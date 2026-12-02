"""Read or download the pinned, public mouse islet atlas with validated HTTP ranges."""
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import io
from itertools import batched
from pathlib import Path
import sys
import time

import requests

URL = "https://datasets.cellxgene.cziscience.com/2cf0b367-e31b-4ab3-8557-8f2c4ac2a31a.h5ad"
SIZE = 4072835803
ETAG = '"22ff9571bb883626c95e14ede2cb7c8c-486"'


def fetch_range(get, start, end, cache_query=False):
    requested = f"bytes={start}-{end}"
    expected = f"bytes {start}-{end}/{SIZE}"
    params = {"range_start": start} if cache_query else None
    for attempt in range(4):
        try:
            with get(URL, params=params,
                     headers={"Range": requested, "If-Range": ETAG},
                     stream=True, timeout=(15, 45)) as response:
                if response.status_code != 206 or response.headers.get("Content-Range") != expected:
                    raise ValueError(f"Invalid range response: {response.status_code} {requested}")
                if response.headers.get("ETag") != ETAG:
                    raise ValueError("The dataset ETag differs from the pinned version")
                result = response.content
            if len(result) != end - start + 1:
                raise ValueError(f"Truncated range: {requested}")
            return result
        except (ValueError, requests.RequestException):
            if attempt == 3:
                raise
            time.sleep(attempt + 1)


class RangeReader(io.RawIOBase):
    block_size = 512 * 1024

    def __init__(self, cache):
        self.pos = 0
        self.cache = Path(cache)
        self.cache.mkdir(parents=True, exist_ok=True)
        self.session = requests.Session()

    def readable(self):
        return True

    def seekable(self):
        return True

    def tell(self):
        return self.pos

    def seek(self, offset, whence=0):
        if whence == 0:
            self.pos = offset
        elif whence == 1:
            self.pos += offset
        elif whence == 2:
            self.pos = SIZE + offset
        else:
            raise ValueError(f"Invalid whence: {whence}")
        if self.pos < 0:
            raise ValueError("Negative seek offset")
        return self.pos

    @lru_cache(maxsize=48)
    def block(self, idx):
        start = idx * self.block_size
        end = min(start + self.block_size, SIZE) - 1
        path = self.cache / f"{idx:06d}.bin"
        if path.exists():
            cached = path.read_bytes()
            if len(cached) == end - start + 1:
                return cached
        result = fetch_range(self.session.get, start, end, cache_query=True)
        path.write_bytes(result)
        return result

    def readinto(self, destination):
        out = memoryview(destination).cast("B")
        copied = 0
        while copied < len(out) and self.pos < SIZE:
            index, shift = divmod(self.pos, self.block_size)
            data = self.block(index)
            length = min(len(out) - copied, len(data) - shift)
            out[copied:copied+length] = data[shift:shift+length]
            copied += length
            self.pos += length
        return copied


def download(path):
    block_size = 16 * 1024**2
    part = path.with_suffix(".ranges.part")
    if path.exists() or part.exists():
        raise FileExistsError(f"Destination or partial file exists: {path}")
    offsets = range(0, SIZE, block_size)

    def chunk(start):
        return fetch_range(requests.get, start, min(start + block_size, SIZE) - 1)

    with part.open("xb") as file, ThreadPoolExecutor(max_workers=8) as pool:
        count = 0
        for batch in batched(offsets, 8):
            for data in pool.map(chunk, batch):
                file.write(data)
                count += 1
            file.flush()
            print(f"{count}/{len(offsets)} ranges written", flush=True)
    if part.stat().st_size != SIZE:
        raise ValueError("Downloaded file size does not match the pinned asset")
    part.rename(path)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python cellxgene_asset.py output.h5ad")
    download(Path(sys.argv[1]))
