const { createHash } = require("node:crypto");
const { readFileSync } = require("node:fs");
const { join } = require("node:path");

// Reuse the archived forced-triple enumeration and low graph census independently
// of the new checker's direct combinations of triple holes.
const source = readFileSync(join(__dirname, "../exactly-eighteen-large-omissions/replay.cjs"),
  "utf8").replaceAll("\r\n", "\n");
const digest = createHash("sha256").update(source).digest("hex");
if (digest !== "df8a5c942fea526ea8cf4c26a320599aeeafbe2f59d929cff2ab6af2d6376f5a") {
  throw new Error("unexpected eighteen-omission archive");
}
const end = "\nconst result=eighteenHoleCensus(graphCensus);";
const definitions = source.slice(0, source.indexOf(end))
  .replace("nineHoleReps(18)", "nineHoleReps(19)")
  .replace("[3,41,615,4306,12172,11640,2979,147,3,0]", "[1,12,196,2002,8978,15315,8191,1012,22,1]");

const result = new Function(definitions + "\nreturn eighteenHoleCensus(graphCensus);")();
const { types, total, counts, labels, all } = result;
if (all.length || Object.keys(counts).length !== 1 || Object.keys(labels).length !== 1 ||
    total.closed !== 10347638 || total.noLow !== 5397341 || total.repair !== 2838382 ||
    total.weighted !== 2109080 || total.survives !== 2835 || labels.pair !== 2835 ||
    counts.pair !== 2174) {
  throw new Error(JSON.stringify({ types, total, counts, labels, residual: all.length }));
}
console.log(JSON.stringify({ types, total, counts, labels, residual: all.length }));
