/* Exact finite replay of the original orbit. All quantities fit in 64 bits:
   n <= 16e9 and a(n) < 4n. C guarantees at least 64 bits for this type. */
typedef unsigned long long U64;
extern int puts(const char *);

struct record {
    unsigned int length;
    U64 start, initial_value, final_value;
};

static const struct record records[] = {
    {13, 93837822ULL, 135288873ULL, 344072193ULL},
    {14, 182842696ULL, 551118563ULL, 670423415ULL},
    {15, 4940022444ULL, 11193746087ULL, 18113415833ULL},
    {16, 15789912388ULL, 24491044223ULL, 57896345641ULL}
};

/* Check the predicted word directly under the defining recurrence. */
static int check_word(const struct record *r) {
    U64 x = r->initial_value;
    for (unsigned int i = 0; i < 4*r->length; ++i) {
        U64 sum = x + r->start + i + 1;
        int retained = (int)(sum & 1);
        if (retained != (i % 4 >= 2)) return 0;
        x = retained ? sum : sum/2;
    }
    return x == r->final_value;
}

int main(void) {
    /* Track z=a(n)-n. A halving sends odd z to (z-1)/2, and
       retention sends even z to z+n (where n was the old index). */
    U64 z = 0;
    U64 modulus = 2ULL << 26; /* 2 * 4^13 */
    unsigned int next = 0;
    for (U64 n = 2; n <= 16000000000ULL; ++n) {
        z = (z & 1) ? z / 2 : z + n - 1;
        if ((n & 1) || n < 40) continue;
        U64 defect = 24*n - 9*z - 77;
        if (defect & (modulus - 1)) continue;
        if (next >= sizeof records / sizeof records[0]) return 1;
        const struct record *r = &records[next];
        if (n != r->start || n+z != r->initial_value || !check_word(r)) return 2;
        if (defect % (4*modulus) == 0) return 3;
        ++next;
        modulus *= 4;
    }
    if (next != 4 || z + 16000000000ULL != 56502084987ULL) return 4;
    puts("Original orbit verified through index 16,000,000,000. First runs of lengths 13--16 and their endpoints matched; no 17-block start through that index.");
    return 0;
}
