/* Banc d'exécution sur le RTL : même flux d'événements que tools/match-test/harness.c, mais le code appelé est le binaire
   produit par le compilateur prouvé de bedrock2 (proofs/MatchSize.v), non le C engendré. La sortie est écrite dans un tampon
   de la RAM (adresse 0x10000 : longueur, puis octets), que le banc Verilator relit. */
typedef unsigned int uint32_t; typedef unsigned char uint8_t;
extern uint32_t bs_wrap(uint32_t bk, uint32_t kind, uint32_t side, uint32_t id, uint32_t price, uint32_t qty, uint32_t cap);
volatile uint32_t done_flag;
__attribute__((section(".outbuf"))) volatile uint32_t outlen;
__attribute__((section(".outbuf"))) volatile uint8_t outbuf[60000];
static void putc_(char c) { outbuf[outlen] = (uint8_t)c; outlen = outlen + 1; }
static void puts_(const char *s) { while (*s) putc_(*s++); }
static void print_dec(uint32_t v) {
  char b[12]; int i = 0;
  if (v == 0) { putc_('0'); return; }
  while (v) { b[i++] = '0' + (v % 10); v /= 10; }
  while (i) putc_(b[--i]);
}
#ifndef NEV
#define NEV 150
#endif
#define CAP 16
static uint32_t bids[CAP * 3], asks[CAP * 3], nb, na;
static uint32_t outb[(CAP + 1) * 4], tmp[4], res[4];
static uint32_t bk[14];
static uint32_t lcg = 12345;
static uint32_t rnd(uint32_t n) { lcg = lcg * 1103515245u + 12345u; return (lcg >> 16) % n; }
static void print_side(const char *tag, uint32_t *a, uint32_t n) {
  puts_(tag);
  for (int i = (int)n - 1; i >= 0; i--) { putc_(' '); print_dec(a[3*i]); putc_(':'); print_dec(a[3*i+1]); putc_(':'); print_dec(a[3*i+2]); }
}
int main(void) {
  bk[0] = (uint32_t)bids; bk[1] = (uint32_t)&nb; bk[2] = (uint32_t)asks; bk[3] = (uint32_t)&na;
  bk[4] = (uint32_t)outb; bk[5] = (uint32_t)tmp; bk[6] = (uint32_t)res;
  bk[7] = bk[2]; bk[8] = bk[3]; bk[9] = bk[0]; bk[10] = bk[1]; bk[11] = bk[4]; bk[12] = bk[5]; bk[13] = bk[6];
  uint32_t next_id = 1;
  for (int ev = 0; ev < NEV; ev++) {
    uint32_t k = rnd(100), side = rnd(2), price = 95 + rnd(11), qty = 1 + rnd(20), r10 = rnd(10), rid = rnd(next_id);
    uint32_t kind = k < 55 ? 0 : (k < 75 ? 1 : 2), id;
    if (kind == 2) id = 1 + rid;
    else if (r10 == 0 && next_id > 1) id = 1 + (rid % (next_id - 1));
    else id = next_id++;
    if (kind == 2) { price = 0; qty = 0; }
    if (kind == 1) price = 0;
    res[0] = res[1] = res[2] = res[3] = 0;
    bs_wrap((uint32_t)bk, kind, side, id, price, qty, CAP);
    print_dec(kind); putc_(' '); print_dec(side); putc_(' '); print_dec(id); putc_(' '); print_dec(price); putc_(' '); print_dec(qty);
    puts_(" |"); for (int i = 0; i < 4; i++) { putc_(' '); print_dec(res[i]); }
    puts_(" |");
    for (uint32_t t = 0; t < res[0]; t++) { putc_(' '); for (int f = 0; f < 4; f++) { if (f) putc_(','); print_dec(outb[4*t+f]); } }
    puts_(" |"); print_side(" B", bids, nb); puts_(" |"); print_side(" A", asks, na); putc_('\n');
  }
  return 0;
}
