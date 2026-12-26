/* Banc d'essai de l'appariement sur le RTL d'Aizelin (variante book_run : un appel par lot de 10 événements) : le code de l'appariement est le binaire produit par le compilateur
   prouvé de bedrock2 (proofs/MatchSize.v), placé à CODE_BASE ; ce harnais le pilote avec les mêmes événements pseudo-aléatoires que
   tools/match-test (QEMU).  Au lieu d'imprimer, il accumule un condensé FNV-1a sur 32 bits, lot par lot : événements du lot,
   puis ses échanges, puis l'état des deux côtés.  La zone de résultat (res) n'y entre pas.  Un point de contrôle est rangé tous les
   100 événements ; tools/match-rtl/refhash.py, avec la taille du lot en argument, calcule les mêmes condensés à partir de la
   spécification (ref.py). */
typedef unsigned int uint32_t;
#ifndef NEV
#define NEV 4000
#endif
#define CAP 16
extern uint32_t callb(uint32_t fn, uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3, uint32_t a4, uint32_t a5, uint32_t a6);
static uint32_t bids[CAP * 3], asks[CAP * 3], nb, na;
#define BATCH 10
static uint32_t outb[(BATCH * CAP + CAP) * 4], tmp[4], res[4];
static uint32_t evs[BATCH * 5];
static uint32_t bk[14];
uint32_t hist[NEV / 100 + 2];
static uint32_t lcg = 12345, h = 2166136261u;
static uint32_t rnd(uint32_t n) { lcg = lcg * 1103515245u + 12345u; return (lcg >> 16) % n; }
static void feed(uint32_t w) { h = (h ^ w) * 16777619u; }
static void feed_side(uint32_t *a, uint32_t n) {
  feed(n);
  for (int i = (int)n - 1; i >= 0; i--) { feed(a[3 * i]); feed(a[3 * i + 1]); feed(a[3 * i + 2]); }
}
int main(void) {
  bk[0] = (uint32_t)bids; bk[1] = (uint32_t)&nb; bk[2] = (uint32_t)asks; bk[3] = (uint32_t)&na;
  bk[4] = (uint32_t)outb; bk[5] = (uint32_t)tmp; bk[6] = (uint32_t)res;
  bk[7] = bk[2]; bk[8] = bk[3]; bk[9] = bk[0]; bk[10] = bk[1]; bk[11] = bk[4]; bk[12] = bk[5]; bk[13] = bk[6];
  uint32_t next_id = 1;
  for (int ev = 0; ev < NEV; ev += BATCH) {
    for (int j = 0; j < BATCH; j++) {
      uint32_t k = rnd(100), side = rnd(2), price = 95 + rnd(11), qty = 1 + rnd(20), r10 = rnd(10), rid = rnd(next_id);
      uint32_t kind = k < 55 ? 0 : (k < 75 ? 1 : 2), id;
      if (kind == 2) id = 1 + rid;
      else if (r10 == 0 && next_id > 1) id = 1 + (rid % (next_id - 1));
      else id = next_id++;
      if (kind == 2) { price = 0; qty = 0; }
      if (kind == 1) price = 0;
      evs[5 * j] = kind; evs[5 * j + 1] = side; evs[5 * j + 2] = id; evs[5 * j + 3] = price; evs[5 * j + 4] = qty;
    }
    bk[4] = bk[11] = (uint32_t)outb;
    callb(CODE_BASE + BOOK_RUN, (uint32_t)bk, (uint32_t)evs, BATCH, CAP, 0, 0, 0);
    for (int j = 0; j < BATCH; j++) for (int i = 0; i < 5; i++) feed(evs[5 * j + i]);
    for (uint32_t *p = outb; p < (uint32_t *)bk[4]; p++) feed(*p);
    feed_side(bids, nb); feed_side(asks, na);
    if ((ev + BATCH) % 100 == 0) hist[(ev + BATCH) / 100 - 1] = h;
  }
  hist[NEV / 100] = 0xC0FFEE;
  for (;;) ;
}
