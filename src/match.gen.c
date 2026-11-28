// Generated from Bedrock code. Avoid editing directly.
#include <stdint.h>
#include <string.h>
#include <assert.h>

#define BR_WORD_MAX UINTPTR_MAX
typedef uintptr_t br_word_t;
typedef intptr_t br_signed_t;

static_assert(sizeof(br_word_t) == sizeof(br_signed_t), "signed size");
static_assert(UINTPTR_MAX <= BR_WORD_MAX, "pointer fits in int");
static_assert(~(br_signed_t)0 == -(br_signed_t)1, "two's complement");

#if __STDC_VERSION__ >= 202311L && __has_include(<stdbit.h>)
  #include <stdbit.h>
  static_assert(__STDC_ENDIAN_NATIVE__ == __STDC_ENDIAN_LITTLE__, "little-endian");
#elif defined(__GNUC__) && defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__)
  static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "little-endian");
#elif defined(_MSC_VER) && !defined(__clang__) &&                              \
    (defined(_M_IX86) || defined(_M_X64) || defined(_M_ARM) || defined(_M_ARM64))
  // these MSVC targets are little-endian
#else
  #error "failed to confirm that target is little-endian"
#endif

// "An object shall have its stored value accessed only ... a character type."
static inline br_word_t _br_load1(br_word_t a) {
  return *((uint8_t *)a);
}

static inline br_word_t _br_load2(br_word_t a) {
  uint16_t r = 0;
  memcpy(&r, (void *)a, sizeof(r));
  return r;
}

static inline br_word_t _br_load4(br_word_t a) {
  uint32_t r = 0;
  memcpy(&r, (void *)a, sizeof(r));
  return r;
}

static inline br_word_t _br_load(br_word_t a) {
  br_word_t r = 0;
  memcpy(&r, (void *)a, sizeof(r));
  return r;
}

static inline void _br_store1(br_word_t a, uint8_t v) {
  *((uint8_t *)a) = v;
}

static inline void _br_store2(br_word_t a, uint16_t v) {
  memcpy((void *)a, &v, sizeof(v));
}

static inline void _br_store4(br_word_t a, uint32_t v) {
  memcpy((void *)a, &v, sizeof(v));
}

static inline void _br_store(br_word_t a, br_word_t v) {
  memcpy((void *)a, &v, sizeof(v));
}

static inline br_word_t _br_mulhuu(br_word_t a, br_word_t b) {
  #if BR_WORD_MAX == UINT32_MAX
	  return ((uint64_t)a * b) >> 32;
  #elif BR_WORD_MAX == UINT64_MAX && (defined(__GNUC__) || defined(__clang__))
    return ((unsigned __int128)a * b) >> 64;
  #elif defined(_M_X64)
    uint64_t hi;
    _umul128(a, b, &hi);
    return hi;
  #elif defined(_M_ARM64)
    return __umulh(a, b);
  #else
    // See full_mul.v
    br_word_t hh, lh, hl, low, second_halfword_w_oflow, n, ll, M;
    n = ((((0u-(br_word_t)0x1)>>27)&0x3f)+0x1)>>1;
    M = ((br_word_t)0x1<<n)-0x1;
    ll = (a&M)*(b&M);
    lh = (a&M)*(b>>n);
    hl = (a>>n)*(b&M);
    hh = (a>>n)*(b>>n);
    second_halfword_w_oflow = ((ll>>n)+(lh&M))+(hl&M);
    return ((hh+(lh>>n))+(hl>>n))+(second_halfword_w_oflow>>n);
  #endif
}

static inline br_word_t _br_divu(br_word_t a, br_word_t b) {
  if (!b) return -1;
  return a/b;
}

static inline br_word_t _br_remu(br_word_t a, br_word_t b) {
  if (!b) return a;
  return a%b;
}

static void ms_full(br_word_t out, br_word_t st, br_word_t rc, br_word_t tid);
static void ms_part(br_word_t out, br_word_t st, br_word_t rc, br_word_t tid);
static void match_step(br_word_t a, br_word_t n, br_word_t out, br_word_t st, br_word_t p, br_word_t buy, br_word_t tid);
static void match_run(br_word_t a, br_word_t n, br_word_t out, br_word_t st, br_word_t p, br_word_t buy, br_word_t tid);
static void ins_stop(br_word_t st);
static void ins_move(br_word_t a, br_word_t st);
static void ins_step(br_word_t a, br_word_t st, br_word_t op, br_word_t bid);
static void ins_put(br_word_t a, br_word_t st, br_word_t id, br_word_t price, br_word_t qty);
static void ins_run(br_word_t a, br_word_t n, br_word_t st, br_word_t id, br_word_t price, br_word_t qty, br_word_t bid);
static void cx_copy(br_word_t a, br_word_t t);
static void cx_step(br_word_t a, br_word_t st, br_word_t id, br_word_t t);
static void cx_run(br_word_t a, br_word_t n, br_word_t st, br_word_t id);
static void has_step(br_word_t a, br_word_t st, br_word_t id, br_word_t t);
static void has_run(br_word_t a, br_word_t n, br_word_t st, br_word_t id);
static br_word_t lim_check(br_word_t same, br_word_t ns, br_word_t opp, br_word_t no, br_word_t tmp, br_word_t id);
static void lim_match(br_word_t opp, br_word_t nop, br_word_t out, br_word_t tmp, br_word_t id, br_word_t price, br_word_t qty, br_word_t buy);
static void lim_rest(br_word_t same, br_word_t nsp, br_word_t ns, br_word_t tmp, br_word_t id, br_word_t price, br_word_t rest, br_word_t buy);
static void limit(br_word_t sp, br_word_t id, br_word_t price, br_word_t qty, br_word_t buy, br_word_t cap);
static void market(br_word_t opp, br_word_t nop, br_word_t out, br_word_t tmp, br_word_t res, br_word_t id, br_word_t qty, br_word_t buy);
static br_word_t cancel_side(br_word_t a, br_word_t np, br_word_t tmp, br_word_t id);
static void cancel(br_word_t bids, br_word_t nbp, br_word_t asks, br_word_t nap, br_word_t tmp, br_word_t res, br_word_t id);
static void book_step(br_word_t bk, br_word_t kind, br_word_t side, br_word_t id, br_word_t price, br_word_t qty, br_word_t cap);
static void book_run(br_word_t bk, br_word_t ev, br_word_t n, br_word_t cap);

void ms_stop(br_word_t st) {
  _br_store4(st+8, (br_word_t)1);
}

static void ms_full(br_word_t out, br_word_t st, br_word_t rc, br_word_t tid) {
  br_word_t tr, q, qty, nt, pops;
  q = _br_load4(st);
  nt = _br_load4(st+4);
  pops = _br_load4(st+12);
  qty = _br_load4(rc+8);
  tr = out+(nt*16);
  _br_store4(tr, tid);
  _br_store4(tr+4, _br_load4(rc));
  _br_store4(tr+8, _br_load4(rc+4));
  _br_store4(tr+12, qty);
  _br_store4(st, q-qty);
  _br_store4(st+4, nt+1);
  _br_store4(st+12, pops+1);
}

static void ms_part(br_word_t out, br_word_t st, br_word_t rc, br_word_t tid) {
  br_word_t tr, qty, q, nt;
  q = _br_load4(st);
  nt = _br_load4(st+4);
  qty = _br_load4(rc+8);
  tr = out+(nt*16);
  _br_store4(tr, tid);
  _br_store4(tr+4, _br_load4(rc));
  _br_store4(tr+8, _br_load4(rc+4));
  _br_store4(tr+12, q);
  _br_store4(rc+8, qty-q);
  _br_store4(st, (br_word_t)0);
  _br_store4(st+4, nt+1);
}

static void match_step(br_word_t a, br_word_t n, br_word_t out, br_word_t st, br_word_t p, br_word_t buy, br_word_t tid) {
  br_word_t d, pops, mp, ok, q, rc;
  d = _br_load4(st+8);
  q = _br_load4(st);
  pops = _br_load4(st+12);
  if ((br_word_t)(d==(br_word_t)0)) {
    if ((br_word_t)(((br_word_t)(q==(br_word_t)0))==(br_word_t)0)) {
      if ((br_word_t)(pops<n)) {
        rc = a+(((n-pops)-1)*12);
        mp = _br_load4(rc+4);
        if ((br_word_t)(buy==(br_word_t)0)) {
          ok = (br_word_t)(((br_word_t)(mp<p))==(br_word_t)0);
        } else {
          ok = (br_word_t)(((br_word_t)(p<mp))==(br_word_t)0);
        }
        if (ok) {
          if ((br_word_t)(q<(_br_load4(rc+8)))) {
            ms_part(out, st, rc, tid);
          } else {
            ms_full(out, st, rc, tid);
          }
        } else {
          ms_stop(st);
        }
      } else {
        /*skip*/
      }
    } else {
      /*skip*/
    }
  } else {
    /*skip*/
  }
}

static void match_run(br_word_t a, br_word_t n, br_word_t out, br_word_t st, br_word_t p, br_word_t buy, br_word_t tid) {
  br_word_t t;
  t = (br_word_t)0;
  while ((br_word_t)(t<n)) {
    match_step(a, n, out, st, p, buy, tid);
    t = t+1;
  }
}

static void ins_stop(br_word_t st) {
  _br_store4(st+4, (br_word_t)1);
}

static void ins_move(br_word_t a, br_word_t st) {
  br_word_t dst, src, i;
  i = _br_load4(st);
  src = a+((i-1)*12);
  dst = src+12;
  _br_store4(dst, _br_load4(src));
  _br_store4(dst+4, _br_load4(src+4));
  _br_store4(dst+8, _br_load4(src+8));
  _br_store4(st, i-1);
}

static void ins_step(br_word_t a, br_word_t st, br_word_t op, br_word_t bid) {
  br_word_t d, i, src, pr, c;
  d = _br_load4(st+4);
  i = _br_load4(st);
  if ((br_word_t)(d==(br_word_t)0)) {
    if ((br_word_t)(i==(br_word_t)0)) {
      ins_stop(st);
    } else {
      src = a+((i-1)*12);
      pr = _br_load4(src+4);
      if ((br_word_t)(bid==(br_word_t)0)) {
        c = (br_word_t)(((br_word_t)(op<pr))==(br_word_t)0);
      } else {
        c = (br_word_t)(((br_word_t)(pr<op))==(br_word_t)0);
      }
      if (c) {
        ins_move(a, st);
      } else {
        ins_stop(st);
      }
    }
  } else {
    /*skip*/
  }
}

static void ins_put(br_word_t a, br_word_t st, br_word_t id, br_word_t price, br_word_t qty) {
  br_word_t i, r;
  i = _br_load4(st);
  r = a+(i*12);
  _br_store4(r, id);
  _br_store4(r+4, price);
  _br_store4(r+8, qty);
}

static void ins_run(br_word_t a, br_word_t n, br_word_t st, br_word_t id, br_word_t price, br_word_t qty, br_word_t bid) {
  br_word_t t;
  _br_store4(st, n);
  _br_store4(st+4, (br_word_t)0);
  t = (br_word_t)0;
  while ((br_word_t)(t<n)) {
    ins_step(a, st, price, bid);
    t = t+1;
  }
  ins_put(a, st, id, price, qty);
}

static void cx_copy(br_word_t a, br_word_t t) {
  br_word_t dst, src;
  dst = a+((t-1)*12);
  src = dst+12;
  _br_store4(dst, _br_load4(src));
  _br_store4(dst+4, _br_load4(src+4));
  _br_store4(dst+8, _br_load4(src+8));
}

static void cx_step(br_word_t a, br_word_t st, br_word_t id, br_word_t t) {
  br_word_t f, rc;
  f = _br_load4(st);
  if ((br_word_t)(f==(br_word_t)0)) {
    rc = a+(t*12);
    if ((br_word_t)((_br_load4(rc))==id)) {
      _br_store4(st, (br_word_t)1);
      _br_store4(st+4, _br_load4(rc+8));
    } else {
      /*skip*/
    }
  } else {
    cx_copy(a, t);
  }
}

static void cx_run(br_word_t a, br_word_t n, br_word_t st, br_word_t id) {
  br_word_t t;
  _br_store4(st, (br_word_t)0);
  _br_store4(st+4, (br_word_t)0);
  t = (br_word_t)0;
  while ((br_word_t)(t<n)) {
    cx_step(a, st, id, t);
    t = t+1;
  }
}

static void has_step(br_word_t a, br_word_t st, br_word_t id, br_word_t t) {
  br_word_t rc;
  rc = a+(t*12);
  if ((br_word_t)((_br_load4(rc))==id)) {
    _br_store4(st, (br_word_t)1);
  } else {
    /*skip*/
  }
}

static void has_run(br_word_t a, br_word_t n, br_word_t st, br_word_t id) {
  br_word_t t;
  _br_store4(st, (br_word_t)0);
  t = (br_word_t)0;
  while ((br_word_t)(t<n)) {
    has_step(a, st, id, t);
    t = t+1;
  }
}

static br_word_t lim_check(br_word_t same, br_word_t ns, br_word_t opp, br_word_t no, br_word_t tmp, br_word_t id) {
  br_word_t r, f1, f2;
  has_run(same, ns, tmp, id);
  f1 = _br_load4(tmp);
  has_run(opp, no, tmp, id);
  f2 = _br_load4(tmp);
  r = f1|f2;
  return r;
}

static void lim_match(br_word_t opp, br_word_t nop, br_word_t out, br_word_t tmp, br_word_t id, br_word_t price, br_word_t qty, br_word_t buy) {
  br_word_t no, pops;
  no = _br_load4(nop);
  _br_store4(tmp, qty);
  _br_store4(tmp+4, (br_word_t)0);
  _br_store4(tmp+8, (br_word_t)0);
  _br_store4(tmp+12, (br_word_t)0);
  match_run(opp, no, out, tmp, price, buy, id);
  pops = _br_load4(tmp+12);
  _br_store4(nop, no-pops);
}

static void lim_rest(br_word_t same, br_word_t nsp, br_word_t ns, br_word_t tmp, br_word_t id, br_word_t price, br_word_t rest, br_word_t buy) {
  ins_run(same, ns, tmp, id, price, rest, buy);
  _br_store4(nsp, ns+1);
}

static void limit(br_word_t sp, br_word_t id, br_word_t price, br_word_t qty, br_word_t buy, br_word_t cap) {
  br_word_t no, live, po, pno, pout, ntr, ps, pns, ns, ptmp, rest, pres;
  ps = _br_load4(sp);
  pns = _br_load4(sp+4);
  po = _br_load4(sp+8);
  pno = _br_load4(sp+12);
  pout = _br_load4(sp+16);
  ptmp = _br_load4(sp+20);
  pres = _br_load4(sp+24);
  ns = _br_load4(pns);
  no = _br_load4(pno);
  if ((br_word_t)(ns<cap)) {
    live = lim_check(ps, ns, po, no, ptmp, id);
    if (((br_word_t)(qty==(br_word_t)0))|live) {
      _br_store4(pres, (br_word_t)0);
      _br_store4(pres+4, (br_word_t)0);
      _br_store4(pres+8, qty);
      _br_store4(pres+12, (br_word_t)0);
    } else {
      lim_match(po, pno, pout, ptmp, id, price, qty, buy);
      rest = _br_load4(ptmp);
      ntr = _br_load4(ptmp+4);
      _br_store4(pres, ntr);
      _br_store4(pres+4, rest);
      _br_store4(pres+8, (br_word_t)0);
      _br_store4(pres+12, (br_word_t)0);
      if ((br_word_t)(((br_word_t)(rest==(br_word_t)0))==(br_word_t)0)) {
        lim_rest(ps, pns, ns, ptmp, id, price, rest, buy);
      } else {
        /*skip*/
      }
    }
  } else {
    _br_store4(pres, (br_word_t)0);
    _br_store4(pres+4, (br_word_t)0);
    _br_store4(pres+8, qty);
    _br_store4(pres+12, (br_word_t)2);
  }
}

static void market(br_word_t opp, br_word_t nop, br_word_t out, br_word_t tmp, br_word_t res, br_word_t id, br_word_t qty, br_word_t buy) {
  br_word_t no, price, ntr, rest;
  no = _br_load4(nop);
  price = buy*0xffffffff;
  lim_match(opp, nop, out, tmp, id, price, qty, buy);
  rest = _br_load4(tmp);
  ntr = _br_load4(tmp+4);
  _br_store4(res, ntr);
  _br_store4(res+4, (br_word_t)0);
  _br_store4(res+8, rest);
  _br_store4(res+12, (br_word_t)0);
}

static br_word_t cancel_side(br_word_t a, br_word_t np, br_word_t tmp, br_word_t id) {
  br_word_t q, n, f;
  n = _br_load4(np);
  cx_run(a, n, tmp, id);
  f = _br_load4(tmp);
  q = _br_load4(tmp+4);
  _br_store4(np, n-f);
  return q;
}

static void cancel(br_word_t bids, br_word_t nbp, br_word_t asks, br_word_t nap, br_word_t tmp, br_word_t res, br_word_t id) {
  br_word_t q1, q2;
  q1 = cancel_side(bids, nbp, tmp, id);
  q2 = cancel_side(asks, nap, tmp, id);
  _br_store4(res, (br_word_t)0);
  _br_store4(res+4, (br_word_t)0);
  _br_store4(res+8, q1+q2);
  _br_store4(res+12, (br_word_t)0);
}

static void book_step(br_word_t bk, br_word_t kind, br_word_t side, br_word_t id, br_word_t price, br_word_t qty, br_word_t cap) {
  br_word_t po, pb, pnb, pa, pna, pt, pr;
  pb = _br_load4(bk);
  pnb = _br_load4(bk+4);
  pa = _br_load4(bk+8);
  pna = _br_load4(bk+12);
  po = _br_load4(bk+16);
  pt = _br_load4(bk+20);
  pr = _br_load4(bk+24);
  if ((br_word_t)(kind==(br_word_t)0)) {
    if ((br_word_t)(side==(br_word_t)0)) {
      limit(bk+28, id, price, qty, side, cap);
    } else {
      limit(bk, id, price, qty, side, cap);
    }
  } else {
    if ((br_word_t)(kind==(br_word_t)1)) {
      if ((br_word_t)(side==(br_word_t)0)) {
        market(pb, pnb, po, pt, pr, id, qty, side);
      } else {
        market(pa, pna, po, pt, pr, id, qty, side);
      }
    } else {
      cancel(pb, pnb, pa, pna, pt, pr, id);
    }
  }
}

static void book_run(br_word_t bk, br_word_t ev, br_word_t n, br_word_t cap) {
  br_word_t t;
  t = (br_word_t)0;
  while ((br_word_t)(t<n)) {
    book_step(bk, _br_load4(ev+(t*20)), _br_load4((ev+(t*20))+4), _br_load4((ev+(t*20))+8), _br_load4((ev+(t*20))+12), _br_load4((ev+(t*20))+16), cap);
    _br_store4(bk+16, (_br_load4(bk+16))+((_br_load4(_br_load4(bk+24)))*16));
    _br_store4((bk+28)+16, _br_load4(bk+16));
    t = t+1;
  }
}
