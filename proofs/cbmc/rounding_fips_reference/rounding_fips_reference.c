// Copyright (c) The mldsa-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

/*
 * Reference check of the rounding contracts against FIPS 204.
 *
 * Standalone: it includes no mldsa-native header. It writes FIPS 204
 * Algorithms 35 (Power2Round), 36 (Decompose) and 40 (UseHint) in C and
 * asks CBMC to compare a contract clause against them for every a in
 * [0, MLDSA_Q). It is not named *harness.c, so list_proofs.sh and
 * `tests cbmc` do not run it. Run it by hand in the cbmc nix shell:
 *
 *   cbmc rounding_fips_reference.c                       power2round, unique
 *   cbmc rounding_fips_reference.c -DSOUND               power2round, sound
 *   cbmc rounding_fips_reference.c -DDEC -DG2=95232      decompose, unique
 *   cbmc rounding_fips_reference.c -DDEC -DG2=95232 -DSOUND
 *   cbmc rounding_fips_reference.c -DUH -DG2=95232       use_hint formula
 *
 * G2 is MLDSA_GAMMA2: 95232 (ML-DSA-44) or 261888 (ML-DSA-65/87).
 * - unique (default): every (a1, a0) the clause accepts is the FIPS output;
 * - sound (-DSOUND): the FIPS output satisfies the clause;
 * - -DUH: the closed form MLD_USE_HINT_SPEC equals Algorithm 40, h = 0, 1.
 * The clause defaults to the one in rounding.h; another one can be given
 * with '-DCLAUSE=(...)', e.g. '-DCLAUSE=((a1 * D2 + a0 - a) % Q == 0)'
 * (the old power2round clause; add --trace for a counterexample).
 */
#include <stdint.h>
#define Q 8380417
#ifndef G2
#define G2 95232
#endif
#define M ((Q - 1) / (2 * G2))
#define D2 8192
#ifndef CLAUSE
#if defined(DEC)
#define CLAUSE ((a1 * 2 * G2 + a0 == a && a0 > -G2) || (a1 == 0 && a0 == a - Q))
#else
#define CLAUSE (a0 == a - a1 * D2)
#endif
#endif
int32_t nondet_int32(void);

static void fips_power2round(int32_t a, int32_t *r1, int32_t *r0) /* Alg 35 */
{
  int32_t t = a % D2;
  if (t > D2 / 2)
  {
    t -= D2;
  }
  *r0 = t;
  *r1 = (a - t) / D2;
}

static void fips_decompose(int32_t a, int32_t *r1, int32_t *r0) /* Alg 36 */
{
  int32_t t = a % (2 * G2);
  if (t > G2)
  {
    t -= 2 * G2; /* r0 = r+ mod+- 2g2 */
  }
  if (a - t == Q - 1)
  {
    *r1 = 0;
    *r0 = t - 1;
  }
  else
  {
    *r1 = (a - t) / (2 * G2);
    *r0 = t;
  }
}

static int32_t fips_use_hint(int32_t a, int32_t h) /* Alg 40 */
{
  int32_t r1, r0;
  fips_decompose(a, &r1, &r0);
  if (h == 1 && r0 > 0)
  {
    return (r1 + 1) % M;
  }
  if (h == 1 && r0 <= 0)
  {
    return (r1 - 1 + M) % M; /* math mod, in [0,m) */
  }
  return r1;
}

#define UH_R(a) (((a) + G2 - 1) / (2 * G2))
#define UH_HB(a) (UH_R(a) % M)
#define UH_POS(a) (UH_R(a) < M && (a) - UH_R(a) * 2 * G2 > 0)
#define UH_SPEC(a, h)  \
  ((h) == 0 ? UH_HB(a) \
            : (UH_POS(a) ? (UH_HB(a) + 1) % M : (UH_HB(a) + M - 1) % M))

int main(void)
{
  int32_t a = nondet_int32();
  __CPROVER_assume(a >= 0 && a < Q);
#if defined(UH)
  int32_t h = nondet_int32();
  __CPROVER_assume(h == 0 || h == 1);
  __CPROVER_assert(UH_SPEC(a, h) == fips_use_hint(a, h),
                   "use_hint formula == FIPS Alg 40");
#else
  int32_t r1, r0;
#if defined(DEC)
  fips_decompose(a, &r1, &r0);
#define BOUNDS (a0 >= -G2 && a0 <= G2 && a1 >= 0 && a1 < M)
#else
  fips_power2round(a, &r1, &r0);
#define BOUNDS (a0 > -(D2 / 2) && a0 <= D2 / 2 && a1 >= 0 && a1 <= (Q - 1) / D2)
#endif
#ifdef SOUND
  {
    int32_t a1 = r1, a0 = r0;
    __CPROVER_assert(BOUNDS && (CLAUSE), "FIPS output satisfies the contract");
  }
#else
  int32_t a1 = nondet_int32(), a0 = nondet_int32();
  __CPROVER_assume(BOUNDS && (CLAUSE));
  __CPROVER_assert(a1 == r1 && a0 == r0, "contract determines the FIPS output");
#endif
#endif
  return 0;
}
