import OMAStatements.S_mse_3261953

/-!
# A fifth-degree sieve for gaps just after powers of three

Let X(k) count the primes strictly between 3^k and 3^k + 3k.
Use R(x) = (x-3)(x-4)(x-7)(x-8). Consecutive roots make R nonnegative
at every integer, while R(0) = 672. The pointwise inequality
R(x) - x R(x) ≤ 672 [x=0] converts two moments into a gap count.

The hypotheses are unproved. To motivate their scale only, a Poisson
variable of mean 3/log 3 would give E[R] about 104.98 and E[X R] about
84.94. The proof assumes no distribution law or independence.
It gives at least N/96 empty intervals in arbitrarily large blocks.
-/

namespace OMA.R_mse_3261953_R1
open OMA.S_mse_3261953 Finset

/-- A fourth moment lower bound along an unbounded sequence of blocks. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ N : ℕ, A ≤ N ∧
    98 * (N : ℤ) ≤ ∑ k ∈ Ico N (2*N),
      let x : ℤ := ((Ioo (3^k) (3^k+3*k)).filter Nat.Prime).card
      (x-3)*(x-4)*(x-7)*(x-8)

/-- An eventual upper bound for the prime-count weighted moment. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ N : ℕ, A ≤ N →
    (∑ k ∈ Ico N (2*N),
      let x : ℤ := ((Ioo (3^k) (3^k+3*k)).filter Nat.Prime).card
      x*((x-3)*(x-4)*(x-7)*(x-8))) ≤ 91 * (N : ℤ)

lemma sieve (s : Finset ℕ) (f : ℕ → ℕ) (N : ℕ)
    (lo : 98 * (N : ℤ) ≤ ∑ k ∈ s,
      let x : ℤ := f k
      (x-3)*(x-4)*(x-7)*(x-8))
    (hi : (∑ k ∈ s,
      let x : ℤ := f k
      x*((x-3)*(x-4)*(x-7)*(x-8))) ≤ 91 * (N : ℤ)) :
    N ≤ 96 * (s.filter fun k => f k = 0).card := by
  let R (x : ℤ) := (x-3)*(x-4)*(x-7)*(x-8)
  have pair (x a : ℤ) : 0 ≤ (x-a)*(x-(a+1)) := by
    rcases (show x ≤ a ∨ a+1 ≤ x by omega) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have point (m : ℕ) : R m - m * R m ≤ if m = 0 then 672 else 0 := by
    by_cases z : m=0
    · subst m; decide
    rw [if_neg z, sub_nonpos]
    have pos : 0 ≤ R m := by
      unfold R
      rw [mul_assoc _ ((m : ℤ)-7)]
      exact mul_nonneg (pair m 3) (pair m 7)
    exact le_mul_of_one_le_left pos (by omega)
  have total : (∑ k ∈ s, (R (f k) - f k * R (f k))) ≤
      ∑ k ∈ s, (if f k = 0 then (672 : ℤ) else 0) :=
    sum_le_sum fun k _ => point _
  rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at total
  change 98 * (N : ℤ) ≤ ∑ k ∈ s, R (f k) at lo
  change (∑ k ∈ s, (f k : ℤ)*R (f k)) ≤ 91 * (N : ℤ) at hi
  omega

lemma delta_pow (k : ℕ) : δ (3^k) = 3*k := by
  unfold δ
  rw [Nat.prime_three.primeFactorsList_pow]
  simp [List.sum_replicate, mul_comm]

theorem main : H1 → H2 → type_of% @OMA.S_mse_3261953.main := by
  rintro h1 ⟨A,h2⟩ finite
  obtain ⟨M,hm⟩ := finite.bddAbove
  obtain ⟨N,hn,lo⟩ := h1 (A+M+1)
  let f (k : ℕ) := ((Ioo (3^k) (3^k+3*k)).filter Nat.Prime).card
  have cnt := sieve (Ico N (2*N)) f N lo (h2 N (by omega))
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((Ico N (2*N)).filter fun k => f k = 0).card by omega)
  obtain ⟨rng,empty⟩ := mem_filter.mp hk
  have low := (mem_Ico.mp rng).1
  have big : k < 3^k := Nat.lt_pow_self (by decide)
  have mem : 2 ≤ 3^k ∧ Unrefined (3^k) := by
    refine ⟨by omega, ?_⟩
    rintro ⟨p,pr,gt,lt⟩
    rw [delta_pow] at lt
    have hp : p ∈ (Ioo (3^k) (3^k+3*k)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Ioo.mpr ⟨gt,lt⟩,pr⟩
    exact (card_pos.mpr ⟨p,hp⟩).ne' empty
  have : 3^k ≤ M := hm mem
  omega
end OMA.R_mse_3261953_R1
