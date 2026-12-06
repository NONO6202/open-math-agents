import OMAStatements.S_mse_4649148
/-!
# A pair and triple sieve at decimal boundaries

In a block of N=10^r exponents take offsets a,b below N whose digits
are all in 0..4. Subtract a from a string of nines, and add b to a
power of ten. This places the two endpoints in disjoint digit sets.
There are 25^r offset pairs for each exponent before testing primality.

H1 counts prime endpoints, without a consecutiveness requirement.
H2 counts prime triples with an unrestricted interior prime. The
normalization reflects two prime tests at numbers of log size about N,
summed over N exponents. Both estimates are hypotheses.
-/

namespace OMA.R_mse_4649148_R1
open Finset Nat

/-- Prime pairs on arbitrarily large scales. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ r : ℕ, A ≤ r ∧
    let N := 10^r
    let D := (range N).filter fun a => ∀ d ∈ digits 10 a, d ≤ 4
    let S := (Ico N (2*N) ×ˢ (D ×ˢ D)).filter fun t =>
      (10^t.1-1-t.2.1).Prime ∧ (10^t.1+t.2.2).Prime
    25^r ≤ 20*N*S.card

/-- An eventual upper bound for triples, counting interior primes with multiplicity. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ r : ℕ, A ≤ r →
    let N := 10^r
    let D := (range N).filter fun a => ∀ d ∈ digits 10 a, d ≤ 4
    let S := (Ico N (2*N) ×ˢ (D ×ˢ D)).filter fun t =>
      (10^t.1-1-t.2.1).Prime ∧ (10^t.1+t.2.2).Prime
    40*N*(∑ t ∈ S, ((Ioo (10^t.1-1-t.2.1) (10^t.1+t.2.2)).filter Nat.Prime).card) ≤ 25^r

lemma split_digits (k a : ℕ) (lt : a < 10^k) (ok : ∀ d ∈ digits 10 a, d ≤ 4) :
    (∀ d ∈ digits 10 (10^k-1-a), 5 ≤ d) ∧ (∀ d ∈ digits 10 (10^k+a), d ≤ 4) := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by simpa using lt
    subst a
    decide
  | succ k ih =>
    rw [pow_succ] at lt ⊢
    obtain ⟨unit,tail⟩ : a%10 ≤ 4 ∧ ∀ d ∈ digits 10 (a/10), d ≤ 4 := by
      by_cases h : a = 0
      · subst a; simp
      rw [digits_eq_cons_digits_div (by decide : 1<10) h] at ok
      simpa using ok
    have sub := ih (a/10) (by omega) tail
    have pos : 0 < 10^k := by positivity
    have u : 10^k*10-1-a ≠ 0 := by omega
    have v : 10^k*10+a ≠ 0 := by omega
    rw [digits_eq_cons_digits_div (by decide : 1<10) u,
        digits_eq_cons_digits_div (by decide : 1<10) v,
        show (10^k*10-1-a)/10 = 10^k-1-a/10 by omega,
        show (10^k*10+a)/10 = 10^k+a/10 by omega]
    simp only [List.forall_mem_cons]
    exact ⟨⟨by omega,sub.1⟩,⟨by omega,sub.2⟩⟩

lemma adjacent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (empty : ((Ioo p q).filter Nat.Prime).card = 0) :
    ∃ i, nth Nat.Prime i = p ∧ nth Nat.Prime (i+1) = q := by
  have inc : StrictMono (nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let i := Nat.count Nat.Prime p
  let j := Nat.count Nat.Prime q
  have u : nth Nat.Prime i = p := nth_count hp
  have v : nth Nat.Prime j = q := nth_count hq
  have ij : i < j := inc.lt_iff_lt.mp (by rw [u,v]; exact lt)
  refine ⟨i,u,?_⟩
  rcases (show i+1 ≤ j from ij).eq_or_lt with a|a
  · rw [a,v]
  have z : nth Nat.Prime (i+1) ∈ (Ioo p q).filter Nat.Prime := by
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨?_,?_⟩,Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
    · exact u ▸ inc (Nat.lt_succ_self i)
    · exact v ▸ inc a
  exact ((card_pos.mpr ⟨_,z⟩).ne' empty).elim

lemma sift {α : Type} (s : Finset α) (f : α → ℕ) {M N : ℕ} (pos : 0 < M)
    (lo : M ≤ 20*N*s.card) (hi : 40*N*(∑ t ∈ s, f t) ≤ M) :
    ∃ t ∈ s, f t = 0 := by
  by_contra! nonzero
  have bound : s.card ≤ ∑ t ∈ s, f t := by
    simpa using (sum_le_sum (s := s) (f := fun _ => (1:ℕ)) (g := f)
      (fun t ht => Nat.one_le_iff_ne_zero.mpr (nonzero t ht)))
  have := Nat.mul_le_mul_left (40*N) bound
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_mse_4649148.main := by
  rintro h1 ⟨A,h2⟩ finite
  obtain ⟨M,hm⟩ := finite.bddAbove
  obtain ⟨r,hr,lo⟩ := h1 (A+nth Nat.Prime M+1)
  let N : ℕ := 10^r
  let D := (range N).filter fun a => ∀ d ∈ digits 10 a, d ≤ 4
  let S := (Ico N (2*N) ×ˢ (D ×ˢ D)).filter fun t =>
    (10^t.1-1-t.2.1).Prime ∧ (10^t.1+t.2.2).Prime
  obtain ⟨⟨k,a,b⟩,h,empty⟩ := sift S
    (fun t => ((Ioo (10^t.1-1-t.2.1) (10^t.1+t.2.2)).filter Nat.Prime).card)
    (M := 25^r) (N := N) (by positivity) lo (h2 r (by omega))
  simp only [S,D,mem_filter,mem_product,mem_Ico,mem_range] at h
  obtain ⟨⟨⟨nk,_⟩,⟨al,ad⟩,⟨bl,bd⟩⟩,hp,hq⟩ := h
  have rn : r < N := Nat.lt_pow_self (by decide : 1 < 10)
  have pow : N*10 ≤ 10^k := by
    change 10^r*10 ≤ 10^k
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨i,u,v⟩ := adjacent hp hq (by omega) empty
  have left := (split_digits k a (by omega) ad).1
  have right := (split_digits k b (by omega) bd).2
  have le : i ≤ M := by
    apply hm
    change Disjoint (digits 10 (nth Nat.Prime i)).toFinset (digits 10 (nth Nat.Prime (i+1))).toFinset
    rw [u,v,disjoint_left]
    intro d hd he
    have := left d (List.mem_toFinset.mp hd)
    have := right d (List.mem_toFinset.mp he)
    omega
  have upper : nth Nat.Prime i ≤ nth Nat.Prime M := Nat.nth_monotone Nat.infinite_setOfPred_prime le
  rw [u] at upper
  omega
end OMA.R_mse_4649148_R1
