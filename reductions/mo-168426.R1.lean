import OMAStatements.S_mo_168426

/-!
# Reflection and a discrete test for the cubic graph

Reflection reverses the translation edges and preserves the cube edges.
The even estimate controls the variation of the magnitude of an odd
function. Rounding the latter to its sign then costs only a controlled
amount of energy. Both uniform estimates below remain open.
-/

namespace OMA.R_mo_168426_R1
open Finset

/-- Gap on the quotient by reflection. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 →
    ∀ f : ZMod p → ℝ, (∀ x, f (-x) = f x) → (∑ x, f x) = 0 →
    (∑ x, f x ^ 2) ≤ A * ∑ x, ((f (x+1) - f x)^2 + (f (x^3) - f x)^2)

/-- Discrete test on disjoint reflected sets, using their signed indicators. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 →
    ∀ s : ZMod p → ℝ, (∀ x, s (-x) = -s x) →
    (∀ x, s x = -1 ∨ s x = 0 ∨ s x = 1) →
    (∑ x, s x ^ 2) ≤ B * ∑ x, ((s (x+1) - s x)^2 + (s (x^3) - s x)^2)

lemma cubePerm {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2) :
    Function.Bijective (fun x : ZMod p => x ^ 3) := by
  have inv : Function.LeftInverse (fun x : ZMod p => x ^ (2*(p/3)+1))
      (fun x => x^3) := by
    intro x
    change (x^3)^(2*(p/3)+1) = x
    by_cases hx : x = 0
    · simp [hx]
    rw [← pow_mul, show 3*(2*(p/3)+1) = (p-1)*2+1 by omega,
        pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
  exact Finite.injective_iff_bijective.mp inv.injective

lemma rounding (x m : ℝ) : (x - m * x.sign)^2 ≤ (|x| - m)^2 := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    exact le_of_eq (by ring)
  · simpa [h] using sq_nonneg m
  · simp [Real.sign_of_pos h, abs_of_pos h]

lemma edge (x y m : ℝ) :
    m^2 * (x.sign - y.sign)^2 ≤
    3*(x-y)^2 + 3*(|x|-m)^2 + 3*(|y|-m)^2 := by
  have aux (a b c : ℝ) : (a-b+c)^2 ≤ 3*a^2 + 3*b^2 + 3*c^2 := by
    nlinarith [sq_nonneg (a+b), sq_nonneg (a-c), sq_nonneg (b+c)]
  have h := aux (x-y) (x-m*x.sign) (y-m*y.sign)
  linarith only [h, rounding x m, rounding y m]

lemma reflected {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    (∑ x, ((f (-(x+1)) - f (-x))^2 + (f (-(x^3)) - f (-x))^2)) =
    ∑ x, ((f (x+1) - f x)^2 + (f (x^3) - f x)^2) := by
  rw [sum_add_distrib, sum_add_distrib]
  congr 1
  · refine Eq.trans ?_ ((Equiv.subLeft (-1 : ZMod p)).sum_comp
      (fun x => (f (x+1) - f x)^2))
    apply sum_congr rfl
    intro x _
    change _ = (f (-1-x+1) - f (-1-x))^2
    rw [show (-1:ZMod p)-x+1 = -x by ring, show (-1:ZMod p)-x = -(x+1) by ring]
    ring
  · refine Eq.trans ?_ (Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => (f (x^3)-f x)^2))
    apply sum_congr rfl
    intro x _
    change _ = (f ((-x)^3) - f (-x))^2
    rw [show (-x)^3 = -(x^3) by ring]

lemma reindexBound {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (m : ℝ)
    (T : ZMod p → ZMod p) (bij : Function.Bijective T) :
    m^2 * (∑ x, ((g (T x)).sign - (g x).sign)^2) ≤
    3 * (∑ x, (g (T x) - g x)^2) + 6 * ∑ x, (|g x| - m)^2 := by
  have h := sum_le_sum (s := univ) (fun x _ => edge (g (T x)) (g x) m)
  have r : (∑ x, (|g (T x)| - m)^2) = ∑ x, (|g x| - m)^2 :=
    Equiv.sum_comp (Equiv.ofBijective T bij) (fun x => (|g x| - m)^2)
  simp only [sum_add_distrib, ← mul_sum, r] at h
  linarith only [h]

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_168426.main := by
  rintro ⟨A,hA,ha⟩ ⟨B,hB,hb⟩
  let D := 2*A + 2*B*(3+12*A)
  refine ⟨A+D, by unfold D; positivity, ?_⟩
  intro p inst hp f hf
  let M := fun u : ZMod p → ℝ => ∑ x, (u x)^2
  let E := fun u : ZMod p → ℝ =>
    ∑ x, ((u (x+1)-u x)^2 + (u (x^3)-u x)^2)
  have en (u : ZMod p → ℝ) : 0 ≤ E u :=
    sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  let e := fun x => f x + f (-x)
  let g := fun x => f x - f (-x)
  have ge (x) : g (-x) = -g x := by simp [g]
  have he : M e ≤ A * E e := by
    apply ha p hp e
    · intro x
      simp [e, add_comm]
    · have r : (∑ x, f (-x)) = ∑ x, f x := Equiv.sum_comp (Equiv.neg (ZMod p)) f
      simp only [e, sum_add_distrib, r, hf, add_zero]
  let m := (∑ x, |g x|) / (Fintype.card (ZMod p) : ℝ)
  let h := fun x => |g x| - m
  have hh : M h ≤ A * E g := by
    have hz : (∑ x, h x) = 0 := by
      have hc : (Fintype.card (ZMod p) : ℝ) ≠ 0 := by positivity
      simp only [h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, m]
      field_simp
      ring
    refine (ha p hp h (fun x => by simp [h,ge]) hz).trans ?_
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply sum_le_sum
    intro x _
    simp only [h, sub_sub_sub_cancel_right]
    exact add_le_add (sq_le_sq.mpr (abs_abs_sub_abs_le _ _))
      (sq_le_sq.mpr (abs_abs_sub_abs_le _ _))
  let s := fun x => (g x).sign
  have hs : M s ≤ B * E s := by
    apply hb p hp s
    · intro x
      simp only [s,ge,Real.sign_neg]
    · intro x
      rcases lt_trichotomy (g x) 0 with hx|hx|hx
      · exact .inl (Real.sign_of_neg hx)
      · simp [s,hx]
      · exact .inr (.inr (Real.sign_of_pos hx))
  have es : m^2 * E s ≤ 3 * E g + 12 * M h := by
    have t := reindexBound g m (fun x => x+1) (Equiv.addRight (1 : ZMod p)).bijective
    have c := reindexBound g m (fun x => x^3) (cubePerm hp)
    simp only [E, s, M, h, sum_add_distrib]
    linarith only [t,c]
  have mg : M g ≤ 2 * M h + 2*m^2 * M s := by
    simp only [M, h, s, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    nlinarith only [rounding (g x) m, sq_nonneg (g x - 2*m*(g x).sign)]
  have hg : M g ≤ D * E g := by
    have b1 := mul_le_mul_of_nonneg_left hs (sq_nonneg m)
    have b2 := mul_le_mul_of_nonneg_left es hB.le
    have b3 := mul_le_mul_of_nonneg_left hh hB.le
    unfold D
    linarith only [mg,b1,b2,b3,hh]
  have norm : M e + M g = 4 * M f := by
    have r : (∑ x, (f (-x))^2) = M f :=
      Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => (f x)^2)
    calc
      _ = 2 * M f + 2 * ∑ x, (f (-x))^2 := by
        simp only [M, e, g, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [r]; ring
  have energy : E e + E g = 4 * E f := by
    calc
      _ = 2 * E f + 2 * ∑ x, ((f (-(x+1)) - f (-x))^2 +
          (f (-(x^3)) - f (-x))^2) := by
        simp only [E, e, g, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [reflected]; unfold E; ring
  change M f ≤ (A+D) * E f
  have hD : 0 ≤ D := by unfold D; positivity
  linarith only [he, hg, norm, congrArg (fun x : ℝ => (A+D)*x) energy,
    mul_nonneg hA.le (en g), mul_nonneg hD (en e)]

end OMA.R_mo_168426_R1
