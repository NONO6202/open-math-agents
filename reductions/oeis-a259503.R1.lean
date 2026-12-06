import OMAStatements.S_oeis_a259503

/-!
# A259503 via squares shifted by two Fibonacci numbers

A positive Lucas index must be 1 modulo 6. For even indices the
obstruction comes from the largest power of two dividing the index.
The product identity then gives two signs. In the sum case the gap
two would leave an unshifted square Fibonacci number. We completely
classify this branch by descent modulo Lucas numbers of dyadic index.
The zero Lucas index instead gives two fixed quartic curves.
-/

namespace OMA.R_oeis_a259503_R1
open OMA.S_oeis_a259503 Nat

/-- Integral points on two fixed nonsingular quartics. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ k y : ℕ, (y^2 + 16 = 5*(k^2+1)^2 ∨ y^2 = 5*(k^2+1)^2 + 16) → k ≤ B

/-- A difference of Fibonacci numbers one above a square. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ k m n : ℕ, n ≤ m →
    ((m-n)%12 = 2 ∨ ((m+n)%12 = 2 ∧ n%2 = 1)) →
    fib m = k^2+1+fib n → k ≤ B

/-- A sum with both indices even and the smaller index at least four. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ k m n : ℕ, 4 ≤ n → n ≤ m → n%2 = 0 → (m+n)%12 = 2 →
    fib m + fib n = k^2+1 → k ≤ B

lemma recV (n : ℕ) : lucas (2*(n+2)) + lucas (2*n) = 3 * lucas (2*(n+1)) := by
  rw [show 2*(n+2) = 2*n+2+2 by ring, show 2*(n+1) = 2*n+2 by ring,
    lucas, lucas, lucas]
  omega

lemma shift (d n : ℕ) : lucas (2*(n+2*d)) + lucas (2*n) = lucas (2*(n+d))*lucas (2*d) := by
  induction d using Nat.twoStepInduction generalizing n with
  | zero => simp [show lucas 0 = 2 by rfl]; ring
  | one => simpa [show lucas (2*1) = 3 by rfl, mul_comm] using recV n
  | more d ih ih' =>
    have a := ih (n+2)
    have b := ih' (n+1)
    have e := recV (n+2*d+2)
    have h := recV d
    have u := recV n
    have hh := congrArg (· * lucas (2*(2+n+d))) h
    ring_nf at a b e u hh ⊢
    nlinarith only [a,b,e,u,hh]

lemma doubleV (d : ℕ) : lucas (2*(2*d)) + 2 = (lucas (2*d))^2 := by
  simpa [show lucas 0 = 2 by rfl, sq] using shift d 0

lemma dyadic (s : ℕ) : lucas (2*(2^s)) % 4 = 3 ∧ (s = 0 ∨ lucas (2*(2^s)) % 3 ≠ 0) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ']
    have h := doubleV (2^s)
    have eq4 := congrArg (· % 4) h
    have eq3 := congrArg (· % 3) h
    rw [Nat.pow_mod, ih.1] at eq4
    rw [Nat.pow_mod] at eq3
    have hh := Nat.mod_lt (lucas (2*(2^s))) (by decide : 0 < 3)
    interval_cases t : lucas (2*(2^s)) % 3 <;> norm_num at eq3 eq4 <;> omega

lemma odd_dvd (d t : ℕ) : lucas (2*d) ∣ lucas (2*((2*t+1)*d)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show (2*(t+1)+1)*d = (2*t+1)*d+2*d by ring]
    apply (Nat.dvd_add_iff_left ih).mpr
    rw [shift]
    exact dvd_mul_left _ _

lemma obstruction {M x y : ℕ} (hM : M%4 = 3) (hy : y.Coprime M)
    (dvd : M ∣ 2*x^2+2*y^2) : False := by
  have h2 : IsUnit (2 : ZMod M) := by
    simpa using (ZMod.isUnit_iff_coprime 2 M).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  have h : (2 : ZMod M)*x^2+2*y^2 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2*x^2+2*y^2) M).mpr dvd
  have e : (x : ZMod M)^2 = -(y : ZMod M)^2 := by
    apply h2.mul_left_cancel
    linear_combination h
  obtain ⟨z,hz⟩ := ((ZMod.isUnit_iff_coprime y M).mpr hy).exists_right_inv
  have hs : IsSquare (-1 : ZMod M) := by
    refine ⟨x*z, ?_⟩
    rw [← sq, mul_pow, e, neg_mul, ← mul_pow, hz, one_pow]
  obtain ⟨a,b,hab⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hs
  have r (a : ℕ) : a^2%4 = 0 ∨ a^2%4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt a (by decide : 0 < 4)
    interval_cases a%4 <;> decide
  have := r a
  have := r b
  omega

lemma dyadic_dvd (n : ℕ) (hn : n ≠ 0) :
    ∃ M, M ∣ lucas (2*n) ∧ M%4 = 3 ∧ (2 ∣ n → (3 : ℕ).Coprime M) := by
  obtain ⟨s,t,⟨u,hu⟩,he⟩ := Nat.exists_eq_two_pow_mul_odd hn
  obtain ⟨r,hs⟩ := dyadic s
  refine ⟨lucas (2*(2^s)), ?_, r, ?_⟩
  · rw [he,hu,mul_comm (2^s) (2*u+1)]; exact odd_dvd _ _
  intro h
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  rcases hs with rfl|hs
  · simp at he; omega
  · omega

lemma twice_sq {m x : ℕ} (hm : 3 ≤ m) (he : lucas (2*m) = 2*x^2) : m = 3 := by
  by_contra ne
  rcases (show 2 ∣ m ∨ 4 ∣ m-3 ∨ 4 ∣ m+3 by omega) with h|h|h
  · obtain ⟨u,rfl⟩ := h
    obtain ⟨M,d,r,_⟩ := dyadic_dvd u (by omega)
    apply obstruction (x := x) (y := 1) r (by simp)
    rw [← he, one_pow, mul_one, doubleV]
    exact dvd_pow d (by decide)
  · let u := (m-3)/2
    obtain ⟨M,d,r,c⟩ := dyadic_dvd u (by unfold u; omega)
    apply obstruction (x := x) (y := 3) r (c (by unfold u; omega))
    rw [← he, show 2*3^2 = lucas (2*3) by rfl, show m = 3+2*u by unfold u; omega, shift]
    exact dvd_mul_of_dvd_right d _
  · let u := (m+3)/2
    obtain ⟨M,d,r,c⟩ := dyadic_dvd u (by unfold u; omega)
    apply obstruction (x := x) (y := 3) r (c (by unfold u; omega))
    rw [← he, show 2*3^2 = lucas (2*3) by rfl, show m = 3+2*(u-3) by unfold u; omega, shift,
      show 3+(u-3) = u by unfold u; omega]
    exact dvd_mul_of_dvd_left d _

lemma lucas_fib (n : ℕ) : lucas n + fib n = 2 * fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n a b =>
    rw [lucas, fib_add_two (n := n+1), fib_add_two (n := n)]
    have c : fib (n+1+1) = fib n + fib (n+1) := fib_add_two
    omega

lemma evenFib {n : ℕ} (hn : 3 ∣ n) : 2 ∣ fib n := by
  change fib 3 ∣ fib n
  exact Nat.fib_dvd 3 n hn

theorem square_multiple {n k : ℕ} (hn : 6 ∣ n) (pos : 0 < n)
    (sqn : fib (2*n) = k^2) : n = 6 := by
  obtain ⟨a,ha⟩ := evenFib (n := n) (by omega)
  have lf := lucas_fib n
  obtain ⟨b,hb⟩ : 2 ∣ lucas n := by omega
  have sum : b+a = fib (n+1) := by omega
  have cp : b.Coprime a := by
    have h := (fib_coprime_fib_succ n).of_dvd_left (show a ∣ fib n by rw [ha]; exact dvd_mul_left _ _)
    rw [← sum, Nat.coprime_add_self_right] at h
    exact h.symm
  rw [fib_two_mul, show 2*fib (n+1)-fib n = lucas n by omega, ha, hb] at sqn
  obtain ⟨w,hw⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ k^2 by rw [← sqn]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [hw] at sqn
  have eq : b*a = w^2 := by nlinarith
  obtain ⟨x,hx⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (GCDMonoid.gcd b a) from Nat.isUnit_iff.mpr cp.gcd_eq_one) eq
  have e : lucas (2*(n/2)) = 2*x^2 := by
    rw [show 2*(n/2)=n by omega,hb,hx]
  have := twice_sq (by omega) e
  omega

lemma cass (n : ℕ) : (n%2 = 0 ∧ fib (n+1)^2 = fib n*fib (n+2)+1) ∨
    (n%2 = 1 ∧ fib n*fib (n+2) = fib (n+1)^2+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have a := fib_add_two (n := n)
    have b := fib_add_two (n := n+1)
    rcases ih with ⟨r,e⟩ | ⟨r,e⟩
    · right; refine ⟨by omega, ?_⟩; rw [b]; rw [a] at e ⊢; nlinarith
    · left; refine ⟨by omega, ?_⟩; rw [b]; rw [a] at e ⊢; nlinarith

lemma luc2 (i : ℕ) : lucas (i+2) = fib i + 3*fib (i+1) := by
  have h := lucas_fib (i+2)
  rw [show i+2+1=i+1+2 by omega, fib_add_two (n := i+1),
    show i+1+1=i+2 by omega, fib_add_two (n := i)] at h
  omega

lemma per (i : ℕ) : fib i % 8 = fib (i%12) % 8 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i < 12
    · rw [Nat.mod_eq_of_lt h]
    obtain ⟨n,rfl⟩ : ∃ n, i = n+12 := ⟨i-12,by omega⟩
    rw [show (n+12)%12=n%12 by omega, ← ih n (by omega), show n+12=n+11+1 by omega,
      fib_add, show fib 11 = 89 by rfl, show fib (11+1) = 144 by rfl]
    omega

lemma residue {i k : ℕ} (eq : k^2+1 = fib i * lucas (i+2)) : i%6 = 5 := by
  rw [luc2] at eq
  have eq8 := congrArg (· % 8) eq
  have p : fib (i+1)%8 = fib (i%12+1)%8 := by
    rw [per (i+1), per (i%12+1), show (i%12+1)%12=(i+1)%12 by omega]
  rw [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, Nat.add_mod (fib i), Nat.mul_mod 3, per i, p] at eq8
  have table : ∀ a : Fin 12, ∀ b : Fin 8,
      (b.val^2%8 + 1%8)%8 = (fib a.val%8 * ((fib a.val%8+(3%8*(fib (a.val+1)%8))%8)%8))%8 →
        a.val%6 = 5 := by decide
  have := table ⟨i%12, Nat.mod_lt _ (by decide)⟩ ⟨k%8, Nat.mod_lt _ (by decide)⟩ eq8
  change (i%12)%6 = 5 at this
  omega

theorem classify (i k : ℕ) (eq : k^2 + 1 = fib i * lucas (i+2)) : i = 5 ∧ k = 12 := by
  have r := residue eq
  have cs := cass i
  rw [luc2] at eq
  have fs : fib (2*(i+1)) = k^2 := by
    rw [fib_two_mul, show 2*fib (i+1+1)-fib (i+1) = 2*fib i+fib (i+1) by
      have h : fib (i+1+1) = fib i+fib (i+1) := fib_add_two
      omega]
    rcases cs with ⟨h,_⟩|⟨_,e⟩
    · omega
    rw [fib_add_two] at e
    nlinarith
  have h := square_multiple (by omega) (by omega) fs
  have : i = 5 := by omega
  subst i
  rw [show fib (2*(5+1))=144 by rfl] at fs
  exact ⟨rfl, by nlinarith⟩

lemma index {i j k : ℕ} (eq : k^2+1 = fib i * lucas j) : j = 0 ∨ j%6 = 1 := by
  by_cases zero : j = 0
  · exact Or.inl zero
  right
  have dv : lucas j ∣ k^2+1 := by rw [eq]; exact dvd_mul_left _ _
  have exclude (M : ℕ) (d : M ∣ lucas j) (r : M%4 = 3) : False := by
    apply obstruction (x := k) (y := 1) r (by simp)
    rw [one_pow, ← mul_add]
    exact dvd_mul_of_dvd_right (d.trans dv) _
  by_cases even : 2 ∣ j
  · obtain ⟨u,rfl⟩ := even
    obtain ⟨M,d,r,_⟩ := dyadic_dvd u (by omega)
    exact (exclude M d r).elim
  have per6 (n : ℕ) : lucas (n+6)%4 = lucas n%4 := by
    induction n using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more n a b =>
      change (lucas (n+1+6) + lucas (n+6))%4 = (lucas (n+1) + lucas n)%4
      rw [Nat.add_mod, a, b, ← Nat.add_mod]
  have perL (n : ℕ) : lucas n%4 = lucas (n%6)%4 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 6
      · rw [Nat.mod_eq_of_lt h]
      obtain ⟨m,rfl⟩ : ∃ m, n=m+6 := ⟨n-6,by omega⟩
      rw [per6, ih m (by omega), show (m+6)%6=m%6 by omega]
  rcases (show j%6=1 ∨ j%6=3 ∨ j%6=5 by omega) with a|a|a
  · exact a
  · have v : 4 ∣ lucas j := Nat.dvd_of_mod_eq_zero (by rw [perL j,a]; decide)
    have z := Nat.mod_eq_zero_of_dvd (v.trans dv)
    rw [Nat.add_mod,Nat.pow_mod] at z
    have := Nat.mod_lt k (by decide : 0 < 4)
    interval_cases k%4 <;> norm_num at z
  · exact (exclude _ (dvd_refl _) (by rw [perL j,a]; decide)).elim

lemma det (d n : ℕ) :
    (n%2 = 0 ∧ fib (n+d)*fib (n+1) = fib (n+d+1)*fib n + fib d) ∨
    (n%2 = 1 ∧ fib (n+d+1)*fib n = fib (n+d)*fib (n+1) + fib d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ+d=n+d+1 by omega, show n.succ+1=n+2 by omega, fib_add_two,
      show n+d+1+1=n+d+2 by omega, fib_add_two (n := n+d)]
    rcases ih with ⟨h,e⟩|⟨h,e⟩
    · right; exact ⟨by omega, by nlinarith⟩
    · left; exact ⟨by omega, by nlinarith⟩

lemma product (i j : ℕ) :
    fib i * lucas j + fib (i+1)*fib j = fib (i+j) + fib i*fib (j+1) := by
  have h := fib_add i j
  have g := fib_add i (j+1)
  rw [show i+(j+1)+1=i+j+2 by omega, fib_add_two, show j+1+1=j+2 by omega,
    fib_add_two (n := j)] at g
  nlinarith [congrArg (fib i * ·) (lucas_fib j)]

lemma norm_id (i : ℕ) :
    lucas i ^ 2 + 4 = 5 * fib i ^ 2 ∨ lucas i ^ 2 = 5 * fib i ^ 2 + 4 := by
  have l := lucas_fib i
  have m := congrArg (· ^ 2) l
  have n := congrArg (· * fib i) l
  rcases cass i with ⟨_,h⟩|⟨_,h⟩
  · right; rw [fib_add_two] at h; nlinarith
  · left; rw [fib_add_two] at h; nlinarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a259503.main := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  apply (Set.finite_Iic (B+C+D+12)).subset
  rintro k ⟨i,j,eq⟩
  rw [Set.mem_Iic]
  rcases index eq with rfl|hj
  · have b : k ≤ B := by
      apply hB k (2*lucas i)
      rw [eq, show lucas 0 = 2 by rfl]
      rcases norm_id i with h|h
      · left; nlinarith
      · right; nlinarith
    omega
  have p := product i j
  by_cases le : j ≤ i
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    rcases det d j with ⟨h,_⟩|⟨_,h⟩
    · omega
    have c := hC k (j+d+j) d (by omega) (Or.inl (by omega)) (by omega)
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
  rcases det d i with ⟨h,e⟩|⟨h,e⟩
  · rw [mul_comm (fib (i+d)) (fib (i+1)), mul_comm (fib (i+d+1)) (fib i)] at e
    have c := hC k (i+(i+d)) d (by omega) (Or.inr ⟨by omega,by omega⟩) (by omega)
    omega
  · by_cases two : d = 2
    · subst d
      have := classify i k eq
      omega
    rw [mul_comm (fib (i+d)) (fib (i+1)), mul_comm (fib (i+d+1)) (fib i)] at e
    have b := hD k (i+(i+d)) d (by omega) (by omega) (by omega) (by omega) (by omega)
    omega

end OMA.R_oeis_a259503_R1
