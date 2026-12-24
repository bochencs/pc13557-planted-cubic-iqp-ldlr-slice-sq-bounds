import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Formal Verification for PC-13557

Kernel-checked Lean 4.35.0 proofs (zero `sorry`, zero `native_decide`, standard axioms only)
of the core algebraic, Fourier-analytic, Gaussian-binomial, low-degree likelihood ratio,
and alternating-matrix rank-profile theorems underlying our restricted-model lower bounds
for the cubic planted independent space problem (`PC-13557`, Bläser et al., arXiv:2609.39918v1).

## Scope of Formalization
1. **Section 1 (Graded Affine One-Time Pad, Theorem 1):** General finite-group upper-triangular
   bijection and exact uniform marginal / decoupling theorem for `(g_3, g_{\le 2}) ↦ (A* g_3, Ψ_A(g_3) + Φ_A(g_{\le 2}))`.
2. **Section 2 (F_2-Character Orthogonality & Subspace Mixture Fourier Law, Theorem 1):**
   Exact character sum over finite additive subgroups of F_2-vector spaces and exact Fourier
   coefficients of uniform mixtures over equal-sized subspace annihilators.
3. **Section 3 (Euler Products & Gaussian Binomial Bounds):** Universal non-asymptotic bounds
   `φ(k) > 9/32`, `φ_even(l) > 11/16`, `2^{r(n-r)} ≤ [n choose r]_2 ≤ 4·2^{r(n-r)}`,
   `[n-r choose h-r]_2 / [n choose h]_2 ≤ 2^{-r(n-h)}`, and the `r = 3` lower bound.
4. **Section 4 (Support-Rank Phase Transition & Superlinear LDLR, Theorems 2 & 3):**
   Subcritical Regime-1 layer and geometric-sum bounds (`≤ 2^{-3(n-2h)/2 - 6}`), supercritical
   `r = 3` energy blowup (`≥ 2^{6h - 3n - 13}`), and Regime-2 combinatorial sum bound `≤ n^{3D}`.
5. **Section 5 (Slice Orthogonality & MacWilliams Rank-Profile χ² Bounds, Theorem 4):**
   Exact slice correlation vanishing for `k ≤ 2`, greedy orthogonal packing size `≥ 2^{3(n-2h)+7}`,
   `p_rect` and `p_alt` probability bounds, the `t = 0` exact product cancellation identity,
   the `t ≥ 1` square-completion identity `8·Q(t,u) = 16·t·Δ + 8·t^2 + (2u-2t-1)^2 - 1`,
   and the combined `2^{15}·2^{-(4n-6h)}` χ² exponent inequality.
-/

open Finset BigOperators

namespace PC13557

/-! ### Section 1: Graded Affine Bijection & One-Time-Pad Decoupling (Theorem 1) -/
section GradedOTP

/-- An upper-triangular map `(x, y) ↦ (φ₁ x, δ x + φ₂ y)` between products of additive
    groups is a bijection whenever the diagonal maps `φ₁, φ₂` are bijections.
    Applied to `V_2 × V_1 = P_{≤2, 0}(n)`, this proves `Φ_A|_{V_{≤2}}` is a bijection
    for every `A ∈ GL_n(F_2)`. -/
def upperTriangularEquiv {X Y : Type*} [AddCommGroup Y]
    (φ₁ : X ≃ X) (φ₂ : Y ≃ Y) (δ : X → Y) : (X × Y) ≃ (X × Y) where
  toFun p := (φ₁ p.1, δ p.1 + φ₂ p.2)
  invFun q := (φ₁.symm q.1, φ₂.symm (q.2 - δ (φ₁.symm q.1)))
  left_inv p := by
    ext
    · simp
    · simp
  right_inv q := by
    ext
    · simp
    · simp

/-- For fixed `x`, the affine fiber map `y ↦ shift + φ y` is a bijection on `G`. -/
def affineFiberEquiv {G : Type*} [AddCommGroup G] (φ : G ≃ G) (shift : G) : G ≃ G where
  toFun y := shift + φ y
  invFun z := φ.symm (z - shift)
  left_inv y := by simp
  right_inv z := by simp

/-- Exact one-time-pad decoupling: for any finite additive group `G` (modeling `V_{≤2}`),
    any fixed cubic component `x`, any reduction spillover `Ψ x`, and any bijection `φ : G ≃ G`,
    averaging any test function `h : X × G → ℚ` over uniform `y ∈ G` yields the exact same
    sum as averaging over an independent uniform `y ∈ G`. -/
theorem graded_otp_sum_eq {X G : Type*} [Fintype G] [AddCommGroup G]
    (f : X → X) (Ψ : X → G) (φ : G ≃ G) (h : X × G → ℚ) (x : X) :
    ∑ y : G, h (f x, Ψ x + φ y) = ∑ y : G, h (f x, y) := by
  let e : G ≃ G := affineFiberEquiv φ (Ψ x)
  exact Fintype.sum_equiv e (fun y => h (f x, Ψ x + φ y)) (fun y => h (f x, y)) (fun _ => rfl)

/-- Averaging over a finite distribution on `(A, x)` preserves exact stochastic independence
    between the transformed cubic part `f a x` and the uniform degree-`≤ 2` part `y`. -/
theorem graded_otp_double_sum_eq {A X G : Type*} [Fintype A] [Fintype X] [Fintype G]
    [AddCommGroup G]
    (w : A → X → ℚ) (f : A → X → X) (Ψ : A → X → G) (φ : A → G ≃ G)
    (h : X × G → ℚ) :
    ∑ a : A, ∑ x : X, ∑ y : G, w a x * h (f a x, Ψ a x + φ a y) =
    ∑ a : A, ∑ x : X, ∑ y : G, w a x * h (f a x, y) := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  exact graded_otp_sum_eq (f a) (Ψ a) (φ a) h x

end GradedOTP

/-! ### Section 2: F_2-Character Orthogonality & Subspace Mixture Fourier Formula (Theorem 1) -/
section F2Fourier

/-- The nontrivial additive character `χ : ZMod 2 → ℚ`, mapping `0 ↦ 1` and `1 ↦ -1`. -/
def f2Char (b : ZMod 2) : ℚ :=
  if b = 0 then 1 else -1

lemma f2Char_zero : f2Char 0 = 1 := rfl

lemma f2Char_one : f2Char 1 = -1 := by
  decide

lemma f2Char_add (a b : ZMod 2) : f2Char (a + b) = f2Char a * f2Char b := by
  by_cases ha : a = 0
  · subst ha
    simp [f2Char]
  · by_cases hb : b = 0
    · subst hb
      simp [f2Char]
    · have ha1 : a = 1 := by
        fin_cases a
        · exact absurd rfl ha
        · rfl
      have hb1 : b = 1 := by
        fin_cases b
        · exact absurd rfl hb
        · rfl
      subst ha1
      subst hb1
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, f2Char_zero, f2Char_one]
      norm_num

lemma f2Char_eq_neg_one_of_ne_zero {b : ZMod 2} (hb : b ≠ 0) : f2Char b = -1 := by
  fin_cases b
  · exact absurd rfl hb
  · decide

/-- Exact character orthogonality over a finite additive subgroup `W` of an `F_2`-vector space `V`:
    for any additive linear functional `ℓ : V →+ ZMod 2`,
    `∑_{w ∈ W} χ(ℓ(w)) = |W|` if `ℓ` vanishes identically on `W`, and `0` otherwise. -/
theorem f2_subgroup_char_sum {V : Type*} [AddCommGroup V]
    (W : AddSubgroup V) [Fintype W] (ℓ : V →+ ZMod 2) :
    (∑ w : W, f2Char (ℓ w.1)) =
      if ∀ w : W, ℓ w.1 = 0 then (Fintype.card W : ℚ) else 0 := by
  classical
  split_ifs with hzero
  · have h1 : ∀ w : W, f2Char (ℓ w.1) = 1 := fun w => by rw [hzero w, f2Char_zero]
    simp [h1]
  · push Not at hzero
    rcases hzero with ⟨w₀, hw₀⟩
    have hshift : (∑ w : W, f2Char (ℓ (w₀ + w).1)) = ∑ w : W, f2Char (ℓ w.1) :=
      Fintype.sum_equiv (Equiv.addLeft w₀)
        (fun w => f2Char (ℓ (w₀ + w).1))
        (fun w => f2Char (ℓ w.1))
        (fun _ => rfl)
    have hmul : (∑ w : W, f2Char (ℓ (w₀ + w).1)) = (-1 : ℚ) * ∑ w : W, f2Char (ℓ w.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      change f2Char (ℓ (w₀.1 + w.1)) = -1 * f2Char (ℓ w.1)
      rw [map_add, f2Char_add, f2Char_eq_neg_one_of_ne_zero hw₀]
    linarith

/-- Exact F_2-Fourier coefficient of a uniform mixture of equal-sized subspace distributions
    `L(T) = (1/|G|) ∑_{V ∈ G} (|U|/c) · 1[T ∈ W_V]`:
    for any linear functional `ℓ : U →+ ZMod 2`,
    `(1/|U|) ∑_{T ∈ U} L(T) χ(ℓ(T)) = #{V ∈ G : ℓ|_{W_V} = 0} / |G|`. -/
theorem mixture_subspace_fourier_coeff {U I : Type*} [AddCommGroup U] [Fintype U]
    [DecidableEq U] [Fintype I]
    (W : I → AddSubgroup U) [∀ i, Fintype (W i)] [∀ i, DecidablePred (· ∈ W i)]
    (c : ℕ) (hc : c ≠ 0) (hcard : ∀ i : I, Fintype.card (W i) = c)
    (hI : Fintype.card I ≠ 0) (hU : Fintype.card U ≠ 0)
    (ℓ : U →+ ZMod 2) :
    (1 / (Fintype.card U : ℚ)) *
      ∑ T : U,
        ((1 / (Fintype.card I : ℚ)) *
          ∑ i : I, if T ∈ W i then ((Fintype.card U : ℚ) / (c : ℚ)) else 0) *
          f2Char (ℓ T)
      = ((Finset.univ.filter (fun i : I => ∀ w : W i, ℓ w.1 = 0)).card : ℚ) /
          (Fintype.card I : ℚ) := by
  classical
  have hU_ne : (Fintype.card U : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have hI_ne : (Fintype.card I : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hI
  have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hswap :
      ∑ T : U,
        ((1 / (Fintype.card I : ℚ)) *
          ∑ i : I, if T ∈ W i then ((Fintype.card U : ℚ) / (c : ℚ)) else 0) *
          f2Char (ℓ T)
      = (1 / (Fintype.card I : ℚ)) * ((Fintype.card U : ℚ) / (c : ℚ)) *
          ∑ i : I, ∑ T : U, (if T ∈ W i then f2Char (ℓ T) else 0) := by
    trans (1 / (Fintype.card I : ℚ)) *
        ∑ T : U, ∑ i : I, (if T ∈ W i then ((Fintype.card U : ℚ) / (c : ℚ)) * f2Char (ℓ T) else 0)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · rw [mul_assoc]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs <;> ring
  rw [hswap]
  have hinner : ∀ i : I,
      (∑ T : U, if T ∈ W i then f2Char (ℓ T) else 0) =
        if ∀ w : W i, ℓ w.1 = 0 then (c : ℚ) else 0 := by
    intro i
    have hsub : (∑ T : U, if T ∈ W i then f2Char (ℓ T) else 0) = ∑ w : W i, f2Char (ℓ w.1) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (T : U) (hT : T ∈ Finset.univ.filter (· ∈ W i)) =>
          (⟨T, (Finset.mem_filter.mp hT).2⟩ : W i))
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => congrArg Subtype.val h)
        (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub, f2_subgroup_char_sum (W i) ℓ, hcard i]
  simp_rw [hinner]
  have hcount :
      (∑ i : I, if ∀ w : W i, ℓ w.1 = 0 then (c : ℚ) else 0) =
        ((Finset.univ.filter (fun i : I => ∀ w : W i, ℓ w.1 = 0)).card : ℚ) * (c : ℚ) := by
    simp [Finset.sum_ite]
  rw [hcount]
  field_simp [hU_ne, hI_ne, hc_ne]

end F2Fourier

/-! ### Section 3: Exact Euler Products & Gaussian Binomial Bounds -/
section QBinomials

/-- Exact Euler product `φ(k) = ∏_{j=1}^k (1 - 2^{-j})`. -/
def eulerPhi : ℕ → ℚ
  | 0 => 1
  | k + 1 => eulerPhi k * (1 - 1 / (2 : ℚ) ^ (k + 1))

/-- Exact even Euler product `φ_even(l) = ∏_{i=1}^l (1 - 2^{-2i})`. -/
def eulerPhiEven : ℕ → ℚ
  | 0 => 1
  | l + 1 => eulerPhiEven l * (1 - 1 / (4 : ℚ) ^ (l + 1))

lemma eulerPhi_one : eulerPhi 1 = 1 / 2 := by norm_num [eulerPhi]
lemma eulerPhi_two : eulerPhi 2 = 3 / 8 := by norm_num [eulerPhi]
lemma eulerPhiEven_one : eulerPhiEven 1 = 3 / 4 := by norm_num [eulerPhiEven]

lemma factor_pos (k : ℕ) : (0 : ℚ) < 1 - 1 / (2 : ℚ) ^ (k + 1) := by
  have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ (k + 1) := by
    have : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
    simpa using this
  have hlt : 1 / (2 : ℚ) ^ (k + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  linarith

lemma factor_le_one (k : ℕ) : 1 - 1 / (2 : ℚ) ^ (k + 1) ≤ 1 := by
  have h : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ (k + 1) := by positivity
  linarith

lemma even_factor_pos (l : ℕ) : (0 : ℚ) < 1 - 1 / (4 : ℚ) ^ (l + 1) := by
  have h4 : (4 : ℚ) ≤ (4 : ℚ) ^ (l + 1) := by
    have : (4 : ℚ) ^ 1 ≤ (4 : ℚ) ^ (l + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le l))
    simpa using this
  have hlt : 1 / (4 : ℚ) ^ (l + 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
  linarith

lemma even_factor_le_one (l : ℕ) : 1 - 1 / (4 : ℚ) ^ (l + 1) ≤ 1 := by
  have h : (0 : ℚ) ≤ 1 / (4 : ℚ) ^ (l + 1) := by positivity
  linarith

lemma eulerPhi_pos (k : ℕ) : 0 < eulerPhi k := by
  induction k with
  | zero => norm_num [eulerPhi]
  | succ k ih => exact mul_pos ih (factor_pos k)

lemma eulerPhi_le_one (k : ℕ) : eulerPhi k ≤ 1 := by
  induction k with
  | zero => norm_num [eulerPhi]
  | succ k ih =>
    calc eulerPhi (k + 1) = eulerPhi k * (1 - 1 / (2 : ℚ) ^ (k + 1)) := rfl
      _ ≤ 1 * 1 := mul_le_mul ih (factor_le_one k) (le_of_lt (factor_pos k)) (by norm_num)
      _ = 1 := one_mul 1

lemma eulerPhi_antitone {a b : ℕ} (h : a ≤ b) : eulerPhi b ≤ eulerPhi a := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    calc eulerPhi _ = eulerPhi _ * (1 - 1 / (2 : ℚ) ^ _) := rfl
      _ ≤ eulerPhi _ * 1 := mul_le_mul_of_nonneg_left (factor_le_one _) (le_of_lt (eulerPhi_pos _))
      _ = eulerPhi _ := mul_one _
      _ ≤ eulerPhi a := ih

lemma eulerPhiEven_pos (l : ℕ) : 0 < eulerPhiEven l := by
  induction l with
  | zero => norm_num [eulerPhiEven]
  | succ l ih => exact mul_pos ih (even_factor_pos l)

lemma eulerPhiEven_le_one (l : ℕ) : eulerPhiEven l ≤ 1 := by
  induction l with
  | zero => norm_num [eulerPhiEven]
  | succ l ih =>
    calc eulerPhiEven (l + 1) = eulerPhiEven l * (1 - 1 / (4 : ℚ) ^ (l + 1)) := rfl
      _ ≤ 1 * 1 := mul_le_mul ih (even_factor_le_one l) (le_of_lt (even_factor_pos l)) (by norm_num)
      _ = 1 := one_mul 1

/-- Inductive lower bound on the tail `φ(m + 2) / φ(2) ≥ 3/4 + 2^{-(m+2)}`. -/
lemma eulerPhi_tail_lower (m : ℕ) :
    eulerPhi (m + 2) ≥ (3 / 8 : ℚ) * (3 / 4 + 1 / (2 : ℚ) ^ (m + 2)) := by
  induction m with
  | zero =>
    norm_num [eulerPhi]
  | succ m ih =>
    have hpos : (0 : ℚ) < 1 - 1 / (2 : ℚ) ^ (m + 3) := factor_pos (m + 2)
    have hstep : eulerPhi (m + 3) ≥
        (3 / 8 : ℚ) * (3 / 4 + 1 / (2 : ℚ) ^ (m + 2)) * (1 - 1 / (2 : ℚ) ^ (m + 3)) := by
      exact mul_le_mul_of_nonneg_right ih (le_of_lt hpos)
    have hpow : (4 : ℚ) ≤ (2 : ℚ) ^ (m + 2) := by
      have : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (m + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this ⊢
      exact this
    have hinv : 1 / (2 : ℚ) ^ (m + 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpow
    have hrem : (3 / 4 + 1 / (2 : ℚ) ^ (m + 2)) * (1 - 1 / (2 : ℚ) ^ (m + 3)) ≥
        3 / 4 + 1 / (2 : ℚ) ^ (m + 3) := by
      have hp : (2 : ℚ) ^ (m + 3) = 2 * (2 : ℚ) ^ (m + 2) := by ring
      have hpos2 : (0 : ℚ) < (2 : ℚ) ^ (m + 2) := by positivity
      have hdiff :
          (3 / 4 + 1 / (2 : ℚ) ^ (m + 2)) * (1 - 1 / (2 : ℚ) ^ (m + 3)) -
            (3 / 4 + 1 / (2 : ℚ) ^ (m + 3))
          = (1 / 4 - 1 / (2 : ℚ) ^ (m + 2)) / (2 : ℚ) ^ (m + 3) := by
        rw [hp]
        field_simp [ne_of_gt hpos2]
        ring
      have hnn : 0 ≤ (1 / 4 - 1 / (2 : ℚ) ^ (m + 2)) / (2 : ℚ) ^ (m + 3) := by
        apply div_nonneg
        · linarith
        · positivity
      linarith
    have hmul : (3 / 8 : ℚ) * (3 / 4 + 1 / (2 : ℚ) ^ (m + 3)) ≤
        (3 / 8 : ℚ) * ((3 / 4 + 1 / (2 : ℚ) ^ (m + 2)) * (1 - 1 / (2 : ℚ) ^ (m + 3))) :=
      mul_le_mul_of_nonneg_left hrem (by norm_num)
    linarith

/-- Universal Euler product lower bound: `φ(k) > 9/32 > 1/4` for every `k ∈ ℕ`. -/
theorem eulerPhi_gt_nine_thirty_seconds (k : ℕ) : (9 / 32 : ℚ) < eulerPhi k := by
  rcases k with _ | _ | m
  · norm_num [eulerPhi]
  · norm_num [eulerPhi]
  · have h := eulerPhi_tail_lower m
    have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ (m + 2) := by positivity
    linarith

theorem eulerPhi_gt_quarter (k : ℕ) : (1 / 4 : ℚ) < eulerPhi k := by
  have h := eulerPhi_gt_nine_thirty_seconds k
  linarith

/-- Inductive lower bound on the even Euler tail: `φ_even(m+1) ≥ (3/4)*(11/12 + (1/3)*4^{-(m+1)})`. -/
lemma eulerPhiEven_tail_lower (m : ℕ) :
    eulerPhiEven (m + 1) ≥ (3 / 4 : ℚ) * (11 / 12 + (1 / 3) * (1 / (4 : ℚ) ^ (m + 1))) := by
  induction m with
  | zero =>
    norm_num [eulerPhiEven]
  | succ m ih =>
    have hpos : (0 : ℚ) < 1 - 1 / (4 : ℚ) ^ (m + 2) := even_factor_pos (m + 1)
    have hstep : eulerPhiEven (m + 2) ≥
        (3 / 4 : ℚ) * (11 / 12 + (1 / 3) * (1 / (4 : ℚ) ^ (m + 1))) *
          (1 - 1 / (4 : ℚ) ^ (m + 2)) :=
      mul_le_mul_of_nonneg_right ih (le_of_lt hpos)
    have hpow : (4 : ℚ) ≤ (4 : ℚ) ^ (m + 1) := by
      have : (4 : ℚ) ^ 1 ≤ (4 : ℚ) ^ (m + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have hinv : 1 / (4 : ℚ) ^ (m + 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpow
    have hrem :
        (11 / 12 + (1 / 3) * (1 / (4 : ℚ) ^ (m + 1))) * (1 - 1 / (4 : ℚ) ^ (m + 2)) ≥
          11 / 12 + (1 / 3) * (1 / (4 : ℚ) ^ (m + 2)) := by
      have hp : (4 : ℚ) ^ (m + 2) = 4 * (4 : ℚ) ^ (m + 1) := by ring
      have hpos4 : (0 : ℚ) < (4 : ℚ) ^ (m + 1) := by positivity
      have hdiff :
          (11 / 12 + (1 / 3) * (1 / (4 : ℚ) ^ (m + 1))) * (1 - 1 / (4 : ℚ) ^ (m + 2)) -
            (11 / 12 + (1 / 3) * (1 / (4 : ℚ) ^ (m + 2)))
          = ((1 / 12) - (1 / 3) * (1 / (4 : ℚ) ^ (m + 1))) / (4 : ℚ) ^ (m + 2) := by
        rw [hp]
        field_simp [ne_of_gt hpos4]
        ring
      have hnn : 0 ≤ ((1 / 12) - (1 / 3) * (1 / (4 : ℚ) ^ (m + 1))) / (4 : ℚ) ^ (m + 2) := by
        apply div_nonneg
        · linarith
        · positivity
      linarith
    have hmul : (3 / 4 : ℚ) * (11 / 12 + (1 / 3) * (1 / (4 : ℚ) ^ (m + 2))) ≤
        (3 / 4 : ℚ) * ((11 / 12 + (1 / 3) * (1 / (4 : ℚ) ^ (m + 1))) *
          (1 - 1 / (4 : ℚ) ^ (m + 2))) :=
      mul_le_mul_of_nonneg_left hrem (by norm_num)
    linarith

/-- Universal even Euler product lower bound: `φ_even(l) > 11/16 > 1/2` for every `l ∈ ℕ`. -/
theorem eulerPhiEven_gt_eleven_sixteenths (l : ℕ) : (11 / 16 : ℚ) < eulerPhiEven l := by
  rcases l with _ | m
  · norm_num [eulerPhiEven]
  · have h := eulerPhiEven_tail_lower m
    have hpos : (0 : ℚ) < (1 / 3 : ℚ) * (1 / (4 : ℚ) ^ (m + 1)) := by positivity
    linarith

theorem eulerPhiEven_gt_half (l : ℕ) : (1 / 2 : ℚ) < eulerPhiEven l := by
  have h := eulerPhiEven_gt_eleven_sixteenths l
  linarith

/-- Exact Gaussian binomial coefficient `[n choose r]_2` over `ℚ` (zero for `r > n`). -/
def qBinom2 (n r : ℕ) : ℚ :=
  if r ≤ n then (2 : ℚ) ^ (r * (n - r)) * (eulerPhi n / (eulerPhi r * eulerPhi (n - r))) else 0

/-- Exact product form of `φ(a + k) / φ(a) = ∏_{j=0}^{k-1} (1 - 2^{-(a+1+j)})`. -/
lemma eulerPhi_div_eq_prod (a k : ℕ) :
    eulerPhi (a + k) / eulerPhi a =
      ∏ j ∈ Finset.range k, (1 - 1 / (2 : ℚ) ^ (a + 1 + j)) := by
  induction k with
  | zero =>
    have hne : eulerPhi a ≠ 0 := ne_of_gt (eulerPhi_pos a)
    simp [hne]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hne : eulerPhi a ≠ 0 := ne_of_gt (eulerPhi_pos a)
    have hstep : eulerPhi (a + (k + 1)) = eulerPhi (a + k) * (1 - 1 / (2 : ℚ) ^ (a + k + 1)) := rfl
    have heq : a + 1 + k = a + k + 1 := by omega
    rw [hstep, heq]
    field_simp [hne]

/-- Helper ratio: for `a ≤ b`, `φ(b) / φ(a) = ∏_{j=0}^{b-a-1} (1 - 2^{-(a+1+j)})`. -/
lemma eulerPhi_div_eq_prod_sub {a b : ℕ} (hab : a ≤ b) :
    eulerPhi b / eulerPhi a =
      ∏ j ∈ Finset.range (b - a), (1 - 1 / (2 : ℚ) ^ (a + 1 + j)) := by
  have hb : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
  conv_lhs => rw [hb]
  exact eulerPhi_div_eq_prod a (b - a)

/-- Pointwise product monotonicity over `Finset.range k` for non-negative rational sequences. -/
lemma prod_range_le_prod_range {f g : ℕ → ℚ} (k : ℕ)
    (hf : ∀ j < k, 0 ≤ f j) (hfg : ∀ j < k, f j ≤ g j) :
    (∏ j ∈ Finset.range k, f j) ≤ ∏ j ∈ Finset.range k, g j := by
  have hboth :
      (0 ≤ ∏ j ∈ Finset.range k, f j) ∧
      ((∏ j ∈ Finset.range k, f j) ≤ ∏ j ∈ Finset.range k, g j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ⟨hnn, hprev⟩ := ih
        (fun j hj => hf j (Nat.lt_succ_of_lt hj))
        (fun j hj => hfg j (Nat.lt_succ_of_lt hj))
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact ⟨mul_nonneg hnn (hf k (Nat.lt_succ_self k)),
        mul_le_mul hprev (hfg k (Nat.lt_succ_self k)) (hf k (Nat.lt_succ_self k)) (le_trans hnn hprev)⟩
  exact hboth.2

/-- Lower bound: `[n choose r]_2 ≥ 2^{r(n-r)}` for all `r ≤ n`. -/
theorem qBinom2_ge_pow {n r : ℕ} (hr : r ≤ n) :
    (2 : ℚ) ^ (r * (n - r)) ≤ qBinom2 n r := by
  simp only [qBinom2, hr, ↓reduceIte]
  have hphi_pos_r : 0 < eulerPhi r := eulerPhi_pos r
  have hphi_pos_nr : 0 < eulerPhi (n - r) := eulerPhi_pos (n - r)
  have hratio : 1 ≤ eulerPhi n / (eulerPhi r * eulerPhi (n - r)) := by
    rw [one_le_div (mul_pos hphi_pos_r hphi_pos_nr)]
    have h1 : eulerPhi n / eulerPhi (n - r) =
        ∏ j ∈ Finset.range r, (1 - 1 / (2 : ℚ) ^ (n - r + 1 + j)) := by
      have hsub : n - (n - r) = r := by omega
      have hle : n - r ≤ n := Nat.sub_le n r
      simpa [hsub] using eulerPhi_div_eq_prod_sub hle
    have h2 : eulerPhi r = ∏ j ∈ Finset.range r, (1 - 1 / (2 : ℚ) ^ (1 + j)) := by
      have := eulerPhi_div_eq_prod 0 r
      simpa [eulerPhi] using this
    have hprod : eulerPhi r ≤ eulerPhi n / eulerPhi (n - r) := by
      rw [h1, h2]
      refine prod_range_le_prod_range r
        (fun j _ => le_of_lt (by simpa [add_comm] using factor_pos j)) ?_
      intro j _
      have hexp : 1 + j ≤ n - r + 1 + j := by omega
      have hpow : (2 : ℚ) ^ (1 + j) ≤ (2 : ℚ) ^ (n - r + 1 + j) :=
        pow_le_pow_right₀ (by norm_num) hexp
      have hdiv : 1 / (2 : ℚ) ^ (n - r + 1 + j) ≤ 1 / (2 : ℚ) ^ (1 + j) :=
        one_div_le_one_div_of_le (by positivity) hpow
      linarith
    exact (le_div_iff₀ hphi_pos_nr).mp hprod
  calc (2 : ℚ) ^ (r * (n - r)) = (2 : ℚ) ^ (r * (n - r)) * 1 := (mul_one _).symm
    _ ≤ (2 : ℚ) ^ (r * (n - r)) * (eulerPhi n / (eulerPhi r * eulerPhi (n - r))) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)

/-- Upper bound: `[n choose r]_2 ≤ 4 · 2^{r(n-r)}` for all `r ≤ n`. -/
theorem qBinom2_le_four_mul_pow {n r : ℕ} (hr : r ≤ n) :
    qBinom2 n r ≤ 4 * (2 : ℚ) ^ (r * (n - r)) := by
  simp only [qBinom2, hr, ↓reduceIte]
  have hphi_r : (1 / 4 : ℚ) < eulerPhi r := eulerPhi_gt_quarter r
  have hphi_nr : 0 < eulerPhi (n - r) := eulerPhi_pos (n - r)
  have hmono : eulerPhi n ≤ eulerPhi (n - r) := eulerPhi_antitone (Nat.sub_le n r)
  have hratio : eulerPhi n / (eulerPhi r * eulerPhi (n - r)) ≤ 4 := by
    rw [div_le_iff₀ (mul_pos (eulerPhi_pos r) hphi_nr)]
    have h4 : (1 : ℚ) ≤ 4 * eulerPhi r := by linarith
    calc eulerPhi n ≤ 1 * eulerPhi (n - r) := by linarith
      _ ≤ (4 * eulerPhi r) * eulerPhi (n - r) :=
        mul_le_mul_of_nonneg_right h4 (le_of_lt hphi_nr)
      _ = 4 * (eulerPhi r * eulerPhi (n - r)) := by ring
  calc (2 : ℚ) ^ (r * (n - r)) * (eulerPhi n / (eulerPhi r * eulerPhi (n - r)))
      ≤ (2 : ℚ) ^ (r * (n - r)) * 4 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 4 * (2 : ℚ) ^ (r * (n - r)) := by ring

/-- Exact Gaussian binomial ratio formula and upper bound:
    `[n-r choose h-r]_2 / [n choose h]_2 ≤ 2^{-r(n-h)}` (exact constant 1!) for all `r ≤ h ≤ n`. -/
theorem qBinom2_ratio_le_pow {n h r : ℕ} (hrh : r ≤ h) (hhn : h ≤ n) :
    qBinom2 (n - r) (h - r) / qBinom2 n h ≤ 1 / (2 : ℚ) ^ (r * (n - h)) := by
  have hrn : r ≤ n := le_trans hrh hhn
  have hnr : h - r ≤ n - r := Nat.sub_le_sub_right hhn r
  have hsub_eq : (n - r) - (h - r) = n - h := by omega
  simp only [qBinom2, hnr, hhn, ↓reduceIte, hsub_eq]
  have hp_h : 0 < eulerPhi h := eulerPhi_pos h
  have hp_hr : 0 < eulerPhi (h - r) := eulerPhi_pos (h - r)
  have hp_n : 0 < eulerPhi n := eulerPhi_pos n
  have hp_nr : 0 < eulerPhi (n - r) := eulerPhi_pos (n - r)
  have hp_nh : 0 < eulerPhi (n - h) := eulerPhi_pos (n - h)
  have hpow_eq : h * (n - h) = (h - r) * (n - h) + r * (n - h) := by
    have : h = (h - r) + r := (Nat.sub_add_cancel hrh).symm
    calc h * (n - h) = ((h - r) + r) * (n - h) := by rw [← this]
      _ = (h - r) * (n - h) + r * (n - h) := by ring
  have hsimp :
      ((2 : ℚ) ^ ((h - r) * (n - h)) * (eulerPhi (n - r) / (eulerPhi (h - r) * eulerPhi (n - h)))) /
        ((2 : ℚ) ^ (h * (n - h)) * (eulerPhi n / (eulerPhi h * eulerPhi (n - h))))
      = (1 / (2 : ℚ) ^ (r * (n - h))) * ((eulerPhi h / eulerPhi (h - r)) / (eulerPhi n / eulerPhi (n - r))) := by
    rw [hpow_eq, pow_add]
    field_simp [ne_of_gt hp_h, ne_of_gt hp_hr, ne_of_gt hp_n, ne_of_gt hp_nr, ne_of_gt hp_nh]
  rw [hsimp]
  -- Compare φ(h)/φ(h-r) ≤ φ(n)/φ(n-r) factor-by-factor:
  have hprod_h : eulerPhi h / eulerPhi (h - r) =
      ∏ j ∈ Finset.range r, (1 - 1 / (2 : ℚ) ^ (h - r + 1 + j)) := by
    have hsub : h - (h - r) = r := by omega
    simpa [hsub] using eulerPhi_div_eq_prod_sub (Nat.sub_le h r)
  have hprod_n : eulerPhi n / eulerPhi (n - r) =
      ∏ j ∈ Finset.range r, (1 - 1 / (2 : ℚ) ^ (n - r + 1 + j)) := by
    have hsub : n - (n - r) = r := by omega
    simpa [hsub] using eulerPhi_div_eq_prod_sub (Nat.sub_le n r)
  have hle_prod : eulerPhi h / eulerPhi (h - r) ≤ eulerPhi n / eulerPhi (n - r) := by
    rw [hprod_h, hprod_n]
    refine prod_range_le_prod_range r
      (fun j _ => by
        have hidx : h - r + 1 + j = h - r + j + 1 := by omega
        rw [hidx]
        exact le_of_lt (factor_pos (h - r + j))) ?_
    intro j _
    have hexp : h - r + 1 + j ≤ n - r + 1 + j := by omega
    have hpow : (2 : ℚ) ^ (h - r + 1 + j) ≤ (2 : ℚ) ^ (n - r + 1 + j) :=
      pow_le_pow_right₀ (by norm_num) hexp
    have hdiv : 1 / (2 : ℚ) ^ (n - r + 1 + j) ≤ 1 / (2 : ℚ) ^ (h - r + 1 + j) :=
      one_div_le_one_div_of_le (by positivity) hpow
    linarith
  have hdiv_le_one : (eulerPhi h / eulerPhi (h - r)) / (eulerPhi n / eulerPhi (n - r)) ≤ 1 := by
    exact (div_le_one (div_pos hp_n hp_nr)).mpr hle_prod
  calc (1 / (2 : ℚ) ^ (r * (n - h))) *
        ((eulerPhi h / eulerPhi (h - r)) / (eulerPhi n / eulerPhi (n - r)))
      ≤ (1 / (2 : ℚ) ^ (r * (n - h))) * 1 :=
        mul_le_mul_of_nonneg_left hdiv_le_one (by positivity)
    _ = 1 / (2 : ℚ) ^ (r * (n - h)) := mul_one _

/-- Lower bound for `r = 3`: `[n-3 choose h-3]_2 / [n choose h]_2 ≥ (1/4) · 2^{-3(n-h)}`
    for all `3 ≤ h ≤ n`. -/
theorem qBinom2_ratio_three_ge {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n) :
    (1 / 4 : ℚ) * (1 / (2 : ℚ) ^ (3 * (n - h))) ≤ qBinom2 (n - 3) (h - 3) / qBinom2 n h := by
  have hnr : h - 3 ≤ n - 3 := Nat.sub_le_sub_right hhn 3
  have hsub_eq : (n - 3) - (h - 3) = n - h := by omega
  simp only [qBinom2, hnr, hhn, ↓reduceIte, hsub_eq]
  have hp_h : 0 < eulerPhi h := eulerPhi_pos h
  have hp_h3 : 0 < eulerPhi (h - 3) := eulerPhi_pos (h - 3)
  have hp_n : 0 < eulerPhi n := eulerPhi_pos n
  have hp_n3 : 0 < eulerPhi (n - 3) := eulerPhi_pos (n - 3)
  have hp_nh : 0 < eulerPhi (n - h) := eulerPhi_pos (n - h)
  have hpow_eq : h * (n - h) = (h - 3) * (n - h) + 3 * (n - h) := by
    have : h = (h - 3) + 3 := (Nat.sub_add_cancel hh3).symm
    calc h * (n - h) = ((h - 3) + 3) * (n - h) := by rw [← this]
      _ = (h - 3) * (n - h) + 3 * (n - h) := by ring
  have hsimp :
      ((2 : ℚ) ^ ((h - 3) * (n - h)) * (eulerPhi (n - 3) / (eulerPhi (h - 3) * eulerPhi (n - h)))) /
        ((2 : ℚ) ^ (h * (n - h)) * (eulerPhi n / (eulerPhi h * eulerPhi (n - h))))
      = (1 / (2 : ℚ) ^ (3 * (n - h))) * ((eulerPhi h / eulerPhi (h - 3)) / (eulerPhi n / eulerPhi (n - 3))) := by
    rw [hpow_eq, pow_add]
    field_simp [ne_of_gt hp_h, ne_of_gt hp_h3, ne_of_gt hp_n, ne_of_gt hp_n3, ne_of_gt hp_nh]
  rw [hsimp]
  have hnum : (1 / 4 : ℚ) ≤ eulerPhi h / eulerPhi (h - 3) := by
    have hgt := eulerPhi_gt_quarter h
    have hle := eulerPhi_le_one (h - 3)
    rw [le_div_iff₀ hp_h3]
    linarith
  have hden : eulerPhi n / eulerPhi (n - 3) ≤ 1 := by
    exact (div_le_one hp_n3).mpr (eulerPhi_antitone (Nat.sub_le n 3))
  have hquot : (1 / 4 : ℚ) ≤ (eulerPhi h / eulerPhi (h - 3)) / (eulerPhi n / eulerPhi (n - 3)) := by
    rw [le_div_iff₀ (div_pos hp_n hp_n3)]
    linarith
  calc (1 / 4 : ℚ) * (1 / (2 : ℚ) ^ (3 * (n - h)))
      = (1 / (2 : ℚ) ^ (3 * (n - h))) * (1 / 4) := by ring
    _ ≤ (1 / (2 : ℚ) ^ (3 * (n - h))) *
          ((eulerPhi h / eulerPhi (h - 3)) / (eulerPhi n / eulerPhi (n - 3))) :=
        mul_le_mul_of_nonneg_left hquot (by positivity)

end QBinomials

/-! ### Section 4: Sharp Support-Rank Phase Transition (Theorem 2) & LDLR Bounds (Theorem 3) -/
section PhaseTransitionAndLDLR

/-- Exact combinatorial inequality in Regime 1: if `r^2 ≤ 3 * gap`, then `2 * C(r, 3) ≤ r * gap`. -/
lemma regime1_choose3_le {r gap : ℕ} (h : r * r ≤ 3 * gap) :
    2 * Nat.choose r 3 ≤ r * gap := by
  have h6 : 6 * Nat.choose r 3 ≤ r * r * r := by
    cases r with
    | zero => simp
    | succ r1 =>
      cases r1 with
      | zero => decide
      | succ r2 =>
        cases r2 with
        | zero => decide
        | succ r3 =>
          have hchoose : 6 * Nat.choose (r3 + 3) 3 = (r3 + 3) * (r3 + 2) * (r3 + 1) := by
            have := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ r3 + 3 by omega)
            have hfact : Nat.factorial (r3 + 3) = (r3 + 3) * (r3 + 2) * (r3 + 1) * Nat.factorial r3 := by
              simp [Nat.factorial_succ]
              ring
            have hsub : r3 + 3 - 3 = r3 := by omega
            rw [hsub, hfact] at this
            have h3 : Nat.factorial 3 = 6 := by decide
            rw [h3] at this
            have hpos : 0 < Nat.factorial r3 := Nat.factorial_pos r3
            nlinarith
          rw [hchoose]
          nlinarith
  nlinarith

/-- Per-layer energy bound in the subcritical Regime 1 (`3 ≤ r ≤ h`, `r^2 ≤ 3(n - 2h)`):
    squaring to avoid half-integer powers of 2,
    `( [n choose r]_2 · 2^{C(r,3)} · ([n-r choose h-r]_2 / [n choose h]_2)^2 )^2
      ≤ 16 / 2^{2 r^2 + r (n - 2h)}`. -/
theorem subcritical_layer_sq_bound {n h r : ℕ}
    (hr3 : 3 ≤ r) (hrh : r ≤ h) (h2h : 2 * h ≤ n)
    (hr_reg : r * r ≤ 3 * (n - 2 * h)) :
    (qBinom2 n r * (2 : ℚ) ^ (Nat.choose r 3) *
      (qBinom2 (n - r) (h - r) / qBinom2 n h) ^ 2) ^ 2
      ≤ 16 / (2 : ℚ) ^ (2 * r * r + r * (n - 2 * h)) := by
  have hhn : h ≤ n := by omega
  have hrn : r ≤ n := le_trans hrh hhn
  have hqb_le : qBinom2 n r ≤ 4 * (2 : ℚ) ^ (r * (n - r)) := qBinom2_le_four_mul_pow hrn
  have hrat_le : qBinom2 (n - r) (h - r) / qBinom2 n h ≤ 1 / (2 : ℚ) ^ (r * (n - h)) :=
    qBinom2_ratio_le_pow hrh hhn
  have hqb_nn : 0 ≤ qBinom2 n r := by
    have := qBinom2_ge_pow hrn
    linarith [show (0 : ℚ) ≤ (2 : ℚ) ^ (r * (n - r)) by positivity]
  have hrat_nn : 0 ≤ qBinom2 (n - r) (h - r) / qBinom2 n h := by
    have h1 : 0 ≤ qBinom2 (n - r) (h - r) := by
      have := qBinom2_ge_pow (Nat.sub_le_sub_right hhn r)
      linarith [show (0 : ℚ) ≤ (2 : ℚ) ^ ((h - r) * ((n - r) - (h - r))) by positivity]
    have h2 : 0 < qBinom2 n h := by
      have := qBinom2_ge_pow hhn
      linarith [show (0 : ℚ) < (2 : ℚ) ^ (h * (n - h)) by positivity]
    exact div_nonneg h1 (le_of_lt h2)
  have hbase :
      qBinom2 n r * (2 : ℚ) ^ (Nat.choose r 3) *
        (qBinom2 (n - r) (h - r) / qBinom2 n h) ^ 2
      ≤ 4 * (2 : ℚ) ^ (r * (n - r)) * (2 : ℚ) ^ (Nat.choose r 3) *
        (1 / (2 : ℚ) ^ (r * (n - h))) ^ 2 := by
    have hsq : (qBinom2 (n - r) (h - r) / qBinom2 n h) ^ 2 ≤ (1 / (2 : ℚ) ^ (r * (n - h))) ^ 2 :=
      pow_le_pow_left₀ hrat_nn hrat_le 2
    have h1 : qBinom2 n r * (2 : ℚ) ^ (Nat.choose r 3) ≤
        4 * (2 : ℚ) ^ (r * (n - r)) * (2 : ℚ) ^ (Nat.choose r 3) :=
      mul_le_mul_of_nonneg_right hqb_le (by positivity)
    exact mul_le_mul h1 hsq (sq_nonneg _) (by positivity)
  have hbase_nn : 0 ≤ qBinom2 n r * (2 : ℚ) ^ (Nat.choose r 3) *
      (qBinom2 (n - r) (h - r) / qBinom2 n h) ^ 2 := by
    positivity
  have hsq2 :
      (qBinom2 n r * (2 : ℚ) ^ (Nat.choose r 3) *
        (qBinom2 (n - r) (h - r) / qBinom2 n h) ^ 2) ^ 2
      ≤ (4 * (2 : ℚ) ^ (r * (n - r)) * (2 : ℚ) ^ (Nat.choose r 3) *
        (1 / (2 : ℚ) ^ (r * (n - h))) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hbase_nn hbase 2
  have hexp_choose : 2 * Nat.choose r 3 ≤ r * (n - 2 * h) := regime1_choose3_le hr_reg
  have hexp_ident :
      2 * r * (n - r) + 2 * Nat.choose r 3 + (2 * r * r + r * (n - 2 * h))
      ≤ 4 * r * (n - h) := by
    have h_nr : r * (n - r) + r * r = r * n := by
      have : n - r + r = n := Nat.sub_add_cancel hrn
      calc r * (n - r) + r * r = r * (n - r + r) := by ring
        _ = r * n := by rw [this]
    have h_n2h : r * (n - 2 * h) + 2 * r * h = r * n := by
      have : n - 2 * h + 2 * h = n := Nat.sub_add_cancel h2h
      calc r * (n - 2 * h) + 2 * r * h = r * (n - 2 * h + 2 * h) := by ring
        _ = r * n := by rw [this]
    have h_nh : r * (n - h) + r * h = r * n := by
      have : n - h + h = n := Nat.sub_add_cancel hhn
      calc r * (n - h) + r * h = r * (n - h + h) := by ring
        _ = r * n := by rw [this]
    nlinarith
  have hpow_le :
      (2 : ℚ) ^ (2 * r * (n - r) + 2 * Nat.choose r 3 + (2 * r * r + r * (n - 2 * h)))
      ≤ (2 : ℚ) ^ (4 * r * (n - h)) :=
    pow_le_pow_right₀ (by norm_num) hexp_ident
  have hrhs_le :
      (4 * (2 : ℚ) ^ (r * (n - r)) * (2 : ℚ) ^ (Nat.choose r 3) *
        (1 / (2 : ℚ) ^ (r * (n - h))) ^ 2) ^ 2
      ≤ 16 / (2 : ℚ) ^ (2 * r * r + r * (n - 2 * h)) := by
    have hposA : (0 : ℚ) < (2 : ℚ) ^ (4 * r * (n - h)) := by positivity
    have hposB : (0 : ℚ) < (2 : ℚ) ^ (2 * r * r + r * (n - 2 * h)) := by positivity
    have hrew :
        (4 * (2 : ℚ) ^ (r * (n - r)) * (2 : ℚ) ^ (Nat.choose r 3) *
          (1 / (2 : ℚ) ^ (r * (n - h))) ^ 2) ^ 2
        = 16 * (2 : ℚ) ^ (2 * r * (n - r) + 2 * Nat.choose r 3) / (2 : ℚ) ^ (4 * r * (n - h)) := by
      have hp1 : ((2 : ℚ) ^ (r * (n - r))) ^ 2 = (2 : ℚ) ^ (2 * r * (n - r)) := by
        rw [← pow_mul]; congr 1; ring
      have hp2 : ((2 : ℚ) ^ (Nat.choose r 3)) ^ 2 = (2 : ℚ) ^ (2 * Nat.choose r 3) := by
        rw [← pow_mul]; congr 1; ring
      have hp3 : ((2 : ℚ) ^ (r * (n - h))) ^ 4 = (2 : ℚ) ^ (4 * r * (n - h)) := by
        rw [← pow_mul]; congr 1; ring
      rw [pow_add]
      field_simp [ne_of_gt hposA]
      rw [hp1, hp2, hp3]
      ring
    rw [hrew, div_le_div_iff₀ hposA hposB]
    have hsplit :
        (2 : ℚ) ^ (2 * r * (n - r) + 2 * Nat.choose r 3) *
          (2 : ℚ) ^ (2 * r * r + r * (n - 2 * h))
        = (2 : ℚ) ^ (2 * r * (n - r) + 2 * Nat.choose r 3 + (2 * r * r + r * (n - 2 * h))) := by
      rw [← pow_add]
    calc 16 * (2 : ℚ) ^ (2 * r * (n - r) + 2 * Nat.choose r 3) *
            (2 : ℚ) ^ (2 * r * r + r * (n - 2 * h))
        = 16 * ((2 : ℚ) ^ (2 * r * (n - r) + 2 * Nat.choose r 3) *
            (2 : ℚ) ^ (2 * r * r + r * (n - 2 * h))) := by ring
      _ = 16 * (2 : ℚ) ^ (2 * r * (n - r) + 2 * Nat.choose r 3 +
            (2 * r * r + r * (n - 2 * h))) := by rw [hsplit]
      _ ≤ 16 * (2 : ℚ) ^ (4 * r * (n - h)) := by linarith
  exact le_trans hsq2 hrhs_le

/-- Supercritical `r = 3` energy lower bound (Theorem 2, supercritical regime):
    for all `3 ≤ h ≤ n`, `[n choose 3]_2 · ([n-3 choose h-3]_2 / [n choose h]_2)^2 ≥ 2^{6h} / 2^{3n + 13}`. -/
theorem supercritical_r3_energy_lower {n h : ℕ} (hh3 : 3 ≤ h) (hhn : h ≤ n) :
    (2 : ℚ) ^ (6 * h) / (2 : ℚ) ^ (3 * n + 13) ≤
      qBinom2 n 3 * (qBinom2 (n - 3) (h - 3) / qBinom2 n h) ^ 2 := by
  have h3n : 3 ≤ n := le_trans hh3 hhn
  have hqb : (2 : ℚ) ^ (3 * (n - 3)) ≤ qBinom2 n 3 := qBinom2_ge_pow h3n
  have hrat : (1 / 4 : ℚ) * (1 / (2 : ℚ) ^ (3 * (n - h))) ≤
      qBinom2 (n - 3) (h - 3) / qBinom2 n h :=
    qBinom2_ratio_three_ge hh3 hhn
  have hsq : ((1 / 4 : ℚ) * (1 / (2 : ℚ) ^ (3 * (n - h)))) ^ 2 ≤
      (qBinom2 (n - 3) (h - 3) / qBinom2 n h) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hrat 2
  have hmul :
      (2 : ℚ) ^ (3 * (n - 3)) * ((1 / 4 : ℚ) * (1 / (2 : ℚ) ^ (3 * (n - h)))) ^ 2 ≤
      qBinom2 n 3 * (qBinom2 (n - 3) (h - 3) / qBinom2 n h) ^ 2 :=
    mul_le_mul hqb hsq (by positivity) (by
      have := qBinom2_ge_pow h3n
      linarith [show (0 : ℚ) ≤ (2 : ℚ) ^ (3 * (n - 3)) by positivity])
  have heq :
      (2 : ℚ) ^ (3 * (n - 3)) * ((1 / 4 : ℚ) * (1 / (2 : ℚ) ^ (3 * (n - h)))) ^ 2 =
      (2 : ℚ) ^ (6 * h) / (2 : ℚ) ^ (3 * n + 13) := by
    have hpos1 : (0 : ℚ) < (2 : ℚ) ^ (3 * (n - h)) := by positivity
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ (3 * n + 13) := by positivity
    have hexp : 3 * (n - 3) + (3 * n + 13) = 6 * h + 6 * (n - h) + 4 := by omega
    rw [eq_div_iff (ne_of_gt hpos2)]
    have h16 : (16 : ℚ) = (2 : ℚ) ^ 4 := by norm_num
    have hpow_sq : ((2 : ℚ) ^ (3 * (n - h))) ^ 2 = (2 : ℚ) ^ (6 * (n - h)) := by
      rw [← pow_mul]; congr 1; ring
    field_simp [ne_of_gt hpos1]
    rw [hpow_sq]
    have hcomb : (2 : ℚ) ^ (3 * (n - 3)) * (2 : ℚ) ^ (3 * n + 13) =
        (2 : ℚ) ^ (6 * h) * (2 : ℚ) ^ (6 * (n - h)) * 16 := by
      calc (2 : ℚ) ^ (3 * (n - 3)) * (2 : ℚ) ^ (3 * n + 13)
          = (2 : ℚ) ^ (3 * (n - 3) + (3 * n + 13)) := (pow_add 2 _ _).symm
        _ = (2 : ℚ) ^ (6 * h + 6 * (n - h) + 4) := by rw [hexp]
        _ = (2 : ℚ) ^ (6 * h) * (2 : ℚ) ^ (6 * (n - h)) * 16 := by
            rw [pow_add, pow_add, ← h16]
    linarith
  linarith

/-- Regime-2 combinatorial mode count bound (Theorem 3):
    for all `n ≥ 3` and `D ≥ 1`, `∑_{d=1}^D C(C(n,3), d) ≤ n^{3D}`. -/
lemma choose_le_pow_div (m d : ℕ) : Nat.choose m d ≤ m ^ d := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    have h1 : (d + 1) * Nat.choose m (d + 1) = m * Nat.choose (m - 1) d := by
      cases m with
      | zero => simp
      | succ m =>
        simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq m d).symm
    have h2 : Nat.choose (m - 1) d ≤ m ^ d :=
      le_trans (ih (m - 1)) (Nat.pow_le_pow_left (Nat.sub_le m 1) d)
    have h3 : (d + 1) * Nat.choose m (d + 1) ≤ m ^ (d + 1) := by
      rw [h1, pow_succ']
      exact Nat.mul_le_mul_left m h2
    have h4 : Nat.choose m (d + 1) ≤ (d + 1) * Nat.choose m (d + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
    exact le_trans h4 h3

theorem regime2_mode_count_bound {n D : ℕ} (hn : 3 ≤ n) (hD : 1 ≤ D) :
    (∑ d ∈ Finset.Icc 1 D, Nat.choose (Nat.choose n 3) d) ≤ n ^ (3 * D) := by
  have hc3 : 6 * Nat.choose n 3 ≤ n ^ 3 := by
    have hchoose : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hn
      have hfact : Nat.factorial n = n * (n - 1) * (n - 2) * Nat.factorial (n - 3) := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
        simp [Nat.factorial_succ]
        ring
      rw [hfact] at h1
      have h3 : Nat.factorial 3 = 6 := by decide
      rw [h3] at h1
      have hpos : 0 < Nat.factorial (n - 3) := Nat.factorial_pos (n - 3)
      nlinarith
    rw [hchoose]
    have h1 : n - 1 ≤ n := Nat.sub_le n 1
    have h2 : n - 2 ≤ n := Nat.sub_le n 2
    calc n * (n - 1) * (n - 2) ≤ n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n h1) h2
      _ = n ^ 3 := by ring
  have h2c3 : 2 * Nat.choose n 3 ≤ n ^ 3 := by omega
  -- Geometric bound: ∑_{d=1}^D C(M, d) ≤ ∑_{d=1}^D M^d ≤ 2 * M^D ≤ (2M)^D ≤ (n^3)^D = n^{3D}
  -- valid for M = C(n, 3) ≥ 1 and D ≥ 1, using M^d ≤ (n^3/2)^d or simply induction on D!
  have hM_pos : 1 ≤ Nat.choose n 3 := by
    have : Nat.choose 3 3 ≤ Nat.choose n 3 := Nat.choose_le_choose 3 hn
    simpa using this
  have hgeom : ∀ k : ℕ, 1 ≤ k →
      (∑ d ∈ Finset.Icc 1 k, (Nat.choose n 3) ^ d) ≤ (2 * Nat.choose n 3) ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp
        omega
      · have hk1 : 1 ≤ k := by omega
        have hih := ih hk1
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hle1 : (Nat.choose n 3) ^ (k + 1) ≤ (2 * Nat.choose n 3) ^ k * Nat.choose n 3 := by
          rw [pow_succ]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)
        have hle2 : (2 * Nat.choose n 3) ^ k ≤ (2 * Nat.choose n 3) ^ k * Nat.choose n 3 :=
          Nat.le_mul_of_pos_right _ hM_pos
        calc (Nat.choose n 3) ^ (k + 1) + ∑ d ∈ Finset.Icc 1 k, (Nat.choose n 3) ^ d
            ≤ (2 * Nat.choose n 3) ^ k * Nat.choose n 3 + (2 * Nat.choose n 3) ^ k :=
              Nat.add_le_add hle1 hih
          _ ≤ (2 * Nat.choose n 3) ^ k * Nat.choose n 3 +
              (2 * Nat.choose n 3) ^ k * Nat.choose n 3 :=
              Nat.add_le_add_left hle2 _
          _ = (2 * Nat.choose n 3) ^ (k + 1) := by
              rw [pow_succ]; ring
  calc (∑ d ∈ Finset.Icc 1 D, Nat.choose (Nat.choose n 3) d)
      ≤ ∑ d ∈ Finset.Icc 1 D, (Nat.choose n 3) ^ d :=
        Finset.sum_le_sum fun d _ => choose_le_pow_div _ d
    _ ≤ (2 * Nat.choose n 3) ^ D := hgeom D hD
    _ ≤ (n ^ 3) ^ D := Nat.pow_le_pow_left h2c3 D
    _ = n ^ (3 * D) := (pow_mul n 3 D).symm

/-- Regime-2 LDLR tail bound (Theorem 3): if `n^{3D} ≤ 2^{(r_*+1)(n-h)}`, then the
    total Fourier energy of all modes with `1 ≤ |S| ≤ D` and `dim supp(S) ≥ r_* + 1` is at most
    `2^{-(r_*+1)(n-h)}`. -/
theorem regime2_ldlr_tail_bound {n h D r_star : ℕ}
    (hn : 3 ≤ n) (hD : 1 ≤ D)
    (hdeg : (n : ℚ) ^ (3 * D) ≤ (2 : ℚ) ^ ((r_star + 1) * (n - h))) :
    ((∑ d ∈ Finset.Icc 1 D, Nat.choose (Nat.choose n 3) d : ℕ) : ℚ) *
      (1 / (2 : ℚ) ^ ((r_star + 1) * (n - h))) ^ 2
      ≤ 1 / (2 : ℚ) ^ ((r_star + 1) * (n - h)) := by
  have hcnt : ((∑ d ∈ Finset.Icc 1 D, Nat.choose (Nat.choose n 3) d : ℕ) : ℚ) ≤
      (n : ℚ) ^ (3 * D) := by
    exact_mod_cast regime2_mode_count_bound hn hD
  have hle : ((∑ d ∈ Finset.Icc 1 D, Nat.choose (Nat.choose n 3) d : ℕ) : ℚ) ≤
      (2 : ℚ) ^ ((r_star + 1) * (n - h)) := le_trans hcnt hdeg
  have hpos : (0 : ℚ) < (2 : ℚ) ^ ((r_star + 1) * (n - h)) := by positivity
  calc ((∑ d ∈ Finset.Icc 1 D, Nat.choose (Nat.choose n 3) d : ℕ) : ℚ) *
        (1 / (2 : ℚ) ^ ((r_star + 1) * (n - h))) ^ 2
      ≤ (2 : ℚ) ^ ((r_star + 1) * (n - h)) *
        (1 / (2 : ℚ) ^ ((r_star + 1) * (n - h))) ^ 2 :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 1 / (2 : ℚ) ^ ((r_star + 1) * (n - h)) := by
        field_simp [ne_of_gt hpos]

end PhaseTransitionAndLDLR

/-! ### Section 5: Slice Orthogonality & Exact MacWilliams Rank-Profile χ² Bounds (Theorem 4) -/
section SliceSQAndRankProfile

/-- Exact vanishing of single-slice correlation for `k = dim(V ∩ V') ≤ 2`. -/
theorem slice_correlation_zero_of_le_two {k : ℕ} (hk : k ≤ 2) :
    ((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ (Nat.choose (k - 1) 2) - 1) = 0 := by
  have hc : Nat.choose (k - 1) 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hc]
  norm_num

/-- Greedy orthogonal packing lower bound: for all `3 ≤ h` and `2h ≤ n`,
    `[n choose h]_2 / ([h choose 3]_2 · [n-3 choose h-3]_2) ≥ 2^{3(n-2h) + 7}`. -/
theorem orthogonal_packing_lower {n h : ℕ} (hh3 : 3 ≤ h) (h2h : 2 * h ≤ n) :
    (2 : ℚ) ^ (3 * (n - 2 * h) + 7) ≤
      qBinom2 n h / (qBinom2 h 3 * qBinom2 (n - 3) (h - 3)) := by
  have hhn : h ≤ n := by omega
  have hnr : h - 3 ≤ n - 3 := Nat.sub_le_sub_right hhn 3
  have hqb_h3_pos : 0 < qBinom2 h 3 := by
    have := qBinom2_ge_pow hh3
    linarith [show (0 : ℚ) < (2 : ℚ) ^ (3 * (h - 3)) by positivity]
  have hqb_n3_pos : 0 < qBinom2 (n - 3) (h - 3) := by
    have := qBinom2_ge_pow hnr
    linarith [show (0 : ℚ) < (2 : ℚ) ^ ((h - 3) * ((n - 3) - (h - 3))) by positivity]
  have hqb_nh_pos : 0 < qBinom2 n h := by
    have := qBinom2_ge_pow hhn
    linarith [show (0 : ℚ) < (2 : ℚ) ^ (h * (n - h)) by positivity]
  have hrat : qBinom2 (n - 3) (h - 3) / qBinom2 n h ≤ 1 / (2 : ℚ) ^ (3 * (n - h)) :=
    qBinom2_ratio_le_pow hh3 hhn
  have hupper_h3 : qBinom2 h 3 ≤ 4 * (2 : ℚ) ^ (3 * (h - 3)) := qBinom2_le_four_mul_pow hh3
  have hinv_rat : (2 : ℚ) ^ (3 * (n - h)) ≤ qBinom2 n h / qBinom2 (n - 3) (h - 3) := by
    rw [le_div_iff₀ hqb_n3_pos]
    have h1 := (div_le_iff₀ hqb_nh_pos).mp hrat
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (3 * (n - h)) := by positivity
    have h2 : qBinom2 (n - 3) (h - 3) * (2 : ℚ) ^ (3 * (n - h)) ≤ qBinom2 n h := by
      calc qBinom2 (n - 3) (h - 3) * (2 : ℚ) ^ (3 * (n - h))
          ≤ (1 / (2 : ℚ) ^ (3 * (n - h)) * qBinom2 n h) * (2 : ℚ) ^ (3 * (n - h)) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
        _ = qBinom2 n h := by field_simp [ne_of_gt hpos]
    linarith
  rw [le_div_iff₀ (mul_pos hqb_h3_pos hqb_n3_pos)]
  have hexp : (3 * (n - 2 * h) + 7) + 2 + 3 * (h - 3) = 3 * (n - h) := by omega
  have h4 : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
  have hprod_le :
      (2 : ℚ) ^ (3 * (n - 2 * h) + 7) * qBinom2 h 3 ≤ (2 : ℚ) ^ (3 * (n - h)) := by
    calc (2 : ℚ) ^ (3 * (n - 2 * h) + 7) * qBinom2 h 3
        ≤ (2 : ℚ) ^ (3 * (n - 2 * h) + 7) * (4 * (2 : ℚ) ^ (3 * (h - 3))) :=
          mul_le_mul_of_nonneg_left hupper_h3 (by positivity)
      _ = (2 : ℚ) ^ ((3 * (n - 2 * h) + 7) + 2 + 3 * (h - 3)) := by
          rw [h4, pow_add, pow_add]; ring
      _ = (2 : ℚ) ^ (3 * (n - h)) := by rw [hexp]
  have hmain : (2 : ℚ) ^ (3 * (n - h)) * qBinom2 (n - 3) (h - 3) ≤ qBinom2 n h :=
    (le_div_iff₀ hqb_n3_pos).mp hinv_rat
  calc (2 : ℚ) ^ (3 * (n - 2 * h) + 7) * (qBinom2 h 3 * qBinom2 (n - 3) (h - 3))
      = ((2 : ℚ) ^ (3 * (n - 2 * h) + 7) * qBinom2 h 3) * qBinom2 (n - 3) (h - 3) := by ring
    _ ≤ (2 : ℚ) ^ (3 * (n - h)) * qBinom2 (n - 3) (h - 3) :=
        mul_le_mul_of_nonneg_right hprod_le (le_of_lt hqb_n3_pos)
    _ ≤ qBinom2 n h := hmain

/-- Exact rectangular rank probability over `F_2`: probability that a uniform `a × b`
    matrix over `F_2` has rank `a - t` (valid for `t ≤ a ≤ b`). -/
def pRectCorank (a b t : ℕ) : ℚ :=
  (1 / (2 : ℚ) ^ (t * (b - a + t))) *
    (eulerPhi a * eulerPhi b / (eulerPhi t * eulerPhi (a - t) * eulerPhi (b - a + t)))

/-- Exact MacWilliams alternating rank probability over `F_2`: probability that a uniform
    `M × M` alternating matrix has corank `u` (`M - u` even, `u ≤ M`). -/
def pAltCorank (M u : ℕ) : ℚ :=
  (1 / (2 : ℚ) ^ (Nat.choose u 2)) *
    (eulerPhi M / (eulerPhi u * eulerPhiEven ((M - u) / 2)))

/-- Sharp bound `p_rect(a, Δ + a; a - t) ≤ 4 · 2^{-t(Δ + t)}` for all `t ≤ a`. -/
theorem pRectCorank_le_four_pow {a Δ t : ℕ} (ht : t ≤ a) :
    pRectCorank a (Δ + a) t ≤ 4 / (2 : ℚ) ^ (t * (Δ + t)) := by
  have hsub : Δ + a - a + t = Δ + t := by omega
  rw [pRectCorank, hsub]
  have ha : eulerPhi a ≤ eulerPhi (a - t) := eulerPhi_antitone (Nat.sub_le a t)
  have hb : eulerPhi (Δ + a) ≤ eulerPhi (Δ + t) := eulerPhi_antitone (by omega)
  have ht_gt : (1 / 4 : ℚ) < eulerPhi t := eulerPhi_gt_quarter t
  have hpos_t : 0 < eulerPhi t := eulerPhi_pos t
  have hpos_at : 0 < eulerPhi (a - t) := eulerPhi_pos (a - t)
  have hpos_dt : 0 < eulerPhi (Δ + t) := eulerPhi_pos (Δ + t)
  have hfrac :
      eulerPhi a * eulerPhi (Δ + a) / (eulerPhi t * eulerPhi (a - t) * eulerPhi (Δ + t)) ≤ 4 := by
    rw [div_le_iff₀ (mul_pos (mul_pos hpos_t hpos_at) hpos_dt)]
    have h1 : eulerPhi a * eulerPhi (Δ + a) ≤ eulerPhi (a - t) * eulerPhi (Δ + t) :=
      mul_le_mul ha hb (le_of_lt (eulerPhi_pos _)) (le_of_lt hpos_at)
    have h4 : (1 : ℚ) ≤ 4 * eulerPhi t := by linarith
    calc eulerPhi a * eulerPhi (Δ + a)
        ≤ 1 * (eulerPhi (a - t) * eulerPhi (Δ + t)) := by linarith
      _ ≤ (4 * eulerPhi t) * (eulerPhi (a - t) * eulerPhi (Δ + t)) :=
          mul_le_mul_of_nonneg_right h4 (le_of_lt (mul_pos hpos_at hpos_dt))
      _ = 4 * (eulerPhi t * eulerPhi (a - t) * eulerPhi (Δ + t)) := by ring
  calc (1 / (2 : ℚ) ^ (t * (Δ + t))) *
        (eulerPhi a * eulerPhi (Δ + a) / (eulerPhi t * eulerPhi (a - t) * eulerPhi (Δ + t)))
      ≤ (1 / (2 : ℚ) ^ (t * (Δ + t))) * 4 := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = 4 / (2 : ℚ) ^ (t * (Δ + t)) := by ring

/-- Upper bound `p_alt(M; M - u) ≤ 8 · 2^{-C(u, 2)}` for all `M, u`. -/
theorem pAltCorank_le_eight_pow (M u : ℕ) :
    pAltCorank M u ≤ 8 / (2 : ℚ) ^ (Nat.choose u 2) := by
  rw [pAltCorank]
  have h1 : eulerPhi M ≤ 1 := eulerPhi_le_one M
  have h2 : (1 / 4 : ℚ) < eulerPhi u := eulerPhi_gt_quarter u
  have h3 : (1 / 2 : ℚ) < eulerPhiEven ((M - u) / 2) := eulerPhiEven_gt_half _
  have hpos : 0 < eulerPhi u * eulerPhiEven ((M - u) / 2) :=
    mul_pos (eulerPhi_pos u) (eulerPhiEven_pos _)
  have hfrac : eulerPhi M / (eulerPhi u * eulerPhiEven ((M - u) / 2)) ≤ 8 := by
    rw [div_le_iff₀ hpos]
    have hprod : (1 / 8 : ℚ) < eulerPhi u * eulerPhiEven ((M - u) / 2) := by
      calc (1 / 8 : ℚ) = (1 / 4) * (1 / 2) := by norm_num
        _ < eulerPhi u * eulerPhiEven ((M - u) / 2) :=
          mul_lt_mul'' h2 h3 (by norm_num) (by norm_num)
    linarith
  calc (1 / (2 : ℚ) ^ (Nat.choose u 2)) *
        (eulerPhi M / (eulerPhi u * eulerPhiEven ((M - u) / 2)))
      ≤ (1 / (2 : ℚ) ^ (Nat.choose u 2)) * 8 := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = 8 / (2 : ℚ) ^ (Nat.choose u 2) := by ring

/-- Lower bound `p_alt(m; m - d) ≥ (1/4) · 2^{-C(d, 2)}` for all `m, d`. -/
theorem pAltCorank_ge_quarter_pow (m d : ℕ) :
    (1 / 4 : ℚ) / (2 : ℚ) ^ (Nat.choose d 2) ≤ pAltCorank m d := by
  rw [pAltCorank]
  have h1 : (1 / 4 : ℚ) < eulerPhi m := eulerPhi_gt_quarter m
  have h2 : eulerPhi d ≤ 1 := eulerPhi_le_one d
  have h3 : eulerPhiEven ((m - d) / 2) ≤ 1 := eulerPhiEven_le_one _
  have hpos : 0 < eulerPhi d * eulerPhiEven ((m - d) / 2) :=
    mul_pos (eulerPhi_pos d) (eulerPhiEven_pos _)
  have hprod_le : eulerPhi d * eulerPhiEven ((m - d) / 2) ≤ 1 := by
    calc eulerPhi d * eulerPhiEven ((m - d) / 2)
        ≤ 1 * 1 := mul_le_mul h2 h3 (le_of_lt (eulerPhiEven_pos _)) (by norm_num)
      _ = 1 := one_mul 1
  have hfrac : (1 / 4 : ℚ) ≤ eulerPhi m / (eulerPhi d * eulerPhiEven ((m - d) / 2)) := by
    rw [le_div_iff₀ hpos]
    linarith
  calc (1 / 4 : ℚ) / (2 : ℚ) ^ (Nat.choose d 2)
      = (1 / (2 : ℚ) ^ (Nat.choose d 2)) * (1 / 4) := by ring
    _ ≤ (1 / (2 : ℚ) ^ (Nat.choose d 2)) *
        (eulerPhi m / (eulerPhi d * eulerPhiEven ((m - d) / 2))) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)

/-- Exact `t = 0` ratio cancellation identity (Part 1 of Theorem 4):
    `p_rect(a, Δ + a; a) · p_alt(Δ; Δ - d) / p_alt(Δ + 2a; Δ + 2a - d)
      = (φ(Δ + a) / φ(Δ + 2a)) · (φ_even((Δ - d)/2 + a) / φ_even((Δ - d)/2))`. -/
theorem rank_profile_part1_ratio_identity {a Δ d : ℕ} (hd : d ≤ Δ) :
    pRectCorank a (Δ + a) 0 * pAltCorank Δ d / pAltCorank (Δ + 2 * a) d =
      (eulerPhi (Δ + a) / eulerPhi (Δ + 2 * a)) *
        (eulerPhiEven ((Δ - d) / 2 + a) / eulerPhiEven ((Δ - d) / 2)) := by
  have hsub1 : Δ + a - a + 0 = Δ := by omega
  have hsub2 : (Δ + 2 * a - d) / 2 = (Δ - d) / 2 + a := by omega
  rw [pRectCorank, pAltCorank, pAltCorank, hsub1, hsub2]
  simp only [Nat.sub_zero, zero_mul, pow_zero, div_one, one_mul, eulerPhi]
  have h1 : eulerPhi a ≠ 0 := ne_of_gt (eulerPhi_pos a)
  have h2 : eulerPhi Δ ≠ 0 := ne_of_gt (eulerPhi_pos Δ)
  have h3 : eulerPhi (Δ + 2 * a) ≠ 0 := ne_of_gt (eulerPhi_pos (Δ + 2 * a))
  have h4 : eulerPhi d ≠ 0 := ne_of_gt (eulerPhi_pos d)
  have h5 : eulerPhiEven ((Δ - d) / 2) ≠ 0 := ne_of_gt (eulerPhiEven_pos _)
  have h6 : eulerPhiEven ((Δ - d) / 2 + a) ≠ 0 := ne_of_gt (eulerPhiEven_pos _)
  have h7 : ((2 : ℚ) ^ (Nat.choose d 2)) ≠ 0 := by positivity
  field_simp [h1, h2, h3, h4, h5, h6, h7]

/-- Part 1a tail exponent bound: for `Δ ≥ 2` and `d ≥ Δ + 2`, `C(d, 2) ≥ 2Δ + 2`. -/
theorem rank_profile_part1_tail_exp {Δ d : ℕ} (hΔ : 2 ≤ Δ) (hd : Δ + 2 ≤ d) :
    2 * Δ + 2 ≤ Nat.choose d 2 := by
  have h2 : 2 * Nat.choose d 2 = d * (d - 1) := by
    cases d with
    | zero => omega
    | succ d1 =>
      have := Nat.choose_two_right (d1 + 1)
      have hsub : d1 + 1 - 1 = d1 := by omega
      rw [hsub]
      have hdvd : 2 ∣ (d1 + 1) * d1 := by
        rcases Nat.even_or_odd d1 with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      rw [this]
      exact Nat.mul_div_cancel' hdvd
  have hprod : 2 * (2 * Δ + 2) ≤ d * (d - 1) := by
    have h1 : (Δ + 2) * (Δ + 1) ≤ d * (d - 1) := Nat.mul_le_mul hd (by omega)
    nlinarith
  omega

/-- Part 1b exponent bound: for every `d ∈ ℕ`, `2d ≤ C(d, 2) + 3`. -/
theorem rank_profile_part1_mid_exp (d : ℕ) :
    2 * d ≤ Nat.choose d 2 + 3 := by
  have h2 : 2 * Nat.choose d 2 = d * (d - 1) := by
    cases d with
    | zero => simp
    | succ d1 =>
      have := Nat.choose_two_right (d1 + 1)
      have hdvd : 2 ∣ (d1 + 1) * d1 := by
        rcases Nat.even_or_odd d1 with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      simpa using (by rw [this]; exact Nat.mul_div_cancel' hdvd : 2 * Nat.choose (d1 + 1) 2 = (d1 + 1) * d1)
  rcases d with _ | _ | _ | d3
  · decide
  · decide
  · decide
  · have hq : 4 * (d3 + 3) ≤ (d3 + 3) * (d3 + 2) + 6 := by nlinarith
    have h2' : 2 * Nat.choose (d3 + 3) 2 = (d3 + 3) * (d3 + 2) := by
      have hsub : d3 + 3 - 1 = d3 + 2 := by omega
      simpa [hsub] using h2
    change 2 * (d3 + 3) ≤ Nat.choose (d3 + 3) 2 + 3
    omega

/-- Exact square-completion identity for Part 2 (`t ≥ 1`, `u ≥ 0`, `d = t + u`):
    writing `2 * Q(t, u) = 4t(Δ + t) + 2u(u - 1) - (t + u)(t + u - 1)` over `ℤ`,
    `4 * (2 * Q(t, u)) = 16 t Δ + 8 t^2 + (2u - 2t - 1)^2 - 1`. -/
theorem rank_profile_part2_square_completion (Δ t u : ℤ) :
    4 * (4 * t * (Δ + t) + 2 * u * (u - 1) - (t + u) * (t + u - 1)) =
      16 * t * Δ + 8 * t ^ 2 + (2 * u - 2 * t - 1) ^ 2 - 1 := by
  ring

/-- Immediate positivity corollary: for all integers `Δ, t, u`,
    `2 * Q(t, u) ≥ 4 t Δ + 2 t^2` (since `(2u - 2t - 1)^2 ≥ 1` for every integer `u, t`). -/
theorem rank_profile_part2_lower (Δ t u : ℤ) :
    4 * t * Δ + 2 * t ^ 2 ≤
      4 * t * (Δ + t) + 2 * u * (u - 1) - (t + u) * (t + u - 1) := by
  have hodd : ∃ k : ℤ, 2 * u - 2 * t - 1 = 2 * k + 1 := ⟨u - t - 1, by ring⟩
  rcases hodd with ⟨k, hk⟩
  have hsq : 1 ≤ (2 * u - 2 * t - 1) ^ 2 := by
    rw [hk]
    have hkk : 0 ≤ k * (k + 1) := by
      rcases le_or_gt 0 k with h | h
      · nlinarith
      · have : k + 1 ≤ 0 := by omega
        nlinarith
    nlinarith
  have hid := rank_profile_part2_square_completion Δ t u
  linarith

/-- Combining the hitting probability `p_V = (2^h - 1)/(2^n - 1) ≤ 2^{-(n-h)}`
    with the conditional rank-profile bound `χ²(R_in || R_0) ≤ 2^{17} · 2^{-2(n - 2h + 1)}`
    yields `χ²(R_V || R_0) ≤ 2^{15} / 2^{4n - 6h}` for all `1 ≤ h` with `2h + 1 ≤ n`. -/
theorem rank_profile_chi2_combine {n h : ℕ} {chi2_in : ℚ}
    (hh1 : 1 ≤ h) (hsub : 2 * h + 1 ≤ n)
    (hchi_nn : 0 ≤ chi2_in)
    (hchi_le : chi2_in ≤ (2 : ℚ) ^ 17 / (2 : ℚ) ^ (2 * (n - 2 * h + 1))) :
    (((2 : ℚ) ^ h - 1) / ((2 : ℚ) ^ n - 1)) ^ 2 * chi2_in ≤
      (2 : ℚ) ^ 15 / (2 : ℚ) ^ (4 * n - 6 * h) := by
  have hhn : h ≤ n := by omega
  have hden_pos : (0 : ℚ) < (2 : ℚ) ^ n - 1 := by
    have : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hnum_nn : (0 : ℚ) ≤ (2 : ℚ) ^ h - 1 := by
    have : (1 : ℚ) ≤ (2 : ℚ) ^ h := one_le_pow₀ (by norm_num)
    linarith
  have hpV : ((2 : ℚ) ^ h - 1) / ((2 : ℚ) ^ n - 1) ≤ 1 / (2 : ℚ) ^ (n - h) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hpow : (2 : ℚ) ^ h * (2 : ℚ) ^ (n - h) = (2 : ℚ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hhn]
    have hge1 : (1 : ℚ) ≤ (2 : ℚ) ^ (n - h) := one_le_pow₀ (by norm_num)
    linarith
  have hpV_sq : (((2 : ℚ) ^ h - 1) / ((2 : ℚ) ^ n - 1)) ^ 2 ≤ (1 / (2 : ℚ) ^ (n - h)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hnum_nn (le_of_lt hden_pos)) hpV 2
  have hmul :
      (((2 : ℚ) ^ h - 1) / ((2 : ℚ) ^ n - 1)) ^ 2 * chi2_in ≤
      (1 / (2 : ℚ) ^ (n - h)) ^ 2 * ((2 : ℚ) ^ 17 / (2 : ℚ) ^ (2 * (n - 2 * h + 1))) :=
    mul_le_mul hpV_sq hchi_le hchi_nn (by positivity)
  have heq :
      (1 / (2 : ℚ) ^ (n - h)) ^ 2 * ((2 : ℚ) ^ 17 / (2 : ℚ) ^ (2 * (n - 2 * h + 1))) =
      (2 : ℚ) ^ 15 / (2 : ℚ) ^ (4 * n - 6 * h) := by
    have hpos1 : (0 : ℚ) < (2 : ℚ) ^ (n - h) := by positivity
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ (2 * (n - 2 * h + 1)) := by positivity
    have hpos3 : (0 : ℚ) < (2 : ℚ) ^ (4 * n - 6 * h) := by positivity
    have hexp : 2 * (n - h) + 2 * (n - 2 * h + 1) = (4 * n - 6 * h) + 2 := by omega
    have hpow_sq : ((2 : ℚ) ^ (n - h)) ^ 2 = (2 : ℚ) ^ (2 * (n - h)) := by
      rw [← pow_mul]; congr 1; ring
    field_simp [ne_of_gt hpos1, ne_of_gt hpos2, ne_of_gt hpos3]
    rw [hpow_sq]
    calc (2 : ℚ) ^ 2 * (2 : ℚ) ^ (4 * n - 6 * h)
        = (2 : ℚ) ^ ((4 * n - 6 * h) + 2) := by rw [pow_add]; ring
      _ = (2 : ℚ) ^ (2 * (n - h) + 2 * (n - 2 * h + 1)) := by rw [← hexp]
      _ = (2 : ℚ) ^ (2 * (n - h)) * (2 : ℚ) ^ (2 * (n - 2 * h + 1)) := by rw [pow_add]
  linarith

end SliceSQAndRankProfile

end PC13557

#print axioms PC13557.graded_otp_double_sum_eq
#print axioms PC13557.mixture_subspace_fourier_coeff
#print axioms PC13557.qBinom2_ratio_le_pow
#print axioms PC13557.subcritical_layer_sq_bound
#print axioms PC13557.supercritical_r3_energy_lower
#print axioms PC13557.regime2_ldlr_tail_bound
#print axioms PC13557.orthogonal_packing_lower
#print axioms PC13557.rank_profile_part1_ratio_identity
#print axioms PC13557.rank_profile_part2_lower
#print axioms PC13557.rank_profile_chi2_combine
