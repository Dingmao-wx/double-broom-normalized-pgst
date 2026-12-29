import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Normalized-Laplacian state transfer between the hubs of a double broom

The full vertex set has four path vertices and two copies of Fin m.
The main results are classification, no_pst, probability_bound,
readout_bound and two_sided, all in the DoubleBroom namespace.
-/

/-! ## Matrix exponentials and a row estimate -/

open Matrix NormedSpace
open scoped Matrix ComplexConjugate
noncomputable section
namespace DoubleBroom

variable {V : Type} [Fintype V] [DecidableEq V]

def walk (L : Matrix V V ℂ) (t : ℝ) : Matrix V V ℂ :=
  exp ℂ ((-Complex.I * (t : ℂ)) • L)

def phase (t θ : ℝ) : ℂ := Complex.exp (-Complex.I * t * θ)

theorem norm_phase (t θ : ℝ) : ‖phase t θ‖ = 1 := by
  unfold phase
  convert Complex.norm_exp_ofReal_mul_I (-t * θ) using 3
  push_cast
  ring

theorem walk_mulVec {L : Matrix V V ℂ} (t θ : ℝ) (v : V → ℂ)
    (hev : L *ᵥ v = (θ : ℂ) • v) :
    walk L t *ᵥ v = phase t θ • v := by
  letI : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  let A := (-Complex.I * (t : ℂ)) • L
  let z := -Complex.I * (t : ℂ) * θ
  have hp (n : ℕ) : (A ^ n) *ᵥ v = (z ^ n) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, show A *ᵥ v = z • v from by
        simp only [A, z, smul_mulVec_assoc, hev, smul_smul],
        mulVec_smul, ih, smul_smul, pow_succ']
  let f : Matrix V V ℂ →ₗ[ℂ] (V → ℂ) :=
    { toFun := fun B => B *ᵥ v
      map_add' := fun _ _ => add_mulVec _ _ _
      map_smul' := fun _ _ => smul_mulVec_assoc _ _ _ }
  have h := (exp_series_hasSum_exp' (𝕂 := ℂ) A).map f f.continuous_of_finiteDimensional
  have g := (exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v
  unfold walk phase
  rw [Complex.exp_eq_exp_ℂ]
  apply h.unique
  simp only [Function.comp_def, map_smul, show ∀ n : ℕ, f (A ^ n) = (z ^ n) • v from hp,
    smul_smul]
  exact g

theorem row_energy {L : Matrix V V ℂ} (hL : Lᴴ = L) (t : ℝ) (x : V) :
    ∑ j, ‖walk L t x j‖ ^ 2 = 1 := by
  have hu : walk L t * (walk L t)ᴴ = 1 := by
    unfold walk
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hL]
    have hs : star (-Complex.I * (t : ℂ)) = -(-Complex.I * (t : ℂ)) := by
      simp [Complex.star_def]
    rw [hs, neg_smul, ← Matrix.exp_add_of_commute ℂ _ _ (Commute.refl _).neg_right,
      add_neg_cancel, exp_zero]
  have he := congrArg (fun M : Matrix V V ℂ => M x x) hu
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    one_apply_eq, ← Complex.ofReal_sum, Complex.normSq_eq_norm_sq] at he
  exact_mod_cast he

/-- Quantitative estimate from a single signed eigenvector. -/
theorem phase_error {L : Matrix V V ℂ} (hL : Lᴴ = L) (t θ : ℝ)
    (x u : V) (v : V → ℂ) (s : ℂ) (K : ℝ)
    (hev : L *ᵥ v = (θ : ℂ) • v) (hx : v x = s * v u)
    (hu : v u ≠ 0) (hk : ∑ i, ‖v i‖ ^ 2 ≤ K * ‖v u‖ ^ 2) :
    ‖phase t θ * s - walk L t x u‖ ≤ Real.sqrt ((1 - ‖walk L t x u‖ ^ 2) * K) := by
  let S := Finset.univ.erase u
  let w := walk L t x
  have hs : ∑ i ∈ S, ‖w i‖ ^ 2 = 1 - ‖w u‖ ^ 2 := by
    rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ u)]
    exact row_energy hL t x
  have hn : 0 ≤ 1 - ‖w u‖ ^ 2 := by
    rw [← hs]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : ∑ i ∈ S, ‖v i‖ ^ 2 ≤ K * ‖v u‖ ^ 2 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => sq_nonneg _)) hk
  have he : (phase t θ * s - w u) * v u = ∑ i ∈ S, w i * v i := by
    rw [sub_mul, mul_assoc, ← hx, sub_eq_iff_eq_add, Finset.sum_erase_add _ _ (Finset.mem_univ u)]
    exact (congrFun (walk_mulVec t θ v hev) x).symm
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_right _ (show 0 < ‖v u‖ ^ 2 by positivity)
  change ‖phase t θ * s - w u‖ ^ 2 * _ ≤ (1 - ‖w u‖ ^ 2) * K * _
  rw [← mul_pow, ← norm_mul, he, mul_assoc]
  have hb := norm_sum_le S (fun i => w i * v i)
  simp only [norm_mul] at hb
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) hb 2) ?_
  refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖w i‖) (fun i => ‖v i‖)) ?_
  rw [hs]
  exact mul_le_mul_of_nonneg_left hv hn

end DoubleBroom
end

/-! ## The tree and its signed eigenvectors -/

open Matrix
open scoped Matrix
noncomputable section
namespace DoubleBroom

/-- The first summand lists the four path vertices in order.
The remaining two summands are the two sets of private leaves. -/
abbrev Vertex (m : ℕ) := Fin 4 ⊕ Fin m ⊕ Fin m

def u (m : ℕ) : Vertex m := .inl 0
def x (m : ℕ) : Vertex m := .inl 3

def d (m : ℕ) : ℝ := m + 1

theorem d_pos (m : ℕ) : 0 < d m := by unfold d; positivity

def edge (m : ℕ) : ℝ := 1 / (Real.sqrt (d m) * Real.sqrt 2)
def twig (m : ℕ) : ℝ := 1 / Real.sqrt (d m)

/-- Symmetric normalized adjacency, with entry (deg i * deg j)^(-1/2)
on each edge and zero elsewhere. -/
def weight (m : ℕ) : Vertex m → Vertex m → ℝ
  | .inl i, .inl j =>
    ![![0, edge m, 0, 0], ![edge m, 0, 1/2, 0],
      ![0, 1/2, 0, edge m], ![0, 0, edge m, 0]] i j
  | .inl i, .inr (.inl _) => ![twig m, 0, 0, 0] i
  | .inr (.inl _), .inl i => ![twig m, 0, 0, 0] i
  | .inl i, .inr (.inr _) => ![0, 0, 0, twig m] i
  | .inr (.inr _), .inl i => ![0, 0, 0, twig m] i
  | .inr _, .inr _ => 0

def normalized (m : ℕ) : Matrix (Vertex m) (Vertex m) ℂ :=
  Matrix.of fun i j => (weight m i j : ℂ)

def lap (m : ℕ) : Matrix (Vertex m) (Vertex m) ℂ := 1 - normalized m

theorem lap_hermitian (m : ℕ) : (lap m)ᴴ = lap m := by
  have hs (i j : Vertex m) : weight m i j = weight m j i := by
    rcases i with i | (a | b) <;> rcases j with j | (c | e) <;> try rfl
    fin_cases i <;> fin_cases j <;> rfl
  rw [lap, conjTranspose_sub, conjTranspose_one]
  congr 1
  ext i j : 1
  simp [normalized, Complex.star_def, hs j i]

def profile (m : ℕ) (s p q : ℝ) : Vertex m → ℝ
  | .inl i => ![Real.sqrt (d m), Real.sqrt 2 * q,
      s * (Real.sqrt 2 * q), s * Real.sqrt (d m)] i
  | .inr (.inl _) => p
  | .inr (.inr _) => s * p

def vec (m : ℕ) (s p q : ℝ) (i : Vertex m) : ℂ := profile m s p q i

variable {m : ℕ} {s p q r : ℝ}

theorem profile_eq (hs : s ^ 2 = 1) (hp : r * p = 1)
    (hq : m * p + q = d m * r) (hr : (2 * r - s) * q = 1)
    (i : Vertex m) :
    ∑ j, weight m i j * profile m s p q j = r * profile m s p q i := by
  have hd := d_pos m
  have ht := Real.sqrt_pos.2 hd
  have hb := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  have h1 : edge m * (Real.sqrt 2 * q) + m * (twig m * p) = r * Real.sqrt (d m) := by
    unfold edge twig
    field_simp
    linear_combination (Real.sqrt 2 * Real.sqrt (d m)) * hq -
      (r * Real.sqrt (d m) * Real.sqrt 2) * Real.sq_sqrt hd.le
  have h2 : edge m * Real.sqrt (d m) + 1/2 * (s * (Real.sqrt 2 * q)) =
      r * (Real.sqrt 2 * q) := by
    unfold edge
    field_simp
    linear_combination (-2 * Real.sqrt (d m)) * hr +
      (Real.sqrt (d m) * (s - 2 * r) * q) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h3 : twig m * Real.sqrt (d m) = r * p := by
    rw [hp, twig, one_div, inv_mul_cancel₀ ht.ne']
  rcases i with i | (i | i)
  · fin_cases i <;>
      simp [Fintype.sum_sum_type, Fin.sum_univ_four, profile, weight, nsmul_eq_mul]
    · exact h1
    · simpa using h2
    · linear_combination s * h2 - (Real.sqrt 2 * q / 2) * hs
    · linear_combination s * h1
  · simpa [Fintype.sum_sum_type, Fin.sum_univ_four, profile, weight] using h3
  · simp [Fintype.sum_sum_type, Fin.sum_univ_four, profile, weight]
    linear_combination s * h3

theorem vec_eigen (hs : s ^ 2 = 1) (hp : r * p = 1)
    (hq : m * p + q = d m * r) (hr : (2 * r - s) * q = 1) :
    lap m *ᵥ vec m s p q = ((1 - r : ℝ) : ℂ) • vec m s p q := by
  have h : normalized m *ᵥ vec m s p q = (r : ℂ) • vec m s p q := by
    funext i
    simp only [mulVec, dotProduct, normalized, Matrix.of_apply, vec, Pi.smul_apply,
      smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (profile_eq hs hp hq hr i)
  rw [lap, sub_mulVec, one_mulVec, h, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]

theorem vec_energy (m : ℕ) (hs : s ^ 2 = 1) (p q : ℝ) :
    ∑ i, ‖vec m s p q i‖ ^ 2 = 2 * d m + 4 * q ^ 2 + 2 * m * p ^ 2 := by
  simp [vec, Complex.norm_real, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type,
    Fin.sum_univ_four, profile, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_pow, hs, Real.sq_sqrt (d_pos m).le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end DoubleBroom
end

/-! ## Explicit frequencies and norm bounds -/

open Matrix
open scoped Matrix
noncomputable section
namespace DoubleBroom

variable {m : ℕ}

def rootA (m : ℕ) : ℝ := (-1 + Real.sqrt (9 - 8 / d m)) / 4
def rootB (m : ℕ) : ℝ := (-1 - Real.sqrt (9 - 8 / d m)) / 4

theorem root_sum (m : ℕ) : rootA m + rootB m = -1/2 := by
  unfold rootA rootB
  ring

theorem root_eq (hm : 2 ≤ m) {r : ℝ} (hr : r = rootA m ∨ r = rootB m) :
    2 * d m * r ^ 2 + d m * r = m ∧ -1 ≤ r ∧ r ≤ 1/2 := by
  have hd := d_pos m
  have hd3 : 3 ≤ d m := by
    unfold d
    linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have h : 0 ≤ 9 - 8 / d m := by
    rw [sub_nonneg, div_le_iff₀ hd]
    linarith
  have hs := Real.sq_sqrt h
  have hu : Real.sqrt (9 - 8 / d m) ≤ 3 := by
    nlinarith [show 0 ≤ 8 / d m by positivity]
  have hl := Real.sqrt_nonneg (9 - 8 / d m)
  have he : d m * Real.sqrt (9 - 8 / d m) ^ 2 = 9 * d m - 8 := by
    rw [hs]
    field_simp
  have hd1 : d m = (m : ℝ) + 1 := rfl
  rcases hr with rfl | rfl <;> simp only [rootA, rootB] <;>
    refine ⟨?_, ?_, ?_⟩ <;> linarith

def mode (m : ℕ) (r s : ℝ) : Prop :=
  ∃ p q : ℝ, s ^ 2 = 1 ∧ r * p = 1 ∧ m * p + q = d m * r ∧
    (2 * r - s) * q = 1 ∧ p ^ 2 ≤ 9 ∧ q ^ 2 ≤ (3 * d m / 2) ^ 2

theorem root_mode (hm : 2 ≤ m) {r : ℝ} (hr : r = rootA m ∨ r = rootB m) :
    mode m r 1 := by
  obtain ⟨he, hl, hu⟩ := root_eq hm hr
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hd := d_pos m
  have hd1 : d m = (m : ℝ) + 1 := rfl
  refine ⟨d m * (2 * r + 1) / m, -d m * (1 + r), by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    ring
  · linarith
  · have h1 : d m * (2 * r + 1) / m ≤ 3 := by
      rw [div_le_iff₀ hm0]
      linarith [mul_le_mul_of_nonneg_left hu hd.le]
    have h2 : -3 ≤ d m * (2 * r + 1) / m := by
      rw [le_div_iff₀ hm0]
      linarith [mul_le_mul_of_nonneg_left hl hd.le]
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left hl hd.le
    have h2 := mul_le_mul_of_nonneg_left hu hd.le
    have h3 : 0 ≤ d m * (1 + r) := by linarith
    have h4 : d m * (1 + r) ≤ 3 * d m / 2 := by linarith
    rw [neg_mul, neg_sq]
    exact pow_le_pow_left₀ h3 h4 2

theorem end_modes (m : ℕ) : mode m 1 1 ∧ mode m (-1) (-1) := by
  have hd : 1 ≤ d m := by unfold d; simp
  have he : (1 : ℝ) ≤ (3 * d m / 2) ^ 2 := by nlinarith
  constructor
  · refine ⟨1, 1, ?_⟩
    norm_num [d] at he ⊢
    exact he
  · refine ⟨-1, -1, ?_⟩
    norm_num [d] at he ⊢
    constructor
    · ring
    · exact he

def radius (m : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt ((1 - ‖walk (lap m) t (x m) (u m)‖ ^ 2) * (16 * d m))

theorem estimate (hm : 2 ≤ m) {r s : ℝ} (h : mode m r s) (t : ℝ) :
    ‖phase t (1-r) * s - walk (lap m) t (x m) (u m)‖ ≤ radius m t := by
  obtain ⟨p,q,hs,hp,hq,hr,h1,h2⟩ := h
  have hd := d_pos m
  have he : vec m s p q (u m) = (Real.sqrt (d m) : ℂ) := rfl
  apply phase_error (lap_hermitian m) t _ _ _ (vec m s p q) _ (16 * d m)
    (vec_eigen hs hp hq hr)
  · exact Complex.ofReal_mul _ _
  · rw [he]
    exact_mod_cast (Real.sqrt_pos.2 hd).ne'
  · rw [vec_energy m hs, he, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hd.le]
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m)
    unfold d at *
    nlinarith

end DoubleBroom
end

/-! ## A quantitative phase obstruction -/

open Matrix
open scoped Matrix
noncomputable section
namespace DoubleBroom

private theorem prod_error (a b c d : ℂ) (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  rw [show a * b - c * d = (a - c) * d + a * (b - d) by ring]
  exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, ha, hd, one_mul, mul_one])

private theorem power_error (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (prod_error _ _ _ _ (by rw [norm_pow, ha, one_pow]) hb).trans ?_
    push_cast
    linarith

theorem resonance {a b : ℝ} (hab : a + b = -1/2) (t : ℝ) :
    (phase t (1-a) * phase t (1-b)) ^ 4 = phase t 2 ^ 5 := by
  unfold phase
  rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  have hc := congrArg Complex.ofReal hab
  push_cast at hc ⊢
  linear_combination (4 * Complex.I * t) * hc

/-- A positive lower bound for the largest phase error. -/
theorem obstruction {a b : ℝ} (hab : a + b = -1/2) (t : ℝ) (w : ℂ) (δ : ℝ)
    (h₀ : ‖phase t (1-1) * 1 - w‖ ≤ δ)
    (h₂ : ‖phase t (1-(-1)) * (-1) - w‖ ≤ δ)
    (ha : ‖phase t (1-a) * 1 - w‖ ≤ δ)
    (hb : ‖phase t (1-b) * 1 - w‖ ≤ δ) : 1 ≤ 13 * δ := by
  simp only [mul_one] at ha hb
  have h : ‖w - 1‖ ≤ δ := by
    rw [norm_sub_rev]
    simpa [phase] using h₀
  have hv : ‖phase t 2 - (-1)‖ ≤ 2 * δ := by
    rw [show phase t 2 - (-1) = -((-phase t 2 - w) + (w - 1)) by ring, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [show (1 - (-1) : ℝ) = 2 by norm_num, mul_neg_one] at h₂
    linarith
  have hp (y : ℂ) (hy : ‖y - w‖ ≤ δ) : ‖y - 1‖ ≤ 2 * δ :=
    (norm_sub_le_norm_sub_add_norm_sub y w 1).trans (by linarith)
  let z := phase t (1-a) * phase t (1-b)
  have hz : ‖z - 1‖ ≤ 4 * δ := by
    have hprod := prod_error (phase t (1-a)) (phase t (1-b)) 1 1
      (norm_phase _ _) (norm_one)
    rw [one_mul] at hprod
    unfold z
    linarith [hp _ ha, hp _ hb]
  have h4 := power_error z 1 (by simp [z, norm_phase]) norm_one 4
  have h5 := power_error (phase t 2) (-1) (norm_phase _ _) (by simp) 5
  have htri := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) (z ^ 4) (-1)
  rw [norm_sub_rev (1 : ℂ) (z ^ 4)] at htri
  have he : z ^ 4 = phase t 2 ^ 5 := resonance hab t
  rw [← he] at h5
  norm_num at h4 h5 htri hv
  linarith

end DoubleBroom
end

/-! ## Exclusion of perfect and pretty good transfer -/

open Matrix
open scoped Matrix
noncomputable section
namespace DoubleBroom

/-- Modulus of the transition amplitude from u to x at time t. -/
def amplitude (m : ℕ) (t : ℝ) : ℝ := ‖walk (lap m) t (x m) (u m)‖

def peak (m : ℕ) : ℝ := sSup (amplitude m '' Set.Ici 0)

theorem probability_bound {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    amplitude m t ^ 2 ≤ 1 - 1 / (2704 * ((m : ℝ) + 1)) := by
  have h₀ := estimate hm (end_modes m).1 t
  have h₂ := estimate hm (end_modes m).2 t
  have ha := estimate hm (root_mode hm (Or.inl rfl)) t
  have hb := estimate hm (root_mode hm (Or.inr rfl)) t
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at h₀ h₂ ha hb
  have he := obstruction (root_sum m) t _ _ h₀ h₂ ha hb
  have hd := d_pos m
  have hn : 0 ≤ (1 - amplitude m t ^ 2) * (16 * d m) := by
    by_contra! h
    unfold radius at he
    unfold amplitude at h
    rw [Real.sqrt_eq_zero_of_nonpos h.le] at he
    norm_num at he
  have hs : radius m t ^ 2 = (1 - amplitude m t ^ 2) * (16 * d m) :=
    Real.sq_sqrt hn
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) he 2
  rw [le_sub_comm, div_le_iff₀ (show 0 < 2704 * ((m : ℝ) + 1) by positivity)]
  change (1 : ℝ) ≤ (1 - amplitude m t ^ 2) * (2704 * d m)
  linarith

theorem amplitude_bound {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    amplitude m t ≤ 1 - 1 / (5408 * ((m : ℝ) + 1)) := by
  have he : 1 / (2704 * ((m : ℝ) + 1)) = 2 * (1 / (5408 * ((m : ℝ) + 1))) := by
    field_simp
    ring
  have h := probability_bound hm t
  rw [he] at h
  nlinarith [sq_nonneg (amplitude m t - 1)]

theorem no_pgst {m : ℕ} (hm : 2 ≤ m) : peak m < 1 := by
  refine lt_of_le_of_lt (csSup_le ?_ ?_)
    (show 1 - 1 / (5408 * ((m : ℝ) + 1)) < 1 from sub_lt_self _ (by positivity))
  · exact ⟨amplitude m 0, 0, Set.left_mem_Ici, rfl⟩
  · rintro _ ⟨t, _, rfl⟩
    exact amplitude_bound hm t

theorem no_pst {m : ℕ} (hm : 2 ≤ m) : ¬ ∃ t : ℝ, amplitude m t = 1 := by
  rintro ⟨t, ht⟩
  have h := amplitude_bound hm t
  rw [ht] at h
  exact (not_lt_of_ge h) (sub_lt_self _ (by positivity))

theorem classification :
    {m : ℕ | 2 ≤ m ∧ sSup (amplitude m '' Set.Ici 0) = 1} = ∅ := by
  ext m
  exact iff_of_false (fun h => (no_pgst h.1).ne h.2) id

end DoubleBroom
end

/-! ## Pairing the modes at a prescribed time -/

open Matrix
open scoped Matrix
noncomputable section
namespace DoubleBroom

open Real

/-- A time at which the degree-dependent high fidelity is achieved. -/
def readTime (m : ℕ) := (3 * d m - 1/2) * π

theorem twice_time (m : ℕ) :
    2 * readTime m = (↑(3 * (m+1) : ℕ) : ℝ) * (2 * π) - π := by
  unfold readTime d
  push_cast
  ring

theorem phase_re (t r : ℝ) : (phase t r).re = Real.cos (t*r) := by
  rw [phase, Complex.exp_re]
  simp [Complex.mul_re, Complex.mul_im]

theorem paired_cos (m : ℕ) (r : ℝ) :
    Real.cos (readTime m * (1 - -r)) = -Real.cos (readTime m * (1 - r)) := by
  rw [show readTime m * (1 - -r) = 2 * readTime m - readTime m * (1-r) by ring,
    twice_time, sub_sub, Real.cos_nat_mul_two_pi_sub, add_comm π, Real.cos_add_pi]

variable {m : ℕ}

def entry (m : ℕ) (i : Vertex m) := (walk (lap m) (readTime m) (x m) i).re

def side (m : ℕ) :=
  (∑ i : Fin m, entry m (.inr (.inr i))) / Real.sqrt (d m)

def middle (m : ℕ) :=
  entry m (.inl 2) * Real.sqrt 2 / Real.sqrt (d m)

theorem eval_mode {p q s r : ℝ} (hs : s^2 = 1) (hp : r * p = 1)
    (hq : m * p + q = d m * r) (hr : (2*r-s)*q = 1) :
    ∑ j, entry m j * profile m s p q j =
      Real.cos (readTime m * (1-r)) * (s * Real.sqrt (d m)) := by
  have h := congrArg Complex.re (congrFun
    (walk_mulVec (readTime m) _ _ (vec_eigen hs hp hq hr)) (x m))
  simp only [mulVec, dotProduct, Complex.re_sum, vec, Pi.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, phase_re] at h
  exact h

/-- Sum the two signed eigenvector identities before solving for the amplitude. -/
theorem paired_mode {p q r : ℝ} (hp : r * p = 1) (hq : m * p + q = d m * r)
    (hr : (2*r-1)*q = 1) :
    entry m (u m) + p * side m + q * middle m = Real.cos (readTime m * (1-r)) := by
  have ha := eval_mode (by norm_num : (1 : ℝ)^2 = 1) hp hq hr
  have hb := eval_mode (by norm_num : (-1 : ℝ)^2 = 1)
    (show (-r) * (-p) = 1 by simpa using hp)
    (show m * (-p) + (-q) = d m * (-r) by linarith)
    (show (2 * (-r) - (-1)) * (-q) = 1 by linarith)
  rw [paired_cos] at hb
  simp [Fintype.sum_sum_type, Fin.sum_univ_four, profile, ← Finset.sum_mul] at ha hb
  have hd := Real.sqrt_pos.2 (d_pos m)
  unfold u side middle
  field_simp
  linear_combination ha / 2 + hb / 2

def leafVal (m : ℕ) (r : ℝ) := d m * (2*r+1) / m
def innerVal (m : ℕ) (r : ℝ) := -d m * (1+r)

theorem paired_root (hm : 2 ≤ m) {r : ℝ} (hr : r = rootA m ∨ r = rootB m) :
    entry m (u m) + leafVal m r * side m + innerVal m r * middle m =
      Real.cos (readTime m * (1-r)) := by
  have he := (root_eq hm hr).1
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hd1 : d m = (m : ℝ) + 1 := rfl
  apply paired_mode
  · unfold leafVal
    field_simp
    linarith
  · unfold leafVal innerVal
    field_simp
    ring
  · unfold innerVal
    linarith

end DoubleBroom
end

/-! ## Elimination of the two auxiliary coordinates -/

open Matrix
open scoped Matrix
noncomputable section
namespace DoubleBroom

open Real
variable {m : ℕ}

def shift (m : ℕ) := 1 + rootB m
def sep (m : ℕ) := rootA m - rootB m
def small (m : ℕ) := 1 - (d m + 1) * shift m
def big (m : ℕ) := (d m + 1) * sep m - small m
def total (m : ℕ) := (2 * d m + 1) * sep m

theorem degree_lower (hm : 2 ≤ m) : 3 ≤ d m := by
  unfold d
  linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]

theorem shift_bounds (hm : 2 ≤ m) :
    0 ≤ shift m ∧ shift m ≤ 1/4 ∧ d m * shift m * (3 - 2 * shift m) = 1 ∧
    1/3 ≤ d m * shift m ∧ d m * shift m ≤ 2/5 := by
  have hd := degree_lower hm
  have hd' := d_pos m
  have hl : 2 ≤ Real.sqrt (9 - 8 / d m) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_sub_comm, div_le_iff₀ hd']
    linarith
  obtain ⟨he, hb, _⟩ := root_eq hm (r := rootB m) (Or.inr rfl)
  have h0 : 0 ≤ shift m := by unfold shift; linarith
  have h1 : shift m ≤ 1/4 := by unfold shift rootB; linarith
  have h2 : d m * shift m * (3 - 2 * shift m) = 1 := by
    unfold shift
    linarith [show d m = (m : ℝ) + 1 from rfl]
  have hn := mul_nonneg hd'.le h0
  refine ⟨h0,h1,h2,?_,?_⟩
  · linarith [mul_nonneg hn h0]
  · linarith [mul_le_mul_of_nonneg_left h1 hn]

theorem sep_lower (hm : 2 ≤ m) : 1 ≤ sep m := by
  have h := (shift_bounds hm).2.1
  unfold shift at h
  unfold sep
  linarith [root_sum m]

theorem weights (hm : 2 ≤ m) : 0 ≤ small m ∧ small m ≤ 2/3 ∧
    0 ≤ big m ∧ big m ≤ total m ∧ 2 * d m ≤ total m := by
  have hd := degree_lower hm
  have hg := sep_lower hm
  obtain ⟨h0,h1,_,h3,h4⟩ := shift_bounds hm
  have hs : 0 ≤ small m := by unfold small; linarith
  have hu : small m ≤ 2/3 := by unfold small; linarith
  refine ⟨hs,hu,?_,?_,?_⟩
  · unfold big
    nlinarith
  · unfold big total
    nlinarith
  · unfold total
    nlinarith

theorem mix (hm : 2 ≤ m) :
    total m * entry m (u m) =
    d m * sep m + small m * cos (readTime m * (1-rootA m)) +
      big m * cos (readTime m * (1-rootB m)) := by
  have h1 := paired_mode (m := m) (by norm_num : (1:ℝ)*1=1)
    (by simp [d] : (m:ℝ)*1+1=d m * 1) (by norm_num : (2*(1:ℝ)-1)*1=1)
  simp only [sub_self, mul_zero, Real.cos_zero, one_mul] at h1
  have ha := paired_root hm (r := rootA m) (Or.inl rfl)
  have hb := paired_root hm (r := rootB m) (Or.inr rfl)
  have hsum : d m * sep m + small m + big m = total m := by
    unfold total big; ring
  have hq : d m * sep m + small m * innerVal m (rootA m) +
      big m * innerVal m (rootB m) = 0 := by
    unfold big small shift innerVal sep
    ring
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl (r : ℝ) : (m:ℝ) * leafVal m r + 2 * innerVal m r = -d m := by
    unfold leafVal innerVal
    field_simp
    ring
  have hp : d m * sep m + small m * leafVal m (rootA m) +
      big m * leafVal m (rootB m) = 0 := by
    apply mul_left_cancel₀ hm0.ne'
    have hd : (m:ℝ) = d m - 1 := by unfold d; ring
    have hb' : big m + small m = (d m + 1) * sep m := by unfold big; ring
    linear_combination small m * hl (rootA m) + big m * hl (rootB m) - 2 * hq +
      d m * sep m * hd - d m * hb'
  linear_combination (d m * sep m) * h1 + small m * ha + big m * hb -
    side m * hp - middle m * hq - entry m (u m) * hsum

end DoubleBroom
end

/-! ## A matching bound in order -/

open Matrix
open scoped Matrix
noncomputable section
namespace DoubleBroom

open Real
variable {m : ℕ}

private theorem cosine_loss {D y : ℝ} (hD : 3 ≤ D) (hy : 0 ≤ y)
    (h : D * y ≤ 1/2) : D * (1 - cos y) ≤ 1/3 := by
  have hy' : y ≤ 1 := by linarith only [hy, h, mul_le_mul_of_nonneg_right hD hy]
  have hh : D * y * y ≤ 1/2 * 1 := mul_le_mul h hy' hy (by norm_num)
  have hc : 1 - y ^ 2 / 2 ≤ cos y := Real.one_sub_sq_div_two_le_cos
  linarith only [hh, mul_le_mul_of_nonneg_left hc (show 0 ≤ D by linarith)]

theorem tuned_phase (hm : 2 ≤ m) :
    d m * (1 - cos (readTime m * (1-rootB m))) ≤ 1/3 := by
  let e := readTime m * shift m - π
  obtain ⟨h0,h1,h2,h3,h4⟩ := shift_bounds hm
  have hd := degree_lower hm
  have he : e = π * shift m * (2 * (d m * shift m) - 1/2) := by
    unfold e readTime
    linear_combination π * h2
  have he0 : 0 ≤ e := by
    rw [he]
    exact mul_nonneg (mul_nonneg pi_pos.le h0) (by linarith)
  have he1 : d m * e ≤ 1/2 := by
    rw [he, show d m * (π * shift m * (2 * (d m * shift m) - 1/2)) =
      π * (d m * shift m) * (2 * (d m * shift m) - 1/2) by ring]
    have h5 := mul_le_mul pi_le_four h4 (by linarith : 0 ≤ d m * shift m) (by norm_num)
    have h6 := mul_le_mul h5 (by linarith : 2 * (d m * shift m) - 1/2 ≤ 3/10)
      (by linarith) (by norm_num)
    linarith
  have hc : cos (readTime m * (1-rootB m)) = cos e := by
    have h : readTime m * (1-rootB m) = (↑(3 * (m+1) : ℕ) : ℝ) * (2*π) - (e + 2*π) := by
      unfold e shift
      linarith [twice_time m]
    rw [h, Real.cos_nat_mul_two_pi_sub, Real.cos_add_two_pi]
  rw [hc]
  exact cosine_loss hd he0 he1

theorem readout_bound {m : ℕ} (hm : 2 ≤ m) :
    1 - 1 / ((m:ℝ)+1) ≤ amplitude m (readTime m) := by
  obtain ⟨hs,hu,hb,hv,ht⟩ := weights hm
  have hd := d_pos m
  have h₁ : d m * small m * (1 - cos (readTime m * (1-rootA m))) ≤ 2/3 * total m := by
    have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (readTime m * (1-rootA m)))
      (mul_nonneg hd.le hs)
    linarith [mul_le_mul_of_nonneg_left hu hd.le]
  have h₂ := mul_le_mul_of_nonneg_left (tuned_phase hm) hb
  have h₃ : d m * sep m + small m + big m = total m := by unfold big total; ring
  have h₄ : total m * (d m * (1 - entry m (u m))) ≤ total m := by
    linarith [congrArg (fun z => d m * z) (mix hm), congrArg (fun z => d m * z) h₃]
  have h₅ := le_of_mul_le_mul_left (show total m * (d m * (1 - entry m (u m))) ≤ total m * 1
    by simpa using h₄) (by linarith : 0 < total m)
  apply le_trans _ (show entry m (u m) ≤ amplitude m (readTime m) from Complex.re_le_norm _)
  change 1 - 1 / d m ≤ _
  rw [sub_le_comm, le_div_iff₀ hd]
  linarith

/-- The peak amplitude has a deficit of order 1 / (m+1). -/
theorem two_sided {m : ℕ} (hm : 2 ≤ m) :
    1 / (5408 * ((m:ℝ)+1)) ≤ 1 - peak m ∧ 1 - peak m ≤ 1 / ((m:ℝ)+1) := by
  have hu : ∀ y ∈ amplitude m '' Set.Ici 0, y ≤ 1 - 1 / (5408 * ((m:ℝ)+1)) := by
    rintro _ ⟨t,_,rfl⟩
    exact amplitude_bound hm t
  have ht : readTime m ∈ Set.Ici 0 := by
    exact mul_nonneg (by linarith [degree_lower hm] : 0 ≤ 3 * d m - 1/2) pi_pos.le
  have hmem : amplitude m (readTime m) ∈ amplitude m '' Set.Ici 0 := ⟨_,ht,rfl⟩
  constructor
  · rw [le_sub_comm]
    exact csSup_le ⟨_,hmem⟩ hu
  · rw [sub_le_comm]
    exact le_trans (readout_bound hm) (le_csSup ⟨_,hu⟩ hmem)

end DoubleBroom
end

