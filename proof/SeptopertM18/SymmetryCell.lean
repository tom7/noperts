module

public import SeptopertM18.CellPrune

@[expose] public section

/-!
# The cell of relative rotations for any finite list of symmetries

A symmetry of a solid is `g = Q` (a rotation) or `g = -Q` (`Q` a rotation). `Symmetries` is a finite group of symmetries, given by the rational matrices
`Q` and a flag for the sign. If the inner copy is turned by `g`, its shadow stays the same. For `g = Q` the relative rotation `R` becomes `R Q`, and for
`g = -Q` it becomes `H_u R Q`, where `H_u` is the half turn about the view `u` (`cand`).

So `R` can be replaced by the candidate of largest trace (`exists_cell`), and it is enough to look at the cell (`InCell`): no candidate has a larger trace
than `R`. `PruneValid` is a check that no pose of a box, with a view in a given triangle, lies in the cell. For the six symmetries of a triangular pyramid
this is `SeptopertM18/Cell.lean` and `SeptopertM18/CellPrune.lean` (`inCell_c3v_iff`).
-/

namespace Noperts.Pipeline.GroupFar

open scoped Matrix
open Noperts.Checker Noperts.Atlas
open CayleyAtlas SeptopertM18 SeptopertM18.MirrorPrune

/-- A finite group of symmetries `Q` (`flip = false`) and `-Q` (`flip = true`), where the matrices `Q` are rotations. -/
structure Symmetries where
  n : ℕ
  pos : 0 < n
  mat : Fin n → Fin 3 → Fin 3 → ℚ
  flip : Fin n → Bool
  orth : ∀ a i j, ∑ k, mat a i k * mat a j k = if i = j then 1 else 0
  det : ∀ a, mat a 0 0 * (mat a 1 1 * mat a 2 2 - mat a 1 2 * mat a 2 1) - mat a 0 1 * (mat a 1 0 * mat a 2 2 - mat a 1 2 * mat a 2 0) +
    mat a 0 2 * (mat a 1 0 * mat a 2 1 - mat a 1 1 * mat a 2 0) = 1
  mul : ∀ a b, ∃ c, flip c = (flip a ^^ flip b) ∧ ∀ i j, mat c i j = ∑ k, mat a i k * mat b k j
  inv : ∀ a, ∃ b, flip b = flip a ∧ ∀ i j, mat b i j = mat a j i

variable (G : Symmetries)

namespace Symmetries

/-- The rotation `Q`. -/
noncomputable def rot (a : Fin G.n) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (G.mat a i j : ℝ)

/-- The symmetry, `Q` or `-Q`. -/
noncomputable def sym (a : Fin G.n) : Matrix (Fin 3) (Fin 3) ℝ := if G.flip a then -G.rot a else G.rot a

theorem rot_mul_transpose (a : Fin G.n) : G.rot a * (G.rot a)ᵀ = 1 := by
  ext i j
  have h := congrArg (fun q : ℚ => (q : ℝ)) (G.orth a i j)
  simp only [Fin.sum_univ_three] at h
  push_cast at h
  simp only [rot, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [h]
  split_ifs <;> simp

theorem rot_det (a : Fin G.n) : (G.rot a).det = 1 := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (G.det a)
  push_cast at h
  rw [Matrix.det_fin_three]
  simp only [rot, Matrix.of_apply]
  linarith

theorem rot_mem (a : Fin G.n) : G.rot a ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 (G.rot_mul_transpose a), G.rot_det a⟩

/-- The rotation `Q` as an element of the group of rotations. -/
noncomputable def so3 (a : Fin G.n) : SO3 := ⟨G.rot a, G.rot_mem a⟩

theorem exists_mul (a b : Fin G.n) : ∃ c, G.flip c = (G.flip a ^^ G.flip b) ∧ G.rot a * G.rot b = G.rot c := by
  obtain ⟨c, h1, h2⟩ := G.mul a b
  refine ⟨c, h1, ?_⟩
  ext i j
  have h := congrArg (fun q : ℚ => (q : ℝ)) (h2 i j)
  simp only [Fin.sum_univ_three] at h
  push_cast at h
  simp only [rot, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply]
  exact h.symm

theorem exists_inv (a : Fin G.n) : ∃ b, G.flip b = G.flip a ∧ G.rot a * G.rot b = 1 := by
  obtain ⟨b, h1, h2⟩ := G.inv a
  refine ⟨b, h1, ?_⟩
  have : G.rot b = (G.rot a)ᵀ := by
    ext i j
    simp only [rot, Matrix.transpose_apply, Matrix.of_apply, h2]
  rw [this, G.rot_mul_transpose]

end Symmetries

/-! ### The cell -/

/-- The relative rotation after the inner copy is turned by the symmetry `a`. -/
noncomputable def cand (u : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin G.n) : Matrix (Fin 3) (Fin 3) ℝ :=
  if G.flip a then halfTurnMat u * R * G.rot a else R * G.rot a

/-- The cell at the view `u`: no candidate has a larger trace. -/
def InCell (u : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop := ∀ a, (cand G u R a).trace ≤ R.trace

theorem cand_cand {u : Fin 3 → ℝ} (hu : ∑ k, u k ^ 2 ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin G.n) :
    ∃ c, cand G u (cand G u R a) b = cand G u R c := by
  obtain ⟨c, h1, h2⟩ := G.exists_mul a b
  have hH := halfTurnMat_mul_self u hu
  refine ⟨c, ?_⟩
  unfold cand
  rw [h1, ← h2]
  cases G.flip a <;> cases G.flip b <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.xor_false, Bool.xor_true, Bool.not_false,
    Bool.not_true, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (halfTurnMat u) (halfTurnMat u), hH, Matrix.one_mul]

/-- One of the candidates lies in the cell. -/
theorem exists_cell {u : Fin 3 → ℝ} (hu : ∑ k, u k ^ 2 ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ) : ∃ a, InCell G u (cand G u R a) := by
  have : Nonempty (Fin G.n) := ⟨⟨0, G.pos⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => (cand G u R a).trace
  refine ⟨a, fun b => ?_⟩
  obtain ⟨c, hc⟩ := cand_cand G hu R a b
  rw [hc]
  exact ha c

variable {G}

/-- The cell depends only on the line of the view. -/
theorem InCell.of_smul {u : Fin 3 → ℝ} {κ : ℝ} (hκ : κ ≠ 0) {R : Matrix (Fin 3) (Fin 3) ℝ} (h : InCell G (κ • u) R) : InCell G u R := by
  intro a
  have := h a
  unfold cand at this ⊢
  rwa [halfTurnMat_smul κ hκ] at this

/-! ### The prunes -/

/-- `Σ (Q_ji − δ_ij) Num_ij`: the difference `tr (R Q) - tr R`, times the Cayley denominator. -/
def turnQuadratic (chart : ChartIndex) (Q : Fin 3 → Fin 3 → ℚ) : RatQuadratic3 :=
  AtlasQuadratic.sum3Q fun i => AtlasQuadratic.sum3Q fun j =>
    RatQuadratic3.scale (Q j i - if i = j then 1 else 0) (AtlasQuadratic.numeratorQuadratic chart i j)

/-- The coefficient of `Num_ik` in `tieQuadratic`. -/
def tieCoeff (tri : Triangle) (Q : Fin 3 → Fin 3 → ℚ) (c d i k : Fin 3) : ℚ :=
  tri c i * (∑ j, Q k j * tri d j) + tri d i * (∑ j, Q k j * tri c j) - dotQ (tri c) (tri d) * (Q k i + if i = k then 1 else 0)

/-- A coefficient of `(tr (H_u R Q) - tr R) |u|²`, times the Cayley denominator, as a quadratic form in the weights of the view `u` in the triangle. -/
def tieQuadratic (chart : ChartIndex) (tri : Triangle) (Q : Fin 3 → Fin 3 → ℚ) (c d : Fin 3) : RatQuadratic3 :=
  AtlasQuadratic.sum3Q fun i => AtlasQuadratic.sum3Q fun k =>
    RatQuadratic3.scale (tieCoeff tri Q c d i k) (AtlasQuadratic.numeratorQuadratic chart i k)

theorem eval_turnQuadratic (chart : ChartIndex) (Q : Fin 3 → Fin 3 → ℚ) (x y z : ℝ) :
    (turnQuadratic chart Q).evalReal x y z = cayleyDenom x y z *
      (((chartMatrix chart * cayleyMatrix x y z) * Matrix.of fun i j => (Q i j : ℝ)).trace - (chartMatrix chart * cayleyMatrix x y z).trace) := by
  simp only [turnQuadratic, AtlasQuadratic.sum3Q, RatQuadratic3.evalReal_add, RatQuadratic3.evalReal_scale, eval_numerator_eq, Matrix.trace,
    Matrix.diag]
  generalize chartMatrix chart * cayleyMatrix x y z = M
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply]
  push_cast
  simp
  ring

theorem eval_tieQuadratic (chart : ChartIndex) (tri : Triangle) (Q : Fin 3 → Fin 3 → ℚ) (c d : Fin 3) (x y z : ℝ) :
    (tieQuadratic chart tri Q c d).evalReal x y z =
      ∑ i, ∑ k, ((tri c i : ℝ) * (∑ j, (Q k j : ℝ) * (tri d j : ℝ)) + (tri d i : ℝ) * (∑ j, (Q k j : ℝ) * (tri c j : ℝ)) -
        (∑ m, (tri c m : ℝ) * (tri d m : ℝ)) * ((Q k i : ℝ) + if i = k then 1 else 0)) *
          (cayleyDenom x y z * (chartMatrix chart * cayleyMatrix x y z) i k) := by
  simp only [tieQuadratic, AtlasQuadratic.sum3Q, RatQuadratic3.evalReal_add, RatQuadratic3.evalReal_scale, eval_numerator_eq]
  simp only [tieCoeff, dotQ, Fin.sum_univ_three]
  push_cast
  rfl

theorem tieQuadratic_symm (chart : ChartIndex) (tri : Triangle) (Q : Fin 3 → Fin 3 → ℚ) (c d : Fin 3) (x y z : ℝ) :
    (tieQuadratic chart tri Q c d).evalReal x y z = (tieQuadratic chart tri Q d c).evalReal x y z := by
  rw [eval_tieQuadratic, eval_tieQuadratic, show (∑ m, (tri c m : ℝ) * (tri d m : ℝ)) = ∑ m, (tri d m : ℝ) * (tri c m : ℝ) from
    Finset.sum_congr rfl fun m _ => mul_comm _ _]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- If the form is positive, `H_u R Q` has a larger trace than `R`. -/
theorem trace_lt_of_pos (u : Fin 3 → ℝ) (R Q : Matrix (Fin 3) (Fin 3) ℝ)
    (h : 0 < 2 * ∑ i, ∑ k, ∑ j, u i * R i k * Q k j * u j - (∑ m, u m ^ 2) * (∑ i, ∑ k, R i k * Q k i + ∑ i, R i i)) :
    R.trace < (halfTurnMat u * R * Q).trace := by
  have hnorm : 0 < ∑ m, u m ^ 2 := by
    rcases (Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => sq_nonneg (u m)).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have hz : ∀ m, u m = 0 := fun m => pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun m _ => sq_nonneg (u m))).mp h0.symm m (Finset.mem_univ _))
      simp [hz] at h
  have h1 : ∑ i, ∑ j, u i * (R * Q) i j * u j = ∑ i, ∑ k, ∑ j, u i * R i k * Q k j * u j := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h2 : (R * Q).trace = ∑ i, ∑ k, R i k * Q k i := by simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h3 : R.trace = ∑ i, R i i := by simp [Matrix.trace]
  rw [Matrix.mul_assoc, trace_halfTurn_mul, h1, h2, h3, lt_sub_iff_add_lt, lt_div_iff₀ hnorm]
  linarith

variable (G)

/-- The check that no pose of the box lies in the cell, because the candidate `a` has a larger trace. For `flip = true` the view matters, and there must be a
triangle. -/
def PruneValid (chart : ChartIndex) (interval : AtlasInterval ℚ) (tri : Option Triangle) (a : ℕ) : Prop :=
  if h : a < G.n then
    if G.flip ⟨a, h⟩ then
      match tri with
      | none => False
      | some T => ∀ cd ∈ pairs, 0 < quadLower interval (tieQuadratic chart T (G.mat ⟨a, h⟩) cd.1 cd.2)
    else 0 < quadLower interval (turnQuadratic chart (G.mat ⟨a, h⟩))
  else False

@[reducible] instance (chart : ChartIndex) (interval : AtlasInterval ℚ) (tri : Option Triangle) (a : ℕ) :
    Decidable (PruneValid G chart interval tri a) := by
  unfold PruneValid
  cases tri <;> infer_instance

variable {G}

theorem PruneValid.not_inCell {chart : ChartIndex} {interval : AtlasInterval ℚ} {tri : Option Triangle} {a : ℕ} (h : PruneValid G chart interval tri a)
    {p : AtlasPose ℝ} (hp : p ∈ interval.toReal) {u : Fin 3 → ℝ}
    (hu : ∀ T ∈ tri, ∃ w : Fin 3 → ℝ, (∀ c, 0 ≤ w c) ∧ 0 < ∑ c, w c ∧ InCell G (viewOf T w) (chartMatrix chart * cayleyMatrix p.x p.y p.z))
    (hcell : InCell G u (chartMatrix chart * cayleyMatrix p.x p.y p.z)) : False := by
  have hD := cayleyDenom_pos p.x p.y p.z
  unfold PruneValid at h
  split_ifs at h with ha hf
  · cases tri with
    | none => exact h
    | some T =>
      obtain ⟨w, hw, hpos, hc⟩ := hu T rfl
      have hle : ∀ cd ∈ pairs, 0 < (tieQuadratic chart T (G.mat ⟨a, ha⟩) cd.1 cd.2).evalReal p.x p.y p.z := fun cd hcd =>
        lt_of_lt_of_le (by exact_mod_cast h cd hcd) (quadLower_le_eval interval _ hp)
      have hB : ∀ c d : Fin 3, 0 < (tieQuadratic chart T (G.mat ⟨a, ha⟩) c d).evalReal p.x p.y p.z := by
        intro c d
        rcases pairs_cover c d with h1 | h1
        · exact hle (c, d) h1
        · rw [tieQuadratic_symm]; exact hle (d, c) h1
      have hsum := quad_pos _ hB w hw hpos
      have hid := bernstein_identity (chartMatrix chart * cayleyMatrix p.x p.y p.z) (G.rot ⟨a, ha⟩) (fun c i => (T c i : ℝ)) w
        (cayleyDenom p.x p.y p.z)
      simp only [eval_tieQuadratic] at hsum
      have h2 : 0 < cayleyDenom p.x p.y p.z * (2 * ∑ i, ∑ k, ∑ j, viewOf T w i * (chartMatrix chart * cayleyMatrix p.x p.y p.z) i k *
          G.rot ⟨a, ha⟩ k j * viewOf T w j - (∑ m, viewOf T w m ^ 2) *
          (∑ i, ∑ k, (chartMatrix chart * cayleyMatrix p.x p.y p.z) i k * G.rot ⟨a, ha⟩ k i +
            ∑ i, (chartMatrix chart * cayleyMatrix p.x p.y p.z) i i)) := lt_of_lt_of_eq hsum hid
      have h3 := trace_lt_of_pos _ _ _ ((mul_pos_iff_of_pos_left hD).1 h2)
      have h4 := hc ⟨a, ha⟩
      rw [cand, ite_eq_left hf] at h4
      exact absurd h4 (not_le.2 h3)
  · have h1 : (0 : ℝ) < (turnQuadratic chart (G.mat ⟨a, ha⟩)).evalReal p.x p.y p.z :=
      lt_of_lt_of_le (by exact_mod_cast h) (quadLower_le_eval interval _ hp)
    rw [eval_turnQuadratic] at h1
    have h2 := (mul_pos_iff_of_pos_left hD).1 h1
    have h4 := hcell ⟨a, ha⟩
    rw [cand, ite_eq_right (by simpa using hf)] at h4
    exact absurd h4 (not_le.2 (sub_pos.1 h2))

/-! ### The symmetries of a triangular pyramid -/

/-- The three rotations and the three mirrors that permute the coordinates. -/
def c3v : Symmetries where
  n := 6
  pos := by decide
  mat := ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]],
    mirrorQQ 0, mirrorQQ 1, mirrorQQ 2]
  flip := ![false, false, false, true, true, true]
  orth := by decide +kernel
  det := by decide +kernel
  mul := by decide +kernel
  inv := by decide +kernel

/-- For these six symmetries the cell is the one of `SeptopertM18/Cell.lean`. -/
theorem inCell_c3v_iff (u : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : InCell c3v u R ↔ InC3vCell u R := by
  have r0 : c3v.rot (0 : Fin 6) = c3Mat 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Symmetries.rot, c3v, c3Mat]
  have r1 : c3v.rot (1 : Fin 6) = c3Mat 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Symmetries.rot, c3v, c3Mat]
  have r2 : c3v.rot (2 : Fin 6) = c3Mat 2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Symmetries.rot, c3v, c3Mat]
  have r3 : c3v.rot (3 : Fin 6) = mirrorQMat 0 := by ext i j; exact mirrorQQ_cast 0 i j
  have r4 : c3v.rot (4 : Fin 6) = mirrorQMat 1 := by ext i j; exact mirrorQQ_cast 1 i j
  have r5 : c3v.rot (5 : Fin 6) = mirrorQMat 2 := by ext i j; exact mirrorQQ_cast 2 i j
  have e0 : cand c3v u R (0 : Fin 6) = R * c3Mat 0 := by rw [← r0]; rfl
  have e1 : cand c3v u R (1 : Fin 6) = R * c3Mat 1 := by rw [← r1]; rfl
  have e2 : cand c3v u R (2 : Fin 6) = R * c3Mat 2 := by rw [← r2]; rfl
  have e3 : cand c3v u R (3 : Fin 6) = halfTurnMat u * R * mirrorQMat 0 := by rw [← r3]; rfl
  have e4 : cand c3v u R (4 : Fin 6) = halfTurnMat u * R * mirrorQMat 1 := by rw [← r4]; rfl
  have e5 : cand c3v u R (5 : Fin 6) = halfTurnMat u * R * mirrorQMat 2 := by rw [← r5]; rfl
  constructor
  · intro h
    refine ⟨fun k => ?_, fun i => ?_⟩
    · fin_cases k
      exacts [e0 ▸ h (0 : Fin 6), e1 ▸ h (1 : Fin 6), e2 ▸ h (2 : Fin 6)]
    · fin_cases i
      exacts [e3 ▸ h (3 : Fin 6), e4 ▸ h (4 : Fin 6), e5 ▸ h (5 : Fin 6)]
  · rintro ⟨h1, h2⟩ (a : Fin 6)
    fin_cases a
    exacts [e0 ▸ h1 0, e1 ▸ h1 1, e2 ▸ h1 2, e3 ▸ h2 0, e4 ▸ h2 1, e5 ▸ h2 2]

end Noperts.Pipeline.GroupFar
