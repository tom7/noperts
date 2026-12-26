module

public import CompactDeltoidalHexecontahedron.Frame

@[expose] public section

/-!
# Integers with the golden ratio, and symmetries of the deltoidal hexecontahedron

`Gold` has the numbers `a + b φ`, for checks in the kernel. `Move` is a matrix over them with a proof that half of it is a symmetry of the solid. It moves a pose to an equivalent one.
-/

namespace CompactDeltoidalHexecontahedron

open Compact Compact.Field
open scoped Matrix

local notation "φ" => Compact.golden

/-- The number `a + b φ`. -/
structure Gold where
  (a b : ℤ)
deriving DecidableEq

namespace Gold
instance : Add Gold := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub Gold := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul Gold := ⟨fun x y => ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : Coe ℤ Gold := ⟨fun k => ⟨k, 0⟩⟩

/-- The real number. -/
noncomputable def val (x : Gold) : ℝ := x.a + x.b * φ

@[simp] theorem val_add (x y : Gold) : (x + y).val = x.val + y.val := by
  show ((x.a + y.a : ℤ) : ℝ) + (x.b + y.b : ℤ) * φ = _
  simp only [val]; push_cast; ring
@[simp] theorem val_sub (x y : Gold) : (x - y).val = x.val - y.val := by
  show ((x.a - y.a : ℤ) : ℝ) + (x.b - y.b : ℤ) * φ = _
  simp only [val]; push_cast; ring
@[simp] theorem val_mul (x y : Gold) : (x * y).val = x.val * y.val := by
  show ((x.a * y.a + x.b * y.b : ℤ) : ℝ) + (x.a * y.b + x.b * y.a + x.b * y.b : ℤ) * φ = _
  simp only [val]; push_cast; linear_combination (-(x.b : ℝ) * y.b) * golden_sq
theorem val_mk (a b : ℤ) : (⟨a, b⟩ : Gold).val = a + b * φ := rfl
@[simp] theorem val_int (k : ℤ) : (k : Gold).val = k := by simp [val]

/-- `0 ≤ a + b φ`, with two bounds for `φ`. -/
def nonneg (x : Gold) : Bool := decide (0 ≤ 610 * x.a + 987 * x.b) && decide (0 ≤ 987 * x.a + 1597 * x.b)

theorem val_nonneg {x : Gold} (h : x.nonneg = true) : 0 ≤ x.val := by
  simp only [nonneg, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (0 : ℝ) ≤ 610 * x.a + 987 * x.b := by exact_mod_cast h.1
  have h2 : (0 : ℝ) ≤ 987 * x.a + 1597 * x.b := by exact_mod_cast h.2
  have s := golden_sq
  have p := golden_pos
  have l : 0 ≤ 610 * φ - 987 := by nlinarith
  have u : 0 ≤ 1597 - 987 * φ := by nlinarith
  have := add_nonneg (mul_nonneg u h1) (mul_nonneg l h2)
  unfold val; linarith

/-- `0 < a + b φ` -/
def pos (x : Gold) : Bool := decide (0 < 610 * x.a + 987 * x.b) && decide (0 < 987 * x.a + 1597 * x.b)

theorem val_pos {x : Gold} (h : x.pos = true) : 0 < x.val := by
  simp only [pos, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (0 : ℝ) < 610 * x.a + 987 * x.b := by exact_mod_cast h.1
  have h2 : (0 : ℝ) < 987 * x.a + 1597 * x.b := by exact_mod_cast h.2
  have s := golden_sq
  have p := golden_pos
  have l : 0 < 610 * φ - 987 := by nlinarith
  have u : 0 < 1597 - 987 * φ := by nlinarith
  have := add_pos (mul_pos u h1) (mul_pos l h2)
  unfold val; linarith
end Gold

/-- A vector. -/
abbrev Vec := Gold × Gold × Gold

noncomputable def Vec.val (v : Vec) : Fin 3 → ℝ := ![v.1.val, v.2.1.val, v.2.2.val]

/-- The inner product, for `Gold` and for real numbers. -/
def dot {α : Type*} [Add α] [Mul α] (v : α × α × α) (x y z : α) : α := v.1 * x + v.2.1 * y + v.2.2 * z

/-- The integer combination of the rows with the coordinates of `v`. -/
def app (m : Vec × Vec × Vec) (v : Vec) : Vec := (dot m.1 v.1 v.2.1 v.2.2, dot m.2.1 v.1 v.2.1 v.2.2, dot m.2.2 v.1 v.2.1 v.2.2)

def ofPt (p : Field.Pt) : Vec := (⟨p.1.1, p.1.2.1⟩, ⟨p.2.1.1, p.2.1.2.1⟩, ⟨p.2.2.1, p.2.2.2.1⟩)

/-- The point has no `φ²`. -/
def Short (p : Field.Pt) : Prop := p.1.2.2 = 0 ∧ p.2.1.2.2 = 0 ∧ p.2.2.2.2 = 0
instance : DecidablePred Short := fun p => by unfold Short; infer_instance

theorem val_ofPt {p : Field.Pt} (h : Short p) : (ofPt p).val = Pt.val φ p := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [Vec.val, ofPt, Pt.val, Elt.val, Gold.val, h1, h2, h3]

theorem points_short : ∀ p ∈ points, Short p := by decide +kernel

/-! ### Symmetries -/

/-- A matrix that is twice a symmetry of the solid; `e` is the determinant of the symmetry. -/
structure Move where
  m : Vec × Vec × Vec
  e : ℤ
  unit : e * e = 1
  orth : dot m.1 m.1.1 m.1.2.1 m.1.2.2 = (4 : ℤ) ∧ dot m.2.1 m.2.1.1 m.2.1.2.1 m.2.1.2.2 = (4 : ℤ) ∧ dot m.2.2 m.2.2.1 m.2.2.2.1 m.2.2.2.2 = (4 : ℤ) ∧
    dot m.1 m.2.1.1 m.2.1.2.1 m.2.1.2.2 = (0 : ℤ) ∧ dot m.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2 = (0 : ℤ) ∧ dot m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2 = (0 : ℤ) := by decide +kernel
  det : dot m.1 (m.2.1.2.1 * m.2.2.2.2 - m.2.1.2.2 * m.2.2.2.1) (m.2.1.2.2 * m.2.2.1 - m.2.1.1 * m.2.2.2.2) (m.2.1.1 * m.2.2.2.1 - m.2.1.2.1 * m.2.2.1) = ((8 * e : ℤ) : Gold) := by
    decide +kernel
  maps : (∀ p ∈ points, ∃ p' ∈ points, app m (ofPt p) = app ((⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩)) (ofPt p')) ∧
    ∀ p' ∈ points, ∃ p ∈ points, app m (ofPt p) = app ((⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩)) (ofPt p') := by decide +kernel

namespace Move
variable (g : Move)

/-- The symmetry. -/
noncomputable def mat : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • Matrix.of ![g.m.1.val, g.m.2.1.val, g.m.2.2.val]

theorem mat_mulVec (x : Fin 3 → ℝ) : g.mat *ᵥ x = (1 / 2 : ℝ) • ![g.m.1.val ⬝ᵥ x, g.m.2.1.val ⬝ᵥ x, g.m.2.2.val ⬝ᵥ x] := by
  rw [mat, Matrix.smul_mulVec]; congr 1; funext i; fin_cases i <;> rfl

theorem val_app (m : Vec × Vec × Vec) (v : Vec) : (app m v).val = ![m.1.val ⬝ᵥ v.val, m.2.1.val ⬝ᵥ v.val, m.2.2.val ⬝ᵥ v.val] := by
  funext i; fin_cases i <;> simp [app, Vec.val, dot, dotProduct, Fin.sum_univ_three]

theorem mat_orth : g.mat * g.matᵀ = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := g.orth
  replace h1 := congrArg Gold.val h1; replace h2 := congrArg Gold.val h2; replace h3 := congrArg Gold.val h3
  replace h4 := congrArg Gold.val h4; replace h5 := congrArg Gold.val h5; replace h6 := congrArg Gold.val h6
  simp only [dot, Gold.val_add, Gold.val_mul, Gold.val_int] at h1 h2 h3 h4 h5 h6
  push_cast at h1 h2 h3 h4 h5 h6
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_three, Vec.val] <;> linarith

theorem mat_det : g.mat.det = g.e := by
  have h := congrArg Gold.val g.det
  simp only [dot, Gold.val_add, Gold.val_sub, Gold.val_mul, Gold.val_int] at h
  push_cast at h
  rw [Matrix.det_fin_three]
  simp [mat, Vec.val]
  linarith

theorem mat_verts : (∀ i', ∃ i, g.mat *ᵥ vert i = vert i') ∧ ∀ i, ∃ i', vert i' = g.mat *ᵥ vert i := by
  have key : ∀ {p p' : Field.Pt}, p ∈ points → p' ∈ points →
      app g.m (ofPt p) = app ((⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩)) (ofPt p') → g.mat *ᵥ Pt.val φ p = Pt.val φ p' := fun {p p'} hp hp' h => by
    have h := congrArg Vec.val h
    rw [val_app, val_app] at h
    rw [mat_mulVec, ← val_ofPt (points_short p hp), h, ← val_ofPt (points_short p' hp')]
    funext i; fin_cases i <;> simp [Vec.val, Gold.val, dotProduct, Fin.sum_univ_three]
  have get : ∀ {p : Field.Pt}, p ∈ points → ∃ i, vert i = Pt.val φ p := fun hp => by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hp
    exact ⟨j, congrArg (Pt.val φ) hj⟩
  refine ⟨fun i' => ?_, fun i => ?_⟩
  · have hi : points[i'] ∈ points := List.getElem_mem _
    obtain ⟨p, hp, h⟩ := g.maps.2 _ hi
    obtain ⟨i, e⟩ := get hp
    exact ⟨i, by rw [e]; exact key hp hi h⟩
  · have hi : points[i] ∈ points := List.getElem_mem _
    obtain ⟨p, hp, h⟩ := g.maps.1 _ hi
    obtain ⟨i', e⟩ := get hp
    exact ⟨i', by rw [e]; exact (key hi hp h).symm⟩

theorem cross_mulVec {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g * gᵀ = 1) (u x : Fin 3 → ℝ) : (g *ᵥ u) ⨯₃ (g *ᵥ x) = g.det • g *ᵥ (u ⨯₃ x) := by
  have h2 : g.adjugateᵀ = g.det • g := by
    have : g.adjugate = g.det • gᵀ := by
      calc g.adjugate = g.adjugate * (g * gᵀ) := by rw [hg, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [this, Matrix.transpose_smul, Matrix.transpose_transpose]
  rw [← Matrix.smul_mulVec, ← h2, Matrix.adjugate_fin_three]
  funext i
  fin_cases i <;> simp [crossProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Equivalent poses.** A symmetry moves the view and the axis of the rotation. A reflection also changes the sense of the rotation. -/
theorem passage {n u : Fin 3 → ℝ} {q : ℝ} (h : Passage vert n q u) : Passage vert (g.mat *ᵥ n) q ((g.e : ℝ) • g.mat *ᵥ u) := by
  have hg := g.mat_orth
  have hg' := mul_eq_one_comm.mp hg
  have ee : (g.e : ℝ) * g.e = 1 := by exact_mod_cast g.unit
  have hdot : ∀ x y : Fin 3 → ℝ, (g.mat *ᵥ x) ⬝ᵥ (g.mat *ᵥ y) = x ⬝ᵥ y := fun x y => by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hg', Matrix.vecMul_one]
  have hdot' : ∀ d x : Fin 3 → ℝ, d ⬝ᵥ (g.mat *ᵥ x) = (g.matᵀ *ᵥ d) ⬝ᵥ x := fun d x => by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hq : qsq q ((g.e : ℝ) • g.mat *ᵥ u) = qsq q u := by
    rw [qsq, qsq, smul_dotProduct, dotProduct_smul, hdot, smul_smul, ee, one_smul]
  have ht : ∀ x, turn q ((g.e : ℝ) • g.mat *ᵥ u) (g.mat *ᵥ x) = g.mat *ᵥ turn q u x := fun x => by
    have hc : ((g.e : ℝ) • g.mat *ᵥ u) ⨯₃ (g.mat *ᵥ x) = g.mat *ᵥ (u ⨯₃ x) := by
      rw [map_smul, LinearMap.smul_apply, cross_mulVec hg, mat_det, smul_smul, ee, one_smul]
    simp only [turn, hc, smul_dotProduct, dotProduct_smul, hdot, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    congr 2
    · rw [← mul_assoc, ee, one_mul]
    · rw [smul_smul]; congr 1; linear_combination (2 * (u ⬝ᵥ x)) * ee
  obtain ⟨τ, h⟩ := h
  refine ⟨g.mat *ᵥ τ, fun d hd hd0 i' => ?_⟩
  obtain ⟨i, hi⟩ := g.mat_verts.1 i'
  obtain ⟨j, hj⟩ := h (g.matᵀ *ᵥ d) (by rw [← hdot', hd]) (fun h0 => hd0 (by rw [← Matrix.one_mulVec d, ← hg, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero])) i
  obtain ⟨j', hj'⟩ := g.mat_verts.2 j
  refine ⟨j', ?_⟩
  rw [hq, hj', ← hi, ht, hdot', hdot', hdot']
  exact hj
end Move

end CompactDeltoidalHexecontahedron

end
