module

public import MinimalityExtra.SlidingSides
public import Nopert7F.Tie702

@[expose] public section

/-!
# `tie702` is locally Rupert at `u = (0, 0, -1)` (Task 30)

Connects the exact rational witness in `Nopert7F.Tie702` to
`MinimalityExtra.SlidingSides.freeAt_of_outline` and
`MinimalityExtra.SidePlanes.isLocallyRupert_of_freeAt`:

1. `vertE` / `tieVerts`: the 10 exact vertices of `7f/review/tie.txt`
   (`013, 015, 023, 025, 134, 145, 234, 246, 256, 456`), proved equal to
   `vertex3` intersections (`vertQ_eq_vertE`).
2. `tieVerts_satisfy_planes`: every vertex satisfies all 7 half-spaces
   `⟪n f, v⟫ ≤ h f`.
3. `tie_outline_strictSide`: all 7 sides of `013, 023, 234, 246, 256, 025, 015`
   satisfy `IsStrictSide tieVerts (outlineR m) (outlineR (m + 1)) uHingeR`.
4. `tie702_freeAt`: applies `SlidingSides.freeAt_of_outline`.
5. `tie702_isLocallyRupert`: applies `SidePlanes.isLocallyRupert_of_freeAt`.
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra Nopert7F.Tie702

namespace Nopert7F.Tie702Rupert

/-- Embed a rational triple into `ℝ³`. -/
noncomputable def toR3 (p : Q3) : ℝ³ := !₂[(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

/-- All 10 exact vertices of `7f/review/tie.txt` as `vertex3` intersections. -/
def vertQ : Fin 10 → Q3
  | 0 => vertex3 0 1 3
  | 1 => vertex3 0 1 5
  | 2 => vertex3 0 2 3
  | 3 => vertex3 0 2 5
  | 4 => vertex3 1 3 4
  | 5 => vertex3 1 4 5
  | 6 => vertex3 2 3 4
  | 7 => vertex3 2 4 6
  | 8 => vertex3 2 5 6
  | 9 => vertex3 4 5 6

/-- Reduced rational coordinates of the 10 vertices of `7f/review/tie.txt`. -/
def vertE : Fin 10 → Q3
  | 0 => (-540007053 / 10976556922, 5833069756 / 16464835383, -2167457375 / 16464835383)
  | 1 => (-27091 / 200359, 51988 / 200359, -43250 / 200359)
  | 2 => (392705760 / 871088491, -121050289 / 871088491, -38926676 / 871088491)
  | 3 => (-255128 / 715813, -120523 / 715813, -360348 / 715813)
  | 4 => (-226208775 / 3338942611, 913002819 / 3338942611, 617924205 / 3338942611)
  | 5 => (-23049 / 197803, 40047 / 197803, 46053 / 197803)
  | 6 => (2586656130 / 5517576989, -1073928149 / 5517576989, 446203205 / 5517576989)
  | 7 => (128684 / 305365, -69007 / 305365, 6998 / 61073)
  | 8 => (-5992 / 14365, -5711 / 14365, -3152 / 43095)
  | 9 => (-84262 / 443299, 7819 / 443299, 146762 / 443299)

/-- The reduced coordinates match the exact `vertex3` intersections. -/
theorem vertQ_eq_vertE (j : Fin 10) : vertQ j = vertE j := by
  fin_cases j <;> simp only [vertQ, vertE, vertex3, Nopert7F.Tie702.cross, dot, n, h] <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> norm_num

/-- Indices of the 7 outline corners in `vertE`: `013, 023, 234, 246, 256, 025, 015`. -/
def cornerIdx : Fin 7 → Fin 10
  | 0 => 0
  | 1 => 2
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 3
  | 6 => 1

theorem corner_eq_vertE (m : Fin 7) : corner m = vertE (cornerIdx m) := by
  fin_cases m <;>
    simp only [corner, cornerIdx, ← vertQ_eq_vertE, vertQ]

/-- The 10-vertex `tie.txt` finset in `ℝ³`. -/
noncomputable def tieVerts : Finset ℝ³ := Finset.univ.image (fun i : Fin 10 => toR3 (vertE i))

/-- The 7-corner outline indexed by `ZMod 7`. -/
noncomputable def outlineR (m : ZMod 7) : ℝ³ :=
  toR3 (vertE (cornerIdx ⟨m.val, m.val_lt⟩))

/-- View vector `u = (0, 0, -1)` in `ℝ³`. -/
noncomputable def uHingeR : ℝ³ := toR3 uHinge

/-- Angular and translation velocities in `ℝ³`. -/
noncomputable def omegaR : ℝ³ := toR3 omega
noncomputable def tauR : ℝ³ := toR3 tau

private theorem inner_toR3 (a b : Q3) : ⟪toR3 a, toR3 b⟫ = (dot a b : ℝ) := by
  simp only [toR3, dot, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

private theorem sub_toR3 (a b : Q3) : toR3 a - toR3 b = toR3 (sub a b) := by
  ext i; fin_cases i <;> simp [toR3, sub]

private theorem add_toR3 (a b : Q3) : toR3 a + toR3 b = toR3 (add a b) := by
  ext i; fin_cases i <;> simp [toR3, add]

private theorem cross_toR3 (a b : Q3) :
    MinimalityExtra.cross (toR3 a) (toR3 b) = toR3 (Nopert7F.Tie702.cross a b) := by
  ext i; fin_cases i <;> simp [toR3, MinimalityExtra.cross, Nopert7F.Tie702.cross]

private theorem det3_toR3 (a b u : Q3) :
    MinimalityExtra.det3 (toR3 a) (toR3 b) (toR3 u) =
      (dot (Nopert7F.Tie702.cross u a) b : ℝ) := by
  simp only [MinimalityExtra.det3, toR3, dot, Nopert7F.Tie702.cross,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

/-- Every one of the 10 vertices satisfies all 7 defining half-spaces `⟪n f, v⟫ ≤ h f`. -/
theorem tieVerts_satisfy_planes (f : Fin 7) (j : Fin 10) :
    ⟪toR3 (n f), toR3 (vertE j)⟫ ≤ (h f : ℝ) := by
  rw [inner_toR3]
  exact_mod_cast (by
    fin_cases f <;> fin_cases j <;>
      simp only [dot, vertE, n, h] <;>
      norm_num : dot (n f) (vertE j) ≤ h f)

/-- Every outline corner belongs to `tieVerts`. -/
theorem outlineR_mem (m : ZMod 7) : outlineR m ∈ tieVerts :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Rational strict-side verification on the reduced 10-vertex coordinates. -/
private theorem strictSide_Q (m : Fin 7) (j : Fin 10)
    (h1 : j ≠ cornerIdx m) (h2 : j ≠ cornerIdx (m + 1)) :
    0 < dot (Nopert7F.Tie702.cross uHinge (sub (vertE (cornerIdx (m + 1))) (vertE (cornerIdx m))))
      (sub (vertE j) (vertE (cornerIdx m))) := by
  fin_cases m <;> fin_cases j <;>
    first
    | exact (h1 rfl).elim
    | exact (h2 rfl).elim
    | (simp only [cornerIdx, vertE, sub, Nopert7F.Tie702.cross, dot, uHinge]; norm_num)

/-- Every one of the 7 outline sides is a strict side of `tieVerts` at `u = (0, 0, -1)`. -/
theorem tie_outline_strictSide (m : ZMod 7) :
    IsStrictSide tieVerts (outlineR m) (outlineR (m + 1)) uHingeR := by
  intro v hv hvp hvq
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  set mi : Fin 7 := ⟨m.val, m.val_lt⟩
  have hsucc : (⟨(m + 1).val, (m + 1).val_lt⟩ : Fin 7) = mi + 1 := by
    ext
    simp only [mi, Fin.val_add, Fin.val_one]
    have h7 : (m + 1).val = (m.val + 1) % 7 := by
      simp [ZMod.val_add, show (1 : ZMod 7).val = 1 by decide]
    rw [h7]
  have hr0 : outlineR m = toR3 (vertE (cornerIdx mi)) := rfl
  have hr1 : outlineR (m + 1) = toR3 (vertE (cornerIdx (mi + 1))) := by
    simp only [outlineR, hsucc]
  have hj1 : j ≠ cornerIdx mi := fun heq => hvp (by rw [hr0, heq])
  have hj2 : j ≠ cornerIdx (mi + 1) := fun heq => hvq (by rw [hr1, heq])
  rw [hr0, hr1, sub_toR3, sub_toR3, uHingeR, det3_toR3]
  exact_mod_cast strictSide_Q mi j hj1 hj2

/-- Sides `0` and `1` are nonparallel in the screen plane at `u = (0, 0, -1)`. -/
theorem tie_two_sides_nonparallel :
    MinimalityExtra.det3 (outlineR 1 - outlineR 0) (outlineR 2 - outlineR 1) uHingeR ≠ 0 := by
  have e0 : outlineR 0 = toR3 (vertE (cornerIdx 0)) := rfl
  have e1 : outlineR 1 = toR3 (vertE (cornerIdx 1)) := by simp only [outlineR]; congr 1
  have e2 : outlineR 2 = toR3 (vertE (cornerIdx 2)) := by simp only [outlineR]; congr 1
  rw [e0, e1, e2, sub_toR3, sub_toR3, uHingeR, det3_toR3]
  exact_mod_cast (by
    simp only [dot, Nopert7F.Tie702.cross, sub, cornerIdx, vertE, uHinge]
    norm_num :
      dot (Nopert7F.Tie702.cross uHinge (sub (vertE (cornerIdx 1)) (vertE (cornerIdx 0))))
        (sub (vertE (cornerIdx 2)) (vertE (cornerIdx 1))) ≠ 0)

/-- **`tie702` is free at `u = (0, 0, -1)`** (via `SlidingSides.freeAt_of_outline`). -/
theorem tie702_freeAt : FreeAt tieVerts uHingeR := by
  refine SlidingSides.freeAt_of_outline (r := outlineR) (ω := omegaR) (τ := tauR)
    outlineR_mem tie_outline_strictSide (i := 0) (j := 1) tie_two_sides_nonparallel ?_
  intro m
  set mi : Fin 7 := ⟨m.val, m.val_lt⟩
  have hsucc : (⟨(m + 1).val, (m + 1).val_lt⟩ : Fin 7) = mi + 1 := by
    ext
    simp only [mi, Fin.val_add, Fin.val_one]
    have h7 : (m + 1).val = (m.val + 1) % 7 := by
      simp [ZMod.val_add, show (1 : ZMod 7).val = 1 by decide]
    rw [h7]
  have hr0 : outlineR m = toR3 (vertE (cornerIdx mi)) := rfl
  have hr1 : outlineR (m + 1) = toR3 (vertE (cornerIdx (mi + 1))) := by
    simp only [outlineR, hsucc]
  rw [hr0, hr1, ← corner_eq_vertE mi, ← corner_eq_vertE (mi + 1),
    sub_toR3, omegaR, tauR, uHingeR, cross_toR3, cross_toR3,
    add_toR3, add_toR3, det3_toR3, det3_toR3]
  obtain ⟨ha, hb⟩ := hinge_contacts_strictly_inward mi
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- **Main theorem (Task 30):** The actual 10-vertex `tie.txt` polytope is
locally Rupert. -/
theorem tie702_isLocallyRupert : IsLocallyRupert tieVerts := by
  have hne : uHingeR ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℝ³ => p 2) h0
    simp [uHingeR, toR3, uHinge] at this
  exact SidePlanes.isLocallyRupert_of_freeAt hne tie702_freeAt

end Nopert7F.Tie702Rupert
