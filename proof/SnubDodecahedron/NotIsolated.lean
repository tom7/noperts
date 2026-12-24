module

public import SnubDodecahedron
public import Pipeline.IcoNear

@[expose] public section

/-!
# The snub dodecahedron is not an isolated nopert

Move the base point parallel to the 5-fold axis: each pentagon around the axis keeps its edges, other
distances change.
-/

namespace SnubDodecahedron

open Noperts Noperts.Pipeline Noperts.Pipeline.WikipediaSnub
open scoped Matrix

theorem snubBox_close_strict : ∀ i : VertexIndex, ∑ r, sqDistBound (imageLo (vElem i.val) snubBox r)
    (imageHi (vElem i.val) snubBox r) (rationalVertex i r) ≤ (5 / 10 ^ 16 : ℚ) ^ 2 := by
  decide +kernel

/-- Element `vElem 1` of the group moves the axis. -/
theorem vElem_one_axis : IcoZ.hi ((icoEntry (vElem 1)).entry 2 2) < 20 := by decide +kernel

theorem vElem_twelve : vElem 12 = icoRzIndex := by decide +kernel

theorem vElem_zero : vElem 0 = 0 := by decide +kernel

/-- **The snub dodecahedron is not an isolated nopert.**  Given valid certificate data, within every `ε` of the
snub dodecahedron (vertex by vertex) there are noperts that are not similar to it. -/
theorem not_isolated_of_certificatesValid (hS : CertificatesValid) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v v' : Fin 60 → ℝ³), Finset.univ.image v = snubDodecahedron ∧ IsNopert (Finset.univ.image v') ∧
      (∀ i, dist (v' i) (v i) < ε) ∧ ¬ Similar (Finset.univ.image v') snubDodecahedron := by
  set v : VertexIndex → ℝ³ := fun a => (wiki (vertexWiki a.val)).toEuclideanLin snubP with hvdef
  have hq : (0 : ℝ) < (snubScale : ℝ) := by norm_num [snubScale, snubScaleNum]
  have hv : ∀ a : VertexIndex, snubIModel.orbit a.val = (snubScale : ℝ) • snubFrame.toEuclideanLin (v a) := by
    intro a
    rw [IModel.orbit]
    change (ico (vElem a.val)).toEuclideanLin snubV0 = _
    rw [snubV0, map_smul, ← IModel.toEuclideanLin_mul, ico_mul_snubFrame a.isLt, IModel.toEuclideanLin_mul]
  have himg : Finset.univ.image v = snubDodecahedron := by
    have hc := bridgeCheck_eq
    simp only [bridgeCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
    ext x
    simp only [snubDodecahedron, hvdef, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨vertexWiki i.val, (hc.2 i.val i.isLt).1.1.1, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨⟨⟨-, hlt⟩, hinv⟩, -⟩ := hc.2 g hg
      exact ⟨⟨wikiVertex g, hlt⟩, by simp only [hinv]⟩
  have hstab : ∀ o : IOrbitIndex, icoStab o.val = [0] := by decide
  have herr : modelErrorQ = 6 / 10 ^ 16 := rfl
  set e : ℝ³ := WithLp.toLp 2 ![0, 0, 1] with he
  have haxis : ∀ a : VertexIndex, a.val = 0 ∨ a.val = 12 → (ico (vElem a.val)).toEuclideanLin e = e := by
    rintro a (h | h)
    · rw [h, vElem_zero]; simp
    · rw [h, vElem_twelve, ico_rz]
      ext r
      fin_cases r <;> simp [he, Rz_mat, Matrix.toLpLin_apply]
  have hmove : (ico (vElem 1)).toEuclideanLin e ≠ e := by
    intro h
    have h2 := congrArg (fun x : ℝ³ => x 2) h
    simp only [he, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val,
      mul_zero, zero_add, mul_one] at h2
    have h3 := IcoZ.val_le_hi ((icoEntry (vElem 1)).entry 2 2)
    have h4 := (Rat.cast_lt (K := ℝ)).mpr vElem_one_axis
    have h5 : (ico (vElem 1)) 2 2 = IcoZ.val ((icoEntry (vElem 1)).entry 2 2) / 20 := by
      simp [ico, M3.toMatrix]; ring
    rw [h5] at h2
    push_cast at h4
    linarith
  have ne012 : snubIModel.orbit (0 : VertexIndex).val ≠ snubIModel.orbit (12 : VertexIndex).val :=
    IModel.orbit_ne snubIModel herr 0 12 (by decide +kernel)
  obtain ⟨v', h1, h2, h3⟩ := IModel.exists_nopert_not_similar_near snubIModel
    (IModel.norm_orbit_sub_lt snubIModel (fun _ => snubBox) (fun _ => snubV0_mem) snubBox_close_strict herr)
    (not_isRupert_iModel_of_certificatesValid hS) (fun _ => e)
    (fun o g hg => by
      rw [hstab o, List.mem_singleton] at hg
      subst hg; simp)
    (snubScale : ℝ) hq snubFrame snubFrame_orthogonal v hv 1 0 0 12 ne012
    (by rw [haxis 0 (Or.inl rfl), haxis 12 (Or.inr rfl)])
    (by
      rw [haxis 0 (Or.inl rfl)]
      exact hmove)
    (himg ▸ not_coplanar_snubDodecahedron) hε
  exact ⟨v, v', himg, h1, h2, himg ▸ h3⟩

end SnubDodecahedron
