module

public import PentagonalHexecontahedron.Poles
public import PentagonalHexecontahedron.SolidModel

@[expose] public section

/-!
# The pentagonal hexecontahedron as a model with icosahedral symmetry

`Poles.lean` has the definition of the solid and shows that its vertices are 92 poles. Those poles, rotated into the 5-fold frame (`snubFrame`) and scaled
(`phScale`), are an `IModel` (`phIModel`), which the certificates cover.
-/

open Noperts Noperts.Pipeline Noperts.Pipeline.WikipediaSnub

namespace PentagonalHexecontahedron

open IcoZ
open scoped RealInnerProductSpace Matrix

/-! ### The base poles in the 5-fold frame: an `IModel` -/

def phScale : ℚ := (phScaleNum : ℚ) / 10 ^ 40

def orbitWikiOf (o : Nat) : Nat := orbitWiki.getD o 0

/-- The model's base point of orbit o: phScale · T · S_{g_o} (base pole o). -/
noncomputable def phV0 (o : Fin iOrbitCount) : ℝ³ :=
  (phScale : ℝ) • snubFrame.toEuclideanLin ((wiki (orbitWikiOf o.val)).toEuclideanLin (basePole o.val))

/-- The pole's numerator b × c + c × a + a × b, enclosed. -/
def crossSumIv (a b c : Nat) (r : Fin 3) : Iv :=
  match r with
  | 0 => ((((vIv b 1).mul (vIv c 2)).sub ((vIv b 2).mul (vIv c 1))).add
      (((vIv c 1).mul (vIv a 2)).sub ((vIv c 2).mul (vIv a 1)))).add
        (((vIv a 1).mul (vIv b 2)).sub ((vIv a 2).mul (vIv b 1)))
  | 1 => ((((vIv b 2).mul (vIv c 0)).sub ((vIv b 0).mul (vIv c 2))).add
      (((vIv c 2).mul (vIv a 0)).sub ((vIv c 0).mul (vIv a 2)))).add
        (((vIv a 2).mul (vIv b 0)).sub ((vIv a 0).mul (vIv b 2)))
  | 2 => ((((vIv b 0).mul (vIv c 1)).sub ((vIv b 1).mul (vIv c 0))).add
      (((vIv c 0).mul (vIv a 1)).sub ((vIv c 1).mul (vIv a 0)))).add
        (((vIv a 0).mul (vIv b 1)).sub ((vIv a 1).mul (vIv b 0)))

/-- A box around base pole o. -/
def poleBox (o : Nat) : RatBox where
  lo r := ((detIv (fv o 0) (fv o 1) (fv o 2)).inv.mul (crossSumIv (fv o 0) (fv o 1) (fv o 2) r)).lo
  hi r := ((detIv (fv o 0) (fv o 1) (fv o 2)).inv.mul (crossSumIv (fv o 0) (fv o 1) (fv o 2) r)).hi

theorem basePole_mem_box {o : Nat} (ho : o < 3) : (poleBox o).Mem (basePole o) := by
  have h0 := fv_lt ho (show 0 < 3 by norm_num)
  have h1 := fv_lt ho (show 1 < 3 by norm_num)
  have h2 := fv_lt ho (show 2 < 3 by norm_num)
  have hdinv := Iv.inv_mem (baseCheck_spec ho).2.2.2.1 (detIv_mem h0 h1 h2)
  have va := vIv_mem h0
  have vb := vIv_mem h1
  have vc := vIv_mem h2
  intro r
  have key := Iv.mul_mem hdinv (show (crossSumIv (fv o 0) (fv o 1) (fv o 2) r).Mem
      ((WithLp.toLp 2 ![
        (snubV (fv o 1) 1 * snubV (fv o 2) 2 - snubV (fv o 1) 2 * snubV (fv o 2) 1) +
          (snubV (fv o 2) 1 * snubV (fv o 0) 2 - snubV (fv o 2) 2 * snubV (fv o 0) 1) +
          (snubV (fv o 0) 1 * snubV (fv o 1) 2 - snubV (fv o 0) 2 * snubV (fv o 1) 1),
        (snubV (fv o 1) 2 * snubV (fv o 2) 0 - snubV (fv o 1) 0 * snubV (fv o 2) 2) +
          (snubV (fv o 2) 2 * snubV (fv o 0) 0 - snubV (fv o 2) 0 * snubV (fv o 0) 2) +
          (snubV (fv o 0) 2 * snubV (fv o 1) 0 - snubV (fv o 0) 0 * snubV (fv o 1) 2),
        (snubV (fv o 1) 0 * snubV (fv o 2) 1 - snubV (fv o 1) 1 * snubV (fv o 2) 0) +
          (snubV (fv o 2) 0 * snubV (fv o 0) 1 - snubV (fv o 2) 1 * snubV (fv o 0) 0) +
          (snubV (fv o 0) 0 * snubV (fv o 1) 1 - snubV (fv o 0) 1 * snubV (fv o 1) 0)] : ℝ³) r)
      from by
        fin_cases r <;>
        exact Iv.add_mem (Iv.add_mem (Iv.sub_mem (Iv.mul_mem (vb _) (vc _)) (Iv.mul_mem (vb _) (vc _)))
          (Iv.sub_mem (Iv.mul_mem (vc _) (va _)) (Iv.mul_mem (vc _) (va _))))
            (Iv.sub_mem (Iv.mul_mem (va _) (vb _)) (Iv.mul_mem (va _) (vb _))))
  simp only [poleBox, basePole, pole, PiLp.smul_apply, smul_eq_mul]
  exact key

def phV0Box (o : Fin iOrbitCount) : RatBox :=
  let B := imageBoxK snubFrameT (imageBoxK (wikiEntry (orbitWikiOf o.val)) (poleBox o.val))
  ⟨fun r => phScale * B.lo r, fun r => phScale * B.hi r⟩

theorem phScale_pos : (0 : ℝ) < (phScale : ℝ) := by norm_num [phScale, phScaleNum]

theorem orbitWiki_lt : ∀ o < 3, orbitWikiOf o < 60 := by decide

theorem phV0_mem (o : Fin iOrbitCount) : (phV0Box o).Mem (phV0 o) := by
  have ho : o.val < 3 := o.isLt
  have h1 := imageK_mem (wikiEntry (orbitWikiOf o.val)) _ (basePole_mem_box ho)
  have h2 : (imageBoxK snubFrameT (imageBoxK (wikiEntry (orbitWikiOf o.val)) (poleBox o.val))).Mem
      (snubFrame.toEuclideanLin ((wiki (orbitWikiOf o.val)).toEuclideanLin (basePole o.val))) :=
    imageK_mem snubFrameT _ h1
  intro r
  obtain ⟨hl, hh⟩ := h2 r
  have hs := phScale_pos
  simp only [phV0Box, phV0, PiLp.smul_apply, smul_eq_mul]
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left hl hs.le, mul_le_mul_of_nonneg_left hh hs.le⟩

theorem phClose : closeCheck phV0Box = true := by decide +kernel

/-- Decided: for each orbit o and model stabilizer element h, with
[σ, q, τ] = stabConj[o][h]: ico h T = T S_σ, S_σ S_{g_o} = S_q = S_{g_o} S_τ,
τ ∈ baseStab o. -/
def stabRow (o h : Nat) : List Nat := (stabConj.getD o []).getD h []

def stabConjCheck : Bool :=
  (List.range 3).all fun o =>
    (icoStab o).all (· < 60) &&
      (List.range 60).all fun h =>
        !((icoStab o).contains h) ||
          match stabRow o h with
          | [σ, q, τ] =>
              decide (M3.mul8 (icoEntry h) snubFrameT = M3.mul8 snubFrameT (wikiEntry σ)) &&
              decide (M3.mul8 (wikiEntry σ) (wikiEntry (orbitWikiOf o)) = M3.scale 160 (wikiEntry q)) &&
              decide (M3.mul8 (wikiEntry (orbitWikiOf o)) (wikiEntry τ) = M3.scale 160 (wikiEntry q)) &&
              (baseStabOf o).contains τ
          | _ => false

theorem stabConjCheck_eq : stabConjCheck = true := by decide +kernel

theorem ico_mul_snubFrame_of {h σ : Nat}
    (hc : M3.mul8 (icoEntry h) snubFrameT = M3.mul8 snubFrameT (wikiEntry σ)) :
    ico h * snubFrame = snubFrame * wiki σ := by
  have h' := congrArg M3.toMatrix hc
  rw [M3.toMatrix_mul8, M3.toMatrix_mul8] at h'
  have h8 : (icoEntry h).toMatrix * snubFrameT.toMatrix =
      snubFrameT.toMatrix * (wikiEntry σ).toMatrix := by
    have := congrArg (fun M => (1 / 8 : ℝ) • M) h'
    simp only [smul_smul] at this
    norm_num at this
    exact this
  rw [ico, snubFrame, wiki, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, h8]

theorem phV0_fixed (o : Fin iOrbitCount) (h : Nat) (hh : h ∈ icoStab o.val) :
    (ico h).toEuclideanLin (phV0 o) = phV0 o := by
  have hc := stabConjCheck_eq
  simp only [stabConjCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc
  obtain ⟨hlt, hrows⟩ := hc o.val o.isLt
  have h60 : h < 60 := by simpa using hlt h hh
  have hrow := hrows h h60
  have hcont : (icoStab o.val).contains h = true := List.contains_iff_mem.mpr hh
  rw [hcont, Bool.not_true, Bool.false_or] at hrow
  revert hrow
  split
  · rename_i σ q τ _
    intro hrow
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hrow
    obtain ⟨⟨⟨hT, hq⟩, hq'⟩, hτ⟩ := hrow
    obtain ⟨hτ60, hfix⟩ := baseStab_fix o.isLt hτ
    rw [phV0, map_smul, ← IModel.toEuclideanLin_mul, ico_mul_snubFrame_of hT,
      IModel.toEuclideanLin_mul snubFrame (wiki σ), ← IModel.toEuclideanLin_mul (wiki σ),
      wiki_mul_of_mul8' hq, ← wiki_mul_of_mul8' hq', IModel.toEuclideanLin_mul, hfix]
  · intro hrow
    simp at hrow

/-- The pentagonal hexecontahedron, scaled and rotated into the 5-fold frame, as an
`IModel`. -/
noncomputable def phIModel : IModel :=
  IModel.ofBoxes phV0Box phClose phV0 phV0_mem phV0_fixed

/-! #### Its vertices are the poles -/

def slotSigmaOf (i : Nat) : Nat := slotSigma.getD i 0
def slotWikiOf (i : Nat) : Nat := slotWiki.getD i 0
def coverRow (o g : Nat) : List Nat := (orbitCover.getD o []).getD g []

/-- Decided: slot i is phScale · T · S_{w_i} (base pole of its orbit), and every
rotated base pole is a slot. -/
def slotCheck : Bool :=
  ((List.range (Fintype.card VertexIndex)).all fun i =>
    decide (slotWikiOf i < 60) &&
    decide (M3.mul8 (icoEntry (vElem i)) snubFrameT = M3.mul8 snubFrameT (wikiEntry (slotSigmaOf i))) &&
    decide (M3.mul8 (wikiEntry (slotSigmaOf i)) (wikiEntry (orbitWikiOf (vOrbit i).val)) =
      M3.scale 160 (wikiEntry (slotWikiOf i)))) &&
  ((List.range 3).all fun o => (List.range 60).all fun g =>
    match coverRow o g with
    | [i, τ] => decide (i < Fintype.card VertexIndex) && decide ((vOrbit i).val = o) &&
        decide (M3.mul8 (wikiEntry (slotWikiOf i)) (wikiEntry τ) = M3.scale 160 (wikiEntry g)) &&
        (baseStabOf o).contains τ
    | _ => false)

theorem slotCheck_eq : slotCheck = true := by decide +kernel

theorem phIModel_vertex (i : VertexIndex) :
    phIModel.toC5.vertex i = (phScale : ℝ) • snubFrame.toEuclideanLin
      ((wiki (slotWikiOf i.val)).toEuclideanLin (basePole (vOrbit i.val).val)) := by
  have hc := slotCheck_eq
  simp only [slotCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hc
  obtain ⟨⟨-, hT⟩, hw⟩ := hc.1 i.val (by simp)
  rw [IModel.toC5_vertex, IModel.orbit]
  change (ico (vElem i.val)).toEuclideanLin (phV0 (vOrbit i.val)) = _
  rw [phV0, map_smul, ← IModel.toEuclideanLin_mul, ico_mul_snubFrame_of hT,
    IModel.toEuclideanLin_mul snubFrame (wiki (slotSigmaOf i.val)),
    ← IModel.toEuclideanLin_mul (wiki (slotSigmaOf i.val)), wiki_mul_of_mul8' hw]

theorem phIModel_verts :
    (phIModel.toC5.verts : Set ℝ³) =
      (fun x => (phScale : ℝ) • snubFrame.toEuclideanLin x) '' (phPoles : Set ℝ³) := by
  have hc := slotCheck_eq
  simp only [slotCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hc
  ext v
  simp only [CyclicModel.verts, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
    Set.mem_image, Finset.mem_coe, mem_phPoles]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨slotWikiOf i.val, (hc.1 i.val (by simp)).1.1, (vOrbit i.val).val,
      (vOrbit i.val).isLt, rfl⟩, (phIModel_vertex i).symm⟩
  · rintro ⟨_, ⟨g, hg, o, ho, rfl⟩, rfl⟩
    have hrow := hc.2 o ho g hg
    revert hrow
    split
    · rename_i i τ _
      intro hrow
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hrow
      obtain ⟨⟨⟨hi, hio⟩, hmul⟩, hτ⟩ := hrow
      refine ⟨⟨i, by simpa using hi⟩, ?_⟩
      rw [phIModel_vertex]
      simp only [hio]
      rw [← wiki_mul_of_mul8' hmul, IModel.toEuclideanLin_mul, (baseStab_fix ho hτ).2]
    · intro hrow
      simp at hrow

/-! ### Main theorem -/

/-- If no `IModel` is Rupert (what `constructPentagonalHexecontahedron` checks),
then no pentagonal hexecontahedron is Rupert. -/
theorem pentagonalHexecontahedron_not_rupert (h : ∀ P : IModel, ¬ IsRupert P.toC5.verts) :
    ∀ V : Finset ℝ³, IsPentagonalHexecontahedron V → ¬ IsRupert V := by
  rintro V ⟨c, s, M, hs, hM, hV⟩ hr
  apply h phIModel
  -- phIModel's vertices are V under x ↦ phScale T s⁻¹ Mᵀ (x − c), a similarity.
  have hMt : Mᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    simpa using (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hM
  have hMM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hM
  have hTM : snubFrame * Mᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ snubFrame_orthogonal hMt
  have hk : (0 : ℝ) < (phScale : ℝ) * s⁻¹ := mul_pos phScale_pos (inv_pos.mpr hs)
  have hsim := isRupert_image_similarity
    (-(((phScale : ℝ) * s⁻¹) • (snubFrame * Mᵀ).toEuclideanLin c)) _ hk _ hTM _ hr
  convert hsim using 1
  apply Finset.coe_injective
  rw [Finset.coe_image, hV, phIModel_verts, pentagonalHexecontahedron_eq, Set.image_image]
  congr 1
  funext x
  have hx : (snubFrame * Mᵀ).toEuclideanLin (M.toEuclideanLin x) = snubFrame.toEuclideanLin x := by
    rw [← IModel.toEuclideanLin_mul, Matrix.mul_assoc, hMM, Matrix.mul_one]
  simp only [map_add, map_smul, hx, smul_add, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  abel

/-- The polar dual of Wikipedia's snub dodecahedron is a finite set (92 points). -/
theorem pentagonalHexecontahedron_finite :
    ∃ V : Finset ℝ³, (V : Set ℝ³) = pentagonalHexecontahedron :=
  ⟨phPoles, pentagonalHexecontahedron_eq.symm⟩

/-- **Main theorem.** The polar dual of Wikipedia's snub dodecahedron is not
Rupert, given that no `IModel` is (what `constructPentagonalHexecontahedron`
checks). -/
theorem polarDualSnubDodecahedron_not_rupert (h : ∀ P : IModel, ¬ IsRupert P.toC5.verts) :
    ∀ V : Finset ℝ³, (V : Set ℝ³) = pentagonalHexecontahedron → ¬ IsRupert V := by
  intro V hV
  refine pentagonalHexecontahedron_not_rupert h V ⟨0, 1, 1, one_pos, Submonoid.one_mem _, ?_⟩
  have hid : (fun x : ℝ³ => (0 : ℝ³) + (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin x) = id := by
    funext x
    simp
  rw [hV, hid, Set.image_id]

end PentagonalHexecontahedron
