module

public import Pipeline.CornerPos
public import Pipeline.CapCert
public import Pipeline.ShadowFit
public import ParallelBool

@[expose] public section

/-!
# Cap certificates for fits with contact

A cap certificate (`Pipeline.CapCert`) gives a width witness on each box: The inner shadow is at least as wide as the outer
one in some direction, so there is no passage. Here the same certificates are checked with a strict test. The divided witness
polynomials have to be positive at the corners of the box where the blow-up radii are positive (`cornerPos`). Then the inner
shadow is strictly wider at all poses of the box, except at the identity. So a checked certificate (`CapCert.checkS`) shows
that the only fit with contact (`FitsWithin 0`) in the cap is the identity (`CapCert.eq_zero_of_fits`).
-/

namespace Noperts.Pipeline.Cap

open NPoly PVec
open scoped Matrix RealInnerProductSpace

/-- In a fit with contact the inner shadow is at most as wide as the outer one, in each direction. -/
theorem width_le_of_fits {p : MatrixPose} {S : Set ℝ³} (h : FitsWithin 0 p S) (d : ℝ³)
    (hview : (p.outerRot.val.toEuclideanLin d) 2 = 0) {Mp Mm : ℝ} (hMp : ∀ v ∈ S, ⟪d, v⟫ ≤ Mp)
    (hMm : ∀ v ∈ S, -⟪d, v⟫ ≤ Mm) {vk vk' : ℝ³} (hvk : vk ∈ S) (hvk' : vk' ∈ S) :
    ⟪d, p.relativeRotation.toEuclideanLin vk⟫ - ⟪d, p.relativeRotation.toEuclideanLin vk'⟫ ≤ Mp + Mm := by
  set O := p.outerRot.val
  have hO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp p.outerRot.property.1
  set n := proj_xyL (O.toEuclideanLin d)
  have hproj : ∀ v : ℝ³, ⟪n, proj_xyL (O.toEuclideanLin v)⟫ = ⟪d, v⟫ := by
    intro v
    rw [inner_proj_xyL, inner_orth O hO, hview, zero_mul, sub_zero]
  have hinner : ∀ v : ℝ³, p.innerRot.val.toEuclideanLin v = O.toEuclideanLin (p.relativeRotation.toEuclideanLin v) := by
    intro v
    rw [← Noperts.Atlas.MatrixPose.outer_mul_relativeRotation p]
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, O]
  have hslab : innerShadow p S ⊆ {y | ⟪n, y⟫ ≤ Mp} ∩ {y | -⟪n, y⟫ ≤ Mm} := by
    unfold FitsWithin at h
    rw [Metric.cthickening_zero] at h
    refine h.trans (closure_minimal ?_ (IsClosed.inter ?_ ?_))
    · rintro _ ⟨v, hv, rfl⟩
      have e : ⟪n, proj_xyL (PoseLike.outer p v)⟫ = ⟪d, v⟫ := hproj v
      exact ⟨by simpa only [Set.mem_ofPred_eq, e] using hMp v hv, by simpa only [Set.mem_ofPred_eq, e] using hMm v hv⟩
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
  have h1 : ⟪n, proj_xyL (PoseLike.inner p vk)⟫ ≤ Mp := (hslab ⟨vk, hvk, rfl⟩).1
  have h2 : -⟪n, proj_xyL (PoseLike.inner p vk')⟫ ≤ Mm := (hslab ⟨vk', hvk', rfl⟩).2
  rw [MatrixPose.inner_apply, map_add, proj_inject_xy, inner_add_right, hinner, hproj] at h1 h2
  linarith

/-- A chart point is strictly good: As in `ChartGood`, but all witness values are positive, or the rotation is the identity. -/
def ChartGoodS (st : Setup) (pr : Params) (V : List (Fin 3 → ℝ)) (usePrune : Bool)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (id : ChartId) (y : Fin 5 → ℝ) : Prop :=
  (id.kind = .fe ∧ InConeRegion st pr (rES st id (st.frameAB id.side).1 (st.frameAB id.side).2 y).2) ∨
  (usePrune = true ∧ Matrix.trace (cayleyMatrix (rChartW st id y 0) (rChartW st id y 1) (rChartW st id y 2)) <
    Matrix.trace (halfTurnMat (rChartU st id y) *
      cayleyMatrix (rChartW st id y 0) (rChartW st id y 1) (rChartW st id y 2) * G)) ∨
  rChartW st id y = 0 ∨
  ∃ vk ∈ V, ∃ vk' ∈ V, ∃ c : Fin 3 → ℝ,
    ∀ vj ∈ V, ∀ vj' ∈ V, 0 < witnessValue (rChartU st id y) (rChartW st id y) (vk - vk') c (vj - vj')

/-- The cap theorem for fits with contact, given that every chart point is strictly good: The only one is the identity.
The conditions on the pose are those of `cap_pose_not_rupert`. -/
theorem cap_pose_eq_zero (st : Setup) (pr : Params) (zOf : Kind × ℕ × ℕ × Bool → ℕ) (hz : ∀ b, 0 < zOf b)
    (htie : TieOK st pr zOf) (hF : FrameOK st) (hS : 2 ≤ st.strongScale) (hmcm : 1 ≤ st.mcm)
    (V : List (Fin 3 → ℝ)) (usePrune : Bool) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hgood : ∀ id ∈ chartList st pr zOf, ∀ y, InBoxR (rootBox st pr id) y → ChartGoodS st pr V usePrune G id y)
    (S : Set ℝ³) (hSdef : S = convexHull ℝ {v | ∃ vj ∈ V, v = toEuc vj}) (p : MatrixPose)
    (hx : 0 < frameCoord st p.view 2)
    (he1 : |frameCoord st p.view 0| ≤ pr.mu0 * frameCoord st p.view 2)
    (he2 : |frameCoord st p.view 1| ≤ pr.mu0 * frameCoord st p.view 2)
    (w : Fin 3 → ℝ) (hR : p.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2))
    (hw : ∀ i, |frameCoord st w i| ≤ (st.range i : ℝ) * (pr.mu0 : ℝ) ^ isoWt i)
    (hcell : usePrune = true →
      Matrix.trace (halfTurnMat p.view * p.relativeRotation * G) ≤ Matrix.trace p.relativeRotation)
    (hfit : FitsWithin 0 p S) : w = 0 := by
  set u₀ := p.view
  set ξ := frameCoord st u₀ 2
  have hξ : ξ ≠ 0 := hx.ne'
  set t₁ := frameCoord st u₀ 0 / ξ
  set t₂ := frameCoord st u₀ 1 / ξ
  have ht₁ : |t₁| ≤ pr.mu0 := by
    simp only [t₁]; rw [abs_div, abs_of_pos hx, div_le_iff₀ hx]; exact he1
  have ht₂ : |t₂| ≤ pr.mu0 := by
    simp only [t₂]; rw [abs_div, abs_of_pos hx, div_le_iff₀ hx]; exact he2
  have hu : kv st.x + t₁ • kv st.e1 + t₂ • kv st.e2 = (1 / ξ) • u₀ := by
    have hd := decomp_frame st hF u₀
    conv_rhs => rw [hd]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t₁, t₂]
    field_simp
    ring
  obtain ⟨id, hid, y, hy, hU, hW, hFe⟩ :=
    cap_cover st pr zOf hz htie hF.1 hS hmcm t₁ t₂ ht₁ ht₂ (frameCoord st w) hw
  rw [hu] at hU
  rw [← decomp_frame st hF w] at hW
  rcases hgood id hid y hy with ⟨hfe, hcone⟩ | ⟨hp, htr⟩ | hw0 | ⟨vk, hvk, vk', hvk', c, hwit⟩
  · exact absurd hcone (hFe hfe)
  · rw [hU, hW, halfTurnMat_smul (1 / ξ) (by positivity) u₀] at htr
    have : cayleyMatrix (w 0) (w 1) (w 2) = p.relativeRotation := hR.symm
    rw [this] at htr
    exact absurd (hcell hp) (not_le.mpr htr)
  · rwa [hW] at hw0
  · exfalso
    rw [hU, hW] at hwit
    set u := (1 / ξ) • u₀
    set d := rcross u c
    set Rm := cayleyMatrix (w 0) (w 1) (w 2)
    have hD : 0 < 1 + rdot w w := by linarith [rdot_self_nonneg w]
    have hRvk : ∀ vj ∈ V, ∀ vj' ∈ V, rdot vj d - rdot vj' d <
        rdot (Rm.mulVec vk) d - rdot (Rm.mulVec vk') d := by
      intro vj hvj vj' hvj'
      have h := hwit vj hvj vj' hvj'
      unfold witnessValue at h
      rw [← cayley_mulVec] at h
      have e1 : rdot ((1 + rdot w w) • Rm.mulVec (vk - vk')) d =
          (1 + rdot w w) * (rdot (Rm.mulVec vk) d - rdot (Rm.mulVec vk') d) := by
        rw [Matrix.mulVec_sub]
        simp only [rdot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      have e2 : rdot (vj - vj') d = rdot vj d - rdot vj' d := by
        simp only [rdot, Pi.sub_apply]; ring
      rw [e1, e2, ← mul_sub] at h
      linarith [(mul_pos_iff_of_pos_left hD).mp h]
    classical
    have hne : V.toFinset.Nonempty := ⟨vk, List.mem_toFinset.mpr hvk⟩
    obtain ⟨vm, hvm, hmax⟩ := Finset.exists_max_image V.toFinset (fun v => rdot v d) hne
    obtain ⟨vn, hvn, hmin⟩ := Finset.exists_min_image V.toFinset (fun v => rdot v d) hne
    have hmulE : ∀ v : Fin 3 → ℝ, Rm.toEuclideanLin (toEuc v) = toEuc (Rm.mulVec v) := by
      intro v; simp [Matrix.toLpLin_apply, toEuc]
    have hview : (p.outerRot.val.toEuclideanLin (toEuc d)) 2 = 0 := by
      have h2 : (p.outerRot.val.toEuclideanLin (toEuc d)) 2 = rdot u₀ d := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, toEuc, rdot, u₀,
          MatrixPose.view]
      have hud : rdot u d = 0 := rdot_rcross_self u c
      have : rdot u₀ d = ξ * rdot u d := by
        simp only [u, rdot, Pi.smul_apply, smul_eq_mul]; field_simp
      rw [h2, this, hud, mul_zero]
    have h := width_le_of_fits hfit (toEuc d) hview (Mp := rdot vm d) (Mm := -rdot vn d) (vk := toEuc vk) (vk' := toEuc vk')
      (by
        rw [hSdef]
        apply inner_le_of_mem_convexHull
        rintro v ⟨vj, hvj, rfl⟩
        rw [inner_toEuc, rdot_comm]
        exact hmax vj (List.mem_toFinset.mpr hvj))
      (by
        rw [hSdef]
        intro v hv
        have := inner_le_of_mem_convexHull (-(toEuc d)) (-rdot vn d) (T := {v | ∃ vj ∈ V, v = toEuc vj})
          (by
            rintro v ⟨vj, hvj, rfl⟩
            rw [inner_neg_left, inner_toEuc, rdot_comm]
            exact neg_le_neg (hmin vj (List.mem_toFinset.mpr hvj))) v hv
        rwa [inner_neg_left] at this)
      (by rw [hSdef]; exact subset_convexHull ℝ _ ⟨vk, hvk, rfl⟩)
      (by rw [hSdef]; exact subset_convexHull ℝ _ ⟨vk', hvk', rfl⟩)
    rw [hR, hmulE, hmulE, inner_toEuc, inner_toEuc, rdot_comm d, rdot_comm d] at h
    linarith [hRvk vm (List.mem_toFinset.mp hvm) vn (List.mem_toFinset.mp hvn)]

/-! ### The strict check of a leaf -/

/-- The blow-up radii of a chart: `μ`, and for the cones the radius of the cone. -/
def blowVars (id : ChartId) : Fin 5 → Bool := fun i => decide (i = 0) || (isCone id && decide (i = 2))

/-- `q` is positive at the points of the box with positive blow-up radii: The Bernstein coefficients are nonnegative, and `q` is
positive at the corners with positive blow-up radii. -/
def strictOk (id : ChartId) (q : NPoly 5) (box : Box) : Bool :=
  decide (0 ≤ NPoly.lowerDeg 5 (degs q) q box) && NPoly.cornerPos 5 (degs q) (blowVars id) q box

theorem strictOk_sound {id : ChartId} {q : NPoly 5} {box : Box} (h : strictOk id q box = true) (hb : ∀ i, 0 ≤ (box i).2)
    {y : Fin 5 → ℝ} (hy : InBoxR box y) (h0 : 0 < y 0) (h2 : isCone id = true → 0 < y 2) : 0 < NPoly.eval 5 q y := by
  simp only [strictOk, Bool.and_eq_true, decide_eq_true_eq] at h
  refine cornerPos_sound 5 _ _ q box y hb hy h.1 h.2 fun i hi => ?_
  simp only [blowVars, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
  rcases hi with rfl | ⟨hc, rfl⟩
  · exact h0
  · exact h2 hc

/-- Positive divided polynomials make the witness polynomials positive, off the blow-up centers. -/
theorem witnessPoly_pos (ch : Chart) (id : ChartId) (V : Array KVec) (vk c : KVec) (y : Fin 5 → ℝ)
    (hmu : 0 < y 0) (ht : isCone id = true → 0 < y 2) (hQ : ∀ q ∈ witnessPolys ch id V vk c, 0 < NPoly.eval 5 q y) :
    ∀ vj ∈ V, 0 < NPoly.eval 5 (witnessPoly (witnessParts ch.u ch.w vk c) vj) y := by
  intro vj hvj
  set p := witnessPoly (witnessParts ch.u ch.w vk c) vj
  have h0 := hQ (let q := NPoly.divOut 5 0 64 p; if isCone id then NPoly.divOut 5 2 64 q else q)
    (by unfold witnessPolys; exact Array.mem_map.mpr ⟨vj, hvj, rfl⟩)
  obtain ⟨m, hm⟩ := eval_divOut 5 0 y 64 p
  rw [hm]
  apply mul_pos (pow_pos hmu m)
  by_cases hc : isCone id = true
  · simp only [hc, ite_true] at h0
    obtain ⟨n, hn⟩ := eval_divOut 5 2 y 64 (NPoly.divOut 5 0 64 p)
    rw [hn]
    exact mul_pos (pow_pos (ht hc) n) h0
  · simp only [hc] at h0
    simpa using h0

/-- The data of a witness on a chart: the vertices, the direction, and the divided polynomials that are not already positive on
the root box. -/
def witDataS (c : CapCert) (id : ChartId) (wi : ℕ) : Option (Array (NPoly 5)) :=
  match c.wits[wi]? with
  | some (k, k', cv) =>
    match c.verts[k]?, c.verts[k']? with
    | some vk, some vk' => some ((witnessPolys (makeChart c.st id) id (pairDiffs c.verts) (ksub vk vk') cv).filter
        fun q => !strictOk id q (rootBox c.st c.pr id))
    | _, _ => none
  | none => none

theorem witDataS_spec {c : CapCert} {id : ChartId} {wi : ℕ} {Q : Array (NPoly 5)} (h : witDataS c id wi = some Q) :
    ∃ vk ∈ c.verts, ∃ vk' ∈ c.verts, ∃ cv : KVec, Q =
      (witnessPolys (makeChart c.st id) id (pairDiffs c.verts) (ksub vk vk') cv).filter
        fun q => !strictOk id q (rootBox c.st c.pr id) := by
  rcases hw : c.wits[wi]? with _ | ⟨k, k', cv⟩
  · simp only [witDataS, hw] at h; cases h
  · rcases hv : c.verts[k]? with _ | vk
    · simp only [witDataS, hw, hv] at h; cases h
    · rcases hv' : c.verts[k']? with _ | vk'
      · simp only [witDataS, hw, hv, hv'] at h; cases h
      · simp only [witDataS, hw, hv, hv', Option.some.injEq] at h
        exact ⟨vk, Array.mem_of_getElem? hv, vk', Array.mem_of_getElem? hv', cv, h.symm⟩

/-- The witness data of a chart, for the witnesses that the tree uses. -/
def cacheS (c : CapCert) (id : ChartId) (t : CTree) : Array (Option (Array (NPoly 5))) :=
  let used := t.leafIds
  (Array.range c.wits.size).map fun wi => if used.contains wi then witDataS c id wi else none

theorem cacheS_spec {c : CapCert} {id : ChartId} {t : CTree} {wi : ℕ} {Q : Array (NPoly 5)}
    (h : (cacheS c id t)[wi]? = some (some Q)) : witDataS c id wi = some Q := by
  rw [cacheS, Array.getElem?_map, Array.getElem?_range] at h
  split_ifs at h with hwi
  · simp only [Option.map_some, Option.some.injEq] at h
    split_ifs at h with hu
    exact h
  · simp at h

def leafCheckS (id : ChartId) (cache : Array (Option (Array (NPoly 5)))) (wi : ℕ) (box : Box) : Bool :=
  match cache[wi]? with
  | some (some Q) => Q.all fun q => strictOk id q box
  | _ => false

/-- The strict check of a tree, with a given cache of witness data. -/
def treeCheckS (c : CapCert) (id : ChartId) (cache : Array (Option (Array (NPoly 5)))) (t : CTree) (box : Box) : Bool :=
  t.check (leafCheckS id cache) (fun box => c.usePrune && pruneOk c.st id c.Gcol box) (coneOk c.st c.pr id) box

/-- The conditions of a chart apart from its tree. There must be no cone at a tie. -/
def chartHeadS (c : CapCert) (id : ChartId) : Bool :=
  decide (∀ i : Fin 5, 0 ≤ (rootBox c.st c.pr id i).2) && decide (id.axis < 3) && decide (id.side < 4) &&
    decide (id.kind ≠ .mcone)

/-- The conditions of `CapCert.check` that do not concern single charts. -/
def CapCert.headS (c : CapCert) : Bool :=
  decide (0 < c.verts.size) && c.zList.all (fun e => decide (0 < e.2)) && frameCheck c.st &&
    (c.charts.map (·.1) == chartList c.st c.pr c.zOf) && c.tieCheck

/-- The strict check of a cap certificate. -/
def CapCert.checkS (c : CapCert) : Bool :=
  c.headS && c.charts.all fun e => chartHeadS c e.1 &&
    treeCheckS c e.1 (cacheS c e.1 e.2) e.2 (rootBox c.st c.pr e.1)

/-- A strictly checked certificate makes every chart point strictly good. -/
theorem CapCert.checkS_sound (c : CapCert) (h : c.checkS = true) :
    FrameOK c.st ∧ (∀ b, 0 < c.zOf b) ∧ TieOK c.st c.pr c.zOf ∧
      ∀ id ∈ chartList c.st c.pr c.zOf, ∀ y, InBoxR (rootBox c.st c.pr id) y →
        ChartGoodS c.st c.pr (c.verts.toList.map kv) c.usePrune (gMat c.Gcol) id y := by
  simp only [CapCert.checkS, CapCert.headS, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨-, hz⟩, hF⟩, hlist⟩, htc⟩, hall⟩ := h
  have hF' := frameCheck_sound c.st hF
  refine ⟨hF', c.zOf_pos hz, c.tieOK htc, ?_⟩
  intro id hid y hy
  rw [← hlist] at hid
  obtain ⟨⟨id', t⟩, hmem, rfl⟩ := List.mem_map.mp hid
  have hc := List.all_eq_true.mp hall _ hmem
  simp only [chartHeadS, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hw, hax⟩, hside⟩, hnm⟩, htree⟩ := hc
  have hu := rChartU_ne_zero c.st hF' id' hside
  -- The identity rotation at the blow-up centers.
  by_cases hw0 : rChartW c.st id' y = 0
  · exact Or.inr (Or.inr (Or.inl hw0))
  have hpos : 0 < y 0 := (y0_nonneg_of_root c.st c.pr id' y hy).lt_of_ne
    fun h0 => hw0 (rChartW_mu_zero c.st id' y h0.symm)
  have h2pos : isCone id' = true → 0 < y 2 := by
    intro hcone
    have hk : id'.kind = .cone := by
      unfold isCone at hcone; simp only [Bool.or_eq_true, decide_eq_true_eq] at hcone
      exact hcone.resolve_right hnm
    exact (y2_nonneg_of_root_cone c.st c.pr id' hcone hax y hy).lt_of_ne
      fun h0 => hw0 (rChartW_cone_tip c.st id' hk y h0.symm)
  refine CTree.check_sound _ _ _ (fun z => z = y →
      ChartGoodS c.st c.pr (c.verts.toList.map kv) c.usePrune (gMat c.Gcol) id' z)
    ?_ ?_ ?_ t (rootBox c.st c.pr id') hw htree y hy rfl
  · intro wi box hbw hleaf z hyb hz
    rw [hz] at hyb ⊢
    clear hz z
    unfold leafCheckS at hleaf
    split at hleaf
    · next Q hQ =>
      obtain ⟨vk, hvk, vk', hvk', cv, rfl⟩ := witDataS_spec (cacheS_spec hQ)
      refine Or.inr (Or.inr (Or.inr ⟨kv vk, List.mem_map.mpr ⟨vk, Array.mem_toList_iff.mpr hvk, rfl⟩,
        kv vk', List.mem_map.mpr ⟨vk', Array.mem_toList_iff.mpr hvk', rfl⟩, kv cv, ?_⟩))
      have hq : ∀ q ∈ witnessPolys (makeChart c.st id') id' (pairDiffs c.verts) (ksub vk vk') cv, 0 < NPoly.eval 5 q y := by
        intro q hq
        by_cases hr : strictOk id' q (rootBox c.st c.pr id') = true
        · exact strictOk_sound hr hw hy hpos h2pos
        · have hm : q ∈ (witnessPolys (makeChart c.st id') id' (pairDiffs c.verts) (ksub vk vk') cv).filter
              fun q => !strictOk id' q (rootBox c.st c.pr id') := Array.mem_filter.mpr ⟨hq, by simpa using hr⟩
          obtain ⟨i, hi, e⟩ := Array.mem_iff_getElem.mp hm
          have := Array.all_eq_true.mp hleaf i hi
          rw [e] at this
          exact strictOk_sound this hbw hyb hpos h2pos
      have hp := witnessPoly_pos (makeChart c.st id') id' (pairDiffs c.verts) (ksub vk vk') cv _ hpos h2pos hq
      intro vj₁ hvj₁ vj₂ hvj₂
      obtain ⟨vj, hvj, rfl⟩ := List.mem_map.mp hvj₁
      obtain ⟨vj', hvj', rfl⟩ := List.mem_map.mp hvj₂
      have := hp _ (mem_pairDiffs (Array.mem_toList_iff.mp hvj) (Array.mem_toList_iff.mp hvj'))
      rwa [eval_chart_witnessPoly, kv_ksub, kv_ksub] at this
    · exact absurd hleaf (by simp)
  · intro box hbw hprune z hyb hz
    rw [hz] at hyb ⊢
    simp only [Bool.and_eq_true] at hprune
    exact Or.inr (Or.inl ⟨hprune.1, pruneOk_sound c.st id' c.Gcol box hprune.2 hbw _ hyb hpos h2pos
      (rdot_self_ne_zero_of_ne (hu _))⟩)
  · intro box _ hcone z hyb hz
    rw [hz] at hyb ⊢
    exact Or.inl (coneOk_sound c.st c.pr id' box hcone _ hyb)

/-- **Fits with contact in a cap**: With a strictly checked certificate, the only one in the region of the cap is the
identity. -/
theorem CapCert.eq_zero_of_fits (c : CapCert) (hc : c.checkS = true) (hS : 2 ≤ c.st.strongScale)
    (hmcm : 1 ≤ c.st.mcm) (S : Set ℝ³) (hSdef : S = convexHull ℝ {v | ∃ vj ∈ c.verts.toList.map kv, v = toEuc vj})
    (p : MatrixPose)
    (hx : 0 < frameCoord c.st p.view 2)
    (he1 : |frameCoord c.st p.view 0| ≤ c.pr.mu0 * frameCoord c.st p.view 2)
    (he2 : |frameCoord c.st p.view 1| ≤ c.pr.mu0 * frameCoord c.st p.view 2)
    (w : Fin 3 → ℝ) (hR : p.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2))
    (hw : ∀ i, |frameCoord c.st w i| ≤ (c.st.range i : ℝ) * (c.pr.mu0 : ℝ) ^ isoWt i)
    (hcell : c.usePrune = true →
      Matrix.trace (halfTurnMat p.view * p.relativeRotation * gMat c.Gcol) ≤ Matrix.trace p.relativeRotation)
    (hfit : FitsWithin 0 p S) : w = 0 := by
  obtain ⟨hF, hz, htie, hgood⟩ := c.checkS_sound hc
  exact cap_pose_eq_zero c.st c.pr c.zOf hz htie hF hS hmcm _ c.usePrune (gMat c.Gcol) hgood S
    hSdef p hx he1 he2 w hR hw hcell hfit

/-! ### The check in parallel -/

/-- The subtrees at depth `d` (or the leaves above it), with their boxes. -/
def treeParts : ℕ → CTree → Box → List (CTree × Box)
  | d + 1, .split a l r, b => treeParts d l (half b a false) ++ treeParts d r (half b a true)
  | _, t, b => [(t, b)]

theorem check_treeParts (L : ℕ → Box → Bool) (P C : Box → Bool) : ∀ (d : ℕ) (t : CTree) (b : Box),
    (treeParts d t b).all (fun e => e.1.check L P C e.2) = t.check L P C b
  | 0, t, b => by simp [treeParts]
  | d + 1, .split a l r, b => by
    simp only [treeParts, List.all_append, CTree.check]
    rw [check_treeParts L P C d l, check_treeParts L P C d r]
  | _ + 1, .leaf _, b => by simp [treeParts]
  | _ + 1, .prune, b => by simp [treeParts]
  | _ + 1, .cone, b => by simp [treeParts]
  | _ + 1, .fail, b => by simp [treeParts]

/-- The strict check of one chart, with its subtrees at depth `d` as parallel tasks. -/
def chartParS (c : CapCert) (d : ℕ) (e : ChartId × CTree) : Bool :=
  let cache := cacheS c e.1 e.2
  let parts := (treeParts d e.2 (rootBox c.st c.pr e.1)).toArray
  chartHeadS c e.1 && ParallelBool.allParB (fun k => match parts[k]? with
    | some s => treeCheckS c e.1 cache s.1 s.2
    | none => true) parts.size parts.size

theorem chartParS_sound {c : CapCert} {d : ℕ} {e : ChartId × CTree} (h : chartParS c d e = true) :
    (chartHeadS c e.1 && treeCheckS c e.1 (cacheS c e.1 e.2) e.2 (rootBox c.st c.pr e.1)) = true := by
  simp only [chartParS, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have hall := ParallelBool.all_of_parB h.2
  unfold treeCheckS
  rw [← check_treeParts _ _ _ d, List.all_eq_true]
  intro s hs
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
  have := hall k (by simpa using (List.getElem?_eq_some_iff.mp hk).1)
  simpa only [List.getElem?_toArray, hk, treeCheckS] using this

/-- `CapCert.checkS`, with parallel tasks in each chart. -/
def CapCert.checkParS (c : CapCert) (d : ℕ) : Bool := c.headS && c.charts.all (chartParS c d)

theorem CapCert.checkS_of_par {c : CapCert} {d : ℕ} (h : c.checkParS d = true) : c.checkS = true := by
  simp only [CapCert.checkParS, CapCert.checkS, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun e he => by simpa only [Bool.and_eq_true] using chartParS_sound (h.2 e he)⟩

end Noperts.Pipeline.Cap
