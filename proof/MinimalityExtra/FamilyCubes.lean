module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.FamilyCubeMarginSound
public import MinimalityExtra.FamilyDomain
public import MinimalityExtra.FamilyNeighborhood

/-!
# Near a region of the Septopert's family, only the family can have Noperts

`exists_uniform`: a property that holds near every point of a compact set holds in a neighborhood of one size.
With `Cube.oddServed_of_cubeOK` and `locallyUnique_of_oddServed` this gives
`septopertFamilyIsLocallyUnique_of_tables`.  Its hypothesis `CubeTablesValid` is checked by the program
`checkSeptopertFamilyCubes`.  With `Cube.Strong.of_cubeSizeOK` we get `symmetricNopertsAreUniqueWithin_of_tables`; the program
`checkSeptopertFamilyWithin` checks its hypothesis `CubeTablesValidFor 800`.  The optional library `SeptopertFamilyKernel` proves the same without a hypothesis: there
the kernel checks the tables.
-/

@[expose] public section

namespace NearSept

/-- A property that holds near every point of a compact set holds in a neighborhood of one size. -/
theorem exists_uniform {Y : Type*} [PseudoMetricSpace Y] {S : Set Y} (hS : IsCompact S) {P : Y → Prop}
    (h : ∀ x ∈ S, ∃ ε > 0, ∀ y, dist y x < ε → P y) : ∃ ε > 0, ∀ x ∈ S, ∀ y, dist y x < ε → P y := by
  have hU : S ⊆ interior {y | P y} := fun x hx => by
    obtain ⟨ε, hε, H⟩ := h x hx
    exact mem_interior.mpr ⟨Metric.ball x ε, fun y hy => H y hy, Metric.isOpen_ball, Metric.mem_ball_self hε⟩
  obtain ⟨ε, hε, H⟩ := hS.exists_thickening_subset_open isOpen_interior hU
  exact ⟨ε, hε, fun x hx y hy => interior_subset (H (Metric.mem_thickening_iff.mpr ⟨x, hx, hy⟩))⟩

namespace Cube

/-- `(c - a) (b - h) + (d - b) (h - a)`; it is not 0 if the vertices 0, 3 and 6 are not on a line. -/
def spreadQ (M : Mem) : Q10 :=
  (⟨M.c.sub M.a, M.d.sub M.b, ⟨0, 0, 0, 0⟩⟩ : L3).dot ⟨M.b.sub M.h, M.h.sub M.a, ⟨0, 0, 0, 0⟩⟩

theorem spreadQ_pos : ∀ c ∈ centres, (spreadQ (member c)).pos = true := by decide +kernel

theorem spread {c : I3} (hc : c ∈ centres) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : Spread ((member c).pt t) := by
  have h := Q10.pos_sound (spreadQ_pos c hc) ht
  rw [spreadQ, L3.dot_ev] at h
  have e : ∀ u v : L4, (u.sub v).ev t = u.ev t - v.ev t := fun u v => by
    simp only [L4.sub, L4.ev]; push_cast; ring
  simp only [e] at h
  have e0 : (⟨0, 0, 0, 0⟩ : L4).ev t = 0 := by simp [L4.ev]
  rw [e0] at h
  rw [Mem.pt_eq]
  simp only [Spread, fam]
  simp
  intro h'
  linarith

end Cube
end NearSept

namespace MinimalityExtra
open NearSept NearSept.Cube

theorem mem_centres : ∀ c ∈ septopertFamilyCubes, (⟨c.1, c.2.1, c.2.2⟩ : Cube.I3) ∈ centres := by decide +kernel

theorem familyMember_eq (c : ℤ × ℤ × ℤ) (p : Fin 3 → ℝ) : septopertFamilyMember p =
    (member ⟨c.1, c.2.1, c.2.2⟩).pt ![(p 0 - c.1) / 16, (p 1 - c.2.1) / 16, (p 2 - c.2.2) / 16] := by
  rw [Mem.pt_eq]
  funext j; ext k
  fin_cases j <;> fin_cases k <;> simp [septopertFamilyMember, fam, member, L4.ev] <;> ring

theorem continuous_familyMember : Continuous septopertFamilyMember := by
  refine continuous_pi fun j => ?_
  have h : Continuous fun p => fun k => septopertFamilyMember p j k := continuous_pi fun k => by
    fin_cases j <;> fin_cases k <;> simp [septopertFamilyMember] <;> fun_prop
  exact (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp h

/-- **Near these solids, only solids with the symmetry can be Noperts**, if every mirror-odd displacement opens every solid of
the 49 cubes. -/
theorem septopertFamilyIsLocallyUnique_of_served
    (hS : ∀ c ∈ centres, ∀ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) → NearSept.OddServed ((member c).pt t)) : SeptopertFamilyIsLocallyUnique := by
  let B : ℤ × ℤ × ℤ → Set (Fin 3 → ℝ) := fun c =>
    Set.Icc ![(c.1 - 16 : ℝ), c.2.1 - 16, c.2.2 - 16] ![(c.1 + 16 : ℝ), c.2.1 + 16, c.2.2 + 16]
  have hK : IsCompact (septopertFamilyMember '' ⋃ c ∈ septopertFamilyCubes.toFinset, B c) :=
    ((Finset.isCompact_biUnion _) fun _ _ => isCompact_Icc).image continuous_familyMember
  obtain ⟨ε, hε, H⟩ := exists_uniform hK (P := fun w => IsRupert (Finset.univ.image w) ∨
      ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k) (by
    rintro _ ⟨p, hp, rfl⟩
    simp only [Set.mem_iUnion, List.mem_toFinset] at hp
    obtain ⟨c, hc, h1, h2⟩ := hp
    have ht : ∀ i, |(![(p 0 - c.1) / 16, (p 1 - c.2.1) / 16, (p 2 - c.2.2) / 16] : Fin 3 → ℝ) i| ≤ 1 := by
      have a0 := h1 0; have a1 := h1 1; have a2 := h1 2
      have b0 := h2 0; have b1 := h2 1; have b2 := h2 2
      simp at a0 a1 a2 b0 b1 b2
      intro i
      rw [abs_le]
      fin_cases i <;> simp <;> constructor <;> linarith
    rw [familyMember_eq c p]
    obtain ⟨ε, hε, H⟩ := locallyUnique_of_oddServed ⟨_, _, _, _, _, Mem.pt_eq _ _⟩ (spread (mem_centres c hc) ht)
      (hS _ (mem_centres c hc) _ ht)
    exact ⟨ε, hε, fun w hw => H w fun i => by
      rw [← dist_eq_norm]; exact (dist_le_pi_dist w _ i).trans_lt hw⟩)
  refine ⟨ε, hε, fun c hc p hp w hw => H _ ⟨p, ?_, rfl⟩ w ?_⟩
  · simp only [Set.mem_iUnion, List.mem_toFinset]
    have h0 := abs_le.mp hp.1; have h1 := abs_le.mp hp.2.1; have h2 := abs_le.mp hp.2.2
    refine ⟨c, hc, fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith
  · rw [dist_pi_lt_iff hε]
    exact fun i => by rw [dist_eq_norm]; exact hw i

/-- **Near these solids, only solids with the symmetry can be Noperts**, given the checked tables. -/
theorem septopertFamilyIsLocallyUnique_of_tables (hT : CubeTablesValid) : SeptopertFamilyIsLocallyUnique :=
  septopertFamilyIsLocallyUnique_of_served fun c hc _ ht => let ⟨_, _, h⟩ := hT c hc; oddServed_of_cubeOK h ht

/-- The edge between two vertices of the family is not too long. -/
theorem edge_le : ∀ c ∈ septopertFamilyCubes, |c.1| ≤ 1000 ∧ |c.2.1| ≤ 1000 := by decide +kernel

theorem dist_member {c : ℤ × ℤ × ℤ} (hc : c ∈ septopertFamilyCubes) {t : Fin 3 → ℝ} (h0 : |t 0 - c.1| ≤ 16) (h1 : |t 1 - c.2.1| ≤ 16) :
    dist (septopertFamilyMember t 0) (septopertFamilyMember t 1) ≤ 400000000 := by
  obtain ⟨b0, b1⟩ := edge_le c hc
  have b0 : |(c.1 : ℝ)| ≤ 1000 := by exact_mod_cast b0
  have b1 : |(c.2.1 : ℝ)| ≤ 1000 := by exact_mod_cast b1
  rw [abs_le] at *
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  simp [septopertFamilyMember]
  have k : ∀ y : ℝ, -200000000 ≤ y → y ≤ 200000000 → y ^ 2 ≤ 200000000 ^ 2 := fun y h h' => sq_le_sq' h h'
  have k1 := k (-94063800 + 17512 * t 0 - (32765100 + 1029 * t 0 + 15463 * t 1)) (by linarith) (by linarith)
  have k2 := k (32765100 + 1029 * t 0 + 15463 * t 1 - (-94063800 + 17512 * t 0)) (by linarith) (by linarith)
  linarith

/-- This follows from local uniqueness in the cubes. -/
theorem symmetricNopertsAreLocallyUnique_of_family (h : SeptopertFamilyIsLocallyUnique) :
    SymmetricNopertsAreLocallyUnique := by
  obtain ⟨ε, hε, H⟩ := h
  refine ⟨ε / 400000000, by positivity, fun a p q hS hL w hw => ?_⟩
  obtain ⟨c, hc, t, ht, s, g, hs, hv⟩ := symmetricNopertsLieInCubes a p q hS hL
  have hd : dist (p 0) (p 1) ≤ s * 400000000 := by
    have e0 : p 0 = g (s • septopertFamilyMember t 0) := hv 0
    have e1 : p 1 = g (s • septopertFamilyMember t 1) := hv 1
    rw [e0, e1, g.dist_map, dist_smul₀, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (dist_member hc ht.1 ht.2.1) hs.le
  let w' : Fin 7 → ℝ³ := fun i => s⁻¹ • g.symm (w i)
  have ew : ∀ i, w i = g (s • w' i) := fun i => by
    simp only [w', smul_inv_smul₀ hs.ne', AffineIsometryEquiv.apply_symm_apply]
  have h1 : ∀ i, ‖w' i - septopertFamilyMember t i‖ < ε := fun i => by
    have h2 := hw i
    rw [hv, ew, ← dist_eq_norm, g.dist_map, dist_smul₀, Real.norm_eq_abs, abs_of_pos hs] at h2
    rw [← dist_eq_norm]
    have h3 : ε / 400000000 * dist (p 0) (p 1) ≤ s * ε :=
      (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)
    exact lt_of_mul_lt_mul_left (h2.trans_le h3) hs.le
  rcases H c hc t ht w' h1 with h2 | ⟨f, hf⟩
  · left
    have h3 := NearSept.Domain.image_affine g (w := fun i => s • w' i) (by
      have := Noperts.Pipeline.isRupert_image_smul s hs.ne' _ h2
      rwa [Finset.image_image] at this)
    simpa only [← ew] using h3
  · right
    refine ⟨g.symm.trans (f.linearIsometryEquiv.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℝ³ (s • f 0))), fun π i => ?_⟩
    obtain ⟨j, hj⟩ := hf π i
    refine ⟨j, fun k => ?_⟩
    have key : ∀ i, (g.symm.trans (f.linearIsometryEquiv.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℝ³ (s • f 0)))) (w i) =
        s • f (w' i) := fun i => by
      have h3 := f.map_vadd 0 (w' i)
      simp only [vadd_eq_add, add_zero] at h3
      rw [ew i, h3]
      simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, map_smul, smul_add]
      rw [add_comm]
    rw [key, key]
    simp only [PiLp.smul_apply, hj k]

/-- **One `ε` for all symmetric Noperts with the faces of the Septopert**, given the checked tables. -/
theorem symmetricNopertsAreLocallyUnique_of_tables (hT : CubeTablesValid) :
    SymmetricNopertsAreLocallyUnique :=
  symmetricNopertsAreLocallyUnique_of_family (septopertFamilyIsLocallyUnique_of_tables hT)

/-- The two descriptions of the solids of a cube agree. -/
theorem solid_eq_pt (c : Cube.I3) (t : Fin 3 → ℝ) : (familyCube ⟨c.x, c.y, c.z⟩).solid t = (member c).pt t := by
  rw [SolidFamily.solid_eq, Mem.pt_eq]
  simp only [familyCube, Box.family, member, AffineFn.eval, L4.ev]
  push_cast
  congr 1

/-- **`SeptopertFamilyIsUniqueWithin120`**, given the checked tables. -/
theorem septopertFamilyIsUniqueWithin120_of_tables (hT : CubeTablesValidFor 800) : SeptopertFamilyIsUniqueWithin120 :=
  septopertFamilyIsUniqueWithin120_of_halfOpensWithin fun c hc t ht => by
    have hc' : (⟨c.x, c.y, c.z⟩ : Cube.I3) ∈ centres :=
      (by decide +kernel : ∀ c ∈ cubeCenters, (⟨c.x, c.y, c.z⟩ : Cube.I3) ∈ centres) c hc
    obtain ⟨u, T, hT⟩ := hT _ hc'
    refine ⟨⟨u.a, u.b, u.c, u.d, u.e, u.f⟩, fun x h0 hu hx => ?_⟩
    have := Strong.of_cubeSizeOK (by norm_num) hT h0 (by simpa [Int6.form_apply, V6.form_apply] using hu) (by exact_mod_cast hx) ht
    rwa [← solid_eq_pt] at this

/-- **The size of the neighborhood of all symmetric Noperts with the faces of the Septopert**, given the checked tables. -/
theorem symmetricNopertsAreUniqueWithin_of_tables (hT : CubeTablesValidFor 800) : SymmetricNopertsAreUniqueWithin :=
  symmetricNopertsAreUniqueWithin_of_family (septopertFamilyIsUniqueWithin120_of_tables hT)

end MinimalityExtra
