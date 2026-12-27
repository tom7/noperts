module

public import MinimalityExtra.ThreefoldForcesWide
public import MinimalityExtra.NearSeptopertClassic
import Mathlib.Tactic

/-!
# A region of solids around Septopert Classic that are not locally Rupert

`not_isLocallyRupert_of_views`: a solid `cap x z p` that is rigid to first order at all views except the normals of its mirrors is not locally Rupert. Passages
that tend to the trivial position have a limit view. It is not rigid, so it is the normal of a mirror, and there `mirror_cap` applies.

`not_isLocallyRupert_of_systems` is the case where the views are rigid because of forces (`Systems`). `solidC x z c` are the same solids with rational coordinates.
They are not locally Rupert for parameters in the interior of one of the tetrahedra `InT0` and `InT1` (`not_isLocallyRupert_solidC`). `InT0` is given by four linear
inequalities (`inT0_iff`), and so is `InT1` (`inT1_iff`). Septopert Classic satisfies those of `InT0` (`inT0_classic`).
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace Matrix

namespace ThreefoldRigid

open MinimalityExtra Robust ThreefoldNear MirrorCap

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

variable {x z g : ℝ} {p : Fin 3 → ℝ³}

/-- **From the limit views to the solid.** If passages of `cap x z p` cannot tend to a pose whose view is not the normal of a mirror, the solid is not locally Rupert.
It may be scaled and shifted. -/
theorem not_isLocallyRupert_of_limits (hz : 0 < z) (hzx : z < x) (hx1 : x < 1) (hxz : 1 < 2 * x + z) (hg : |g| < 1 / 4)
    (hside : g = 0 ∨ g < 0 ∧ 1 ≤ 2 * x ∧ 0 ≤ g * z + (1 + g) / 2 * (2 * x - 1) ∧ 0 < z + g * (2 * x - 1)) (hp : Sym g p)
    (hno : ∀ R ∈ SO3, ¬ MirrorNormal p (view R) → ∀ (Ri Ro : ℕ → M₃) (o : ℕ → ℝ²), (∀ k, Ri k ∈ SO3) → (∀ k, Ro k ∈ SO3) → Tendsto Ri atTop (𝓝 R) →
      Tendsto Ro atTop (𝓝 R) → (∀ k, Pass (cap x z p) (Ri k) (o k) (Ro k)) → False) {s : ℝ} (hs : 0 < s) (a : ℝ³) :
    ¬ IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  intro hL
  have key : ∀ k : ℕ, ∃ Ri ∈ SO3, ∃ Ro ∈ SO3, ∃ o, (∀ i j, |(Ri - Ro) i j| < 1 / ((k : ℝ) + 1)) ∧ Pass (cap x z p) Ri o Ro := by
    intro k
    obtain ⟨Ri, hRi, o, Ro, hRo, hd, -, hsub⟩ := hL _ (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    exact ⟨Ri, hRi, Ro, hRo, _, hd, Pass.unscale hs (pass_of_subset hsub)⟩
  choose Ri hRi Ro hRo o hd hP using key
  obtain ⟨R, hR, φ, hφ, lR⟩ := isCompact_SO3.tendsto_subseq hRo
  have ld : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact squeeze_zero_norm (fun k => (hd k i j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  replace ld := ld.comp hφ.tendsto_atTop
  by_cases hdeg : MirrorNormal p (view R)
  swap
  · exact hno R hR hdeg _ _ _ (fun k => hRi (φ k)) (fun k => hRo (φ k)) (by simpa using ld.add lR) lR fun k => hP _
  obtain ⟨i, j, hij, c, hc⟩ := hdeg
  obtain ⟨ρ, rfl, rfl⟩ := exists_perm i j hij
  have hU := sh_eq_zero_of_view hR hc
  obtain ⟨δ, hδ, H⟩ := mirror_cap hz hzx hx1 hxz hg hside
  have lU : Tendsto (fun k => sh (Ro (φ k)) (p (ρ 0) - p (ρ 2))) atTop (𝓝 0) := by
    rw [← hU]; exact tendsto_sh lR tendsto_const_nhds
  have hUs : ∀ᶠ k in atTop, ‖sh (Ro (φ k)) (p (ρ 0) - p (ρ 2))‖ < δ := lU.norm.eventually (gt_mem_nhds (by simpa using hδ))
  have hDs : ∀ᶠ k in atTop, ‖Ri (φ k) - Ro (φ k)‖ < δ := ld.norm.eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨k, k4, k5⟩ := (hUs.and hDs).exists
  have hPρ := Pass.range (hP (φ k)) (cap_perm _ _ _ ρ) (cap_perm' _ _ _ ρ)
  have e0 : ∀ y : ℝ, |y - y| < δ := fun y => by simpa using hδ
  obtain ⟨o0, hr⟩ := H _ _ _ (e0 x) (e0 z) (e0 g) _ _ _ (hp.perm ρ).edges _ (hRi (φ k)) _ (hRo (φ k))
    (fun i => (PiLp.norm_apply_le _ i).trans_lt k4) (fun i j => (Matrix.norm_lt_iff hδ).1 k5 i j) _ (Pass.hull hPρ)
  rw [o0] at hPρ
  rcases hr with hr | ⟨r0, r1, r2⟩
  · exact Pass.false_of_eq hPρ fun j => ⟨j, by rw [hr]⟩
  · refine Pass.false_of_eq hPρ fun j => ⟨MirrorCap.flip j, ?_⟩
    fin_cases j <;> simp only [cap, ArcCap.capSolid, MirrorCap.flip, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      ArcCap.sh_zero_right, ArcCap.sh_add_right, ArcCap.sh_smul_right, r0, r1, r2] <;> abel

/-- **From rigid views to the solid.** -/
theorem not_isLocallyRupert_of_views (hz : 0 < z) (hzx : z < x) (hx1 : x < 1) (hxz : 1 < 2 * x + z) (hg : |g| < 1 / 4)
    (hside : g = 0 ∨ g < 0 ∧ 1 ≤ 2 * x ∧ 0 ≤ g * z + (1 + g) / 2 * (2 * x - 1) ∧ 0 < z + g * (2 * x - 1)) (hp : Sym g p)
    (hrig : ∀ u, u ≠ 0 → ¬ MirrorNormal p u → RigidAt (cap x z p) u) {s : ℝ} (hs : 0 < s) (a : ℝ³) :
    ¬ IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) :=
  not_isLocallyRupert_of_limits hz hzx hx1 hxz hg hside hp (fun _ hR hdeg _ _ _ hRi hRo lRi lRo hP =>
    (hrig _ (view_ne hR) hdeg).no_limit hR lRo (fun _ => tendsto_const_nhds) hRi hRo (by simpa using lRi.sub lRo) hP) hs a

/-! ### The tetrahedron of parameters -/

theorem InT0.tight (h : InT0 x z g) : 14 * z < 9 * (2 * x - 1) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, h1, hx, hz, hg⟩ := h
  linarith

theorem InT0.neg (h : InT0 x z g) : g < 0 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, h1, hx, hz, hg⟩ := h
  linarith

theorem InT1.neg (h : InT1 x z g) : g < 0 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, h1, hx, hz, hg⟩ := h
  linarith

/-- The four faces of the tetrahedron. -/
theorem inT0_iff : InT0 x z g ↔ 84000 * x + 45000 * z + 59000 * g < 79003 ∧ 285181 < 243000 * x + 351000 * z + 506000 * g ∧
    127841 < 270000 * x - 297000 * z - 23000 * g ∧ g < -1 / 1000 := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, h1, hx, hz, hg⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(79003 - 84000 * x - 45000 * z - 59000 * g) / 1374, (243000 * x + 351000 * z + 506000 * g - 285181) / 6183,
      (270000 * x - 297000 * z - 23000 * g - 127841) / 12366, (-1000 * g - 1) / 27, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **From forces to the solid.** If the 55 cones are loaded, the solid is not locally Rupert. -/
theorem not_isLocallyRupert_of_systems (R : Rough x z g) (g1 : g < 0) (h : 1 / 2 < x - z) (hW : 14 * z < 9 * (2 * x - 1)) (S : SystemsAt (Loaded x z g) x z) (hp : Sym g p) {s : ℝ} (hs : 0 < s) (a : ℝ³) :
    ¬ IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  obtain ⟨x0, x1, z0, z1, g0, -⟩ := id R
  have h1 : 0 < (g + 1 / 20) * z := mul_pos (by linarith only [g0]) (by linarith)
  have h2 : 0 < (g + 1 / 20) * (2 * x - 1) := mul_pos (by linarith only [g0]) (by linarith)
  exact not_isLocallyRupert_of_views (by linarith) (by linarith only [g1, h, g0]) (by linarith only [g1, x1, g0])
    (by linarith only [g1, h, z0, g0]) (abs_lt.2 ⟨by linarith only [g1, g0], by linarith only [g1, g0]⟩)
    (Or.inr ⟨g1, by linarith, by linarith, by linarith only [g1, x1, z0, g0,
      h2]⟩) hp (fun _ hu hM => rigidAt_of_systems hp R g1 h hW S hu hM) hs a

/-! ### Rational coordinates -/

/-- The solids with the apex `0` and the edges `(-1, c, c), (c, -1, c), (c, c, -1)` at the apex. -/
noncomputable def solidC (x z c : ℝ) : Fin 7 → ℝ³ :=
  ![0, !₂[-1, c, c], !₂[c, -1, c], !₂[c, c, -1],
    !₂[2 * c * x - z, c * x + c * z - x, c * x + c * z - x], !₂[c * x + c * z - x, 2 * c * x - z, c * x + c * z - x],
    !₂[c * x + c * z - x, c * x + c * z - x, 2 * c * x - z]]

/-- The edges divided by their length. -/
noncomputable def edgesC (c : ℝ) : Fin 3 → ℝ³ := fun k => (√(1 + 2 * c ^ 2))⁻¹ • ![!₂[-1, c, c], !₂[c, -1, c], !₂[c, c, -1]] k

theorem sym_edgesC (c : ℝ) : Sym ((c ^ 2 - 2 * c) / (1 + 2 * c ^ 2)) (edgesC c) := by
  have h0 : 0 < 1 + 2 * c ^ 2 := by positivity
  intro i j
  rw [edgesC, edgesC, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt h0.le, inner3, inv_mul_eq_div]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

theorem solidC_eq (x z c : ℝ) : solidC x z c = fun i => 0 + √(1 + 2 * c ^ 2) • cap x z (edgesC c) i := by
  have h0 : √(1 + 2 * c ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have e : ∀ k, √(1 + 2 * c ^ 2) • edgesC c k = ![!₂[-1, c, c], !₂[c, -1, c], !₂[c, c, -1]] k := fun k => smul_inv_smul₀ h0 _
  funext i
  rw [zero_add, cap_eq, pts, ← comb_smul]
  have : ∀ d, comb (edgesC c) (√(1 + 2 * c ^ 2) • d) = d 0 • !₂[-1, c, c] + d 1 • !₂[c, -1, c] + d 2 • !₂[c, c, -1] := by
    intro d
    rw [comb_smul, comb_eq, smul_add, smul_add, smul_comm _ (d 0), smul_comm _ (d 1), smul_comm _ (d 2), e, e, e]; rfl
  rw [this]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [solidC, vt] <;> ring

/-- **No solid with parameters in the interior of one of the two tetrahedra is locally Rupert.** -/
theorem not_isLocallyRupert_solidC {c : ℝ} (h : InT0 x z ((c ^ 2 - 2 * c) / (1 + 2 * c ^ 2)) ∨ InT1 x z ((c ^ 2 - 2 * c) / (1 + 2 * c ^ 2))) :
    ¬ IsLocallyRupert (Finset.univ.image (solidC x z c)) := by
  have hs : 0 < √(1 + 2 * c ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [solidC_eq]
  rcases h with h | h
  · exact not_isLocallyRupert_of_systems h.good.2.1 h.neg h.good.2.2 h.tight (systems h) (sym_edgesC c) hs 0
  · exact not_isLocallyRupert_of_systems h.good.2.1 h.neg h.good.2.2 h.tight (systems1 h) (sym_edgesC c) hs 0

/-- Septopert Classic is one of these solids, scaled and shifted, with the vertices in another order. -/
theorem classic_eq_solidC (i : Fin 7) : classic (![6, 0, 1, 2, 3, 4, 5] i) =
    !₂[-514207, -514207, -514207] + (426431 : ℝ) • solidC (253036491799 / 318920147073) (88035437539 / 318920147073) (841858 / 426431) i := by
  fin_cases i <;> ext k <;> fin_cases k <;> simp [classic, solidC] <;> norm_num

theorem inT0_classic : InT0 (253036491799 / 318920147073) (88035437539 / 318920147073)
    (((841858 / 426431) ^ 2 - 2 * (841858 / 426431)) / (1 + 2 * (841858 / 426431) ^ 2)) := by
  rw [inT0_iff]; norm_num

end ThreefoldRigid
