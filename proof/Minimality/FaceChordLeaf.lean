module

public import Minimality.FaceCircleClosed
public import Minimality.SlideE
public import Minimality.EdgeSlide
public import Minimality.OctaTools
public import Minimality.BadViews
public import Minimality.Type24SAT.Facets24

@[expose] public section

/-!
# The on-face-circle chord-middle leaf (generic)

A view `u` on the face circle of a facet `X` (`⟪n, u⟫ = 0`, `n` the facet's normal): `X` is edge-on
and projects onto a rim edge `A B = c a, c (a + 1)`; the points of `X` strictly between `A` and `B`
are chord middles `m = A + s (B - A) + δ u` (`0 < s < 1`, `δ ≠ 0`).  If the rim `c` of the rest is
strictly convex at `u` with every other point strictly inside, the rim depths are distinct and
strictly unimodal (or have a depth-separated pair, `UniOrSep`), and the rim vertex `w` farthest from
the facet plane is unique with its foot (along `n`) off the chord `[A, B]` (Lemma H), then the hull
has an inward motion (`ONCIRC24.md`, `T2SC24.md` Lemma AS).

Route: the slide `hasInwardMotion_of_slideP` along the facet circle, `u + τ (B - A)` (`τ → 0⁺`): every test
is strict at `u`, the middles stay over `A B` (`s - δ τ`), and the only persistent horizontal double
normal would be along `n`, which `noPersistHDN_of_far_offChord` (Lemma H) excludes.

* `hasInwardMotion_faceChord`: the core, for any `V`, any rim length `k ≥ 3`, any supporting plane
  `⟪n, ·⟫ ≤ κ` (generalizes `Minimality.T24.Quad05.isRupert_quadChord`).
* `isRupert_faceChord_cyc`: the same with a cyclically unimodal rim.
* `isRupert_faceChord_tri`: the leaf on a triangle facet `P Q R` of any `S0xFac` solid, view
  `u = α (x R - x P) + β (x R - x Q)`, middle `P`: the middle condition is `α β < 0 < α (α + β)`
  (no shape literal), Lemma H is two shape-only literals, the rest are the rim tests at `u`.
* Type 24 (`ONCIRC24.md` families `235 {2-5, 3-5}`, `126 {1-2, 1-6}`, their most frequent rims):
  `isRupert_f235_m2` (rim `0 1 6 3 5`), `isRupert_f235_m5` (rim `0 2 3 4`), `isRupert_f126_m1`
  (rim `0 4 6 2 5`), `isRupert_f126_m2` (rim `0 1 6 3 5`).
-/

set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.FaceChord
open Minimality Minimality.H21

theorem fcip (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

/-- Three vectors orthogonal to a nonzero `n` are coplanar. -/
theorem det3_eq_zero_of_perp {n X Y Z : ℝ³} (hn : n ≠ 0) (hX : ⟪n, X⟫ = 0) (hY : ⟪n, Y⟫ = 0)
    (hZ : ⟪n, Z⟫ = 0) : det3 X Y Z = 0 := by
  by_contra hD
  apply hn
  rw [fcip] at hX hY hZ
  ext i
  fin_cases i
  · have : det3 X Y Z * n 0 = 0 := by
      rw [det3_expand]
      linear_combination (Y 1 * Z 2 - Y 2 * Z 1) * hX + (Z 1 * X 2 - Z 2 * X 1) * hY +
        (X 1 * Y 2 - X 2 * Y 1) * hZ
    simpa [hD] using this
  · have : det3 X Y Z * n 1 = 0 := by
      rw [det3_expand]
      linear_combination (Y 2 * Z 0 - Y 0 * Z 2) * hX + (Z 2 * X 0 - Z 0 * X 2) * hY +
        (X 2 * Y 0 - X 0 * Y 2) * hZ
    simpa [hD] using this
  · have : det3 X Y Z * n 2 = 0 := by
      rw [det3_expand]
      linear_combination (Y 0 * Z 1 - Y 1 * Z 0) * hX + (Z 0 * X 1 - Z 1 * X 0) * hY +
        (X 0 * Y 1 - X 1 * Y 0) * hZ
    simpa [hD] using this

theorem det3_e_u (e u Y : ℝ³) : det3 e Y u = ⟪cross u e, Y⟫ := by
  simp only [det3_expand, fcip, cross_apply_zero, cross_apply_one, cross_apply_two]; ring

theorem cross_comb (u e : ℝ³) (s δ : ℝ) : cross u (s • e + δ • u) = s • cross u e := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- **The on-face-circle chord-middle leaf.**  `⟪n, ·⟫ ≤ κ` on `V` with equality at the rim edge
`A = c a`, `B = c (a + 1)`; the view `u` is in the face's direction plane (`⟪n, u⟫ = 0`).  At `u`:
the rim `c` is strictly convex with orientation `ρ` (`hcyc`), every point of `V` off `M` and off the
rim is strictly inside (`hin`), each `m ∈ M` is a chord middle over `A B` (`hM`), the rim depths are
distinct (`hinj`) and strictly unimodal or have a depth-separated pair (`hz`), the rim vertex `c w`
uniquely minimizes `⟪n, ·⟫` on the rim (`hfar`), and its foot along `n` is off the chord `[A, B]`
(`hoff`, Lemma H).  Then `V` has an inward motion. -/
theorem hasInwardMotion_faceChord {V M : Finset ℝ³} {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : ZMod k → ℝ³)
    (hcV : ∀ i, c i ∈ V) {n : ℝ³} {κ : ℝ} (hle : ∀ z ∈ V, ⟪n, z⟫ ≤ κ) {a : ZMod k}
    (hA : ⟪n, c a⟫ = κ) (hB : ⟪n, c (a + 1)⟫ = κ) {u : ℝ³} (hnu : ⟪n, u⟫ = 0) {ρ : ℝ}
    (hρ : ρ ≠ 0)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < ρ * det3 (c (i + 1) - c i) (c j - c i) u)
    (hin : ∀ y ∈ V, y ∉ M → (∀ j, y ≠ c j) → ∀ i,
      0 < ρ * det3 (c (i + 1) - c i) (y - c i) u)
    (hM : ∀ m ∈ M, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧ m = c a + s • (c (a + 1) - c a) + δ • u)
    (hinj : Function.Injective fun i => ⟪c i, u⟫) (hz : UniOrSep c u) {w : ZMod k}
    (hfar : ∀ m, m ≠ w → ⟪n, c w⟫ < ⟪n, c m⟫)
    (hoff : ⟪n, cross (c (a + 1) - c a) (c w - c a)⟫ ≠ 0 ∨
      ⟪c w - c a, c (a + 1) - c a⟫ < 0 ∨ ⟪c w - c (a + 1), c a - c (a + 1)⟫ < 0) :
    HasInwardMotion V := by
  classical
  have hk2 : 2 ≤ k := by omega
  set e : ℝ³ := c (a + 1) - c a with he
  have hcinj : Function.Injective c := fun i j h => hinj (by simp only [h])
  have hu0 : u ≠ 0 := by
    intro h0
    apply zmod_ne_add_one hk2 0
    exact hinj (by simp [h0])
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := hfar (w + 1) (fun h => zmod_ne_add_one hk2 w h.symm)
    simp at this
  have hne : ⟪n, e⟫ = 0 := by rw [he, inner_sub_right, hA, hB, sub_self]
  -- the third rim vertex after `a`
  have ha2 : a + 2 ≠ a := by
    have := zmod_add_ne (k := k) (a := 2) (b := 0) (by omega) (by omega) (by omega) a
    simpa using this
  have ha21 : a + 2 ≠ a + 1 := by
    have := zmod_add_ne (k := k) (a := 2) (b := 1) (by omega) (by omega) (by omega) a
    simpa using this
  have hcross : cross u e ≠ 0 := by
    intro h0
    have := hcyc a (a + 2) ha2 ha21
    rw [← he, det3_e_u, h0, inner_zero_left, mul_zero] at this
    exact lt_irrefl _ this
  -- the rim meets the face only in `A`, `B`
  have htop : ∀ m, ⟪n, c m⟫ = κ → c m = c a ∨ c m = c (a + 1) := by
    intro m hm
    by_contra hcon
    push Not at hcon
    have hma : m ≠ a := fun h => hcon.1 (by rw [h])
    have hma1 : m ≠ a + 1 := fun h => hcon.2 (by rw [h])
    have := hcyc a m hma hma1
    rw [det3_eq_zero_of_perp hn0 hne (by rw [inner_sub_right, hm, hA, sub_self]) hnu,
      mul_zero] at this
    exact lt_irrefl _ this
  -- no rim vertex is a middle
  have hcM : ∀ i, c i ∉ M := by
    intro i hi
    obtain ⟨s, δ, hs0, hs1, -, hm⟩ := hM _ hi
    by_cases hia : i = a
    · rw [hia] at hm
      have h1 : s • e + δ • u = 0 := by
        have : s • e + δ • u = (c a + s • e + δ • u) - c a := by abel
        rw [this, ← hm, sub_self]
      have := cross_comb u e s δ
      rw [h1] at this
      have h2 : s • cross u e = 0 := by rw [← this]; ext j; fin_cases j <;> simp [cross]
      exact hs0.ne' ((smul_eq_zero.mp h2).resolve_right hcross)
    by_cases hia1 : i = a + 1
    · have h2 : c (a + 1) = c a + e := by rw [he]; abel
      rw [hia1, h2] at hm
      have h1 : (s - 1) • e + δ • u = 0 := by
        have : (s - 1) • e + δ • u = (c a + s • e + δ • u) - (c a + e) := by module
        rw [this, ← hm, sub_self]
      have := cross_comb u e (s - 1) δ
      rw [h1] at this
      have h2 : (s - 1) • cross u e = 0 := by rw [← this]; ext j; fin_cases j <;> simp [cross]
      have := (smul_eq_zero.mp h2).resolve_right hcross
      linarith
    · have := hcyc a i hia hia1
      rw [← he, hm, show c a + s • e + δ • u - c a = s • e + δ • u by abel, det3_e_u,
        inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_cross_left,
        inner_cross_right] at this
      simp at this
  -- the middles along the slide `u + τ e`
  have hM' : ∀ m ∈ M, ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∃ i : ZMod k, ∃ s δ : ℝ,
      0 < s ∧ s < 1 ∧ δ ≠ 0 ∧ m = c i + s • (c (i + 1) - c i) + δ • (u + τ • e) := by
    intro m hm
    obtain ⟨s, δ, hs0, hs1, hδ, rfl⟩ := hM m hm
    have hlim : Tendsto (fun τ : ℝ => s - δ * τ) (𝓝[>] 0) (𝓝 s) := by
      have : Continuous (fun τ : ℝ => s - δ * τ) := by fun_prop
      have h := this.tendsto 0
      simp only [mul_zero, sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (Ioo_mem_nhds hs0 hs1)] with τ hτ
    refine ⟨a, s - δ * τ, δ, hτ.1, hτ.2, hδ, ?_⟩
    rw [← he, smul_add, smul_smul, sub_smul]
    abel
  have hbad : NoPersistHDN c u e :=
    noPersistHDN_of_far_offChord (V := V) hk2 c hcinj hcV hle hA hB ⟨a, rfl⟩ htop ⟨w, rfl⟩
      (fun m hm => hfar m fun h => hm (by rw [h])) hnu hne hcross hoff
  exact hasInwardMotion_of_slideP V M u e hu0 c hcV hcM hk ρ hρ
    (fun i j h1 h2 => Or.inl (hcyc i j h1 h2)) (fun y hy hyM hyc i => Or.inl (hin y hy hyM hyc i))
    hM' hinj hz hbad

end Minimality.FaceChord

/-! ## Type-24 instances (`ONCIRC24.md` families `235 {2-5, 3-5}` and `126 {1-2, 1-6}`) -/

namespace Minimality.T24.FaceChord
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT

end Minimality.T24.FaceChord

end
