module
public import Minimality.Type24HoleAtlas
public import Minimality.Type24HoleReduce
public import Minimality.SplitEdgePlane
public import Minimality.EdgeViewLink
public import Minimality.SplitApex
public import Minimality.Type24HoleStatement
public import Mathlib
public import Minimality.Type24Corner
public import Minimality.Prism
public import Minimality.SlideDS
public import Minimality.RimHDN
public import Minimality.Type24DS
public import Minimality.SplitLeaf
public import Minimality.Type24SAT.K24.Wire24
public import Minimality.UnimodalSplit
public import Minimality.Type24NoCoplanar

/-!
# Task FG / FH2: `LexAny → EdgePlaneAny` for type 24 (unconditional)

Proves `lexAny_edgePlaneAny : Gen.LexAny F → Gen.EdgePlaneAny x` for any `F : S0xFac 9 s0x_S24 x`,
and removes `¬ Gen.LexAny F` from the core form of `HoleLeaf` (`holeLeaf_iff_core2`, `hole24_core2`).

Route:
1. `T24.Stmt.openCellRob_of_lexAny` gives an open-cell view `u` on a `k ≥ 4` cycle `c` with `RobUni`.
2. `strictRimN_of_openCell` gives `StrictRimN x u c'` (up to cycle reversal, preserving `RobUni`).
3. Tilt `u' = u + t • v` in the open `StrictRimN` cell to achieve: pairwise distinct depths,
   `HiddenInTriangles`, `⟪E_a, u'⟫ ≠ 0` for all `a`, spin non-degeneracy `⟪n_{a,j}, u'⟫ ≠ 0`,
   `RobUni` (open), and `det3 E_i E_j u' = 0 → E_j = (-lam) • E_i` (`lam > 0`) for `i ≠ j`.
4. Perturb `X` in `(u')^⊥` along a parabola `(2^i, 4^i)` to `X_ε`, apply
   `UnimodalSplit.isDepthSeparatedAt_of_unimodal` at `ε_n → 0`, take a pigeonhole `(a, c)` limit:
   - if `a` has no parallel rim edge, `IsDepthSeparatedAt X u' a c` holds directly (`split_core_ep`);
   - if `a` has an opposite parallel edge `j` (`E_j = -lam • E_a`), then `c ∈ {j, j + 1}`,
     giving strict depth separation between `(a, j]` and `(j, a]`, so `epRows_of_spinCancel_gen`
     certifies `EPRows X u' a s α μ` and hence `Gen.EdgePlaneAny x`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0 Minimality.T24.NC

namespace Minimality.T24.LexEP

private theorem s24_sep :
    ∀ i j : Fin 7, j ≠ i → ∃ t : Fin 9, i ∈ s0x_S24 t ∧ j ∉ s0x_S24 t := by decide

private lemma cross_eq_zero_iff_collinear {a b : ℝ³} (ha : a ≠ 0) :
    cross a b = 0 → ∃ c : ℝ, b = c • a := by
  intro hcr
  have hcr0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [cross] using congrArg (fun v => v 0) hcr
  have hcr1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [cross] using congrArg (fun v => v 1) hcr
  have hcr2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [cross] using congrArg (fun v => v 2) hcr
  have ha012 : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply ha
    ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  rcases ha012 with h0 | h1 | h2
  · refine ⟨b 0 / a 0, ?_⟩
    ext i; fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceFinMk]
    · exact (div_mul_cancel₀ _ h0).symm
    · field_simp [h0]; linarith [hcr2]
    · field_simp [h0]; linarith [hcr1]
  · refine ⟨b 1 / a 1, ?_⟩
    ext i; fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceFinMk]
    · field_simp [h1]; linarith [hcr2]
    · exact (div_mul_cancel₀ _ h1).symm
    · field_simp [h1]; linarith [hcr0]
  · refine ⟨b 2 / a 2, ?_⟩
    ext i; fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceFinMk]
    · field_simp [h2]; linarith [hcr1]
    · field_simp [h2]; linarith [hcr0]
    · exact (div_mul_cancel₀ _ h2).symm

/-- Step 2: an open cell view `CellAt F U Dn u` on `S0xCycUD` gives `StrictRimN` (up to reversal). -/
theorem strictRimN_of_openCell {k : ℕ} [NeZero k] (hk : 3 ≤ k) {x : Fin 7 → ℝ³}
    (F : S0xFac 9 s0x_S24 x) {c : ZMod k → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn) {u : ℝ³} (hu : CellAt F U Dn u) :
    Split.StrictRimN x u c ∨ Split.StrictRimN x u (fun i => c (-i)) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  obtain ⟨D⟩ := silL_of_cell F hcyc hu.cellLe hu
  choose μ hμ0 hμ using fun i => h21b_exists_mu hk hx hc D i
  have hsign := h21b_sign_agree hk hx hc D μ hμ0 hμ
  have Q : ∀ i m, m ≠ c i → m ≠ c (i + 1) →
      0 < D.fA i (x m) * ⟪D.B i, u⟫ - D.fB i (x m) * ⟪D.A i, u⟫ := by
    intro i m h0 h1
    rcases h21b_Q_pos D i m h0 h1 with h | ⟨h0', h⟩
    · exact h
    · rw [h0'] at h; exact absurd h (lt_irrefl _)
  have key : ∀ (i : ZMod k) (m : Fin 7),
      Split.det3 (x (c (i + 1)) - x (c i)) (x m - x (c i)) u =
        μ i * (D.fA i (x m) * ⟪D.B i, u⟫ - D.fB i (x m) * ⟪D.A i, u⟫) := by
    intro i m
    rw [Split.det3_eq_minimality]
    exact h21b_det_eq D i (μ i) (hμ i) m u
  rcases hsign with hp | hn
  · left
    intro m i h0 h1
    rw [key i m]
    exact mul_pos (hp i) (Q i m h0 h1)
  · right
    intro m i h0 h1
    obtain ⟨j, rfl⟩ : ∃ j, i = -j - 1 := ⟨-i - 1, by ring⟩
    simp only [show -(-j - 1 + 1) = j by ring, show -(-j - 1) = j + 1 by ring] at h0 h1 ⊢
    have e : Split.det3 (x (c j) - x (c (j + 1))) (x m - x (c (j + 1))) u =
        -Split.det3 (x (c (j + 1)) - x (c j)) (x m - x (c j)) u := by
      simp only [Split.det3, PiLp.sub_apply]; ring
    rw [e, key j m]
    have := mul_neg_of_neg_of_pos (hn j) (Q j m h1 h0)
    linarith

/-- **Task FH2 (spin cancellation for general `k ≥ 4`):** when edge `j ≠ a` satisfies
`E_j = (-lam) • E_a` (`lam > 0`), `edgePlaneSpin X w a j j = edgePlaneSpin X w a j (j + 1) ≠ 0`,
and if a line `α₀ + μ₀ * ⟪X r - X a, w⟫` strictly separates the `det3 > 0` rows from the `det3 < 0`
rows, then `(s, M * α₀, M * μ₀)` satisfies `Split.EV.EPRows X w a`. -/
theorem epRows_of_spinCancel_gen {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    (X : ZMod k → ℝ³) (w : ℝ³) (a j0 : ZMod k) (lam : ℝ) (hlam : 0 < lam)
    (hw0 : w ≠ 0) (hj0a : j0 ≠ a)
    (hE : X (j0 + 1) - X j0 = (-lam) • (X (a + 1) - X a))
    (hD : ⟪X (a + 1) - X a, w⟫ ≠ 0)
    (hspin_ne : ⟪⟪X (a + 1) - X a, X (a + 1) - X a⟫ • (X j0 - X a) -
        ⟪X (a + 1) - X a, X j0 - X a⟫ • (X (a + 1) - X a), w⟫ ≠ 0)
    (α₀ μ₀ : ℝ)
    (hsep : ∀ i j : ZMod k, i ≠ a → i ≠ j0 → (j = i ∨ j = i + 1) →
      0 < (α₀ + μ₀ * ⟪X j - X a, w⟫) * Split.det3 (X (i + 1) - X i) (X (a + 1) - X a) w) :
    ∃ s α μ : ℝ, Split.EV.EPRows X w a s α μ := by
  have : Fact (1 < k) := ⟨by omega⟩
  set Ea := X (a + 1) - X a
  set Ej := X (j0 + 1) - X j0
  set V := X j0 - X a
  set D := ⟪Ea, w⟫
  have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.2 hw0
  have hSjj : Split.edgePlaneSpin X w a j0 j0 =
      lam * ⟪w, w⟫ * ⟪⟪Ea, Ea⟫ • V - ⟪Ea, V⟫ • Ea, w⟫ / D := by
    simp only [Split.edgePlaneSpin]
    change Split.det3 Ej (cross w V) w + (⟪V, w⟫ / D) * Split.det3 Ej (cross Ea w) w = _
    rw [hE]
    have e1 : Split.det3 ((-lam) • Ea) (cross w V) w =
        -lam * (⟪w, w⟫ * ⟪Ea, V⟫ - ⟪V, w⟫ * D) := by
      simp only [D, Split.det3, Split.inner3, Split.cross_0, Split.cross_1, Split.cross_2,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have e2 : Split.det3 ((-lam) • Ea) (cross Ea w) w =
        -lam * (D * D - ⟪w, w⟫ * ⟪Ea, Ea⟫) := by
      simp only [D, Split.det3, Split.inner3, Split.cross_0, Split.cross_1, Split.cross_2,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hlin : ⟪⟪Ea, Ea⟫ • V - ⟪Ea, V⟫ • Ea, w⟫ = ⟪Ea, Ea⟫ * ⟪V, w⟫ - ⟪Ea, V⟫ * D := by
      simp only [D, inner_sub_left, real_inner_smul_left]
    rw [e1, e2, hlin]
    field_simp [hD]
    ring
  have hSjj1 : Split.edgePlaneSpin X w a j0 (j0 + 1) = Split.edgePlaneSpin X w a j0 j0 := by
    simp only [Split.edgePlaneSpin]
    have hVj : X (j0 + 1) - X a = V + (-lam) • Ea := by
      calc X (j0 + 1) - X a = (X j0 - X a) + (X (j0 + 1) - X j0) := by abel
        _ = V + (-lam) • Ea := by rw [show X (j0 + 1) - X j0 = (-lam) • Ea from hE]
    change Split.det3 Ej (cross w (X (j0 + 1) - X a)) w +
      (⟪X (j0 + 1) - X a, w⟫ / D) * Split.det3 Ej (cross Ea w) w =
      Split.det3 Ej (cross w V) w + (⟪V, w⟫ / D) * Split.det3 Ej (cross Ea w) w
    rw [hVj, hE]
    have e1 : Split.det3 ((-lam) • Ea) (cross w (V + (-lam) • Ea)) w =
        Split.det3 ((-lam) • Ea) (cross w V) w +
        (-lam) * (⟪w, w⟫ * ((-lam) * ⟪Ea, Ea⟫) - ((-lam) * D) * D) := by
      simp only [D, Split.det3, Split.inner3, Split.cross_0, Split.cross_1, Split.cross_2,
        PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    have e2 : Split.det3 ((-lam) • Ea) (cross Ea w) w =
        -lam * (D * D - ⟪w, w⟫ * ⟪Ea, Ea⟫) := by
      simp only [D, Split.det3, Split.inner3, Split.cross_0, Split.cross_1, Split.cross_2,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have ew : ⟪V + (-lam) • Ea, w⟫ = ⟪V, w⟫ + (-lam) * D := by
      simp only [D, inner_add_left, real_inner_smul_left]
    rw [e1, ew, e2]
    field_simp [hD]
    ring
  have hSjj_ne : Split.edgePlaneSpin X w a j0 j0 ≠ 0 := by
    rw [hSjj]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hlam.ne' hww.ne') hspin_ne) hD
  let s : ℝ := if 0 < Split.edgePlaneSpin X w a j0 j0 then 1 else -1
  have hs_pos : 0 < s * Split.edgePlaneSpin X w a j0 j0 := by
    dsimp only [s]
    split_ifs with h
    · simpa using h
    · have hlt : Split.edgePlaneSpin X w a j0 j0 < 0 := lt_of_le_of_ne (not_lt.mp h) hSjj_ne
      nlinarith
  have hd_zero : Split.det3 Ej Ea w = 0 := by
    rw [hE]
    simp only [Split.det3, PiLp.smul_apply, smul_eq_mul]; ring
  let rowFin : Finset (ZMod k × ZMod k) :=
    (Finset.univ.filter fun p : ZMod k × ZMod k => p.1 ≠ a ∧ p.1 ≠ j0 ∧ (p.2 = p.1 ∨ p.2 = p.1 + 1))
  let ratio : ZMod k × ZMod k → ℝ := fun p =>
    |s * Split.edgePlaneSpin X w a p.1 p.2| /
      ((α₀ + μ₀ * ⟪X p.2 - X a, w⟫) * Split.det3 (X (p.1 + 1) - X p.1) Ea w)
  let fB : ZMod k × ZMod k → ℝ := fun p => if p.1 = a then 0 else ratio p
  let B : ℝ := (insert (a, a) rowFin).sup' (Finset.insert_nonempty _ _) fB
  have hB_nonneg : 0 ≤ B := by
    have h0 := Finset.le_sup' fB (Finset.mem_insert_self (a, a) rowFin)
    simpa [fB] using h0
  let M : ℝ := 1 + B
  have hM_pos : 0 < M := by linarith
  refine ⟨s, M * α₀, M * μ₀, fun i j hi hj => ?_⟩
  have hscale : (M * α₀ + (M * μ₀) * ⟪X j - X a, w⟫) * Split.det3 (X (i + 1) - X i) Ea w =
      M * ((α₀ + μ₀ * ⟪X j - X a, w⟫) * Split.det3 (X (i + 1) - X i) Ea w) := by ring
  by_cases hij0 : i = j0
  · subst hij0
    change 0 < (M * α₀ + (M * μ₀) * ⟪X j - X a, w⟫) * Split.det3 Ej Ea w + s * Split.edgePlaneSpin X w a i j
    rw [hd_zero, mul_zero, zero_add]
    rcases hj with rfl | rfl
    · exact hs_pos
    · rw [hSjj1]; exact hs_pos
  · have hp_mem : (i, j) ∈ rowFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hij0, hj⟩
    have hr_pos : 0 < (α₀ + μ₀ * ⟪X j - X a, w⟫) * Split.det3 (X (i + 1) - X i) Ea w :=
      hsep i j hi hij0 hj
    have hle_sup : ratio (i, j) ≤ B := by
      have h1 := Finset.le_sup' (s := insert (a, a) rowFin) fB (Finset.mem_insert_of_mem hp_mem)
      simpa [fB, hi] using h1
    have hlt_M : ratio (i, j) < M := by dsimp only [M]; linarith
    have hMr : |s * Split.edgePlaneSpin X w a i j| <
        M * ((α₀ + μ₀ * ⟪X j - X a, w⟫) * Split.det3 (X (i + 1) - X i) Ea w) := by
      have := (div_lt_iff₀ hr_pos).mp hlt_M
      linarith
    change 0 < (M * α₀ + (M * μ₀) * ⟪X j - X a, w⟫) * Split.det3 (X (i + 1) - X i) Ea w +
      s * Split.edgePlaneSpin X w a i j
    rw [hscale]
    linarith [neg_le_abs (s * Split.edgePlaneSpin X w a i j)]

private lemma hsr_of_sep {k : ℕ} [NeZero k] (hk : 4 ≤ k) (Y : ZMod k → ℝ³) (w : ℝ³)
    (hccw : Split.UnimodalSplit.StrictRimCcw Y w) (a c : ZMod k) (hsep : Split.IsDepthSeparatedAt Y w a c) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ i j : ZMod k, i ≠ a → j ≠ c → (j = i ∨ j = i + 1) →
        0 < σ * (⟪Y j, w⟫ - ⟪Y c, w⟫) * Split.det3 (Y (i + 1) - Y i) (Y (a + 1) - Y a) w := by
  have : Fact (1 < k) := ⟨by omega⟩
  have hca1 : a + 1 ≠ c := by
    intro h; subst h
    have h0 : Split.det3 (Y (a + 1) - Y a) w (Y a) = Split.det3 (Y (a + 1) - Y a) w (Y (a + 1)) := by
      simp only [Split.det3, PiLp.sub_apply]; ring
    linarith [hsep.1 a (Minimality.zmod_ne_add_one (by omega) a)]
  let labK : ZMod k → Fin k := fun i => ⟨i.val, ZMod.val_lt i⟩
  have hlabK : Function.Injective labK := fun i j h => ZMod.val_injective k (congrArg Fin.val h)
  let YK : Fin k → ℝ³ := fun i => Y (i.val : ZMod k)
  have hYK : ∀ i : ZMod k, YK (labK i) = Y i := fun i => by simp [YK, labK]
  have hrim : Split.StrictRimN YK w labK := fun m i h1 h2 => by
    let m' : ZMod k := (m.val : ZMod k)
    have hm' : labK m' = m := Fin.ext (by simp [labK, m', ZMod.val_natCast, Nat.mod_eq_of_lt m.isLt])
    rw [show YK m = Y m' from rfl, hYK, hYK]
    exact hccw i m' (fun e => h1 (by rw [← hm', e])) (fun e => h2 (by rw [← hm', e]))
  have hsepK : Split.IsDepthSeparatedAt (fun i => YK (labK i)) w a c := by
    simpa only [hYK] using hsep
  obtain ⟨⟨σ, hrows⟩, _⟩ := Split.splitRows_of_isDepthSeparatedAt (by omega) YK w labK
    hlabK hrim a c hsepK
  have hσ0 : σ ≠ 0 := by
    intro h0
    have := hrows (a + 1) (a + 1) (Minimality.zmod_ne_add_one (by omega) a).symm (Or.inl rfl) hca1
    rw [h0, zero_mul] at this
    exact lt_irrefl 0 this
  rcases lt_or_gt_of_ne hσ0 with hσ | hσ
  · refine ⟨-1, Or.inr rfl, fun i j hi hjc hj => ?_⟩
    have hr := hrows i j hi hj hjc
    simp only [hYK] at hr
    rw [inner_sub_left] at hr
    have : -1 * (⟪Y j, w⟫ - ⟪Y c, w⟫) * Split.det3 (Y (i + 1) - Y i) (Y (a + 1) - Y a) w =
        ((-1) / σ) * (σ * ((⟪Y j, w⟫ - ⟪Y c, w⟫) * Split.det3 (Y (i + 1) - Y i) (Y (a + 1) - Y a) w)) := by
      field_simp [hσ0]
    rw [this]
    exact mul_pos (div_pos_of_neg_of_neg (by norm_num) hσ) hr
  · refine ⟨1, Or.inl rfl, fun i j hi hjc hj => ?_⟩
    have hr := hrows i j hi hj hjc
    simp only [hYK] at hr
    rw [inner_sub_left] at hr
    have : 1 * (⟪Y j, w⟫ - ⟪Y c, w⟫) * Split.det3 (Y (i + 1) - Y i) (Y (a + 1) - Y a) w =
        (1 / σ) * (σ * ((⟪Y j, w⟫ - ⟪Y c, w⟫) * Split.det3 (Y (i + 1) - Y i) (Y (a + 1) - Y a) w)) := by
      field_simp [hσ0]
    rw [this]
    exact mul_pos (div_pos (by norm_num) hσ) hr

private lemma subcaseB_spin {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    (X : ZMod k → ℝ³) (w : ℝ³) (hw0 : w ≠ 0) (a c j0 : ZMod k)
    (hca : c ≠ a) (hca1 : c ≠ a + 1) (hj0a : j0 ≠ a) (hcj0 : c = j0 ∨ c = j0 + 1)
    (lam : ℝ) (hlam : 0 < lam)
    (hE : X (j0 + 1) - X j0 = (-lam) • (X (a + 1) - X a))
    (hD : ⟪X (a + 1) - X a, w⟫ ≠ 0)
    (hspin : ⟪⟪X (a + 1) - X a, X (a + 1) - X a⟫ • (X j0 - X a) -
        ⟪X (a + 1) - X a, X j0 - X a⟫ • (X (a + 1) - X a), w⟫ ≠ 0)
    (hdist : ∀ i j : ZMod k, i ≠ j → ⟪X i, w⟫ ≠ ⟪X j, w⟫)
    (hdet_ne : ∀ i : ZMod k, i ≠ a → i ≠ j0 → Split.det3 (X (i + 1) - X i) (X (a + 1) - X a) w ≠ 0)
    (σ₀ : ℝ) (hσ₀ : σ₀ = 1 ∨ σ₀ = -1)
    (hlim_rows : ∀ i j : ZMod k, i ≠ a → j ≠ c → (j = i ∨ j = i + 1) →
      0 ≤ σ₀ * (⟪X j, w⟫ - ⟪X c, w⟫) * Split.det3 (X (i + 1) - X i) (X (a + 1) - X a) w) :
    ∃ s α μ : ℝ, Split.EV.EPRows X w a s α μ := by
  have : Fact (1 < k) := ⟨by omega⟩
  let d := X (a + 1) - X a
  let S_ne : Finset (ZMod k) := Finset.univ.filter (· ≠ c)
  have hS_ne : S_ne.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca.symm⟩⟩
  let gap : ℝ := S_ne.inf' hS_ne (fun r => |⟪X r, w⟫ - ⟪X c, w⟫|)
  have hgap : 0 < gap := by
    rw [Finset.lt_inf'_iff]
    intro r hr
    exact abs_pos.mpr (sub_ne_zero.mpr (hdist r c (Finset.mem_filter.mp hr).2))
  have hi₀_ex : ∃ i₀ : ZMod k, i₀ ≠ a ∧ i₀ ≠ j0 ∧ (c = i₀ ∨ c = i₀ + 1) := by
    rcases hcj0 with rfl | rfl
    · refine ⟨c - 1, ?_, ?_, Or.inr (by ring)⟩
      · intro h; apply hca1; linear_combination h
      · intro h
        have : (1 : ZMod k) = 0 := by linear_combination -h
        exact one_ne_zero this
    · refine ⟨j0 + 1, ?_, ?_, Or.inl rfl⟩
      · exact hca
      · exact (Minimality.zmod_ne_add_one (by omega) j0).symm
  obtain ⟨i₀, hi₀a, hi₀j0, hi₀c⟩ := hi₀_ex
  have hdi₀ : Split.det3 (X (i₀ + 1) - X i₀) d w ≠ 0 := hdet_ne i₀ hi₀a hi₀j0
  let sgni : ℝ := if 0 < Split.det3 (X (i₀ + 1) - X i₀) d w then 1 else -1
  let τ : ℝ := -σ₀ * sgni * (gap / 2)
  have hσ₀_sq : σ₀ * σ₀ = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
  have hsg_pos : 0 < sgni * Split.det3 (X (i₀ + 1) - X i₀) d w := by
    dsimp only [sgni]
    split_ifs with h
    · simpa using h
    · have hlt : Split.det3 (X (i₀ + 1) - X i₀) d w < 0 := lt_of_le_of_ne (not_lt.mp h) hdi₀
      nlinarith
  have hτ_abs : |τ| < gap := by
    have hsg_abs : |sgni| = 1 := by dsimp only [sgni]; split_ifs <;> norm_num
    have hσ_abs : |σ₀| = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
    dsimp only [τ]
    rw [abs_mul, abs_mul, abs_neg, hσ_abs, hsg_abs, one_mul, one_mul, abs_of_pos (by linarith)]
    linarith
  let μ₀ : ℝ := σ₀
  let α₀ : ℝ := σ₀ * (⟪X a, w⟫ - (⟪X c, w⟫ + τ))
  have hsep_spin : ∀ i j : ZMod k, i ≠ a → i ≠ j0 → (j = i ∨ j = i + 1) →
      0 < (α₀ + μ₀ * ⟪X j - X a, w⟫) * Split.det3 (X (i + 1) - X i) d w := by
    intro i j hi hij0 hj
    have hlin : α₀ + μ₀ * ⟪X j - X a, w⟫ = σ₀ * (⟪X j, w⟫ - ⟪X c, w⟫ - τ) := by
      dsimp only [α₀, μ₀]; rw [inner_sub_left]; ring
    rw [hlin]
    by_cases hjc : j = c
    · subst hjc
      have hi_eq : i = i₀ := by
        rcases hcj0 with hcj | hcj
        · rcases hj with rfl | h1
          · exact absurd hcj hij0
          · rcases hi₀c with h0 | h0
            · rw [hcj] at h0; exact absurd h0.symm hi₀j0
            · rw [h1] at h0; exact add_right_cancel h0
        · rcases hj with rfl | h1
          · rcases hi₀c with h0 | h0
            · exact h0
            · rw [hcj] at h0; exact absurd (add_right_cancel h0).symm hi₀j0
          · rw [hcj] at h1; exact absurd (add_right_cancel h1.symm) hij0
      subst hi_eq
      have hmul : σ₀ * (⟪X j, w⟫ - ⟪X j, w⟫ - τ) * Split.det3 (X (i + 1) - X i) d w =
          (σ₀ * σ₀) * (gap / 2) * (sgni * Split.det3 (X (i + 1) - X i) d w) := by
        dsimp only [τ]; ring
      rw [hmul, hσ₀_sq, one_mul]
      exact mul_pos (by linarith) hsg_pos
    · have hle := hlim_rows i j hi hjc hj
      have hdi : Split.det3 (X (i + 1) - X i) d w ≠ 0 := hdet_ne i hi hij0
      have hzc : ⟪X j, w⟫ - ⟪X c, w⟫ ≠ 0 := sub_ne_zero.mpr (hdist j c hjc)
      have hσ_ne : σ₀ ≠ 0 := by rcases hσ₀ with rfl | rfl <;> norm_num
      have hprod_ne : σ₀ * (⟪X j, w⟫ - ⟪X c, w⟫) * Split.det3 (X (i + 1) - X i) d w ≠ 0 :=
        mul_ne_zero (mul_ne_zero hσ_ne hzc) hdi
      have hpos : 0 < σ₀ * (⟪X j, w⟫ - ⟪X c, w⟫) * Split.det3 (X (i + 1) - X i) d w :=
        lt_of_le_of_ne hle hprod_ne.symm
      have hgap_j : gap ≤ |⟪X j, w⟫ - ⟪X c, w⟫| :=
        Finset.inf'_le (fun r => |⟪X r, w⟫ - ⟪X c, w⟫|) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjc⟩)
      set zj := ⟪X j, w⟫ - ⟪X c, w⟫
      set dj := Split.det3 (X (i + 1) - X i) d w
      have hsame_sign : 0 < zj * (zj - τ) := by
        rcases abs_cases zj with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
        · have h1 : τ < zj := lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self τ) hτ_abs) (by linarith)
          exact mul_pos (by linarith) (by linarith)
        · have h1 : zj < τ := lt_of_le_of_lt (by linarith)
            (lt_of_lt_of_le (neg_lt.mp (lt_of_le_of_lt (neg_le_abs τ) hτ_abs)) (by linarith))
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have hmul : (σ₀ * (zj - τ) * dj) * (zj ^ 2) = (σ₀ * zj * dj) * (zj * (zj - τ)) := by ring
      have hsq_pos : 0 < zj ^ 2 := sq_pos_of_ne_zero hzc
      have hRHS_pos := mul_pos hpos hsame_sign
      rw [← hmul] at hRHS_pos
      exact pos_of_mul_pos_left hRHS_pos hsq_pos.le
  exact epRows_of_spinCancel_gen hk X w a j0 lam hlam hw0 hj0a hE hD hspin α₀ μ₀ hsep_spin

end Minimality.T24.LexEP
