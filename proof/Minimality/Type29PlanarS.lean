module

public import Minimality.Type29SlideReduce

/-!
# Type 29: `k ≥ 1 → s > Z = K / h` via `RegionPlanar` (`HT473b`, `A180.txt` §1)

Pure real-algebra proof that on the main cell with `k ≥ 1`, `Z = K / h > 1`,
and `s ≤ Z`, both strict inequalities `pos` and `neg` of
`Minimality.H29.PlanarRegion.RegionPlanar` hold on the entire strip:
* `pos_of_kge1_sleZ`: the `pos` field of `RegionPlanar`.
* `neg_of_kge1_sleZ`: the `neg` field of `RegionPlanar`.

Uses the exact `(z, w)` coordinates of `A180.txt` §1 (5)–(8).
Note: in (6) we prove the sharp bound `k * A * (c * z / A + (1 - k) * w) - c * (z - w) ≥ k * L * p`
directly by splitting on the sign of `c - k * A * (k - 1)`, avoiding the typo
`c * (k - 1) * z + L * w` in `A180.txt` line 154.
No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.PlanarS

section helpers

/-- Positive-strip identity `A180.txt` (5) in normalized `(z, w)` coordinates. -/
private lemma pos_margin_eq {a b h c e k ν v : ℝ}
    (ha : a ≠ 0) (hh : h ≠ 0) (hg : 1 + c - k ≠ 0) (hge : 1 + c - k + e ≠ 0) :
    let g := 1 + c - k
    let A := a / h
    let Z := (k * a - h * c) / h
    let R := e / (g + e)
    let B := (1 - R) * b / h
    let d := (1 - R) * (g * (1 - b) - e * (a - h)) / (g * h)
    let m := B + (A - 1) * R
    let N := m + R
    let z := A * ((1 - R) * ν + R)
    let w := (1 - R) * v + R
    (a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) -
      c * ((1 - b - h * v + a * ν) * (b - a * ν))) * ((1 - R) * (1 - R) / (h * h)) =
      (A * (k * m + R) - Z * z) * (c * z / A + (1 - k) * w) - c * (d + z - w) * (N - z) := by
  intro g A Z R B d m N z w
  dsimp only [A, Z, R, B, d, m, N, z, w, g]
  field_simp [ha, hh, hg, hge]
  ring

/-- Extra negative-strip term identity (`A180.txt` §1). -/
private lemma neg_extra_eq {a h c e k ν v : ℝ}
    (ha : a ≠ 0) (hh : h ≠ 0) (hge : 1 + c - k + e ≠ 0) :
    let g := 1 + c - k
    let A := a / h
    let L := (h * c + a * (1 - k)) / h
    let R := e / (g + e)
    let z := A * ((1 - R) * ν + R)
    let w := (1 - R) * v + R
    (a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v))) * ((1 - R) * (1 - R) / (h * h)) =
      L * (z - A * R) * (c * z / A - k * w + R) := by
  intro g A L R z w
  dsimp only [A, L, R, z, w, g]
  field_simp [ha, hh, hge]
  ring

/-- The negative margin `M(z, w)` is affine jointly in `(z, w)`. -/
private lemma neg_margin_affine {a h c k m R d N : ℝ}
    (ha : a ≠ 0) (hh : h ≠ 0) :
    let A := a / h
    let Z := (k * a - h * c) / h
    let L := (h * c + a * (1 - k)) / h
    let M : ℝ → ℝ → ℝ := fun z w =>
      (A * (k * m + R) - Z * z) * (c * z / A + (1 - k) * w) - c * (d + z - w) * (N - z) -
        L * (z - A * R) * (c * z / A - k * w + R)
    ∀ z w, M z w = M 0 0 + (M 1 0 - M 0 0) * z + (M 0 1 - M 0 0) * w := by
  intro A Z L M z w
  dsimp only [M, A, Z, L]
  field_simp [ha, hh]
  ring

/-- `δ < ρ * p` when `k ≥ 1`, `s ≤ Z`, `Z > 1`, `u ≥ 0`, strict `ORD`, and `t g > (s - 1) e`. -/
private lemma delta_lt_rho_p {a b h c e k s t : ℝ}
    (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hk1 : 1 ≤ k) (hck : k ≤ c)
    (hha : h < a) (hs1 : 1 < s) (hal : 0 < h * c + a * (1 - k))
    (hord : (1 - t) * (k * a - h * c) < s * (h * (1 + e) - k * (1 - b)))
    (hu : 0 ≤ (1 - t) * a * (1 + c - k) + s * (e * (a - h) - h * (1 + c - k)))
    (htg : (s - 1) * e < t * (1 + c - k))
    (hZ1 : h < k * a - h * c)
    (hsZ : h * s ≤ k * a - h * c) :
    let g := 1 + c - k
    let A := a / h
    let Z := (k * a - h * c) / h
    let L := (h * c + a * (1 - k)) / h
    let R := e / (g + e)
    let d := (1 - R) * (g * (1 - b) - e * (a - h)) / (g * h)
    let θ := R + (1 - t) * (1 - R) / s
    let j := 1 - s * θ
    let lam := 1 - s / A
    let p := j / lam
    let δ := c * d / L
    let ρ := c / (k * A)
    0 < A ∧ 0 < Z ∧ 0 < L ∧ 0 < R ∧ 0 < 1 - R ∧ 0 < j ∧ 0 < lam ∧ 0 < p ∧ δ < ρ * p := by
  intro g A Z L R d θ j lam p δ ρ
  have hk : 0 < k := by linarith only [hk1]
  have hs : 0 < s := by linarith only [hs1]
  have hg : 0 < g := by dsimp [g]; linarith only [hck]
  have hge : 0 < g + e := by linarith only [hg, he]
  have hA : 0 < A := div_pos (lt_trans hh hha) hh
  have hZ : 0 < Z := div_pos (lt_trans hh hZ1) hh
  have hL : 0 < L := div_pos hal hh
  have hR : 0 < R := div_pos he hge
  have h1R : 0 < 1 - R := by dsimp [R]; rw [sub_pos, div_lt_one hge]; linarith only [hg]
  have h1R_eq : 1 - R = g / (g + e) := by dsimp [R]; field_simp [hge.ne']; ring
  have hL_eq : L = A - Z := by dsimp [L, A, Z]; field_simp [hh.ne']; ring
  have hs_le_Z : s ≤ Z := by dsimp [Z]; rwa [le_div_iff₀ hh, mul_comm]
  have hs_lt_A : s < A := by linarith only [hs_le_Z, hL_eq, hL]
  have hlam : 0 < lam := by dsimp [lam]; rw [sub_pos, div_lt_one hA]; exact hs_lt_A
  have hj : 0 < j := by
    have hj_eq : j * (g + e) = t * g - (s - 1) * e := by
      dsimp [j, θ, R]; rw [h1R_eq]; field_simp [hs.ne', hge.ne']; ring
    exact pos_of_mul_pos_left (by linarith only [hj_eq, htg]) hge.le
  have hp : 0 < p := div_pos hj hlam
  -- θ ≥ 1 / A from u ≥ 0
  have hAθ_ge : 1 ≤ A * θ := by
    have h_id : (A * θ - 1) * (s * g * h) =
        (1 - R) * ((1 - t) * a * g + s * (e * (a - h) - h * g)) := by
      dsimp [A, θ, R]; rw [h1R_eq]; field_simp [hh.ne', hs.ne', hge.ne']; dsimp [g]; ring
    have hnn : 0 ≤ (1 - R) * ((1 - t) * a * g + s * (e * (a - h) - h * g)) :=
      mul_nonneg h1R.le hu
    have hsub : 0 ≤ A * θ - 1 := nonneg_of_mul_nonneg_left (by linarith only [h_id, hnn]) (mul_pos (mul_pos hs hg) hh)
    linarith only [hsub]
  -- Z * θ < 1 - k * d from strict ORD
  have hkd_lt : k * d < 1 - Z * θ := by
    have h_lhs : (Z * ((1 - t) * (1 - R) / s)) * (s * h) = (1 - R) * ((1 - t) * (k * a - h * c)) := by
      dsimp [Z]; field_simp [hh.ne', hs.ne']
    have h_rhs : (1 - k * d - Z * R) * (s * h) = (1 - R) * (s * (h * (1 + e) - k * (1 - b))) := by
      dsimp [d, Z, R]; rw [h1R_eq]; field_simp [hh.ne', hg.ne', hge.ne']; dsimp [g]; ring
    have hmul := mul_lt_mul_of_pos_left hord h1R
    have hlt : Z * ((1 - t) * (1 - R) / s) < 1 - k * d - Z * R :=
      lt_of_mul_lt_mul_right (by linarith only [h_lhs, h_rhs, hmul]) (mul_pos hs hh).le
    have hZθ_eq : Z * θ = Z * R + Z * ((1 - t) * (1 - R) / s) := by dsimp [θ]; ring
    linarith only [hlt, hZθ_eq]
  -- (1 - Z * θ) / j ≤ L / (A - s) since s ≤ Z and A * θ ≥ 1
  have h_frac : (1 - Z * θ) * (A - s) ≤ L * j := by
    have hid : L * j - (1 - Z * θ) * (A - s) = (Z - s) * (A * θ - 1) := by
      rw [hL_eq]; dsimp [j]; ring
    have hnn : 0 ≤ (Z - s) * (A * θ - 1) := mul_nonneg (sub_nonneg.2 hs_le_Z) (sub_nonneg.2 hAθ_ge)
    linarith only [hid, hnn]
  -- Combine into δ < ρ * p
  have hδ_lt : δ < ρ * p := by
    have h1 : δ < c * (1 - Z * θ) / (k * L) := by
      dsimp [δ]; rw [div_lt_div_iff₀ hL (mul_pos hk hL)]
      have := mul_lt_mul_of_pos_left hkd_lt (mul_pos hc hL)
      linarith only [this]
    have h2 : c * (1 - Z * θ) / (k * L) ≤ ρ * p := by
      have hρp_eq : ρ * p = c * j / (k * (A - s)) := by
        dsimp [ρ, p, lam]; field_simp [hk.ne', hA.ne', (sub_pos.2 hs_lt_A).ne']
      rw [hρp_eq, div_le_div_iff₀ (mul_pos hk hL) (mul_pos hk (sub_pos.2 hs_lt_A))]
      have hmul := mul_le_mul_of_nonneg_left h_frac (mul_pos hc hk).le
      linarith only [hmul]
    exact lt_of_lt_of_le h1 h2
  exact ⟨hA, hZ, hL, hR, h1R, hj, hlam, hp, hδ_lt⟩


private lemma pos_div_ge' {A Z L R B d m N c k z w p : ℝ}
    (hc : 0 < c) (hk1 : 1 ≤ k) (hck : k ≤ c) (hR : 0 < R) (hA : 0 < A) (hL : 0 < L)
    (hZ_eq : Z = k * A - c) (hL_eq : L = c + A * (1 - k))
    (_hm_eq : m = B + (A - 1) * R) (hN_eq : N = m + R)
    (hz_ge : A * R ≤ z) (hz_lt : z < N) (hw_ge : p ≤ w) (hw_le : w ≤ z) :
    (k * L * p - c * d) * (N - z) ≤
      (A * (k * m + R) - Z * z) * (c * z / A + (1 - k) * w) - c * (d + z - w) * (N - z) := by
  have hk : 0 < k := by linarith only [hk1]
  have hfac1 : k * A * (N - z) ≤ A * (k * m + R) - Z * z := by
    have hid : (A * (k * m + R) - Z * z) - k * A * (N - z) = c * z - A * (k - 1) * R := by
      rw [hZ_eq, hN_eq]; ring
    have h1 : A * (k - 1) * R ≤ c * (A * R) := by
      have : A * (k - 1) * R = (k - 1) * (A * R) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hck]) (mul_pos hA hR).le
    have h2 : c * (A * R) ≤ c * z := mul_le_mul_of_nonneg_left hz_ge hc.le
    linarith only [hid, h1, h2]
  have hfac2_nn : 0 ≤ c * z / A + (1 - k) * w := by
    have h1 : L * z / A ≤ c * z / A + (1 - k) * w := by
      have hid : (c * z / A + (1 - k) * w) - L * z / A = (k - 1) * (z - w) := by
        rw [hL_eq]; field_simp [hA.ne']; ring
      have : 0 ≤ (k - 1) * (z - w) := mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hw_le)
      linarith only [hid, this]
    have hz_pos : 0 < z := lt_of_lt_of_le (mul_pos hA hR) hz_ge
    exact le_trans (div_pos (mul_pos hL hz_pos) hA).le h1
  have h_lin : k * L * p ≤ k * A * (c * z / A + (1 - k) * w) - c * (z - w) := by
    have hid : k * A * (c * z / A + (1 - k) * w) - c * (z - w) =
        c * (k - 1) * z + (c - k * A * (k - 1)) * w := by
      field_simp [hA.ne']; ring
    rw [hid]
    have hsum : c * (k - 1) + (c - k * A * (k - 1)) = k * L := by rw [hL_eq]; ring
    by_cases hcw : 0 ≤ c - k * A * (k - 1)
    · have h1 : (c * (k - 1) + (c - k * A * (k - 1))) * w ≤
          c * (k - 1) * z + (c - k * A * (k - 1)) * w := by
        have := mul_le_mul_of_nonneg_left hw_le (mul_nonneg hc.le (sub_nonneg.2 hk1))
        linarith only [this]
      rw [hsum] at h1
      exact le_trans (mul_le_mul_of_nonneg_left hw_ge (mul_pos hk hL).le) h1
    · push Not at hcw
      have h1 : (c * (k - 1) + (c - k * A * (k - 1))) * z ≤
          c * (k - 1) * z + (c - k * A * (k - 1)) * w := by
        nlinarith only [hcw, hw_le]
      rw [hsum] at h1
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans hw_ge hw_le) (mul_pos hk hL).le) h1
  have hmul : k * A * (N - z) * (c * z / A + (1 - k) * w) ≤
      (A * (k * m + R) - Z * z) * (c * z / A + (1 - k) * w) :=
    mul_le_mul_of_nonneg_right hfac1 hfac2_nn
  have hN_sub : 0 ≤ N - z := sub_nonneg.2 hz_lt.le
  nlinarith only [hmul, h_lin, hN_sub]

/-- `k * L * p - c * d > 0` from `δ < ρ * p`, `k ≥ 1`, `c ≥ k`, `Z > 0`. -/
private lemma kLp_gt_cd {A Z L c k d p : ℝ}
    (hA : 0 < A) (hZ : 0 < Z) (hL : 0 < L) (hc : 0 < c) (hk1 : 1 ≤ k) (hp : 0 < p)
    (hA_eq : k * A = c + Z)
    (hδ_lt : c * d / L < c / (k * A) * p) :
    0 < k * L * p - c * d := by
  have hk : 0 < k := by linarith only [hk1]
  have hρ_le_k : c / (k * A) ≤ k := by
    rw [div_le_iff₀ (mul_pos hk hA), hA_eq]
    nlinarith only [hk1, hc, hZ]
  have h1 : c * d / L < k * p := lt_of_lt_of_le hδ_lt (mul_le_mul_of_nonneg_right hρ_le_k hp.le)
  have h2 : c * d < k * p * L := (div_lt_iff₀ hL).mp h1
  linarith only [h2]

/-- Strict positivity of a convex combination of strictly positive values. -/
private lemma convex_pos_3 {u1 u2 u3 v1 v2 v3 : ℝ}
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hsum : u1 + u2 + u3 = 1)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) :
    0 < u1 * v1 + u2 * v2 + u3 * v3 := by
  by_contra hle
  push Not at hle
  have h1 : u1 * v1 = 0 := le_antisymm (by linarith only [hle, mul_nonneg hu2 hv2.le, mul_nonneg hu3 hv3.le]) (mul_nonneg hu1 hv1.le)
  have h2 : u2 * v2 = 0 := le_antisymm (by linarith only [hle, mul_nonneg hu1 hv1.le, mul_nonneg hu3 hv3.le]) (mul_nonneg hu2 hv2.le)
  have h3 : u3 * v3 = 0 := le_antisymm (by linarith only [hle, mul_nonneg hu1 hv1.le, mul_nonneg hu2 hv2.le]) (mul_nonneg hu3 hv3.le)
  have z1 : u1 = 0 := (mul_eq_zero.mp h1).resolve_right hv1.ne'
  have z2 : u2 = 0 := (mul_eq_zero.mp h2).resolve_right hv2.ne'
  have z3 : u3 = 0 := (mul_eq_zero.mp h3).resolve_right hv3.ne'
  linarith only [hsum, z1, z2, z3]

/-- Negative-tip formula `A180.txt` (7) multiplied by `L`. -/
private lemma neg_tip_eq {a h c k B R d p : ℝ}
    (ha : a ≠ 0) (hh : h ≠ 0) :
    let g := 1 + c - k
    let A := a / h
    let Z := (k * a - h * c) / h
    let L := (h * c + a * (1 - k)) / h
    let m := B + (A - 1) * R
    let N := m + R
    (A * (k * m + R) - Z * p) * (c * p / A + (1 - k) * p) - c * (d + p - p) * (N - p) -
      L * (p - A * R) * (c * p / A - k * p + R) =
      (k * L * p - c * d) * B + A * R * (L * R - c * d) + p * (L * (g - 1) * R + c * d) := by
  intro g A Z L m N
  dsimp [g, A, Z, L, m, N]; field_simp [ha, hh]; ring

end helpers

/-- **HT473b (`A180.txt` §1)**: on `k ≥ 1`, `Z = K / h > 1`, and `s ≤ Z`,
    the **`pos`** field of `RegionPlanar` holds unconditionally. -/
theorem pos_of_kge1_sleZ {a b h c e k s t : ℝ}
    (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hk1 : 1 ≤ k)
    (hck : k ≤ c) (hha : h < a) (hs1 : 1 < s)
    (hal : 0 < h * c + a * (1 - k))
    (hord : (1 - t) * (k * a - h * c) < s * (h * (1 + e) - k * (1 - b)))
    (hu : 0 ≤ (1 - t) * a * (1 + c - k) + s * (e * (a - h) - h * (1 + c - k)))
    (htg : (s - 1) * e < t * (1 + c - k))
    (hZ1 : h < k * a - h * c)
    (hsZ : h * s ≤ k * a - h * c) :
    ∀ ν v : ℝ, 0 ≤ ν → a * ν < b → s * ν + t ≤ v →
      (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
      c * ((1 - b - h * v + a * ν) * (b - a * ν)) <
        a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) := by
  have hk : 0 < k := by linarith only [hk1]
  have hs : 0 < s := by linarith only [hs1]
  have hg : 0 < 1 + c - k := by linarith only [hck]
  have hge : 0 < 1 + c - k + e := by linarith only [hg, he]
  obtain ⟨hA, hZ, hL, hR, h1R, hj, hlam, hp, hδ_lt⟩ :=
    delta_lt_rho_p hh hc he hk1 hck hha hs1 hal hord hu htg hZ1 hsZ
  set g := 1 + c - k with hg_def
  set A := a / h with hA_def
  set Z := (k * a - h * c) / h with hZ_def
  set L := (h * c + a * (1 - k)) / h with hL_def
  set R := e / (g + e) with hR_def
  set B := (1 - R) * b / h with hB_def
  set d := (1 - R) * (g * (1 - b) - e * (a - h)) / (g * h) with hd_def
  set m := B + (A - 1) * R with hm_def
  set N := m + R with hN_def
  set θ := R + (1 - t) * (1 - R) / s with hθ_def
  set j := 1 - s * θ with hj_def
  set lam := 1 - s / A with hlam_def
  set p := j / lam with hp_def
  have h1R_eq : 1 - R = g / (g + e) := by dsimp only [R]; field_simp [hge.ne']; ring
  have hA_eq : k * A = c + Z := by dsimp only [A, Z]; field_simp [hh.ne']; ring
  have hZ_eq : Z = k * A - c := by linarith only [hA_eq]
  have hL_eq : L = c + A * (1 - k) := by dsimp only [L, A]; field_simp [hh.ne']
  have hkLp : 0 < k * L * p - c * d := kLp_gt_cd hA hZ hL hc hk1 hp hA_eq hδ_lt
  have h_diff_wlo : ∀ (ν v : ℝ),
      let z := A * ((1 - R) * ν + R)
      let w := (1 - R) * v + R
      (w - (j + s * z / A)) * h = (1 - R) * (h * (v - (s * ν + t))) := by
    intro ν v z w
    dsimp only [w, j, θ, z, A]; field_simp [(lt_trans hh hha).ne', hh.ne', hs.ne']; ring
  have h_diff_wle : ∀ (ν v : ℝ),
      let z := A * ((1 - R) * ν + R)
      let w := (1 - R) * v + R
      (z - w) * (h * (g + e)) = g * a * ν + e * (a - h) - g * h * v := by
    intro ν v z w
    dsimp only [z, w, A]; rw [h1R_eq]; dsimp only [R]; field_simp [hh.ne', hge.ne']; ring
  intro ν v hν hνb hlo hhi
  set z := A * ((1 - R) * ν + R) with hz_def
  set w := (1 - R) * v + R with hw_def
  have hz_ge : A * R ≤ z := by
    have : R ≤ (1 - R) * ν + R := by linarith only [mul_nonneg h1R.le hν]
    dsimp only [z]; exact mul_le_mul_of_nonneg_left this hA.le
  have hz_lt : z < N := by
    have hdiff : (N - z) * h = (1 - R) * (b - a * ν) := by
      dsimp only [N, m, B, z, A]; field_simp [hh.ne']; ring
    exact sub_pos.mp (pos_of_mul_pos_left (by rw [hdiff]; exact mul_pos h1R (sub_pos.2 hνb)) hh.le)
  have hw_lo : j + s * z / A ≤ w := by
    have hnn : 0 ≤ (1 - R) * (h * (v - (s * ν + t))) :=
      mul_nonneg h1R.le (mul_nonneg hh.le (sub_nonneg.2 hlo))
    have hsub := nonneg_of_mul_nonneg_left (by rw [h_diff_wlo ν v]; exact hnn) hh
    linarith only [hsub]
  have hw_le : w ≤ z := by
    have hsub := nonneg_of_mul_nonneg_left (by rw [h_diff_wle ν v]; linarith only [hhi]) (mul_pos hh hge)
    linarith only [hsub]
  have hlam_p : lam * p = j := by dsimp only [p]; field_simp [hlam.ne']
  have hjs_p : j + s * p / A = p := by
    have : (1 - s / A) * p = p - s * p / A := by ring
    linarith only [hlam_p, this]
  have hp_le_z : p ≤ z := by
    have : j ≤ lam * z := by
      have h1 : j + s * z / A ≤ z := le_trans hw_lo hw_le
      have h2 : lam * z = z - s * z / A := by dsimp only [lam]; ring
      linarith only [h1, h2]
    dsimp only [p]; rwa [div_le_iff₀ hlam, mul_comm]
  have hp_le_w : p ≤ w := by
    have : s * p / A ≤ s * z / A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le_z hs.le) hA.le
    linarith only [hw_lo, hjs_p, this]
  have hbound : (k * L * p - c * d) * (N - z) ≤
      (A * (k * m + R) - Z * z) * (c * z / A + (1 - k) * w) - c * (d + z - w) * (N - z) :=
    pos_div_ge' hc hk1 hck hR hA hL hZ_eq hL_eq hm_def hN_def hz_ge hz_lt hp_le_w hw_le
  have hmargin_pos : 0 < (A * (k * m + R) - Z * z) * (c * z / A + (1 - k) * w) - c * (d + z - w) * (N - z) :=
    lt_of_lt_of_le (mul_pos hkLp (sub_pos.2 hz_lt)) hbound
  have heq := pos_margin_eq (a := a) (b := b) (h := h) (c := c) (e := e) (k := k) (ν := ν) (v := v)
    (lt_trans hh hha).ne' hh.ne' hg.ne' hge.ne'
  have hfac_pos : 0 < (1 - R) * (1 - R) / (h * h) := div_pos (mul_pos h1R h1R) (mul_pos hh hh)
  have horig_pos : 0 < a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) -
      c * ((1 - b - h * v + a * ν) * (b - a * ν)) :=
    pos_of_mul_pos_left (by rw [heq]; exact hmargin_pos) hfac_pos.le
  linarith only [horig_pos]

/-- **HT473b (`A180.txt` §1)**: on `k ≥ 1`, `Z = K / h > 1`, and `s ≤ Z`,
    the **`neg`** field of `RegionPlanar` holds unconditionally. -/
theorem neg_of_kge1_sleZ {a b h c e k s t : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hk1 : 1 ≤ k)
    (hck : k ≤ c) (hha : h < a) (hs1 : 1 < s)
    (hal : 0 < h * c + a * (1 - k))
    (hord : (1 - t) * (k * a - h * c) < s * (h * (1 + e) - k * (1 - b)))
    (hu : 0 ≤ (1 - t) * a * (1 + c - k) + s * (e * (a - h) - h * (1 + c - k)))
    (htg : (s - 1) * e < t * (1 + c - k))
    (hZ1 : h < k * a - h * c)
    (hsZ : h * s ≤ k * a - h * c) :
    ∀ ν v : ℝ, ν ≤ 0 → s * ν + t ≤ v →
      (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
      c * ((1 - b - h * v + a * ν) * (b - a * ν)) + a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v)) <
        a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) := by
  have hk : 0 < k := by linarith only [hk1]
  have hs : 0 < s := by linarith only [hs1]
  have ha : 0 < a := lt_trans hh hha
  have hg : 0 < 1 + c - k := by linarith only [hck]
  have hge : 0 < 1 + c - k + e := by linarith only [hg, he]
  obtain ⟨hA, hZ, hL, hR, h1R, hj, hlam, hp, hδ_lt⟩ :=
    delta_lt_rho_p hh hc he hk1 hck hha hs1 hal hord hu htg hZ1 hsZ
  set g := 1 + c - k with hg_def
  set A := a / h with hA_def
  set Z := (k * a - h * c) / h with hZ_def
  set L := (h * c + a * (1 - k)) / h with hL_def
  set R := e / (g + e) with hR_def
  set B := (1 - R) * b / h with hB_def
  set d := (1 - R) * (g * (1 - b) - e * (a - h)) / (g * h) with hd_def
  set m := B + (A - 1) * R with hm_def
  set N := m + R with hN_def
  set θ := R + (1 - t) * (1 - R) / s with hθ_def
  set j := 1 - s * θ with hj_def
  set lam := 1 - s / A with hlam_def
  set p := j / lam with hp_def
  have h1R_eq : 1 - R = g / (g + e) := by dsimp only [R]; field_simp [hge.ne']; ring
  have hA_eq : k * A = c + Z := by dsimp only [A, Z]; field_simp [hh.ne']; ring
  have hZ_eq : Z = k * A - c := by linarith only [hA_eq]
  have hL_eq : L = c + A * (1 - k) := by dsimp only [L, A]; field_simp [hh.ne']
  have hB_pos : 0 < B := div_pos (mul_pos h1R hb) hh
  have hAR_lt_N : A * R < N := by
    have : N = B + A * R := by dsimp only [N, m]; ring
    linarith only [this, hB_pos]
  have hkLp : 0 < k * L * p - c * d := kLp_gt_cd hA hZ hL hc hk1 hp hA_eq hδ_lt
  have hlam_p : lam * p = j := by dsimp only [p]; field_simp [hlam.ne']
  have hjs_p : j + s * p / A = p := by
    have : lam * p = p - s * p / A := by dsimp only [lam]; ring
    linarith only [hlam_p, this]
  have h_diff_wlo : ∀ (ν v : ℝ),
      let z := A * ((1 - R) * ν + R)
      let w := (1 - R) * v + R
      (w - (j + s * z / A)) * h = (1 - R) * (h * (v - (s * ν + t))) := by
    intro ν v z w
    dsimp only [w, j, θ, z, A]; field_simp [(lt_trans hh hha).ne', hh.ne', hs.ne']; ring
  have h_diff_wle : ∀ (ν v : ℝ),
      let z := A * ((1 - R) * ν + R)
      let w := (1 - R) * v + R
      (z - w) * (h * (g + e)) = g * a * ν + e * (a - h) - g * h * v := by
    intro ν v z w
    dsimp only [z, w, A]; rw [h1R_eq]; dsimp only [R]; field_simp [hh.ne', hge.ne']; ring
  let M : ℝ → ℝ → ℝ := fun z w =>
    (A * (k * m + R) - Z * z) * (c * z / A + (1 - k) * w) - c * (d + z - w) * (N - z) -
      L * (z - A * R) * (c * z / A - k * w + R)
  intro ν v hν hlo hhi
  set z := A * ((1 - R) * ν + R) with hz_def
  set w := (1 - R) * v + R with hw_def
  have hz_le_AR : z ≤ A * R := by
    have : (1 - R) * ν + R ≤ R := by linarith only [mul_nonpos_of_nonneg_of_nonpos h1R.le hν]
    dsimp only [z]; exact mul_le_mul_of_nonneg_left this hA.le
  have hw_lo : j + s * z / A ≤ w := by
    have hnn : 0 ≤ (1 - R) * (h * (v - (s * ν + t))) :=
      mul_nonneg h1R.le (mul_nonneg hh.le (sub_nonneg.2 hlo))
    have hsub := nonneg_of_mul_nonneg_left (by rw [h_diff_wlo ν v]; exact hnn) hh
    linarith only [hsub]
  have hw_le : w ≤ z := by
    have hsub := nonneg_of_mul_nonneg_left (by rw [h_diff_wle ν v]; linarith only [hhi]) (mul_pos hh hge)
    linarith only [hsub]
  have hp_le_z : p ≤ z := by
    have : j ≤ lam * z := by
      have h1 : j + s * z / A ≤ z := le_trans hw_lo hw_le
      have h2 : lam * z = z - s * z / A := by dsimp only [lam]; ring
      linarith only [h1, h2]
    dsimp only [p]; rwa [div_le_iff₀ hlam, mul_comm]
  have hp_le_AR : p ≤ A * R := le_trans hp_le_z hz_le_AR
  -- Vertex 1: (A * R, A * R)
  have hV1 : 0 < M (A * R) (A * R) := by
    have h1 := pos_div_ge' (d := d) hc hk1 hck hR hA hL hZ_eq hL_eq hm_def hN_def
      le_rfl hAR_lt_N hp_le_AR le_rfl
    have h2 : M (A * R) (A * R) =
        (A * (k * m + R) - Z * (A * R)) * (c * (A * R) / A + (1 - k) * (A * R)) -
          c * (d + A * R - A * R) * (N - A * R) := by dsimp only [M]; ring
    rw [h2]
    exact lt_of_lt_of_le (mul_pos hkLp (sub_pos.2 hAR_lt_N)) h1
  -- Vertex 2: (A * R, j + s * R)
  have hV2 : 0 < M (A * R) (j + s * R) := by
    have hw2_ge : p ≤ j + s * R := by
      have : s * p / A ≤ s * (A * R) / A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le_AR hs.le) hA.le
      have hsr : s * (A * R) / A = s * R := by field_simp [hA.ne']
      linarith only [hjs_p, this, hsr]
    have hw2_le : j + s * R ≤ A * R := by
      have h_eq : j + s * (A * R) / A = j + s * R := by field_simp [hA.ne']
      have : j ≤ lam * (A * R) := by
        have := mul_le_mul_of_nonneg_left hp_le_AR hlam.le
        linarith only [this, hlam_p]
      have hlam_AR : lam * (A * R) = A * R - s * R := by dsimp only [lam]; field_simp [hA.ne']
      linarith only [this, hlam_AR]
    have h1 := pos_div_ge' (d := d) hc hk1 hck hR hA hL hZ_eq hL_eq hm_def hN_def
      le_rfl hAR_lt_N hw2_ge hw2_le
    have h2 : M (A * R) (j + s * R) =
        (A * (k * m + R) - Z * (A * R)) * (c * (A * R) / A + (1 - k) * (j + s * R)) -
          c * (d + A * R - (j + s * R)) * (N - A * R) := by dsimp only [M]; ring
    rw [h2]
    exact lt_of_lt_of_le (mul_pos hkLp (sub_pos.2 hAR_lt_N)) h1
  -- Vertex 3: tip (p, p) via A180.txt (7)–(8)
  have hV3 : 0 < M p p := by
    have h_eq := neg_tip_eq (a := a) (h := h) (c := c) (k := k) (B := B) (R := R) (d := d) (p := p)
      ha.ne' hh.ne'
    change 0 < (A * (k * m + R) - Z * p) * (c * p / A + (1 - k) * p) - c * (d + p - p) * (N - p) -
      L * (p - A * R) * (c * p / A - k * p + R)
    rw [h_eq]
    have h_cd_lt : c * d < (c / (k * A)) * L * p := by
      have := (div_lt_iff₀ hL).mp hδ_lt; linarith only [this]
    have hρ_le_k : c / (k * A) ≤ k := by
      rw [div_le_iff₀ (mul_pos hk hA), hA_eq]
      nlinarith only [hk1, hc, hZ]
    have h_kg_ge : c ≤ k * g := by
      have hid : k * g - c = (k - 1) * (c - k) := by dsimp only [g]; ring
      nlinarith only [hid, hk1, hck]
    have h_Nmp : 0 < N - p := lt_of_lt_of_le (sub_pos.2 hAR_lt_N) (sub_le_sub_left hp_le_AR N)
    have h_rew : (k * L * p - c * d) * B + A * R * (L * R - c * d) + p * (L * (g - 1) * R + c * d) =
        L * (k * p * B + A * R * R + (g - 1) * p * R) - c * d * (N - p) := by
      dsimp only [N, m]; ring
    rw [h_rew]
    have h_rhs1 : (c / (k * A)) * p * B ≤ k * p * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ_le_k hp.le) hB_pos.le
    have h_rhs2 : (c / (k * A)) * p * (A * R) ≤ A * R * R + (g - 1) * p * R := by
      have h1 : (c / (k * A)) * p * (A * R) = (c / k) * p * R := by field_simp [hk.ne', hA.ne']
      have h2 : c / k ≤ g := (div_le_iff₀ hk).mpr (by linarith only [h_kg_ge])
      rw [h1]
      have h3 : (c / k) * p * R ≤ g * p * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hp.le) hR.le
      have h4 : g * p * R ≤ A * R * R + (g - 1) * p * R := by
        have := mul_le_mul_of_nonneg_right hp_le_AR hR.le
        linarith only [this]
      exact le_trans h3 h4
    have h_sum : (c / (k * A)) * p * N ≤ k * p * B + A * R * R + (g - 1) * p * R := by
      have : N = B + A * R := by dsimp only [N, m]; ring
      rw [this]; linarith only [h_rhs1, h_rhs2]
    have h_cmp : c * d * (N - p) < L * ((c / (k * A)) * p * N) := by
      have h1 : c * d * (N - p) < (c / (k * A)) * L * p * (N - p) :=
        mul_lt_mul_of_pos_right h_cd_lt h_Nmp
      have h2 : (c / (k * A)) * L * p * (N - p) < L * ((c / (k * A)) * p * N) := by
        have hpos : 0 < (c / (k * A)) * L * p := mul_pos (mul_pos (div_pos hc (mul_pos hk hA)) hL) hp
        nlinarith only [hpos, hp]
      exact lt_trans h1 h2
    nlinarith only [h_sum, h_cmp, hL]
  -- Convex combination on the triangle with vertices (A*R, A*R), (A*R, j+s*R), (p, p)
  have hM_pos : 0 < M z w := by
    have haff : ∀ z' w', M z' w' = M 0 0 + (M 1 0 - M 0 0) * z' + (M 0 1 - M 0 0) * w' :=
      neg_margin_affine ha.ne' hh.ne'
    by_cases heq : A * R = p
    · have hz_eq : z = p := by linarith only [hz_le_AR, hp_le_z, heq]
      have hw_eq : w = p := by rw [hz_eq] at hw_lo hw_le; linarith only [hw_lo, hw_le, hjs_p]
      rw [hz_eq, hw_eq]; exact hV3
    · have hΔ_pos : 0 < A * R - p := sub_pos.2 (lt_of_le_of_ne hp_le_AR (Ne.symm heq))
      set u1 := (w - (j + s * z / A)) / (lam * (A * R - p))
      set u2 := (z - w) / (lam * (A * R - p))
      set u3 := (A * R - z) / (A * R - p)
      have hu1 : 0 ≤ u1 := div_nonneg (sub_nonneg.2 hw_lo) (mul_pos hlam hΔ_pos).le
      have hu2 : 0 ≤ u2 := div_nonneg (sub_nonneg.2 hw_le) (mul_pos hlam hΔ_pos).le
      have hu3 : 0 ≤ u3 := div_nonneg (sub_nonneg.2 hz_le_AR) hΔ_pos.le
      have h_id1 : (w - (j + s * z / A)) + (z - w) = lam * (z - p) := by
        have hlam_eq : lam * (z - p) = (z - s * z / A) - lam * p := by dsimp only [lam]; ring
        linarith only [hlam_eq, hlam_p]
      have husum : u1 + u2 + u3 = 1 := by
        dsimp only [u1, u2, u3]
        have : (w - (j + s * z / A)) / (lam * (A * R - p)) + (z - w) / (lam * (A * R - p)) =
            (z - p) / (A * R - p) := by
          rw [← add_div, h_id1, mul_div_mul_left _ _ hlam.ne']
        rw [this, ← add_div]
        field_simp [hΔ_pos.ne']; ring
      have hcz : u1 * (A * R) + u2 * (A * R) + u3 * p = z := by
        dsimp only [u1, u2, u3]
        have : ((w - (j + s * z / A)) / (lam * (A * R - p)) + (z - w) / (lam * (A * R - p))) * (A * R) =
            (z - p) / (A * R - p) * (A * R) := by
          rw [← add_div, h_id1, mul_div_mul_left _ _ hlam.ne']
        calc (w - (j + s * z / A)) / (lam * (A * R - p)) * (A * R) +
              (z - w) / (lam * (A * R - p)) * (A * R) +
              (A * R - z) / (A * R - p) * p
            = ((w - (j + s * z / A)) / (lam * (A * R - p)) +
                (z - w) / (lam * (A * R - p))) * (A * R) +
                (A * R - z) / (A * R - p) * p := by ring
          _ = (z - p) / (A * R - p) * (A * R) + (A * R - z) / (A * R - p) * p := by rw [this]
          _ = z := by field_simp [hΔ_pos.ne']; ring
      have h_diff_AR : A * R - (j + s * R) = lam * (A * R - p) := by
        have hlam_AR : lam * (A * R) = A * R - s * R := by dsimp only [lam]; field_simp [hA.ne']
        linarith only [hlam_AR, hlam_p]
      have hcw : u1 * (A * R) + u2 * (j + s * R) + u3 * p = w := by
        calc u1 * (A * R) + u2 * (j + s * R) + u3 * p
            = (u1 * (A * R) + u2 * (A * R) + u3 * p) - u2 * (A * R - (j + s * R)) := by ring
          _ = z - u2 * (lam * (A * R - p)) := by rw [hcz, h_diff_AR]
          _ = w := by dsimp only [u2]; rw [div_mul_cancel₀ _ (mul_pos hlam hΔ_pos).ne']; ring
      have hcomb : M z w = u1 * M (A * R) (A * R) + u2 * M (A * R) (j + s * R) + u3 * M p p := by
        rw [haff z w, haff (A * R) (A * R), haff (A * R) (j + s * R), haff p p]
        have h0 := congr_arg (· * M 0 0) husum
        have h1 := congr_arg (· * (M 1 0 - M 0 0)) hcz
        have h2 := congr_arg (· * (M 0 1 - M 0 0)) hcw
        linarith only [h0, h1, h2]
      rw [hcomb]
      exact convex_pos_3 hu1 hu2 hu3 husum hV1 hV2 hV3
  have heq1 := pos_margin_eq (a := a) (b := b) (h := h) (c := c) (e := e) (k := k) (ν := ν) (v := v)
    ha.ne' hh.ne' hg.ne' hge.ne'
  have heq2 := neg_extra_eq (a := a) (h := h) (c := c) (e := e) (k := k) (ν := ν) (v := v)
    ha.ne' hh.ne' hge.ne'
  have hM_eq : (a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) -
      (c * ((1 - b - h * v + a * ν) * (b - a * ν)) + a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v)))) *
      ((1 - R) * (1 - R) / (h * h)) = M z w := by
    change (a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) -
        (c * ((1 - b - h * v + a * ν) * (b - a * ν)) + a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v)))) *
        ((1 - R) * (1 - R) / (h * h)) =
      (A * (k * m + R) - Z * z) * (c * z / A + (1 - k) * w) - c * (d + z - w) * (N - z) -
        L * (z - A * R) * (c * z / A - k * w + R)
    linear_combination heq1 - heq2
  have hfac_pos : 0 < (1 - R) * (1 - R) / (h * h) := div_pos (mul_pos h1R h1R) (mul_pos hh hh)
  have horig_pos : 0 < a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) -
      (c * ((1 - b - h * v + a * ν) * (b - a * ν)) + a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v))) :=
    pos_of_mul_pos_left (by rw [hM_eq]; exact hM_pos) hfac_pos.le
  linarith only [horig_pos]

section wall
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2 Minimality.H29.PlanarEC Minimality.H29.SlideReduce
variable {x : Fin 7 → ℝ³}

/-- **Wall SZ** (A180 section 1; Lean by Hydrogen, HT473b): for `k ≥ 1`, `K < h s` on the main side off the ties; on `h s ≤ K`
the region Planar holds. -/
def WallSZN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 →
    (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 ≠ N.s * N.h2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) ≠ N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) →
        1 ≤ N.h2 → N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s

theorem wallSZ_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hPl : ¬ PlanarRegion.RegionPlanarN N) (hMH : ChamberMH.WallMHN N)
    (hA : ChamberHA.WallHAN N) (hO : WallOrdN N) (hM : WallMN N) (h4 : WallH4N N) (hU : WallUN N) (hCK : WallCKN N) (hK2 : WallK2N N) :
    WallSZN N := by
  intro hs hq hJ htie hne hm1 hot hk1
  by_contra hsz
  push Not at hsz
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hha := hA.ha (by linarith) hhk
  have o := hO hs.le hq hJ hm1
  have o' := lt_of_le_of_ne o hot
  have hp := ord_pos H ht hhk o
  have hck := hCK hs hq
  have h4' := h4 hs hq hJ htie hne
  have hu := hU hs hq hJ htie hne
  have hm := hM hs hq hJ hm1 hck h4' hu htie
  have hHM := hMH hs.le (by linarith) hhk
  have hm' : 0 < (1 + -N.a2 - N.h2) * (1 - N.b0) - -N.b2 * (-N.a0 - N.h0) := by linarith
  have hal : 0 < N.h0 * -N.a2 + -N.a0 * (1 - N.h2) := by linarith
  have hu' : 0 ≤ (1 - N.t) * -N.a0 * (1 + -N.a2 - N.h2) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) := by linarith
  have htg : (N.s - 1) * -N.b2 < N.t * (1 + -N.a2 - N.h2) := by linarith [H.x2F7]
  have hZ1 := (hK2 hs hq hJ htie hne hm1 hot).1
  have hsZ : N.h0 * N.s ≤ N.h2 * -N.a0 - N.h0 * -N.a2 := hsz
  refine hPl ⟨⟨hs, ht, by linarith, hhk, hha, by linarith [hHM, mul_comm N.b0 N.h2], hck, h4', hal, hu⟩, hp.2, hm', hq, h1, htie, hp.1,
    pos_of_kge1_sleZ H.hh H.hc H.he hk1 hck hha hs hal o' hu' htg hZ1 hsZ,
    neg_of_kge1_sleZ H.hb H.hh H.hc H.he hk1 hck hha hs hal o' hu' htg hZ1 hsZ⟩

/-- The open statement `SlideReduce.StageGOpen29Q47` with one more hypothesis, the wall `WallSZN`. -/
def StageGOpen29Q48 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → Coverage2.WallK2N N → PlanarEC.WallECN N → SlideReduce.WallSPN N → WallSZN N → False

theorem stageGOpen29Q47_of_Q48 (hQ : StageGOpen29Q48) : SlideReduce.StageGOpen29Q47 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP
    (wallSZ_of N hI hD ht hPl hWM hWA hOr hWMm hWH4 hWU hWC hWK2)

end wall

end Minimality.H29.PlanarS
