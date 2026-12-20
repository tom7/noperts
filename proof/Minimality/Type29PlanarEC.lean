module

public import Minimality.Type29WallK2

/-!
# Type 29: `k ≥ 1 → e < c` via `RegionPlanar` (`HT471b`, `A179.txt` §2–§3)

Pure real-algebra proof that on the main cell with `k ≥ 1`, `e ≥ c`, and `P1456N`,
both strict inequalities `pos` and `neg` of `Minimality.H29.PlanarRegion.RegionPlanar`
hold on the entire strip:
* `pos_of_kge1_ece`: the `pos` field of `RegionPlanar`.
* `neg_of_kge1_ece`: the `neg` field of `RegionPlanar`.

Uses the exact elimination of `A179.txt` §2 (`N` affine in `(x, y)`, `U` concave,
`Q` Bernstein expansion on `[0, B]`) and the `Z ≥ C` / `Z < C` split of §3 (11)–(13).
No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.PlanarEC

section helpers
variable {a b h c e k s t : ℝ}

/-- From `P1456N` (`c ≤ k * s → s * e ≤ t * c`), `e ≥ c`, `s > 1`, `t < 1`,
    we have `k * s < c` (i.e. `s < C = c / k`). -/
lemma ks_lt_c_of_p1456
    (hc : 0 < c) (he : c ≤ e) (hs1 : 1 < s) (ht1 : t < 1)
    (hP1 : c ≤ k * s → s * e ≤ t * c) :
    k * s < c := by
  by_contra hge
  push Not at hge
  have hse := hP1 hge
  nlinarith only [hse, hc, he, hs1, ht1]

/-- Key `A179.txt` §3 (11)–(13) lemma for `k ≥ 1, e ≥ c`:
    the negative tip `N(x0, W)` is strictly positive. -/
private lemma Nx0W_pos
    (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (hek : c ≤ e) (hk1 : 1 ≤ k)
    (hck : k ≤ c) (hhk : h < k) (hha : h < a) (hs1 : 1 < s) (ht1 : t < 1)
    (hal : 0 < h * c + a * (1 - k))
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (h4 : h * (1 + c) ≤ k * a)
    (hF2 : ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) ≤
      (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)))
    (hord : (1 - t) * (k * a - h * c) < s * (h * (1 + e) - k * (1 - b)))
    (hu : 0 ≤ (1 - t) * a * (1 + c - k) + s * (e * (a - h) - h * (1 + c - k)))
    (htg : (s - 1) * e < t * (1 + c - k))
    (hks : k * s < c) :
    let g := 1 + c - k
    let A := a / h
    let D := A - 1
    let Z := (k * a - h * c) / h
    let L := (h * c + a * (1 - k)) / h
    let R := e / (g + e)
    let B := (1 - R) * b / h
    let d := (1 - R) * (g * (1 - b) - e * (a - h)) / (g * h)
    let W := D * R
    let T := (1 - R) * t
    let lam := 1 - s / A
    let x0 := (T - W) / lam
    0 < L * ((x0 + A * R) * (k * B + (g - 1) * R) + A * R * R) - c * d * (B - x0) := by
  intro g A D Z L R B d W T lam x0
  have hk : 0 < k := by linarith only [hk1]
  have he : 0 < e := by linarith only [hc, hek]
  have hg_ge : 1 ≤ g := by dsimp [g]; linarith only [hck]
  have hg : 0 < g := by linarith only [hg_ge]
  have hge : 0 < g + e := by linarith only [hg, he]
  have hA : 0 < A := div_pos (lt_trans hh hha) hh
  have hD : 0 < D := by dsimp [D, A]; rw [sub_pos, one_lt_div hh]; exact hha
  have hL : 0 < L := div_pos hal hh
  have hR : 0 < R := div_pos he hge
  have h1R : 0 < 1 - R := by dsimp [R]; rw [sub_pos, div_lt_one hge]; linarith only [hg]
  have hB : 0 < B := div_pos (mul_pos h1R hb) hh
  have hd : 0 < d := div_pos (mul_pos h1R hm1) (mul_pos hg hh)
  have h1R_eq : 1 - R = g / (g + e) := by dsimp [R]; field_simp [hge.ne']; ring
  -- Useful identities
  have hZ_gt : 1 < Z := by
    have hK_ge : h ≤ k * a - h * c := by linarith only [h4]
    have hK_gt : h < k * a - h * c := by
      rcases hK_ge.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hal_eq : h * c + a * (1 - k) = a - h := by linarith only [heq]
        rw [hal_eq, heq.symm] at hF2
        have hdif : ((1 + c - k) * (k * b + h * e) + e * h) -
            ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * h) = (1 + c - k) * (k - h) := by ring
        have hgt : (1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * h <
            (1 + c - k) * (k * b + h * e) + e * h := by linarith only [hdif, mul_pos hg (sub_pos.2 hhk)]
        rw [mul_comm _ (a - h)] at hF2
        exact absurd hF2 (not_le.2 (mul_lt_mul_of_pos_left hgt (sub_pos.2 hha)))
    dsimp [Z]; rwa [one_lt_div hh]
  have hZ : 0 < Z := by linarith only [hZ_gt]
  have hA_eq : A = (c + Z) / k := by dsimp [A, Z]; field_simp [hh.ne', hk.ne']; ring
  have hs_lt_A : s < A := by
    have : k * s < c + Z := by linarith only [hks, hZ]
    rw [hA_eq, lt_div_iff₀ hk]; linarith only [this]
  have hlam : 0 < lam := by dsimp [lam]; rw [sub_pos, div_lt_one hA]; exact hs_lt_A
  -- Eq (9): R ≥ c/(g+c), A*R > 1, T < W
  have hR_ge : c / (g + c) ≤ R := by
    dsimp [R]; rw [div_le_div_iff₀ (by linarith only [hg, hc]) hge]
    nlinarith only [hek, hg]
  have hAR : 1 < A * R := by
    have hc1 : c * (c + 1) ≥ k * (g + c) := by
      have : c * (c + 1) - k * (g + c) = (c - k) ^ 2 + (c - k) := by dsimp [g]; ring
      nlinarith only [this, hck, sq_nonneg (c - k)]
    have hA_gt : (c + 1) / k < A := by rw [hA_eq]; exact div_lt_div_of_pos_right (by linarith only [hZ_gt]) hk
    have h1 : 1 ≤ ((c + 1) / k) * (c / (g + c)) := by
      rw [div_mul_div_comm, one_le_div (mul_pos hk (by linarith only [hg, hc]))]; linarith only [hc1]
    have h2 : ((c + 1) / k) * (c / (g + c)) < A * R :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hA_gt (div_pos hc (by linarith only [hg, hc])))
        (mul_le_mul_of_nonneg_left hR_ge hA.le)
    linarith only [h1, h2]
  -- Define θ, C, δ, p
  set θ := R + (1 - t) * (1 - R) / s with hθ_def
  have hs : 0 < s := by linarith only [hs1]
  have hθ_ge : 1 / A ≤ θ := by
    have h_id : A * θ - 1 = (1 - R) * ((1 - t) * a * g + s * (e * (a - h) - h * g)) / (s * g * h) := by
      dsimp [θ, A, R]; rw [h1R_eq]; field_simp [hh.ne', hg.ne', hge.ne', hs.ne']; dsimp [g]; ring
    have hnn : 0 ≤ A * θ - 1 := by
      rw [h_id]; exact div_nonneg (mul_nonneg h1R.le hu) (mul_pos (mul_pos hs hg) hh).le
    rw [div_le_iff₀ hA]; linarith only [hnn]
  have hθ_lt : Z * θ < 1 - k * d := by
    have h_ord' : Z * (θ - R) < 1 - k * d - Z * R := by
      have h_lhs : (Z * (θ - R)) * (s * h) = (1 - R) * ((1 - t) * (k * a - h * c)) := by
        dsimp [θ, Z]; field_simp [hh.ne', hs.ne']; ring
      have h_rhs : (1 - k * d - Z * R) * (s * h) = (1 - R) * (s * (h * (1 + e) - k * (1 - b))) := by
        dsimp [d, Z, R]; rw [h1R_eq]; field_simp [hh.ne', hg.ne', hge.ne']; dsimp [g]; ring
      have hmul := mul_lt_mul_of_pos_left hord h1R
      exact lt_of_mul_lt_mul_right (by linarith only [h_lhs, h_rhs, hmul]) (mul_pos hs hh).le
    linarith only [h_ord']
  have hR_lt_θ : R < θ := by
    dsimp [θ]; linarith only [div_pos (mul_pos (sub_pos.2 ht1) h1R) hs]
  have hkd_lt : k * d < 1 - Z * R := by
    have : Z * R < Z * θ := mul_lt_mul_of_pos_left hR_lt_θ hZ
    linarith only [hθ_lt, this]
  set C := c / k with hC_def
  set del := c * d / L with hdel_def
  set p := x0 + A * R with hp_def
  have hp_id : p = (T - (s - 1) * R) / lam := by
    dsimp [p, x0, W, lam, D]; field_simp [hlam.ne', hA.ne']; ring
  have hp : 0 < p := by
    rw [hp_id]; refine div_pos ?_ hlam
    dsimp [T, R]; rw [h1R_eq]; field_simp [hge.ne']; linarith only [htg]
  -- Eq (10): δ < C*(1-ZR)/L < R
  have hdel_lt_C : del < C * (1 - Z * R) / L := by
    dsimp [del, C]
    have : c * d < (c / k) * (1 - Z * R) := by
      have := mul_lt_mul_of_pos_left hkd_lt (div_pos hc hk)
      field_simp [hk.ne'] at this ⊢; linarith only [this]
    exact div_lt_div_of_pos_right this hL
  have hcZ_id : c * Z + k * L = c + g * Z := by
    dsimp [Z, L, g]; field_simp [hh.ne']; ring
  have hden_pos : 0 < (c + g * Z) * R - c := by
    have : c < (c + g * Z) * (c / (g + c)) := by
      rw [mul_div_assoc', lt_div_iff₀ (by linarith only [hg, hc])]
      have hid : (c + g * Z) * c - c * (g + c) = c * g * (Z - 1) := by ring
      have hpos : 0 < c * g * (Z - 1) := mul_pos (mul_pos hc hg) (sub_pos.2 hZ_gt)
      linarith only [hid, hpos]
    exact sub_pos.2 (lt_of_lt_of_le this (mul_le_mul_of_nonneg_left hR_ge (by positivity)))
  have hC_lt_R : C * (1 - Z * R) / L < R := by
    rw [div_lt_iff₀ hL]
    have h1 : c * (1 - Z * R) < k * L * R := by
      have hid : k * L * R - c * (1 - Z * R) = (c + g * Z) * R - c := by
        have : k * L = c + g * Z - c * Z := by linarith only [hcZ_id]
        rw [this]; ring
      linarith only [hid, hden_pos]
    have h2 := mul_lt_mul_of_pos_right h1 (inv_pos.2 hk)
    dsimp [C]; field_simp [hk.ne'] at h2 ⊢; linarith only [h2]
  have hdel_lt_R : del < R := lt_trans hdel_lt_C hC_lt_R
  -- Eq (12): N(x0, W) / L = (k*p - del)*B + A*R*(R - del) + p*((g - 1)*R + del)
  have h12 : L * ((x0 + A * R) * (k * B + (g - 1) * R) + A * R * R) - c * d * (B - x0) =
      L * ((k * p - del) * B + A * R * (R - del) + p * ((g - 1) * R + del)) := by
    dsimp [del, p]; field_simp [hL.ne']; ring
  rw [h12]; refine mul_pos hL ?_
  have hterm3 : 0 < p * ((g - 1) * R + del) :=
    mul_pos hp (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith only [hg_ge]) hR.le) (div_pos (mul_pos hc hd) hL))
  by_cases hZC : C ≤ Z
  · -- Case Z ≥ C: δ < C*(1-Zθ)/L ≤ C*p/A ≤ k*p
    have hlam_p : 1 - s * θ = lam * p := by
      dsimp [θ, lam, p, x0, W, T, D]; field_simp [hlam.ne', hA.ne', hs.ne']; ring
    have h1 : 1 - Z * θ ≤ (A - Z) / (A - s) * (1 - s * θ) := by
      have hAs : 0 < A - s := sub_pos.2 hs_lt_A
      have hs_lt_C : s < C := by dsimp [C]; rw [lt_div_iff₀ hk]; linarith only [hks]
      have hstep : 0 ≤ (Z - s) * (A * θ - 1) :=
        mul_nonneg (by linarith only [hZC, hs_lt_C])
          (by have := (div_le_iff₀ hA).mp hθ_ge; linarith only [this])
      have hid : (A - Z) * (1 - s * θ) - (A - s) * (1 - Z * θ) = (Z - s) * (A * θ - 1) := by ring
      have hle : (1 - Z * θ) * (A - s) ≤ (A - Z) * (1 - s * θ) := by linarith only [hstep, hid]
      exact (le_div_iff₀ hAs).mpr hle |>.trans_eq (by rw [div_mul_eq_mul_div])
    have hdel_lt_kp : del < k * p := by
      have hdel_θ : del < C * (1 - Z * θ) / L := by
        dsimp [del, C]
        have : c * d < (c / k) * (1 - Z * θ) := by
          have := mul_lt_mul_of_pos_left (show k * d < 1 - Z * θ by linarith only [hθ_lt]) (div_pos hc hk)
          field_simp [hk.ne'] at this ⊢; linarith only [this]
        exact div_lt_div_of_pos_right this hL
      have hAL : A - Z = L := by dsimp [A, Z, L]; field_simp [hh.ne']; ring
      have hAs : A - s = A * lam := by dsimp [lam]; field_simp [hA.ne']
      have hle1 : C * (1 - Z * θ) / L ≤ C * p / A := by
        have h' : (A - Z) / (A - s) * (1 - s * θ) = L * p / A := by
          rw [hAL, hAs, hlam_p]; field_simp [hA.ne', hlam.ne']
        rw [h'] at h1
        have h'' := mul_le_mul_of_nonneg_left h1 (div_pos hc hk).le
        rw [div_le_iff₀ hL]
        have hring : C * (L * p / A) = C * p / A * L := by ring
        linarith only [h'', hring]
      have hCA : C / A ≤ k := by
        rw [div_le_iff₀ hA, hA_eq]
        have h_cz : c ≤ k * Z := by
          dsimp [C] at hZC; rw [div_le_iff₀ hk] at hZC; linarith only [hZC]
        dsimp [C]; field_simp [hk.ne']
        nlinarith only [h_cz, hk, hc]
      have hle2 : C * p / A ≤ k * p := by
        rw [show C * p / A = C / A * p by ring]; exact mul_le_mul_of_nonneg_right hCA hp.le
      linarith only [hdel_θ, hle1, hle2]
    have hterm1 : 0 < (k * p - del) * B := mul_pos (sub_pos.2 hdel_lt_kp) hB
    have hterm2 : 0 < A * R * (R - del) := mul_pos (mul_pos hA hR) (sub_pos.2 hdel_lt_R)
    linarith only [hterm1, hterm2, hterm3]
  · -- Case Z < C: prove B ≤ A*R*(Z - 1) (13), then δ*B < A*R*(R - δ)
    push Not at hZC
    have h3 : L * (k * (B + D * R) + R) ≤ D * (1 - k * d) := by
      have h_num : (L * (k * (B + D * R) + R)) * (h * h * (g + e)) =
          ((g * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) := by
        dsimp [L, B, D, R, A]; rw [h1R_eq]; field_simp [hh.ne', hge.ne']; dsimp [g]; ring
      have h_rhs : (D * (1 - k * d)) * (h * h * (g + e)) =
          (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) := by
        dsimp [D, d, R, A]; rw [h1R_eq]; field_simp [hh.ne', hg.ne', hge.ne']; dsimp [g]; ring
      have hden : 0 < h * h * (g + e) := mul_pos (mul_pos hh hh) hge
      exact le_of_mul_le_mul_right (by rw [h_num, h_rhs]; exact hF2) hden
    have hkB_le : k * B ≤ (Z - 1) / L := by
      have h1 : k * (B + D * R) + R ≤ D / L := by
        have hkd_nn : 0 ≤ k * d := (mul_pos hk hd).le
        exact (le_div_iff₀ hL).mpr (by nlinarith only [h3, hkd_nn, hD])
      have hDL : D / L = (Z - 1) / L + 1 := by
        have : D - L = Z - 1 := by dsimp [D, L, Z, A]; field_simp [hh.ne']; ring
        have hL' : ((Z - 1) / L + 1) * L = D := by field_simp [hL.ne']; linarith only [this]
        exact mul_right_cancel₀ hL.ne' (by rw [div_mul_cancel₀ _ hL.ne', hL'])
      have hkD_id : k * D + 1 = g + Z := by dsimp [D, Z, g, A]; field_simp [hh.ne']; ring
      have hg1R : 1 ≤ (g + 1) * R := by
        have hc1 : 1 ≤ c := by linarith only [hk1, hck]
        have : 1 / (g + 1) ≤ c / (g + c) := by
          rw [div_le_div_iff₀ (by linarith only [hg]) (by linarith only [hg, hc])]; nlinarith only [hc1, hg]
        have hle : 1 / (g + 1) ≤ R := le_trans this hR_ge
        have hle' := (div_le_iff₀ (by linarith only [hg])).mp hle
        linarith only [hle']
      have hgZR : 1 ≤ (g + Z) * R := by nlinarith only [hg1R, hZ_gt, hR]
      rw [hDL] at h1
      have hkm : k * B + (g + Z) * R = k * (B + D * R) + R := by rw [← hkD_id]; ring
      linarith only [h1, hkm, hgZR]
    have hkL_ge : 1 ≤ k * L := by
      have h_id : k * L = c - (k - 1) * Z := by dsimp [L, Z]; field_simp [hh.ne']; ring
      have h1 : c - (k - 1) * C = C := by dsimp [C]; field_simp [hk.ne']; ring
      have hC_ge : 1 ≤ C := by dsimp [C]; rw [one_le_div hk]; exact hck
      nlinarith only [h_id, h1, hC_ge, hZC, hk1]
    have hB_le : B ≤ A * R * (Z - 1) := by
      have h1 : B ≤ (Z - 1) / (k * L) := by
        rw [le_div_iff₀ (mul_pos hk hL)]
        have := (le_div_iff₀ hL).mp hkB_le
        linarith only [this]
      have h2 : (Z - 1) / (k * L) ≤ Z - 1 := div_le_self (by linarith only [hZ_gt]) hkL_ge
      nlinarith only [h1, h2, hAR, hZ_gt]
    have hdel_rel : del * (Z - 1) < R - del := by
      have hdel_Z : del * Z < R := by
        have h1' : del * (k * L) < c * (1 - Z * R) := by
          have h0 : del * L < C * (1 - Z * R) := by
            dsimp [del] at hdel_lt_C ⊢
            have := (div_lt_div_iff_of_pos_right hL).mp hdel_lt_C
            field_simp [hL.ne']; linarith only [this]
          have h1 := mul_lt_mul_of_pos_left h0 hk
          have h2 : k * (C * (1 - Z * R)) = c * (1 - Z * R) := by dsimp [C]; field_simp [hk.ne']
          linarith only [h1, h2]
        have h2' : c * Z * (1 - Z * R) ≤ R * (k * L) := by
          have hkl : k * L = c + g * Z - c * Z := by linarith only [hcZ_id]
          have hlin : 0 < c * (Z * Z - Z + 1) + g * Z := by
            have : 0 < Z * Z - Z + 1 := by nlinarith only [sq_nonneg (Z - 1 / 2)]
            positivity
          have hmono : (c / (g + c)) * (k * L) - c * Z * (1 - Z * (c / (g + c))) ≤
              R * (k * L) - c * Z * (1 - Z * R) := by
            have hdiff : (R * (k * L) - c * Z * (1 - Z * R)) -
                ((c / (g + c)) * (k * L) - c * Z * (1 - Z * (c / (g + c)))) =
                (R - c / (g + c)) * (c * (Z * Z - Z + 1) + g * Z) := by rw [hkl]; ring
            linarith only [hdiff, mul_nonneg (sub_nonneg.2 hR_ge) hlin.le]
          have hbase : (c / (g + c)) * (k * L) - c * Z * (1 - Z * (c / (g + c))) =
              c * c * (Z - 1) ^ 2 / (g + c) := by
            rw [hkl]; field_simp [(by linarith only [hg, hc] : g + c ≠ 0)]; ring
          have hnn : 0 ≤ c * c * (Z - 1) ^ 2 / (g + c) := by positivity
          linarith only [hmono, hbase, hnn]
        have h3' : del * (k * L) * Z < R * (k * L) :=
          lt_of_lt_of_le (by have := mul_lt_mul_of_pos_right h1' hZ; linarith only [this]) h2'
        exact lt_of_mul_lt_mul_right (by linarith only [h3']) (mul_pos hk hL).le
      linarith only [hdel_Z]
    have hterm12 : 0 < (k * p - del) * B + A * R * (R - del) := by
      have : del * B < A * R * (R - del) := by
        have hpos_del : 0 < del := div_pos (mul_pos hc hd) hL
        have h1' : del * B ≤ del * (A * R * (Z - 1)) := mul_le_mul_of_nonneg_left hB_le hpos_del.le
        have h2' : del * (A * R * (Z - 1)) < A * R * (R - del) := by
          have := mul_lt_mul_of_pos_left hdel_rel (mul_pos hA hR); linarith only [this]
        exact lt_of_le_of_lt h1' h2'
      have hkp : 0 < k * p * B := mul_pos (mul_pos hk hp) hB
      linarith only [this, hkp]
    linarith only [hterm12, hterm3]

end helpers

/-- Standalone polynomial identity relating `P(x, y)` to the `pos` margin of `RegionPlanar`. -/
private lemma P_eq_orig {a b h c e k ν v : ℝ}
    (ha : a ≠ 0) (hh : h ≠ 0) (hg : 1 + c - k ≠ 0) (hge : 1 + c - k + e ≠ 0) :
    let g := 1 + c - k
    let A := a / h
    let D := A - 1
    let Z := (k * a - h * c) / h
    let L := (h * c + a * (1 - k)) / h
    let R := e / (g + e)
    let B := (1 - R) * b / h
    let d := (1 - R) * (g * (1 - b) - e * (a - h)) / (g * h)
    let Y := k * B + g * R
    let X := D * R + d
    let x := A * (1 - R) * ν
    let y := (1 - R) * (v - A * ν)
    ((A * Y - Z * x) * (g * R + (1 - k) * y + L * x / A) - c * (X - y) * (B - x)) * (h * h / ((1 - R) * (1 - R))) =
      a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) -
        c * ((1 - b - h * v + a * ν) * (b - a * ν)) := by
  intro g A D Z L R B d Y X x y
  have h1R : 1 - R = g / (g + e) := by
    have hge' : g + e ≠ 0 := hge
    dsimp [R]; field_simp [hge']; ring
  dsimp [x, y, A, Y, B, Z, R, L, X, d, D]
  rw [h1R]
  have hA_ne : a / h ≠ 0 := div_ne_zero ha hh
  have hg' : g ≠ 0 := hg
  have hge' : g + e ≠ 0 := hge
  field_simp [hh, hg', hge', ha, hA_ne]
  dsimp [g]; ring

/-- Standalone polynomial identity relating `N(x, y)` to the `neg` margin of `RegionPlanar`. -/
private lemma N_eq_orig {a b h c e k ν v : ℝ}
    (ha : a ≠ 0) (hh : h ≠ 0) (hg : 1 + c - k ≠ 0) (hge : 1 + c - k + e ≠ 0) :
    let g := 1 + c - k
    let A := a / h
    let D := A - 1
    let Z := (k * a - h * c) / h
    let L := (h * c + a * (1 - k)) / h
    let R := e / (g + e)
    let B := (1 - R) * b / h
    let d := (1 - R) * (g * (1 - b) - e * (a - h)) / (g * h)
    let Y := k * B + g * R
    let X := D * R + d
    let x := A * (1 - R) * ν
    let y := (1 - R) * (v - A * ν)
    (A * Y * g * R - c * X * B + (c * X + L * Y - A * g * R) * x + (c * B + A * (1 - k) * Y) * y) *
        (h * h / ((1 - R) * (1 - R))) =
      a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) -
        (c * ((1 - b - h * v + a * ν) * (b - a * ν)) + a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v))) := by
  intro g A D Z L R B d Y X x y
  have h1R : 1 - R = g / (g + e) := by
    have hge' : g + e ≠ 0 := hge
    dsimp [R]; field_simp [hge']; ring
  dsimp [x, y, A, Y, B, Z, R, L, X, d, D]
  rw [h1R]
  have hg' : g ≠ 0 := hg
  have hge' : g + e ≠ 0 := hge
  field_simp [hh, hg', hge', ha]
  dsimp [g]; ring

/-- Standalone helper: positivity of `P(x, y)` on the strip `[0, B) × [T - λx, W]`. -/
private lemma P_pos_of_strip {A Y Z g R k L c X B T W lam q2 x y : ℝ}
    (hA : 0 < A) (hZ : 0 < Z) (hL : 0 < L) (hB : 0 < B) (hq2 : 0 < q2)
    (hP0W : 0 < (A * Y - Z * 0) * (g * R + (1 - k) * W + L * 0 / A) - c * (X - W) * (B - 0))
    (hP0T : 0 < (A * Y - Z * 0) * (g * R + (1 - k) * T + L * 0 / A) - c * (X - T) * (B - 0))
    (hPBW : 0 < (A * Y - Z * B) * (g * R + (1 - k) * W + L * B / A) - c * (X - W) * (B - B))
    (hQB : q2 * B * B < (A * Y - Z * B) * (g * R + (1 - k) * (T - lam * B) + L * B / A) - c * (X - (T - lam * B)) * (B - B))
    (hq2_eq : q2 = c * lam - Z * (L / A - (1 - k) * lam))
    (hx_nn : 0 ≤ x) (hx_lt_B : x < B) (hy_lo : T - lam * x ≤ y) (hy_hi : y ≤ W) :
    0 < (A * Y - Z * x) * (g * R + (1 - k) * y + L * x / A) - c * (X - y) * (B - x) := by
  let P : ℝ → ℝ → ℝ := fun u w => (A * Y - Z * u) * (g * R + (1 - k) * w + L * u / A) - c * (X - w) * (B - u)
  have hUx : 0 < P x W := by
    have h_conc : B * P x W = (B - x) * P 0 W + x * P B W + Z * L / A * B * x * (B - x) := by
      dsimp [P]; field_simp [hA.ne']; ring
    have h1 : 0 < (B - x) * P 0 W := mul_pos (sub_pos.2 hx_lt_B) hP0W
    have h2 : 0 ≤ x * P B W := mul_nonneg hx_nn hPBW.le
    have h3 : 0 ≤ Z * L / A * B * x * (B - x) :=
      mul_nonneg (mul_nonneg (mul_nonneg (div_pos (mul_pos hZ hL) hA).le hB.le) hx_nn) (sub_pos.2 hx_lt_B).le
    exact pos_of_mul_pos_right (by linarith only [h_conc, h1, h2, h3]) hB.le
  have hQx : 0 < P x (T - lam * x) := by
    have h_bern : B * P x (T - lam * x) =
        (B - x) * P 0 T + x * (P B (T - lam * B) - q2 * B * (B - x)) := by
      dsimp [P]; rw [hq2_eq]; field_simp [hA.ne']; ring
    have h1 : 0 < (B - x) * P 0 T := mul_pos (sub_pos.2 hx_lt_B) hP0T
    have h2 : q2 * B * (B - x) ≤ q2 * B * B := by
      have : 0 ≤ q2 * B * x := mul_nonneg (mul_pos hq2 hB).le hx_nn
      linarith only [this]
    have h3 : 0 ≤ x * (P B (T - lam * B) - q2 * B * (B - x)) :=
      mul_nonneg hx_nn (by linarith only [hQB, h2])
    exact pos_of_mul_pos_right (by linarith only [h_bern, h1, h3]) hB.le
  by_cases hgap : T - lam * x = W
  · have : y = W := le_antisymm hy_hi (by linarith only [hy_lo, hgap])
    rwa [this]
  · have hgap_lt : T - lam * x < W := lt_of_le_of_ne (le_trans hy_lo hy_hi) hgap
    have h_aff : (W - (T - lam * x)) * P x y =
        (W - y) * P x (T - lam * x) + (y - (T - lam * x)) * P x W := by dsimp [P]; ring
    have hsum : 0 < (W - y) * P x (T - lam * x) + (y - (T - lam * x)) * P x W := by
      rcases (sub_nonneg.2 hy_hi).lt_or_eq with h1 | h1
      · linarith only [mul_pos h1 hQx, mul_nonneg (sub_nonneg.2 hy_lo) hUx.le]
      · have hyW : y = W := by linarith only [h1]
        rw [hyW]; linarith only [mul_pos (sub_pos.2 hgap_lt) hUx]
    exact pos_of_mul_pos_right (by linarith only [h_aff, hsum]) (sub_pos.2 hgap_lt).le

/-- Standalone helper: positivity of an affine function on the closed triangle `(0,T), (0,W), (x0,W)`. -/
private lemma N_pos_of_tri {a0 a1 a2 T W lam x0 x y : ℝ}
    (hlam : 0 < lam) (hTW : T < W) (hx0 : x0 = (T - W) / lam)
    (h0T : 0 < a0 + a2 * T) (h0W : 0 < a0 + a2 * W) (hx0W : 0 < a0 + a1 * x0 + a2 * W)
    (hx_le : x ≤ 0) (hy_lo : T - lam * x ≤ y) (hy_hi : y ≤ W) :
    0 < a0 + a1 * x + a2 * y := by
  have h_tri : (W - T) * (a0 + a1 * x + a2 * y) =
      (W - y) * (a0 + a2 * T) + (y - (T - lam * x)) * (a0 + a2 * W) + (lam * (-x)) * (a0 + a1 * x0 + a2 * W) := by
    rw [hx0]; field_simp [hlam.ne']; ring
  have hw1 : 0 ≤ W - y := sub_nonneg.2 hy_hi
  have hw2 : 0 ≤ y - (T - lam * x) := sub_nonneg.2 hy_lo
  have hw3 : 0 ≤ lam * (-x) := mul_nonneg hlam.le (neg_nonneg.2 hx_le)
  have hw_sum : (W - y) + (y - (T - lam * x)) + lam * (-x) = W - T := by ring
  have hw_pos : 0 < W - T := sub_pos.2 hTW
  have hpos_sum : 0 < (W - y) * (a0 + a2 * T) + (y - (T - lam * x)) * (a0 + a2 * W) + (lam * (-x)) * (a0 + a1 * x0 + a2 * W) := by
    by_contra hle; push Not at hle
    have h1 : (W - y) * (a0 + a2 * T) ≤ 0 := by nlinarith only [hle, mul_nonneg hw2 h0W.le, mul_nonneg hw3 hx0W.le]
    have h2 : (y - (T - lam * x)) * (a0 + a2 * W) ≤ 0 := by nlinarith only [hle, mul_nonneg hw1 h0T.le, mul_nonneg hw3 hx0W.le]
    have h3 : (lam * (-x)) * (a0 + a1 * x0 + a2 * W) ≤ 0 := by nlinarith only [hle, mul_nonneg hw1 h0T.le, mul_nonneg hw2 h0W.le]
    have z1 : W - y = 0 := by nlinarith only [hw1, h1, h0T]
    have z2 : y - (T - lam * x) = 0 := by nlinarith only [hw2, h2, h0W]
    have z3 : lam * (-x) = 0 := by nlinarith only [hw3, h3, hx0W]
    linarith only [hw_sum, hw_pos, z1, z2, z3]
  exact pos_of_mul_pos_right (by linarith only [h_tri, hpos_sum]) hw_pos.le

/-- **HT471b (`A179.txt` §3)**: on `k ≥ 1`, `e ≥ c`, with `P1456N` and `FarFails`,
    the **`pos`** field of `RegionPlanar` holds unconditionally. -/
theorem pos_of_kge1_ece {a b h c e k s t : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (hek : c ≤ e) (hk1 : 1 ≤ k)
    (hck : k ≤ c) (hhk : h < k) (hha : h < a) (hs1 : 1 < s) (ht1 : t < 1)
    (hal : 0 < h * c + a * (1 - k))
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (h4 : h * (1 + c) ≤ k * a)
    (hF2 : ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) ≤
      (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)))
    (hord : (1 - t) * (k * a - h * c) < s * (h * (1 + e) - k * (1 - b)))
    (htg : (s - 1) * e < t * (1 + c - k))
    (hP1 : c ≤ k * s → s * e ≤ t * c) :
    ∀ ν v : ℝ, 0 ≤ ν → a * ν < b → s * ν + t ≤ v →
      (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
      c * ((1 - b - h * v + a * ν) * (b - a * ν)) <
        a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) := by
  have hks := ks_lt_c_of_p1456 hc hek hs1 ht1 hP1
  have hk : 0 < k := by linarith only [hk1]
  have he : 0 < e := by linarith only [hc, hek]
  have ha : 0 < a := lt_trans hh hha
  set g := 1 + c - k with hg_def
  set A := a / h with hA_def
  set D := A - 1 with hD_def
  set Z := (k * a - h * c) / h with hZ_def
  set L := (h * c + a * (1 - k)) / h with hL_def
  set R := e / (g + e) with hR_def
  set B := (1 - R) * b / h with hB_def
  set d := (1 - R) * (g * (1 - b) - e * (a - h)) / (g * h) with hd_def
  set Y := k * B + g * R with hY_def
  set W := D * R with hW_def
  set T := (1 - R) * t with hT_def
  set lam := 1 - s / A with hlam_def
  set X := W + d with hX_def
  set x0 := (T - W) / lam with hx0_def
  have hg_ge : 1 ≤ g := by dsimp [g]; linarith only [hck]
  have hg : 0 < g := by linarith only [hg_ge]
  have hge : 0 < g + e := by linarith only [hg, he]
  have hA : 0 < A := div_pos ha hh
  have hD : 0 < D := by dsimp [D, A]; rw [sub_pos, one_lt_div hh]; exact hha
  have hL : 0 < L := div_pos hal hh
  have hR : 0 < R := div_pos he hge
  have h1R : 0 < 1 - R := by dsimp [R]; rw [sub_pos, div_lt_one hge]; linarith only [hg]
  have hB : 0 < B := div_pos (mul_pos h1R hb) hh
  have hd : 0 < d := div_pos (mul_pos h1R hm1) (mul_pos hg hh)
  have h1R_eq : 1 - R = g / (g + e) := by dsimp [R]; field_simp [hge.ne']; ring
  have hZ_gt : 1 < Z := by
    have hK_ge : h ≤ k * a - h * c := by linarith only [h4]
    have hK_gt : h < k * a - h * c := by
      rcases hK_ge.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hal_eq : h * c + a * (1 - k) = a - h := by linarith only [heq]
        rw [hal_eq, heq.symm] at hF2
        have hdif : ((1 + c - k) * (k * b + h * e) + e * h) -
            ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * h) = (1 + c - k) * (k - h) := by ring
        have hgt : (1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * h <
            (1 + c - k) * (k * b + h * e) + e * h := by linarith only [hdif, mul_pos hg (sub_pos.2 hhk)]
        rw [mul_comm _ (a - h)] at hF2
        exact absurd hF2 (not_le.2 (mul_lt_mul_of_pos_left hgt (sub_pos.2 hha)))
    dsimp [Z]; rwa [one_lt_div hh]
  have hZ : 0 < Z := by linarith only [hZ_gt]
  have hA_eq : A = (c + Z) / k := by dsimp [A, Z]; field_simp [hh.ne', hk.ne']; ring
  have hs_lt_A : s < A := by
    rw [hA_eq, lt_div_iff₀ hk]; linarith only [hks, hZ]
  have hlam : 0 < lam := by dsimp [lam]; rw [sub_pos, div_lt_one hA]; exact hs_lt_A
  have hR_ge : c / (g + c) ≤ R := by
    dsimp [R]; rw [div_le_div_iff₀ (by linarith only [hg, hc]) hge]; nlinarith only [hek, hg]
  have hAR : 1 < A * R := by
    have hc1 : c * (c + 1) ≥ k * (g + c) := by
      have : c * (c + 1) - k * (g + c) = (c - k) ^ 2 + (c - k) := by dsimp [g]; ring
      nlinarith only [this, hck, sq_nonneg (c - k)]
    have hA_gt : (c + 1) / k < A := by rw [hA_eq]; exact div_lt_div_of_pos_right (by linarith only [hZ_gt]) hk
    have h1 : 1 ≤ ((c + 1) / k) * (c / (g + c)) := by
      rw [div_mul_div_comm, one_le_div (mul_pos hk (by linarith only [hg, hc]))]; linarith only [hc1]
    have h2 : ((c + 1) / k) * (c / (g + c)) < A * R :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hA_gt (div_pos hc (by linarith only [hg, hc])))
        (mul_le_mul_of_nonneg_left hR_ge hA.le)
    linarith only [h1, h2]
  have hAk : 1 < A * k := by
    have hK_gt : h < k * a - h * c := (one_lt_div hh).mp hZ_gt
    have : A * k = (k * a) / h := by dsimp [A]; ring
    rw [this, one_lt_div hh]; linarith only [hK_gt, mul_pos hh hc]
  -- δ < R
  have hθ_lt : Z * (R + (1 - t) * (1 - R) / s) < 1 - k * d := by
    have hs : 0 < s := by linarith only [hs1]
    have h_lhs : (Z * ((1 - t) * (1 - R) / s)) * (s * h) = (1 - R) * ((1 - t) * (k * a - h * c)) := by
      dsimp [Z]; field_simp [hh.ne', hs.ne']
    have h_rhs : (1 - k * d - Z * R) * (s * h) = (1 - R) * (s * (h * (1 + e) - k * (1 - b))) := by
      dsimp [d, Z, R]; rw [h1R_eq]; field_simp [hh.ne', hg.ne', hge.ne']; dsimp [g]; ring
    have hmul := mul_lt_mul_of_pos_left hord h1R
    have : Z * ((1 - t) * (1 - R) / s) < 1 - k * d - Z * R :=
      lt_of_mul_lt_mul_right (by linarith only [h_lhs, h_rhs, hmul]) (mul_pos hs hh).le
    linarith only [this]
  have hkd_lt : k * d < 1 - Z * R := by
    have hs : 0 < s := by linarith only [hs1]
    have : 0 < Z * ((1 - t) * (1 - R) / s) := mul_pos hZ (div_pos (mul_pos (sub_pos.2 ht1) h1R) hs)
    linarith only [hθ_lt, this]
  have hcd_lt : c * d < L * R := by
    have hcZ_id : c * Z + k * L = c + g * Z := by dsimp [Z, L, g]; field_simp [hh.ne']; ring
    have hden_pos : c < (c + g * Z) * R := by
      have : c < (c + g * Z) * (c / (g + c)) := by
        rw [mul_div_assoc', lt_div_iff₀ (by linarith only [hg, hc])]
        have hid : (c + g * Z) * c - c * (g + c) = c * g * (Z - 1) := by ring
        have hpos : 0 < c * g * (Z - 1) := mul_pos (mul_pos hc hg) (sub_pos.2 hZ_gt)
        linarith only [hid, hpos]
      exact lt_of_lt_of_le this (mul_le_mul_of_nonneg_left hR_ge (by positivity))
    have : c * (k * d) < k * (L * R) := by
      have h1 : c * (k * d) < c * (1 - Z * R) := mul_lt_mul_of_pos_left hkd_lt hc
      have h2 : c * (1 - Z * R) < k * (L * R) := by
        have hid : k * (L * R) - c * (1 - Z * R) = (c + g * Z) * R - c := by
          have : k * L = c + g * Z - c * Z := by linarith only [hcZ_id]
          rw [show k * (L * R) = (k * L) * R by ring, this]; ring
        linarith only [hid, hden_pos]
      exact lt_trans h1 h2
    exact lt_of_mul_lt_mul_left (by linarith only [this]) hk.le
  -- Define P(x, y)
  let P : ℝ → ℝ → ℝ := fun x y => (A * Y - Z * x) * (g * R + (1 - k) * y + L * x / A) - c * (X - y) * (B - x)
  have hP0W : 0 < P 0 W := by
    have h_eq : P 0 W = A * Y * L * R - c * d * B := by
      dsimp [P, X, W, L, D, A]; field_simp [hh.ne']; ring
    rw [h_eq]
    have hY_ge : k * B < Y := by dsimp [Y]; linarith only [mul_pos hg hR]
    have h1 : (A * k) * B * (L * R) < A * Y * L * R := by
      have := mul_lt_mul_of_pos_left hY_ge (mul_pos hA (mul_pos hL hR)); linarith only [this]
    have h2 : c * d * B < B * (L * R) := by
      have := mul_lt_mul_of_pos_right hcd_lt hB; linarith only [this]
    have h3 : B * (L * R) < (A * k) * B * (L * R) := by
      have := mul_lt_mul_of_pos_right hAk (mul_pos hB (mul_pos hL hR)); linarith only [this]
    linarith only [h1, h2, h3]
  have hP00 : 0 < P 0 0 := by
    have h_eq : P 0 0 = B * ((A * k * g - c * D) * R - c * d) + A * g * g * R * R := by
      dsimp [P, Y, X, W]; ring
    rw [h_eq]
    have h_coef : L ≤ A * k * g - c * D := by
      have hid : A * k * g - c * D = k * L + (k - 1) * c * D := by
        dsimp [A, L, D, g]; field_simp [hh.ne']; ring
      have h1 : L ≤ k * L := by nlinarith only [hk1, hL]
      have h2 : 0 ≤ (k - 1) * c * D := mul_nonneg (mul_nonneg (sub_nonneg.2 hk1) hc.le) hD.le
      linarith only [hid, h1, h2]
    have h1 : 0 < (A * k * g - c * D) * R - c * d := by nlinarith only [h_coef, hR, hcd_lt]
    exact add_pos (mul_pos hB h1) (by positivity)
  have hP0T : 0 < P 0 T := by
    -- Wait: T = (1-R)*t, so P(0, T) is affine in y between 0 and W!
    have hT_pos : 0 < T := mul_pos h1R (by
      have : 0 < (s - 1) * e := mul_pos (sub_pos.2 hs1) he
      exact pos_of_mul_pos_right (by linarith only [htg, this]) hg.le)
    have hT_lt_W : T < W := by
      have hT_lt : T < 1 - R := by dsimp [T]; nlinarith only [h1R, ht1]
      have h1R_lt_W : 1 - R < W := by
        dsimp [W, D]; nlinarith only [hAR, hR]
      exact lt_trans hT_lt h1R_lt_W
    have h_aff : W * P 0 T = (W - T) * P 0 0 + T * P 0 W := by dsimp [P]; ring
    have hW_pos : 0 < W := mul_pos hD hR
    exact pos_of_mul_pos_right (by rw [h_aff]; nlinarith only [hP00, hP0W, hT_pos, hT_lt_W]) hW_pos.le
  -- Positivity of U(x) = P(x, W) on [0, B] (concave, U(0) > 0, U(B) > 0)
  have hPBW : 0 < P B W := by
    have h_eq : P B W = (A * Y - Z * B) * (L * (R + B / A)) := by
      dsimp [P, X, W, L, D, A]; field_simp [hh.ne']; ring
    rw [h_eq]
    have h1 : 0 < A * Y - Z * B := by
      have : A * Y - Z * B = A * g * R + c * B := by dsimp [Y, A, Z]; field_simp [hh.ne']; ring
      rw [this]; positivity
    exact mul_pos h1 (mul_pos hL (by positivity))
  -- Positivity of Q(x) = P(x, T - λ*x) on [0, B] via Bernstein expansion
  set q2 := L * (c - k * s) / A with hq2_def
  have hq2_pos : 0 < q2 := div_pos (mul_pos hL (sub_pos.2 hks)) hA
  have hQB_gt : q2 * B * B < P B (T - lam * B) := by
    have h1 : A * Y - Z * B = A * g * R + c * B := by dsimp [Y, A, Z]; field_simp [hh.ne']; ring
    have hfac_ge : L * (R + B / A) ≤ g * R + (1 - k) * (T - lam * B) + L * B / A := by
      have h_eq : g * R + (1 - k) * W + L * B / A = L * (R + B / A) := by
        dsimp [W, L, D, A]; field_simp [hh.ne']; ring
      have hT_lt_W : T < W := by
        have hT_lt : T < 1 - R := by dsimp [T]; nlinarith only [h1R, ht1]
        have h1R_lt_W : 1 - R < W := by dsimp [W, D]; nlinarith only [hAR, hR]
        exact lt_trans hT_lt h1R_lt_W
      have : T - lam * B < W := by nlinarith only [hT_lt_W, hlam, hB]
      rw [← h_eq]; nlinarith only [this, hk1]
    have hQB_eq : P B (T - lam * B) = (A * Y - Z * B) * (g * R + (1 - k) * (T - lam * B) + L * B / A) := by
      dsimp [P]; ring
    rw [hQB_eq]
    have hpos1 : 0 < A * Y - Z * B := by rw [h1]; positivity
    have hge1 : (A * Y - Z * B) * (L * (R + B / A)) ≤
        (A * Y - Z * B) * (g * R + (1 - k) * (T - lam * B) + L * B / A) :=
      mul_le_mul_of_nonneg_left hfac_ge hpos1.le
    have hgt2 : c * L * B * B / A < (A * Y - Z * B) * (L * (R + B / A)) := by
      rw [h1]
      have : (A * g * R + c * B) * (L * (R + B / A)) - c * L * B * B / A =
          L * R * (A * g * R + c * B + g * B) := by field_simp [hA.ne']; ring
      linarith only [this, mul_pos (mul_pos hL hR) (show 0 < A * g * R + c * B + g * B by positivity)]
    have hgt3 : q2 * B * B < c * L * B * B / A := by
      dsimp [q2]
      have : c * L * B * B / A - L * (c - k * s) / A * B * B = L * k * s * B * B / A := by ring
      have hs : 0 < s := by linarith only [hs1]
      linarith only [this, div_pos (by positivity : 0 < L * k * s * B * B) hA]
    linarith only [hge1, hgt2, hgt3]
  -- Apply to arbitrary (ν, v) in the strip
  intro ν v hν hνb hlo hhi
  set x := A * (1 - R) * ν with hx_def
  set y := (1 - R) * (v - A * ν) with hy_def
  have hx_nn : 0 ≤ x := mul_nonneg (mul_pos hA h1R).le hν
  have hx_lt_B : x < B := by
    dsimp [x, B, A]; field_simp [hh.ne']; nlinarith only [hνb, h1R]
  have hy_lo : T - lam * x ≤ y := by
    have h_lhs : (y - (T - lam * x)) * h = (1 - R) * (h * v - h * (s * ν + t)) := by
      dsimp [y, T, lam, x, A]; field_simp [hh.ne']; ring
    have hnn : 0 ≤ (1 - R) * (h * v - h * (s * ν + t)) :=
      mul_nonneg h1R.le (by nlinarith only [hlo, hh])
    have : 0 ≤ y - (T - lam * x) := nonneg_of_mul_nonneg_left (by linarith only [h_lhs, hnn]) hh
    linarith only [this]
  have hy_hi : y ≤ W := by
    have h_lhs : (W - y) * (h * (g + e)) = e * (a - h) - (g * h * v - g * a * ν) := by
      dsimp [y, W, D, A]; rw [h1R_eq]; dsimp [R]; field_simp [hh.ne', hge.ne']
    have hnn : 0 ≤ e * (a - h) - (g * h * v - g * a * ν) := by linarith only [hhi]
    have : 0 ≤ W - y := nonneg_of_mul_nonneg_left (by linarith only [h_lhs, hnn]) (mul_pos hh hge)
    linarith only [this]
  have hP_eq : P x y * (h * h / ((1 - R) * (1 - R))) =
      a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) -
        c * ((1 - b - h * v + a * ν) * (b - a * ν)) :=
    P_eq_orig ha.ne' hh.ne' hg.ne' hge.ne'
  have hP_pos : 0 < P x y :=
    P_pos_of_strip hA hZ hL hB hq2_pos hP0W hP0T hPBW hQB_gt
      (by dsimp [q2, lam, L, Z, A]; field_simp [hh.ne', ha.ne']; ring)
      hx_nn hx_lt_B hy_lo hy_hi
  have hfac_pos : 0 < h * h / ((1 - R) * (1 - R)) := div_pos (mul_pos hh hh) (mul_pos h1R h1R)
  linarith only [hP_eq, mul_pos hP_pos hfac_pos]

/-- **HT471b (`A179.txt` §3)**: on `k ≥ 1`, `e ≥ c`, with `P1456N` and `FarFails`,
    the **`neg`** field of `RegionPlanar` holds unconditionally. -/
theorem neg_of_kge1_ece {a b h c e k s t : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (hek : c ≤ e) (hk1 : 1 ≤ k)
    (hck : k ≤ c) (hhk : h < k) (hha : h < a) (hs1 : 1 < s) (ht1 : t < 1)
    (hal : 0 < h * c + a * (1 - k))
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (h4 : h * (1 + c) ≤ k * a)
    (hF2 : ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) ≤
      (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)))
    (hord : (1 - t) * (k * a - h * c) < s * (h * (1 + e) - k * (1 - b)))
    (hu : 0 ≤ (1 - t) * a * (1 + c - k) + s * (e * (a - h) - h * (1 + c - k)))
    (htg : (s - 1) * e < t * (1 + c - k))
    (hP1 : c ≤ k * s → s * e ≤ t * c) :
    ∀ ν v : ℝ, ν ≤ 0 → s * ν + t ≤ v →
      (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
      c * ((1 - b - h * v + a * ν) * (b - a * ν)) + a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v)) <
        a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) := by
  have hks := ks_lt_c_of_p1456 hc hek hs1 ht1 hP1
  have hk : 0 < k := by linarith only [hk1]
  have he : 0 < e := by linarith only [hc, hek]
  have ha : 0 < a := lt_trans hh hha
  have hNx0W := Nx0W_pos hb hh hc hek hk1 hck hhk hha hs1 ht1 hal hm1 h4 hF2 hord hu htg hks
  set g := 1 + c - k with hg_def
  set A := a / h with hA_def
  set D := A - 1 with hD_def
  set Z := (k * a - h * c) / h with hZ_def
  set L := (h * c + a * (1 - k)) / h with hL_def
  set R := e / (g + e) with hR_def
  set B := (1 - R) * b / h with hB_def
  set d := (1 - R) * (g * (1 - b) - e * (a - h)) / (g * h) with hd_def
  set Y := k * B + g * R with hY_def
  set W := D * R with hW_def
  set T := (1 - R) * t with hT_def
  set lam := 1 - s / A with hlam_def
  set X := W + d with hX_def
  set x0 := (T - W) / lam with hx0_def
  have hg_ge : 1 ≤ g := by dsimp [g]; linarith only [hck]
  have hg : 0 < g := by linarith only [hg_ge]
  have hge : 0 < g + e := by linarith only [hg, he]
  have hA : 0 < A := div_pos ha hh
  have hD : 0 < D := by dsimp [D, A]; rw [sub_pos, one_lt_div hh]; exact hha
  have hL : 0 < L := div_pos hal hh
  have hR : 0 < R := div_pos he hge
  have h1R : 0 < 1 - R := by dsimp [R]; rw [sub_pos, div_lt_one hge]; linarith only [hg]
  have hB : 0 < B := div_pos (mul_pos h1R hb) hh
  have hd : 0 < d := div_pos (mul_pos h1R hm1) (mul_pos hg hh)
  have h1R_eq : 1 - R = g / (g + e) := by dsimp [R]; field_simp [hge.ne']; ring
  have hZ_gt : 1 < Z := by
    have hK_ge : h ≤ k * a - h * c := by linarith only [h4]
    have hK_gt : h < k * a - h * c := by
      rcases hK_ge.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hal_eq : h * c + a * (1 - k) = a - h := by linarith only [heq]
        rw [hal_eq, heq.symm] at hF2
        have hdif : ((1 + c - k) * (k * b + h * e) + e * h) -
            ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * h) = (1 + c - k) * (k - h) := by ring
        have hgt : (1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * h <
            (1 + c - k) * (k * b + h * e) + e * h := by linarith only [hdif, mul_pos hg (sub_pos.2 hhk)]
        rw [mul_comm _ (a - h)] at hF2
        exact absurd hF2 (not_le.2 (mul_lt_mul_of_pos_left hgt (sub_pos.2 hha)))
    dsimp [Z]; rwa [one_lt_div hh]
  have hZ : 0 < Z := by linarith only [hZ_gt]
  have hA_eq : A = (c + Z) / k := by dsimp [A, Z]; field_simp [hh.ne', hk.ne']; ring
  have hs_lt_A : s < A := by rw [hA_eq, lt_div_iff₀ hk]; linarith only [hks, hZ]
  have hlam : 0 < lam := by dsimp [lam]; rw [sub_pos, div_lt_one hA]; exact hs_lt_A
  have hR_ge : c / (g + c) ≤ R := by
    dsimp [R]; rw [div_le_div_iff₀ (by linarith only [hg, hc]) hge]; nlinarith only [hek, hg]
  have hAR : 1 < A * R := by
    have hc1 : c * (c + 1) ≥ k * (g + c) := by
      have : c * (c + 1) - k * (g + c) = (c - k) ^ 2 + (c - k) := by dsimp [g]; ring
      nlinarith only [this, hck, sq_nonneg (c - k)]
    have hA_gt : (c + 1) / k < A := by rw [hA_eq]; exact div_lt_div_of_pos_right (by linarith only [hZ_gt]) hk
    have h1 : 1 ≤ ((c + 1) / k) * (c / (g + c)) := by
      rw [div_mul_div_comm, one_le_div (mul_pos hk (by linarith only [hg, hc]))]; linarith only [hc1]
    have h2 : ((c + 1) / k) * (c / (g + c)) < A * R :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hA_gt (div_pos hc (by linarith only [hg, hc])))
        (mul_le_mul_of_nonneg_left hR_ge hA.le)
    linarith only [h1, h2]
  have hAk : 1 < A * k := by
    have hK_gt : h < k * a - h * c := (one_lt_div hh).mp hZ_gt
    have : A * k = (k * a) / h := by dsimp [A]; ring
    rw [this, one_lt_div hh]; linarith only [hK_gt, mul_pos hh hc]
  have hcd_lt : c * d < L * R := by
    have hs : 0 < s := by linarith only [hs1]
    have h_lhs : (Z * ((1 - t) * (1 - R) / s)) * (s * h) = (1 - R) * ((1 - t) * (k * a - h * c)) := by
      dsimp [Z]; field_simp [hh.ne', hs.ne']
    have h_rhs : (1 - k * d - Z * R) * (s * h) = (1 - R) * (s * (h * (1 + e) - k * (1 - b))) := by
      dsimp [d, Z, R]; rw [h1R_eq]; field_simp [hh.ne', hg.ne', hge.ne']; dsimp [g]; ring
    have hmul := mul_lt_mul_of_pos_left hord h1R
    have hθ_lt : Z * ((1 - t) * (1 - R) / s) < 1 - k * d - Z * R :=
      lt_of_mul_lt_mul_right (by linarith only [h_lhs, h_rhs, hmul]) (mul_pos hs hh).le
    have hkd_lt : k * d < 1 - Z * R := by
      have : 0 < Z * ((1 - t) * (1 - R) / s) := mul_pos hZ (div_pos (mul_pos (sub_pos.2 ht1) h1R) hs)
      linarith only [hθ_lt, this]
    have hcZ_id : c * Z + k * L = c + g * Z := by dsimp [Z, L, g]; field_simp [hh.ne']; ring
    have hden_pos : c < (c + g * Z) * R := by
      have : c < (c + g * Z) * (c / (g + c)) := by
        rw [mul_div_assoc', lt_div_iff₀ (by linarith only [hg, hc])]
        have hid : (c + g * Z) * c - c * (g + c) = c * g * (Z - 1) := by ring
        have hpos : 0 < c * g * (Z - 1) := mul_pos (mul_pos hc hg) (sub_pos.2 hZ_gt)
        linarith only [hid, hpos]
      exact lt_of_lt_of_le this (mul_le_mul_of_nonneg_left hR_ge (by positivity))
    have : c * (k * d) < k * (L * R) := by
      have h1 : c * (k * d) < c * (1 - Z * R) := mul_lt_mul_of_pos_left hkd_lt hc
      have h2 : c * (1 - Z * R) < k * (L * R) := by
        have hid : k * (L * R) - c * (1 - Z * R) = (c + g * Z) * R - c := by
          have : k * L = c + g * Z - c * Z := by linarith only [hcZ_id]
          rw [show k * (L * R) = (k * L) * R by ring, this]; ring
        linarith only [hid, hden_pos]
      exact lt_trans h1 h2
    exact lt_of_mul_lt_mul_left (by linarith only [this]) hk.le
  -- N(x, y) is affine in (x, y) (`A179.txt` (7))
  let N : ℝ → ℝ → ℝ := fun x y => A * Y * g * R - c * X * B + (c * X + L * Y - A * g * R) * x + (c * B + A * (1 - k) * Y) * y
  have hN_x0W : 0 < N x0 W := by
    have h_eq : N x0 W = L * ((x0 + A * R) * (k * B + (g - 1) * R) + A * R * R) - c * d * (B - x0) := by
      dsimp [N, Y, X, W, L, D, A, Z]; field_simp [hh.ne']; dsimp [g]; ring
    rwa [h_eq]
  have hN_0W : 0 < N 0 W := by
    have h_eq : N 0 W = A * Y * L * R - c * d * B := by
      dsimp [N, X, W, L, D, A]; field_simp [hh.ne']; ring
    rw [h_eq]
    have hY_ge : k * B < Y := by dsimp [Y]; linarith only [mul_pos hg hR]
    have h1 : (A * k) * B * (L * R) < A * Y * L * R := by
      have := mul_lt_mul_of_pos_left hY_ge (mul_pos hA (mul_pos hL hR)); linarith only [this]
    have h2 : c * d * B < B * (L * R) := by
      have := mul_lt_mul_of_pos_right hcd_lt hB; linarith only [this]
    have h3 : B * (L * R) < (A * k) * B * (L * R) := by
      have := mul_lt_mul_of_pos_right hAk (mul_pos hB (mul_pos hL hR)); linarith only [this]
    linarith only [h1, h2, h3]
  have hN_00 : 0 < N 0 0 := by
    have h_eq : N 0 0 = B * ((A * k * g - c * D) * R - c * d) + A * g * g * R * R := by
      dsimp [N, Y, X, W]; ring
    rw [h_eq]
    have h_coef : L ≤ A * k * g - c * D := by
      have hid : A * k * g - c * D = k * L + (k - 1) * c * D := by
        dsimp [A, L, D, g]; field_simp [hh.ne']; ring
      have h1 : L ≤ k * L := by nlinarith only [hk1, hL]
      have h2 : 0 ≤ (k - 1) * c * D := mul_nonneg (mul_nonneg (sub_nonneg.2 hk1) hc.le) hD.le
      linarith only [hid, h1, h2]
    have h1 : 0 < (A * k * g - c * D) * R - c * d := by nlinarith only [h_coef, hR, hcd_lt]
    exact add_pos (mul_pos hB h1) (by positivity)
  have hT_pos : 0 < T := mul_pos h1R (pos_of_mul_pos_right (by linarith only [htg, mul_pos (sub_pos.2 hs1) he]) hg.le)
  have hT_lt_W : T < W := by
    have hT_lt : T < 1 - R := by dsimp [T]; nlinarith only [h1R, ht1]
    have h1R_lt_W : 1 - R < W := by dsimp [W, D]; nlinarith only [hAR, hR]
    exact lt_trans hT_lt h1R_lt_W
  have hW_pos : 0 < W := mul_pos hD hR
  have hN_0T : 0 < N 0 T := by
    have h_aff : W * N 0 T = (W - T) * N 0 0 + T * N 0 W := by dsimp [N]; ring
    exact pos_of_mul_pos_right (by rw [h_aff]; nlinarith only [hN_00, hN_0W, hT_pos, hT_lt_W]) hW_pos.le
  have hx0_neg : x0 < 0 := by dsimp [x0]; exact div_neg_of_neg_of_pos (sub_neg.2 hT_lt_W) hlam
  -- Apply to arbitrary (ν, v) with ν ≤ 0 in the strip (closed triangle with vertices (x0,W), (0,W), (0,T))
  intro ν v hν hlo hhi
  set x := A * (1 - R) * ν with hx_def
  set y := (1 - R) * (v - A * ν) with hy_def
  have hx_le : x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hA h1R).le hν
  have hy_lo : T - lam * x ≤ y := by
    have h_lhs : (y - (T - lam * x)) * h = (1 - R) * (h * v - h * (s * ν + t)) := by
      dsimp [y, T, lam, x, A]; field_simp [hh.ne']; ring
    have hnn : 0 ≤ (1 - R) * (h * v - h * (s * ν + t)) :=
      mul_nonneg h1R.le (by nlinarith only [hlo, hh])
    have : 0 ≤ y - (T - lam * x) := nonneg_of_mul_nonneg_left (by linarith only [h_lhs, hnn]) hh
    linarith only [this]
  have hy_hi : y ≤ W := by
    have h_lhs : (W - y) * (h * (g + e)) = e * (a - h) - (g * h * v - g * a * ν) := by
      dsimp [y, W, D, A]; rw [h1R_eq]; dsimp [R]; field_simp [hh.ne', hge.ne']
    have hnn : 0 ≤ e * (a - h) - (g * h * v - g * a * ν) := by linarith only [hhi]
    have : 0 ≤ W - y := nonneg_of_mul_nonneg_left (by linarith only [h_lhs, hnn]) (mul_pos hh hge)
    linarith only [this]
  have hN_eq : N x y * (h * h / ((1 - R) * (1 - R))) =
      a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)) -
        (c * ((1 - b - h * v + a * ν) * (b - a * ν)) + a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v))) :=
    N_eq_orig ha.ne' hh.ne' hg.ne' hge.ne'
  have hN_pos : 0 < N x y :=
    N_pos_of_tri hlam hT_lt_W hx0_def
      (by simpa [N] using hN_0T) (by simpa [N] using hN_0W) (by simpa [N] using hN_x0W)
      hx_le hy_lo hy_hi
  have hfac_pos : 0 < h * h / ((1 - R) * (1 - R)) := div_pos (mul_pos hh hh) (mul_pos h1R h1R)
  linarith only [hN_eq, mul_pos hN_pos hfac_pos]

section wall
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2
variable {x : Fin 7 → ℝ³}

/-- **Wall EC** (A179 section 3): for `k ≥ 1`, `e < c` on the main side off the ties of `WallFarN`; on `c ≤ e` the region Planar holds
(Lean algebra by Hydrogen, HT471b). -/
def WallECN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 →
    (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 ≠ N.s * N.h2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) ≠ N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) →
        1 ≤ N.h2 → -N.b2 < -N.a2

theorem wallEC_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hPl : ¬ PlanarRegion.RegionPlanarN N) (hP : P1456N N) (hMH : ChamberMH.WallMHN N)
    (hA : ChamberHA.WallHAN N) (hO : WallOrdN N) (hM : WallMN N) (h4 : WallH4N N) (hU : WallUN N) (hF : WallFarN N) (hCK : WallCKN N) :
    WallECN N := by
  intro hs hq hJ htie hne hm1 hot hk1
  by_contra hec
  push Not at hec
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
  have FF := hF hs hq hJ htie hne hm1 hck hot
  have hu' : 0 ≤ (1 - N.t) * -N.a0 * (1 + -N.a2 - N.h2) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) := by linarith
  have htg : (N.s - 1) * -N.b2 < N.t * (1 + -N.a2 - N.h2) := by linarith [H.x2F7]
  have hP1 : -N.a2 ≤ N.h2 * N.s → N.s * -N.b2 ≤ N.t * -N.a2 := fun h => hP hq.le hhk h
  refine hPl ⟨⟨hs, ht, by linarith, hhk, hha, by linarith [hHM, mul_comm N.b0 N.h2], hck, h4', hal, hu⟩, hp.2, hm', hq, h1, htie, hp.1,
    pos_of_kge1_ece H.hb H.hh H.hc hec hk1 hck hhk hha hs ht hal hm' h4' (FF.2 hk1) o' htg hP1,
    neg_of_kge1_ece H.hb H.hh H.hc hec hk1 hck hhk hha hs ht hal hm' h4' (FF.2 hk1) o' hu' htg hP1⟩

/-- The open statement `Coverage2.StageGOpen29Q45` with one more hypothesis, the wall `WallECN`. -/
def StageGOpen29Q46 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → Coverage2.WallK2N N → WallECN N → False

theorem stageGOpen29Q45_of_Q46 (hQ : StageGOpen29Q46) : Coverage2.StageGOpen29Q45 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2
    (wallEC_of N hI hD ht hPl hP1 hWM hWA hOr hWMm hWH4 hWU hWF hWC)

end wall

end Minimality.H29.PlanarEC
