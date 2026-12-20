module

public import Minimality.Type29TieHK

/-!
# Type 29: pure-algebra walls from `FarFails` (`HT471a`, `A179.txt` §1)

On the main cell with `FarFails` (`WallFar.FarFails`), proves in the original letters
`(a b h c e k s t : ℝ)`:
* `eK_lt_geh`: `e * K < (g + e) * h` (i.e. `R * Z < 1` in `A179.txt` (1)).
* `far_h_lt_K`: `h < K` (i.e. `Z > 1`).
* `far_k_a_h_K_gt_h_al`: `k < 1 → h * al < k * (a - h) * K` (i.e. `k * D * Z > L`, `A179.txt` (5)).
* `far_H_lt_K`: `k < 1 → H < K`.
* `far_c_lt_a`: `k < 1 → c < a`.
* `far_H_lt_K_and_c_lt_a`: combines the two.

Internally uses `A179.txt` §1's exact normalization `(A, D, Z, L, R, B, d, m, Y)`.
Every proof is pure real algebra; no `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.Coverage2

/-- From `strict ORD`, `m1 > 0`, `t < 1`, `s > 0`, `g > 0`, `k > 0`, `K > 0`,
    we have `e * K < (g + e) * h` (i.e. `R * Z < 1` in `A179.txt` §1).
    Notice `u ≥ 0`, `s > 1`, `hs ≤ a`, and `tg > (s - 1)e` are NOT needed. -/
theorem eK_lt_geh {a b h c e k s t : ℝ}
    (hK : 0 < k * a - h * c) (hg : 0 < 1 + c - k) (hk : 0 < k)
    (hs : 0 < s) (ht1 : t < 1)
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (hord : (1 - t) * (k * a - h * c) < s * (h * (1 + e) - k * (1 - b))) :
    e * (k * a - h * c) < (1 + c - k + e) * h := by
  have h1 : 0 < (1 - t) * (1 + c - k) * (k * a - h * c) :=
    mul_pos (mul_pos (sub_pos.2 ht1) hg) hK
  have h2 : (1 - t) * (1 + c - k) * (k * a - h * c) <
      s * ((1 + c - k) * (h * (1 + e) - k * (1 - b))) := by
    nlinarith only [hord, hg]
  have h3 : s * (e * (k * a - h * c)) <
      s * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) := by
    linarith only [h1, h2]
  have hid : (1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c) =
      (1 + c - k + e) * h - k * ((1 + c - k) * (1 - b) - e * (a - h)) := by ring
  rw [hid] at h3
  have h4 : e * (k * a - h * c) < (1 + c - k + e) * h - k * ((1 + c - k) * (1 - b) - e * (a - h)) :=
    lt_of_mul_lt_mul_left h3 hs.le
  linarith only [h4, mul_pos hk hm1]

section norm
variable {a b h c e k : ℝ}

/-- `A179.txt` (2): normalized `FarFails` for `k < 1`. -/
private lemma norm_F1
    (hh : 0 < h) (he : 0 < e) (hk : 0 < k) (_hk1 : k < 1)
    (hck : k ≤ c) (hha : h < a) (hal : 0 < h * c + a * (1 - k))
    (hF1 : h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) ≤
      k * (a - h) * ((h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) +
        (1 - k) * (k * a - h * c) * ((1 + c - k) * (1 - b) - e * (a - h)))) :
    let g := 1 + c - k
    let A := a / h
    let D := A - 1
    let L := (h * c + a * (1 - k)) / h
    let R := e / (g + e)
    let B := (1 - R) * b / h
    let d := (1 - R) * (g * (1 - b) - e * (a - h)) / (g * h)
    let m := B + D * R
    g * (m + R / k) / D + c * d / L ≤ 1 := by
  intro g A D L R B d m
  have hg : 0 < g := by linarith only [hck]
  have hge : 0 < g + e := by linarith only [hg, he]
  have hD : 0 < D := by dsimp [D, A]; rw [sub_pos, one_lt_div hh]; exact hha
  have hL : 0 < L := div_pos hal hh
  have h_num : (g * (m + R / k) / D + c * d / L) * (k * h * (a - h) * (g + e) * (h * c + a * (1 - k))) =
      h * g * (g * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) +
        k * (a - h) * (c * h * (g * (1 - b) - e * (a - h))) := by
    dsimp [m, B, d, R, D, L, A]
    field_simp [hh.ne', hg.ne', hge.ne', hk.ne', hal.ne', (sub_pos.2 hha).ne']
    dsimp [g]; ring
  have h_rhs : (h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) +
      (1 - k) * (k * a - h * c) * ((1 + c - k) * (1 - b) - e * (a - h)) =
      (h * c + a * (1 - k)) * (g + e) * h - c * h * (g * (1 - b) - e * (a - h)) := by
    dsimp [g]; ring
  have h_den : 0 < k * h * (a - h) * (g + e) * (h * c + a * (1 - k)) := by positivity
  have h_le : (g * (m + R / k) / D + c * d / L) * (k * h * (a - h) * (g + e) * (h * c + a * (1 - k))) ≤
      1 * (k * h * (a - h) * (g + e) * (h * c + a * (1 - k))) := by
    rw [h_num, one_mul]
    rw [h_rhs] at hF1
    dsimp [g] at hF1 ⊢
    linarith only [hF1]
  exact le_of_mul_le_mul_right h_le h_den

/-- `A179.txt` (4): for `k < 1`, `(g * Z - L) * m > -L * R * (Z - 1) / k`. -/
private lemma norm_eq4
    (hh : 0 < h) (he : 0 < e) (hk : 0 < k) (hk1 : k < 1)
    (hck : k ≤ c) (hha : h < a)
    (hq : a * (1 - k) - c * (1 - h) < 0)
    (hal : 0 < h * c + a * (1 - k))
    (hF1 : h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) ≤
      k * (a - h) * ((h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) +
        (1 - k) * (k * a - h * c) * ((1 + c - k) * (1 - b) - e * (a - h)))) :
    let g := 1 + c - k
    let A := a / h
    let D := A - 1
    let Z := (k * a - h * c) / h
    let L := (h * c + a * (1 - k)) / h
    let R := e / (g + e)
    let B := (1 - R) * b / h
    let m := B + D * R
    (-(L * R * (Z - 1) / k)) < (g * Z - L) * m := by
  intro g A D Z L R B m
  have hg : 0 < g := by linarith only [hck]
  have hge : 0 < g + e := by linarith only [hg, he]
  have hD : 0 < D := by dsimp [D, A]; rw [sub_pos, one_lt_div hh]; exact hha
  have hL : 0 < L := div_pos hal hh
  have h2 := norm_F1 hh he hk hk1 hck hha hal hF1
  dsimp only [] at h2
  set d := (1 - R) * (g * (1 - b) - e * (a - h)) / (g * h) with hd_def
  have hmd : m + d = (1 - R) / h := by
    dsimp [m, B, d, D, A, R]; field_simp [hh.ne', hg.ne', hge.ne']; ring
  have h1R : 0 < 1 - R := by dsimp [R]; rw [sub_pos, div_lt_one hge]; linarith only [hg]
  have hq' : L * (1 - R) < c * (m + d) := by
    rw [hmd]; dsimp [L]
    have hq'' : h * c + a * (1 - k) < c := by linarith only [hq]
    have : (h * c + a * (1 - k)) * (1 - R) < c * (1 - R) := mul_lt_mul_of_pos_right hq'' h1R
    have hdiv := div_lt_div_of_pos_right this hh
    field_simp [hh.ne'] at hdiv ⊢; linarith only [hdiv]
  have h2' : g * (m + R / k) * L + c * d * D ≤ D * L := by
    have hmul : (g * (m + R / k) / D + c * d / L) * (D * L) ≤ 1 * (D * L) :=
      mul_le_mul_of_nonneg_right h2 (mul_pos hD hL).le
    have hL' : (g * (m + R / k) / D + c * d / L) * (D * L) = g * (m + R / k) * L + c * d * D := by
      field_simp [hD.ne', hL.ne']
    linarith only [hmul, hL']
  have hcD : c * D - g * L = g * Z - L := by
    dsimp [D, Z, L, A, g]; field_simp [hh.ne']; ring
  have hkD : k * D - g = Z - 1 := by
    dsimp [D, Z, A, g]; field_simp [hh.ne']; ring
  have hstep : g * (m + R / k) * L + (L * (1 - R) - c * m) * D < D * L := by
    have hcd_gt : L * (1 - R) - c * m < c * d := by linarith only [hq']
    nlinarith only [h2', hcd_gt, hD]
  have hring : (c * D - g * L) * m + L * R * (k * D - g) / k =
      D * L - (g * (m + R / k) * L + (L * (1 - R) - c * m) * D) := by
    field_simp [hk.ne']; ring
  rw [hcD, hkD] at hring
  linarith only [hstep, hring]

end norm

/-- **`A179.txt` §1 (i)**: on `FarFails`, `h < K = k * a - h * c` (i.e. `Z > 1`). -/
theorem far_h_lt_K {a b h c e k : ℝ}
    (hb : 0 < b) (hh : 0 < h) (he : 0 < e) (hk : 0 < k)
    (hck : k ≤ c) (hhk : h < k) (hha : h < a)
    (hq : a * (1 - k) - c * (1 - h) < 0)
    (hal : 0 < h * c + a * (1 - k))
    (h4 : h * (1 + c) ≤ k * a)
    (hF1 : k < 1 → h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) ≤
      k * (a - h) * ((h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) +
        (1 - k) * (k * a - h * c) * ((1 + c - k) * (1 - b) - e * (a - h))))
    (hF2 : 1 ≤ k → ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) ≤
      (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c))) :
    h < k * a - h * c := by
  have hK_ge : h ≤ k * a - h * c := by linarith only [h4]
  rcases hK_ge.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hK_eq : k * a - h * c = h := heq.symm
    have hg : 0 < 1 + c - k := by linarith only [hck]
    have hD : 0 < a - h := sub_pos.2 hha
    rcases lt_or_ge k 1 with hk1 | hk1
    · have h4' := norm_eq4 hh he hk hk1 hck hha hq hal (hF1 hk1)
      dsimp only [] at h4'
      have hZ1 : (k * a - h * c) / h = 1 := by rw [hK_eq, div_self hh.ne']
      rw [hZ1] at h4'
      have hL_gt_g : 1 + c - k < (h * c + a * (1 - k)) / h := by
        rw [lt_div_iff₀ hh]
        have : (h * c + a * (1 - k)) - (1 + c - k) * h = (1 - k) * (a - h) := by linarith only [hK_eq]
        nlinarith only [this, hk1, hD]
      have hm_pos : 0 < (1 - e / (1 + c - k + e)) * b / h + (a / h - 1) * (e / (1 + c - k + e)) := by
        have hge : 0 < 1 + c - k + e := by linarith only [hg, he]
        have h1R : 0 < 1 - e / (1 + c - k + e) := by
          rw [sub_pos, div_lt_one hge]; linarith only [hg]
        have hDR : 0 < (a / h - 1) * (e / (1 + c - k + e)) :=
          mul_pos (by rw [sub_pos, one_lt_div hh]; exact hha) (div_pos he hge)
        have hB_nn : 0 ≤ (1 - e / (1 + c - k + e)) * b / h :=
          (div_pos (mul_pos h1R hb) hh).le
        linarith only [hB_nn, hDR]
      have : (1 + c - k) * 1 - (h * c + a * (1 - k)) / h < 0 := by linarith only [hL_gt_g]
      have hLHS : 0 ≤ -((h * c + a * (1 - k)) / h * (e / (1 + c - k + e)) * (1 - 1) / k) := by
        ring_nf; norm_num
      nlinarith only [h4', this, hm_pos, hLHS]
    · have hf := hF2 hk1
      have hal_eq : h * c + a * (1 - k) = a - h := by linarith only [hK_eq]
      rw [hal_eq, hK_eq] at hf
      have hdif : ((1 + c - k) * (k * b + h * e) + e * h) -
          ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * h) = (1 + c - k) * (k - h) := by ring
      have hgt : (1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * h <
          (1 + c - k) * (k * b + h * e) + e * h := by
        linarith only [hdif, mul_pos hg (sub_pos.2 hhk)]
      rw [mul_comm _ (a - h)] at hf
      exact absurd hf (not_le.2 (mul_lt_mul_of_pos_left hgt hD))

/-- **`A179.txt` §1 (ii)**: on `FarFails` with `k < 1`, `h * al < k * (a - h) * K`
    (i.e. `k * D * Z > L`, `A179.txt` (5)). -/
theorem far_k_a_h_K_gt_h_al {a b h c e k : ℝ}
    (hb : 0 < b) (hh : 0 < h) (he : 0 < e) (hk : 0 < k) (hk1 : k < 1)
    (hck : k ≤ c) (hha : h < a)
    (hq : a * (1 - k) - c * (1 - h) < 0)
    (hal : 0 < h * c + a * (1 - k))
    (h4 : h * (1 + c) ≤ k * a)
    (hF1 : h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) ≤
      k * (a - h) * ((h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) +
        (1 - k) * (k * a - h * c) * ((1 + c - k) * (1 - b) - e * (a - h)))) :
    h * (h * c + a * (1 - k)) < k * (a - h) * (k * a - h * c) := by
  set g := 1 + c - k with hg_def
  set A := a / h with hA_def
  set D := A - 1 with hD_def
  set Z := (k * a - h * c) / h with hZ_def
  set L := (h * c + a * (1 - k)) / h with hL_def
  set R := e / (g + e) with hR_def
  set B := (1 - R) * b / h with hB_def
  set m := B + D * R with hm_def
  have hg : 0 < g := by linarith only [hck]
  have hge : 0 < g + e := by linarith only [hg, he]
  have hD : 0 < D := by dsimp [D, A]; rw [sub_pos, one_lt_div hh]; exact hha
  have hR : 0 < R := div_pos he hge
  have h1R : 0 < 1 - R := by dsimp [R]; rw [sub_pos, div_lt_one hge]; linarith only [hg]
  have hB : 0 < B := div_pos (mul_pos h1R hb) hh
  have hL : 0 < L := div_pos hal hh
  have hK_gt : h < k * a - h * c := by
    have h4' := norm_eq4 hh he hk hk1 hck hha hq hal hF1
    dsimp only [] at h4'
    have hK_ge : h ≤ k * a - h * c := by linarith only [h4]
    rcases hK_ge.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hZ1 : Z = 1 := by dsimp [Z]; rw [← heq, div_self hh.ne']
      have hL_gt_g : g < L := by
        dsimp [L, g]; rw [lt_div_iff₀ hh]
        have : (h * c + a * (1 - k)) - (1 + c - k) * h = (1 - k) * (a - h) := by linarith only [heq]
        nlinarith only [this, hk1, hha]
      have hm_pos : 0 < m := add_pos hB (mul_pos hD hR)
      change (-(L * R * (Z - 1) / k)) < (g * Z - L) * m at h4'
      rw [hZ1] at h4'
      have h0 : -(L * R * (1 - 1) / k) = 0 := by ring
      rw [h0] at h4'
      nlinarith only [h4', hL_gt_g, hm_pos]
  have hZ_gt : 1 < Z := by dsimp [Z]; rw [one_lt_div hh]; exact hK_gt
  have hZ_pos : 0 < Z := by linarith only [hZ_gt]
  have hkDZ_goal : L < k * D * Z := by
    by_cases hcase : L ≤ g * Z
    · have hkd : g < k * D := by
        have : k * D = g + Z - 1 := by dsimp [D, Z, g, A]; field_simp [hh.ne']; ring
        linarith only [this, hZ_gt]
      nlinarith only [hcase, hkd, hZ_pos]
    · push Not at hcase
      have h4' := norm_eq4 hh he hk hk1 hck hha hq hal hF1
      change (-(L * R * (Z - 1) / k)) < (g * Z - L) * m at h4'
      have hm_gt : D * R < m := by dsimp [m]; linarith only [hB]
      have h1 : (g * Z - L) * m < (g * Z - L) * (D * R) :=
        mul_lt_mul_of_neg_left hm_gt (by linarith only [hcase])
      have h2 : (-(L * R * (Z - 1) / k)) < (g * Z - L) * (D * R) := lt_trans h4' h1
      have h3 : k * D * (L - g * Z) < L * (Z - 1) := by
        have h2' := mul_lt_mul_of_pos_right h2 hk
        have h2L : (-(L * R * (Z - 1) / k)) * k = -(L * R * (Z - 1)) := by field_simp [hk.ne']
        rw [h2L] at h2'
        have : (k * D * (L - g * Z) - L * (Z - 1)) * R < 0 := by linarith only [h2']
        nlinarith only [this, hR]
      have hkD_id : k * D - Z + 1 = g := by dsimp [D, Z, g, A]; field_simp [hh.ne']; ring
      have hstep : g * (L - k * D * Z) = (k * D * (L - g * Z) - L * (Z - 1)) := by
        rw [← hkD_id]; ring
      nlinarith only [h3, hstep, hg]
  have hmul := mul_lt_mul_of_pos_right hkDZ_goal (mul_pos hh hh)
  dsimp [L, D, Z, A] at hmul
  field_simp [hh.ne'] at hmul
  nlinarith only [hmul]

/-- **`A179.txt` §1 (iii-a)**: on `FarFails` with `k < 1`, `H < K` (i.e. `k * b + h * e < k * a - h * c`). -/
theorem far_H_lt_K {a b h c e k : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hk : 0 < k) (hk1 : k < 1)
    (hck : k ≤ c) (hha : h < a)
    (hal : 0 < h * c + a * (1 - k))
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (h4 : h * (1 + c) ≤ k * a)
    (hF1 : h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) ≤
      k * (a - h) * ((h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) +
        (1 - k) * (k * a - h * c) * ((1 + c - k) * (1 - b) - e * (a - h)))) :
    k * b + h * e < k * a - h * c := by
  set g := 1 + c - k with hg_def
  set A := a / h with hA_def
  set D := A - 1 with hD_def
  set Z := (k * a - h * c) / h with hZ_def
  set L := (h * c + a * (1 - k)) / h with hL_def
  set R := e / (g + e) with hR_def
  set B := (1 - R) * b / h with hB_def
  set d := (1 - R) * (g * (1 - b) - e * (a - h)) / (g * h) with hd_def
  set m := B + D * R with hm_def
  set Y := k * B + g * R with hY_def
  have hg_ge : 1 ≤ g := by linarith only [hck]
  have hg : 0 < g := by linarith only [hg_ge]
  have hge : 0 < g + e := by linarith only [hg, he]
  have hD : 0 < D := by dsimp [D, A]; rw [sub_pos, one_lt_div hh]; exact hha
  have h1R : 0 < 1 - R := by dsimp [R]; rw [sub_pos, div_lt_one hge]; linarith only [hg]
  have hd : 0 < d := div_pos (mul_pos h1R hm1) (mul_pos hg hh)
  have hL : 0 < L := div_pos hal hh
  have hZ_ge : 1 ≤ Z := by dsimp [Z]; rw [one_le_div hh]; linarith only [h4]
  have h2 := norm_F1 hh he hk hk1 hck hha hal hF1
  change g * (m + R / k) / D + c * d / L ≤ 1 at h2
  have hcd_pos : 0 < c * d / L := div_pos (mul_pos hc hd) hL
  have hlt1 : g * (m + R / k) / D < 1 := by linarith only [h2, hcd_pos]
  have hkm : k * m + R < k * D / g := by
    have : g * (m + R / k) < D := (div_lt_one hD).mp hlt1
    have : (k * m + R) * g < k * D := by field_simp [hk.ne'] at this ⊢; linarith only [this]
    exact (lt_div_iff₀ hg).mpr this
  have hkd_le : k * D / g ≤ Z := by
    rw [div_le_iff₀ hg]
    have : k * D = g + Z - 1 := by dsimp [D, Z, g, A]; field_simp [hh.ne']; ring
    nlinarith only [this, hg_ge, hZ_ge]
  have hY_id : Y + R * Z = k * m + R := by
    dsimp [Y, m, B, D, Z, g, A]; field_simp [hh.ne']; ring
  have hY_lt : Y < Z * (1 - R) := by linarith only [hkm, hkd_le, hY_id]
  have hY_eq : Y = (1 - R) * (k * b + h * e) / h := by
    dsimp [Y, B, R]; field_simp [hh.ne', hge.ne']; dsimp [g]; ring
  rw [hY_eq] at hY_lt
  have hfinal : (1 - R) * (k * b + h * e) < (1 - R) * (k * a - h * c) := by
    have hL' : (1 - R) * (k * b + h * e) = h * ((1 - R) * (k * b + h * e) / h) := by field_simp [hh.ne']
    have hR' : (1 - R) * (k * a - h * c) = h * (Z * (1 - R)) := by dsimp [Z]; field_simp [hh.ne']
    rw [hL', hR']
    exact mul_lt_mul_of_pos_left hY_lt hh
  exact lt_of_mul_lt_mul_left hfinal h1R.le

/-- **`A179.txt` §1 (iii-b)**: on `FarFails` with `k < 1` and `e * K < (g + e) * h`, `c < a`. -/
theorem far_c_lt_a {a b h c e k : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hk : 0 < k) (hk1 : k < 1)
    (hck : k ≤ c) (hha : h < a)
    (hq : a * (1 - k) - c * (1 - h) < 0)
    (hal : 0 < h * c + a * (1 - k))
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (h4 : h * (1 + c) ≤ k * a)
    (hRZ : e * (k * a - h * c) < (1 + c - k + e) * h)
    (hF1 : h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) ≤
      k * (a - h) * ((h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) +
        (1 - k) * (k * a - h * c) * ((1 + c - k) * (1 - b) - e * (a - h)))) :
    c < a := by
  have h5_orig := far_k_a_h_K_gt_h_al hb hh he hk hk1 hck hha hq hal h4 hF1
  set g := 1 + c - k with hg_def
  set A := a / h with hA_def
  set D := A - 1 with hD_def
  set Z := (k * a - h * c) / h with hZ_def
  set L := (h * c + a * (1 - k)) / h with hL_def
  set R := e / (g + e) with hR_def
  set B := (1 - R) * b / h with hB_def
  set d := (1 - R) * (g * (1 - b) - e * (a - h)) / (g * h) with hd_def
  set m := B + D * R with hm_def
  have hg_ge : 1 ≤ g := by linarith only [hck]
  have hg : 0 < g := by linarith only [hg_ge]
  have hge : 0 < g + e := by linarith only [hg, he]
  have hD : 0 < D := by dsimp [D, A]; rw [sub_pos, one_lt_div hh]; exact hha
  have hR : 0 < R := div_pos he hge
  have h1R : 0 < 1 - R := by dsimp [R]; rw [sub_pos, div_lt_one hge]; linarith only [hg]
  have hB : 0 < B := div_pos (mul_pos h1R hb) hh
  have hm_pos : 0 < m := add_pos hB (mul_pos hD hR)
  have hL : 0 < L := div_pos hal hh
  have h5 : L < k * D * Z := by
    have hL' : (k * D * Z - L) * (h * h) = k * (a - h) * (k * a - h * c) - h * (h * c + a * (1 - k)) := by
      dsimp [L, D, Z, A]; field_simp [hh.ne']
    have hpos : 0 < (k * D * Z - L) * (h * h) := by linarith only [hL', h5_orig]
    have : 0 < k * D * Z - L := pos_of_mul_pos_left hpos (mul_pos hh hh).le
    linarith only [this]
  have hRZ' : R * Z < 1 := by
    dsimp [R, Z]; rw [div_mul_div_comm, div_lt_one (mul_pos hge hh)]; exact hRZ
  have hZ_gt : 1 < Z := by
    have : 1 ≤ Z := by dsimp [Z]; rw [one_le_div hh]; linarith only [h4]
    have h4' := norm_eq4 hh he hk hk1 hck hha hq hal hF1
    change -(L * R * (Z - 1) / k) < (g * Z - L) * m at h4'
    rcases this.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq] at h4'
      have h0 : -(L * R * (1 - 1) / k) = 0 := by ring
      rw [h0] at h4'
      have hL_gt_g : g < L := by
        have : L = g + (1 - k) * D := by dsimp [L, g, D, A]; field_simp [hh.ne']; ring
        nlinarith only [this, hk1, hD]
      nlinarith only [h4', hL_gt_g, hm_pos]
  have h2 := norm_F1 hh he hk hk1 hck hha hal hF1
  change g * (m + R / k) / D + c * d / L ≤ 1 at h2
  -- Eq (6): c * (m + d) ≤ L + (c - g * L / D) * m - g * L * R / (k * D)
  have h6 : c * (m + d) ≤ L + (c - g * L / D) * m - g * L * R / (k * D) := by
    have hcd : c * d ≤ L * (1 - g * (m + R / k) / D) := by
      have : c * d / L ≤ 1 - g * (m + R / k) / D := by linarith only [h2]
      have h' := (div_le_iff₀ hL).mp this
      linarith only [h']
    have hr : L * (1 - g * (m + R / k) / D) + c * m =
        L + (c - g * L / D) * m - g * L * R / (k * D) := by
      field_simp [hD.ne', hk.ne']; ring
    linarith only [hcd, hr]
  have hmd : m + d = (1 - R) / h := by
    dsimp [m, B, d, D, A, R]; field_simp [hh.ne', hg.ne', hge.ne']; ring
  have hgoal : c * (m + d) < A * (1 - R) := by
    by_cases hcase : g * L ≤ c * D
    · have hd_pos : 0 < d := div_pos (mul_pos h1R hm1) (mul_pos hg hh)
      have hcd_nn : 0 ≤ c * d / L := (div_pos (mul_pos hc hd_pos) hL).le
      have hm_le : m ≤ D / g - R / k := by
        have : g * (m + R / k) ≤ D := (div_le_one hD).mp (by linarith only [h2, hcd_nn])
        field_simp [hg.ne', hk.ne'] at this ⊢; linarith only [this]
      have hcg : 0 ≤ c - g * L / D := by rw [sub_nonneg, div_le_iff₀ hD]; exact hcase
      have h1' : (c - g * L / D) * (D / g - R / k) + L - g * L * R / (k * D) =
          c * D / g - c * R / k := by field_simp [hg.ne', hk.ne', hD.ne']; ring
      have hkl : g < k * L := by
        have : k * L = g + (1 - k) * (Z - 1) := by dsimp [L, g, Z, A]; field_simp [hh.ne']; ring
        nlinarith only [this, hk1, hZ_gt]
      have hdiff : 0 < L / g - R * Z / k := by
        have h1 : R * Z / k < 1 / k := div_lt_div_of_pos_right hRZ' hk
        have h2' : 1 / k < L / g := by rw [div_lt_div_iff₀ hk hg]; linarith only [hkl]
        linarith only [h1, h2']
      have hA_eq : A * (1 - R) - (c * D / g - c * R / k) = L / g - R * Z / k := by
        dsimp [A, D, L, Z]; field_simp [hh.ne', hg.ne', hk.ne']; dsimp [g]; ring
      have h2_c : c * (m + d) ≤ L + (c - g * L / D) * (D / g - R / k) - g * L * R / (k * D) := by
        nlinarith only [h6, hcg, hm_le]
      linarith only [h2_c, h1', hA_eq, hdiff]
    · push Not at hcase
      have hcg : c - g * L / D < 0 := by rw [sub_neg, lt_div_iff₀ hD]; exact hcase
      have hdrop : c * (m + d) < L - g * L * R / (k * D) := by nlinarith only [h6, hcg, hm_pos]
      have hA_id : A * (1 - R) - (L - g * L * R / (k * D)) =
          Z - R * (Z + L * (Z - 1) / (k * D)) := by
        have hkD : g = k * D - (Z - 1) := by dsimp [D, Z, g, A]; field_simp [hh.ne']; ring
        have hAZ : A - L = Z := by dsimp [A, L, Z]; field_simp [hh.ne']; ring
        rw [hkD]
        have hnum : (A * (1 - R) - (L - (k * D - (Z - 1)) * L * R / (k * D))) * (k * D) =
            (Z - R * (Z + L * (Z - 1) / (k * D))) * (k * D) := by
          field_simp [hk.ne', hD.ne']
          have h1 : A * k * D - L * k * D = k * D * Z := by rw [← hAZ]; ring
          have h2 : (A * k * D - L * k * D) * R = k * D * Z * R := by rw [h1]
          linarith only [h1, h2]
        exact mul_right_cancel₀ (mul_pos hk hD).ne' hnum
      have hfrac : L / (Z * (k * D)) < 1 := by
        rw [div_lt_one (mul_pos (by linarith only [hZ_gt]) (mul_pos hk hD))]
        nlinarith only [h5]
      have hpos : 0 < Z - R * (Z + L * (Z - 1) / (k * D)) := by
        have hR_lt : R < 1 / Z := by
          rw [lt_div_iff₀ (by linarith only [hZ_gt])]; exact hRZ'
        have hbr : 0 < Z + L * (Z - 1) / (k * D) := by
          have : 0 < L * (Z - 1) / (k * D) := div_pos (mul_pos hL (sub_pos.2 hZ_gt)) (mul_pos hk hD)
          linarith only [this, hZ_gt]
        have h1 : R * (Z + L * (Z - 1) / (k * D)) < (1 / Z) * (Z + L * (Z - 1) / (k * D)) :=
          mul_lt_mul_of_pos_right hR_lt hbr
        have h2 : Z - (1 / Z) * (Z + L * (Z - 1) / (k * D)) = (Z - 1) * (1 - L / (Z * (k * D))) := by
          field_simp [(by linarith only [hZ_gt] : Z ≠ 0), hk.ne', hD.ne']; ring
        have h3 : 0 < (Z - 1) * (1 - L / (Z * (k * D))) :=
          mul_pos (sub_pos.2 hZ_gt) (sub_pos.2 hfrac)
        linarith only [h1, h2, h3]
      linarith only [hdrop, hA_id, hpos]
  rw [hmd] at hgoal
  have hgoal' : c / h < a / h := by
    have hL1 : c * ((1 - R) / h) = (1 - R) * (c / h) := by ring
    have hR1 : A * (1 - R) = (1 - R) * (a / h) := by dsimp [A]; ring
    rw [hL1, hR1] at hgoal
    exact lt_of_mul_lt_mul_left hgoal h1R.le
  exact (div_lt_div_iff_of_pos_right hh).mp hgoal'

/-- Combined statement of **`A179.txt` §1 (iii)**: `k < 1 → H < K ∧ c < a`. -/
theorem far_H_lt_K_and_c_lt_a {a b h c e k : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hk : 0 < k) (hk1 : k < 1)
    (hck : k ≤ c) (hha : h < a)
    (hq : a * (1 - k) - c * (1 - h) < 0)
    (hal : 0 < h * c + a * (1 - k))
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (h4 : h * (1 + c) ≤ k * a)
    (hRZ : e * (k * a - h * c) < (1 + c - k + e) * h)
    (hF1 : h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) ≤
      k * (a - h) * ((h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) +
        (1 - k) * (k * a - h * c) * ((1 + c - k) * (1 - b) - e * (a - h)))) :
    k * b + h * e < k * a - h * c ∧ c < a :=
  ⟨far_H_lt_K hb hh hc he hk hk1 hck hha hal hm1 h4 hF1,
   far_c_lt_a hb hh hc he hk hk1 hck hha hq hal hm1 h4 hRZ hF1⟩

section wall
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK
variable {x : Fin 7 → ℝ³}

/-- **Wall K2** (A179 section 1, from FarFails; Lean algebra by Hydrogen): `h < K`, and for `k < 1` also `H < K`, `c < a` and
`h α < k (a - h) K`, on the main side off the ties of `WallFarN`. -/
def WallK2N (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 → N.t * -N.a2 ≠ N.s * -N.b2 →
    (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 ≠ N.s * N.h2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) ≠ N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0 ∧
            N.h0 * (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) < N.h2 * (-N.a0 - N.h0) * (N.h2 * -N.a0 - N.h0 * -N.a2))

theorem wallK2_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hA : ChamberHA.WallHAN N) (hO : WallOrdN N) (hM : WallMN N) (h4 : WallH4N N) (hU : WallUN N) (hF : WallFarN N) (hCK : WallCKN N) :
    WallK2N N := by
  intro hs hq hJ htie hne hm1 hot
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hha := hA.ha (by linarith) hhk
  have o := hO hs.le hq hJ hm1
  have o' := lt_of_le_of_ne o hot
  have hck := hCK hs hq
  have h4' := h4 hs hq hJ htie hne
  have hu := hU hs hq hJ htie hne
  have hm := hM hs hq hJ hm1 hck h4' hu htie
  have hm' : 0 < (1 + -N.a2 - N.h2) * (1 - N.b0) - -N.b2 * (-N.a0 - N.h0) := by linarith
  have hal : 0 < N.h0 * -N.a2 + -N.a0 * (1 - N.h2) := by linarith
  have FF := hF hs hq hJ htie hne hm1 hck hot
  have hRZ := eK_lt_geh H.x0F4 (by linarith) H.hk H.hs ht hm' o'
  refine ⟨far_h_lt_K H.hb H.hh H.he H.hk hck hhk hha hq hal h4' FF.1 FF.2, fun hk1 => ?_⟩
  obtain ⟨a1, a2⟩ := far_H_lt_K_and_c_lt_a H.hb H.hh H.hc H.he H.hk hk1 hck hha hq hal hm' h4' hRZ (FF.1 hk1)
  exact ⟨by linarith [a1, mul_comm N.b0 N.h2], a2, far_k_a_h_K_gt_h_al H.hb H.hh H.he H.hk hk1 hck hha hq hal h4' (FF.1 hk1)⟩

/-- The open statement `TieHK.StageGOpen29Q44` with one more hypothesis, the wall `WallK2N`. -/
def StageGOpen29Q45 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → WallK2N N → False

theorem stageGOpen29Q44_of_Q45 (hQ : StageGOpen29Q45) : TieHK.StageGOpen29Q44 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK
    (wallK2_of N hI hD ht hWA hOr hWMm hWH4 hWU hWF hWC)

end wall

end Minimality.H29.Coverage2
