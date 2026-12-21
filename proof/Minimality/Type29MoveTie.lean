module

public import Minimality.Type29WallH4U

/-!
# Type 29: `Move` and the new endgame on the tie `t * c = s * e` (`HT481a`, `A182.txt`)

Formalizes sections 1–3 of `A182.txt` on the tie `c = s * (k + d)`, `e = t * (k + d)` with `0 ≤ d`:

* `xy_nonpos_of_tie` (**A182 (8)**): for `k < 1` and `m1 > 0`, using `J(r) = (x 2 - x 1) - r • (x 4 - x 1)`
  at `r = K / h + ε` on rim `1235` (`Edge34.row_gen`, `m = 1`, `j = 2`), `⟪x 2 - x 1, Y⟫ ≤ 0`
  implies `⟪x 4 - x 1, x 5 - x 1⟫ ≤ 0`.
* `exchange_of_tie` (**A182 (4)**): under `qP_pos` and strict order `(1 - t) * K < s * κ`,
  `PRows.exchange2` forces `⟪C, P⟫ ≤ 0`, `(1 - t) * ⟪Y, P⟫ ≤ s * ⟪X, P⟫`, `0 < ⟪Y, P⟫`, and
  `(k - h) * ⟪x 2 - x 1, P⟫ ≤ ⟪Q, P⟫`.
* `tie_kge1_false` (**A182 §2a**): for `1 ≤ k` and `L ≤ s * k` (including all `m1 ≥ 0`),
  `Far.row_R` at `F = -(g • X + e • Y)` contradicts `⟪x 2 - x 4, F⟫ > 0`.
* `tie_klt1_eq10_false` (**A182 §3 (10)**): for `k < 1`, `m1 > 0`, and
  `(1 - k) * (c - k) * L < (k - h) * c * (1 - t)`, `xy_nonpos_of_tie` + `Far.row_D` gives `False`.
* `tie_klt1_false` (**A182 §2b–2c**): for `k < 1`, `m1 > 0`, `0 ≤ Z3`, and `MoveLt.neg`,
  `xy_nonpos_of_tie` + `Far.row_D` + `neg_lt` gives `False`.
* `tie_endgame_union_false`: combines all three under `⟪x 2 - x 3, Q⟫ < 0`.

No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG
open Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.MoveTie
open Minimality.H29.Edge34 Minimality.H29.PRows Minimality.H29.Far Minimality.H29.Transport

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t d : ℝ}

/-- **A182 (8)**: On the tie `c = s * (k + d), e = t * (k + d)` (`0 ≤ d`), for `k < 1` and
    `m1 > 0`, `⟪x 2 - x 1, x 5 - x 1⟫ ≤ 0` implies `⟪x 4 - x 1, x 5 - x 1⟫ ≤ 0`, via the view
    `J(r) = (x 2 - x 1) - r • (x 4 - x 1)` on rim `1235` (`r = K / h + ε`). -/
theorem xy_nonpos_of_tie (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hc_eq : c = s * (k + d)) (he_eq : e = t * (k + d)) (hd : 0 ≤ d)
    (hk1 : k < 1) (ht1 : t < 1) (hs1 : 1 < s) (hh1 : h ≤ 1) (hK_ge : h ≤ k * a - h * c)
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (hAY : ⟪x 2 - x 1, x 5 - x 1⟫ ≤ 0) :
    ⟪x 4 - x 1, x 5 - x 1⟫ ≤ 0 := by
  set g : ℝ := 1 + c - k with hg_def
  set K : ℝ := k * a - h * c with hK_def
  set Hval : ℝ := k * b + h * e with hH_def
  set n : ℝ := 1 - b - h with hn_def
  have hg : 0 < g := by
    have : 1 + c - k = c + (1 - k) := by ring
    dsimp only [g]; linarith [H.hc, hk1]
  have hkH : 0 < k - Hval := by
    have hid : g * (k - Hval) = k * ((1 + c - k) * (1 - b) - e * (a - h)) + e * (K - h) := by
      dsimp only [g, Hval, K]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact add_pos_of_pos_of_nonneg (mul_pos H.hk hm1)
        (mul_nonneg H.he.le (sub_nonneg.2 hK_ge))) hg.le
  set eps : ℝ := a * (k - Hval) / (2 * h * (|n| + 1)) with heps_def
  have hden : 0 < 2 * h * (|n| + 1) := mul_pos (mul_pos two_pos H.hh) (by positivity)
  have heps : 0 < eps := div_pos (mul_pos H.ha hkH) hden
  set r : ℝ := K / h + eps with hr_def
  have hr_h_gt : K < r * h := by
    have : r * h = K + eps * h := by dsimp only [r]; field_simp [H.hh.ne']
    linarith [mul_pos heps H.hh]
  have hr_gt1 : 1 < r := by
    have hK_ge1 : 1 ≤ K / h := (one_le_div H.hh).2 hK_ge
    linarith
  have hr_pos : 0 < r := by linarith
  have hf3_pos : 0 < (c + r) * n + a * (k - e) := by
    have h_at_Kh : (c + K / h) * n + a * (k - e) = a * (k - Hval) / h := by
      dsimp only [K, Hval, n]; field_simp [H.hh.ne']; ring
    have heps_n : eps * |n| ≤ a * (k - Hval) / (2 * h) := by
      dsimp only [eps]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (mul_pos two_pos H.hh)]
      nlinarith [mul_pos H.ha hkH, H.hh, abs_nonneg n]
    have h_lo : -(eps * |n|) ≤ eps * n := by
      have := neg_abs_le n; nlinarith [heps]
    have : (c + r) * n + a * (k - e) = a * (k - Hval) / h + eps * n := by
      dsimp only [r]; linarith [h_at_Kh]
    rw [this]
    have hhalf : 0 < a * (k - Hval) / (2 * h) := div_pos (mul_pos H.ha hkH) (mul_pos two_pos H.hh)
    linarith [show a * (k - Hval) / h = 2 * (a * (k - Hval) / (2 * h)) by ring]
  have hY_eq : Y N (c + r) e (-k) = (x 2 - x 1) - r • (x 4 - x 1) := by
    simp only [Y]; rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have hH_pos : 0 < Hval := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hM_pos : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hpp_pos : 0 < b * (1 - k) + e * (1 - h) := by
    have h1h : 0 ≤ 1 - h := by linarith only [hh1]
    have : 0 < b * (1 - k) := mul_pos H.hb (sub_pos.2 hk1)
    nlinarith [H.he, h1h]
  have key := row_gen N hN ha2 hb0 L 1 (v := ![c + r, e, -k]) (d := ![0, -1, 0]) (by
    intro i
    fin_cases i
    · left; simp [rimSgn, ffp]
      have : (c + r) * (k * b + h * e) + e * (k * a - h * c) - k * (a * e + b * c) = r * Hval := by
        dsimp only [Hval]; ring
      linarith [this, mul_pos hr_pos hH_pos]
    · left; simp [rimSgn, ffp]; linarith [hr_h_gt]
    · left; simp [rimSgn, ffp]
      have : (c + r) * (b * (1 - k) + e * (1 - h)) + e * (a * (1 - k) - c * (1 - h)) +
          k * (a * e + b * c) = (a * e + b * c) + r * (b * (1 - k) + e * (1 - h)) := by ring
      linarith [this, hM_pos, mul_pos hr_pos hpp_pos]
    · left; simp [rimSgn, ffp]; linarith [hf3_pos]
    · right; constructor
      · simp [rimSgn, ffp]; exact le_of_eq (by ring)
      · simp [rimSgn, ffp]; exact H.hk
    · left; simp [rimSgn, ffp]; exact H.hk
    · left; simp [rimSgn, ffp]
      have : -((c + r - k) * e) + e * (1 + c - k) = e * (1 - r) := by ring
      have : e * (1 - r) < 0 := mul_neg_of_pos_of_neg H.he (by linarith)
      linarith
    · left; simp [rimSgn, ffp]
      have : e * (s - 1) - (c + r - k) * t = -t * (d + r) := by rw [hc_eq, he_eq]; ring
      have : -t * (d + r) < 0 := by nlinarith [H.ht, hd, hr_pos]
      linarith
    · left; simp [rimSgn, ffp]
      have : (c + r) * (t - 1) - (e - k) * s = -(s * d + (1 - t) * r) := by rw [hc_eq, he_eq]; ring
      nlinarith [hs1, hd, ht1, hr_pos, this]) 2
  simp only [rimPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hY_eq] at key
  rw [inner_sub_right, real_inner_smul_right] at key
  have hAY' : ⟪x 5 - x 1, x 2 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact hAY
  have : 0 ≤ -(r * ⟪x 5 - x 1, x 4 - x 1⟫) := by linarith only [key, hAY']
  have hle : r * ⟪x 5 - x 1, x 4 - x 1⟫ ≤ 0 := by linarith only [this]
  rw [real_inner_comm]
  exact nonpos_of_mul_nonpos_right hle hr_pos

/-- **A182 (4)**: Under `qP_pos`, `YT ≤ 0`, and strict order `(1 - t) * K < s * κ`,
    `PRows.exchange2` forces `⟪C, P⟫ ≤ 0`, `(1 - t) * ⟪Y, P⟫ ≤ s * ⟪X, P⟫`, `0 < ⟪Y, P⟫`,
    and `(k - h) * ⟪x 2 - x 1, P⟫ ≤ ⟪Q, P⟫`. -/
theorem exchange_of_tie (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hhk : h < k) (hs1 : 1 < s) (hha : h < a)
    (hHM : k * b + h * e < a * e + b * c)
    (hord : (1 - t) * (k * a - h * c) < s * (h * (1 + e) - k * (1 - b)))
    (hQP : 0 < ⟪QQ x h k, x 3 - x 4⟫) :
    ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧
    (1 - t) * ⟪x 5 - x 1, x 3 - x 4⟫ ≤ s * ⟪x 4 - x 1, x 3 - x 4⟫ ∧
    0 < ⟪x 5 - x 1, x 3 - x 4⟫ ∧
    (k - h) * ⟪x 2 - x 1, x 3 - x 4⟫ ≤ ⟪QQ x h k, x 3 - x 4⟫ := by
  set K : ℝ := k * a - h * c with hK_def
  set Hval : ℝ := k * b + h * e with hH_def
  set kap : ℝ := h * (1 + e) - k * (1 - b) with hkap_def
  set X : ℝ³ := x 4 - x 1 with hX_def
  set Yv : ℝ³ := x 5 - x 1 with hYv_def
  set P : ℝ³ := x 3 - x 4 with hP_def
  set C : ℝ³ := x 5 - x 6 with hC_def
  set B : ℝ³ := x 4 - x 6 with hB_def
  have hK : 0 < K := H.x0F4
  have hH : 0 < Hval := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hB_ne : B ≠ 0 := sub_ne_zero.2 (N.inj.ne (by decide))
  have hBP : ⟪B, P⟫ < 0 := by
    have : ⟪B, P⟫ = ⟪x 3 - x 6, B⟫ - ⟪B, B⟫ := by
      rw [hP_def, hB_def, show x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) by module,
        inner_sub_right, real_inner_comm (x 4 - x 6) (x 3 - x 6)]
    linarith [hOB.1, real_inner_self_pos.2 hB_ne]
  have hBP_eq : ⟪B, P⟫ = (1 - s) * ⟪X, P⟫ - t * ⟪Yv, P⟫ := by
    have : B = (1 - s) • X - t • Yv := by
      rw [hB_def, hX_def, hYv_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    rw [this, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hCP_eq : ⟪C, P⟫ = -s * ⟪X, P⟫ + (1 - t) * ⟪Yv, P⟫ := by
    have : C = (-s) • X + (1 - t) • Yv := by
      rw [hC_def, hX_def, hYv_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
    rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hQQ_eq : QQ x h k = -K • X + Hval • Yv := by
    unfold QQ; rw [hX_def, hYv_def, N.x0, N.x1, N.x2, N.x4, N.x5]; simp only [nfP]
    rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh,
        show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]
    dsimp only [K, Hval]; module
  have hQP_eq : ⟪QQ x h k, P⟫ = -K * ⟪X, P⟫ + Hval * ⟪Yv, P⟫ := by
    rw [hQQ_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hYP : 0 < ⟪Yv, P⟫ := by
    have h1 : 0 < (Hval * (s - 1) + K * t) * ⟪Yv, P⟫ := by
      have hpos : 0 < K * (-⟪B, P⟫) + (s - 1) * ⟪QQ x h k, P⟫ :=
        add_pos (mul_pos hK (neg_pos.2 hBP)) (mul_pos (sub_pos.2 hs1) hQP)
      have heq : (Hval * (s - 1) + K * t) * ⟪Yv, P⟫ = K * (-⟪B, P⟫) + (s - 1) * ⟪QQ x h k, P⟫ := by
        rw [hBP_eq, hQP_eq]; ring
      linarith only [hpos, heq]
    exact pos_of_mul_pos_right h1 (add_pos (mul_pos hH (sub_pos.2 hs1)) (mul_pos hK H.ht)).le
  have hXP_eq_id : (k - h) • (x 0 - x 5) + h • (x 0 - x 2) = -K • X + kap • Yv := by
    rw [hX_def, hYv_def, N.x0, N.x1, N.x2, N.x4, N.x5]; simp only [nfP]
    rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh,
        show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]
    dsimp only [K, kap]; module
  have hex := exchange2 N hN hOB
    (by rw [← L.hh, show -N.a0 = a by linarith [L.ha]]; exact hha)
    (by rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh,
            show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]
        linarith only [hHM])
  have hcaseB : ⟪C, P⟫ ≤ 0 ∧ ⟪x 2 - x 0, P⟫ ≤ 0 := by
    rcases hex with ⟨hC_nn, h05_np, h02_np⟩ | ⟨hC_np, h20_np, _⟩
    · exfalso
      have hsXP : s * ⟪X, P⟫ ≤ (1 - t) * ⟪Yv, P⟫ := by linarith only [hCP_eq, hC_nn]
      have hKXP : kap * ⟪Yv, P⟫ ≤ K * ⟪X, P⟫ := by
        have h1 : ⟪(k - h) • (x 0 - x 5) + h • (x 0 - x 2), P⟫ ≤ 0 := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hhk).le h05_np)
            (mul_nonpos_of_nonneg_of_nonpos H.hh.le h02_np)
        rw [hXP_eq_id, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
        linarith only [h1]
      have h1 : s * kap * ⟪Yv, P⟫ ≤ (1 - t) * K * ⟪Yv, P⟫ := by
        have ha1 : s * (kap * ⟪Yv, P⟫) ≤ s * (K * ⟪X, P⟫) :=
          mul_le_mul_of_nonneg_left hKXP H.hs.le
        have ha2 : K * (s * ⟪X, P⟫) ≤ K * ((1 - t) * ⟪Yv, P⟫) :=
          mul_le_mul_of_nonneg_left hsXP hK.le
        linarith only [ha1, ha2]
      have h2 : (1 - t) * K * ⟪Yv, P⟫ < s * kap * ⟪Yv, P⟫ := mul_lt_mul_of_pos_right hord hYP
      linarith only [h1, h2]
    · exact ⟨hC_np, h20_np⟩
  have hCP_le : ⟪C, P⟫ ≤ 0 := hcaseB.1
  have hsXP_ge : (1 - t) * ⟪Yv, P⟫ ≤ s * ⟪X, P⟫ := by linarith only [hCP_eq, hCP_le]
  have hAP_le : (k - h) * ⟪x 2 - x 1, P⟫ ≤ ⟪QQ x h k, P⟫ := by
    have h01 : k • (x 0 - x 1) = h • (x 2 - x 1) + QQ x h k := by unfold QQ; module
    have h01P : ⟪x 2 - x 1, P⟫ ≤ ⟪x 0 - x 1, P⟫ := by
      have : ⟪x 2 - x 0, P⟫ = ⟪x 2 - x 1, P⟫ - ⟪x 0 - x 1, P⟫ := by
        rw [← inner_sub_left]; congr 1; module
      linarith only [this, hcaseB.2]
    have h1 : k * ⟪x 0 - x 1, P⟫ = h * ⟪x 2 - x 1, P⟫ + ⟪QQ x h k, P⟫ := by
      rw [← real_inner_smul_left, h01, inner_add_left, real_inner_smul_left]
    linarith only [h1, mul_le_mul_of_nonneg_left h01P H.hk.le]
  exact ⟨hCP_le, hsXP_ge, hYP, hAP_le⟩

/-- **A182 §2a**: On the tie `c = s * (k + d), e = t * (k + d)` (`0 ≤ d`), for `1 ≤ k` and
    `L ≤ s * k` (including all `m1 ≥ 0`), `DQ < 0` with projection facts `(2), (5)` and
    exchange `(4)` contradicts `Far.row_R`. -/
theorem tie_kge1_false (N : NF29 x) (hN : IsNopert (univ.image x))
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hc_eq : c = s * (k + d)) (hd : 0 ≤ d)
    (hk1 : 1 ≤ k) (ht1 : t < 1) (hs1 : 1 < s) (hh1 : h ≤ 1)
    (hK_ge : h ≤ k * a - h * c)
    (hL_le : s * (k * b + h * e) - (1 - t) * (k * a - h * c) ≤ s * k)
    (hXF : ⟪x 4 - x 1, -((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))⟫ < 0)
    (hYF : ⟪x 5 - x 1, -((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))⟫ < 0)
    (hBF : 0 < ⟪x 4 - x 6, -((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))⟫)
    (hCF : 0 < ⟪x 5 - x 6, -((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))⟫)
    (hAF : 0 ≤ ⟪x 2 - x 1, -((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))⟫) :
    False := by
  set g : ℝ := 1 + c - k with hg_def
  set K : ℝ := k * a - h * c with hK_def
  set Hval : ℝ := k * b + h * e with hH_def
  set X : ℝ³ := x 4 - x 1 with hX_def
  set Yv : ℝ³ := x 5 - x 1 with hYv_def
  set R : ℝ³ := x 6 - x 1 with hR_def
  set F : ℝ³ := -(g • X + e • Yv) with hF_def
  have hg : 0 < g := by dsimp only [g]; rw [hc_eq]; nlinarith [hs1, H.hk, hd]
  have h24F : 0 < ⟪x 2 - x 4, F⟫ := by
    have : x 2 - x 4 = (x 2 - x 1) - X := by rw [hX_def]; module
    rw [this, inner_sub_left]; linarith only [hAF, hXF]
  have hR_eq : R = s • X + t • Yv := by
    rw [hR_def, hX_def, hYv_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
  have hRF : ⟪R, F⟫ < 0 := by
    rw [hR_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_neg (mul_neg_of_pos_of_neg H.hs hXF) (mul_neg_of_pos_of_neg H.ht hYF)
  have hYF_gt_RF : ⟪R, F⟫ < ⟪Yv, F⟫ := by
    have : ⟪Yv, F⟫ - ⟪R, F⟫ = ⟪x 5 - x 6, F⟫ := by
      rw [← inner_sub_left, hYv_def, hR_def]; congr 1; module
    linarith only [this, hCF]
  have hE_id : (s * k) • (x 0 - x 5) =
      (s * h) • (x 2 - x 1) - K • R + (s * (Hval - k) + t * K) • Yv := by
    rw [hR_eq, hX_def, hYv_def, N.x0, N.x1, N.x2, N.x4, N.x5]; simp only [nfP]
    rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh,
        show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]
    dsimp only [K, Hval]; module
  have hEF : 0 < ⟪x 0 - x 5, F⟫ := by
    have hcoef_le : s * (Hval - k) + t * K ≤ K := by
      have : s * (Hval - k) + t * K - K = (s * Hval - (1 - t) * K) - s * k := by ring
      linarith only [this, hL_le]
    have hskEF : (s * k) * ⟪x 0 - x 5, F⟫ =
        (s * h) * ⟪x 2 - x 1, F⟫ + (-K) * ⟪R, F⟫ + (s * (Hval - k) + t * K) * ⟪Yv, F⟫ := by
      rw [← real_inner_smul_left, hE_id, inner_add_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]; ring
    have hK_pos : 0 < K := by linarith [H.hh, hK_ge]
    have hpos : 0 < (-K) * ⟪R, F⟫ + (s * (Hval - k) + t * K) * ⟪Yv, F⟫ := by
      by_cases hc : s * (Hval - k) + t * K ≤ 0
      · nlinarith only [hK_pos, hRF, hc, hYF]
      · push Not at hc
        have h1 : (s * (Hval - k) + t * K) * ⟪R, F⟫ < (s * (Hval - k) + t * K) * ⟪Yv, F⟫ :=
          mul_lt_mul_of_pos_left hYF_gt_RF hc
        have h2 : 0 ≤ (K - (s * (Hval - k) + t * K)) * (-⟪R, F⟫) :=
          mul_nonneg (by linarith only [hcoef_le]) (neg_nonneg.2 hRF.le)
        linarith only [h1, h2]
    exact pos_of_mul_pos_right (by linarith only [hskEF, hpos, mul_nonneg (mul_pos H.hs H.hh).le hAF])
      (mul_pos H.hs H.hk).le
  exact not_le_of_gt h24F (row_R N hN L H ht1 hg hh1 hk1 hBF hCF hEF)

/-- **A182 §3 (10)**: On the tie `c = s * (k + d), e = t * (k + d)` (`0 ≤ d`), for `k < 1` and
    `m1 > 0`, `(1 - k) * (c - k) * L < (k - h) * c * (1 - t)` contradicts `Far.row_D`
    (no `MoveLt.z3` or `MoveLt.neg` needed). -/
theorem tie_klt1_eq10_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hc_eq : c = s * (k + d)) (he_eq : e = t * (k + d)) (hd : 0 ≤ d)
    (hk1 : k < 1) (ht1 : t < 1) (hs1 : 1 < s) (hh1 : h ≤ 1) (hhk : h < k)
    (hJ : a * (k - 1) - h * c < 0) (hK_ge : h ≤ k * a - h * c)
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (heq10 : (1 - k) * (c - k) * (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) <
      (k - h) * c * (1 - t))
    (hXP : (1 - t) * ⟪x 5 - x 1, x 3 - x 4⟫ ≤ s * ⟪x 4 - x 1, x 3 - x 4⟫)
    (hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫)
    (hAP : (k - h) * ⟪x 2 - x 1, x 3 - x 4⟫ ≤
      (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) * ⟪x 5 - x 1, x 3 - x 4⟫ / s)
    (hAX : ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0)
    (hAY : ⟪x 2 - x 1, x 5 - x 1⟫ ≤ 0)
    (hDX : ⟪x 4 - x 1, x 2 - x 3⟫ < 0)
    (hDY : ⟪x 5 - x 1, x 2 - x 3⟫ < 0)
    (hDB : 0 < ⟪x 4 - x 6, x 2 - x 3⟫)
    (hDC : 0 < ⟪x 5 - x 6, x 2 - x 3⟫) :
    False := by
  set g : ℝ := 1 + c - k with hg_def
  set K : ℝ := k * a - h * c with hK_def
  set Hval : ℝ := k * b + h * e with hH_def
  set Lval : ℝ := s * Hval - (1 - t) * K with hL_def
  set X : ℝ³ := x 4 - x 1 with hX_def
  set Yv : ℝ³ := x 5 - x 1 with hYv_def
  set P : ℝ³ := x 3 - x 4 with hP_def
  set D : ℝ³ := x 2 - x 3 with hD_def
  set V : ℝ³ := g • X + e • Yv with hV_def
  have hg : 0 < g := by dsimp only [g]; linarith [H.hc, hk1]
  have hck : 0 < c - k := by rw [hc_eq]; nlinarith [hs1, H.hk, hd]
  have hXY : ⟪X, Yv⟫ ≤ 0 :=
    xy_nonpos_of_tie N hN ha2 hb0 L H hc_eq he_eq hd hk1 ht1 hs1 hh1 hK_ge hm1 hAY
  have hAV : ⟪x 2 - x 1, V⟫ ≤ 0 := by
    rw [hV_def, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hg.le hAX)
      (mul_nonpos_of_nonneg_of_nonpos H.he.le hAY)
  have hA_eq : x 2 - x 1 = (-c) • X - e • Yv + k • (x 3 - x 1) := by
    rw [hX_def, hYv_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]; module
  have hAX_id : k * ⟪X, P⟫ ≤ (c - k) * ⟪X, X⟫ + e * ⟪X, Yv⟫ := by
    have : x 2 - x 1 = k • P - (c - k) • X - e • Yv := by
      rw [hA_eq, hP_def, hX_def]; module
    have h1 : ⟪x 2 - x 1, X⟫ = k * ⟪X, P⟫ - (c - k) * ⟪X, X⟫ - e * ⟪X, Yv⟫ := by
      rw [this, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_comm P X, real_inner_comm Yv X]
    linarith only [hAX, h1]
  have hVX_ge : g * k * ⟪X, P⟫ ≤ (c - k) * ⟪X, V⟫ := by
    have hXV : ⟪X, V⟫ = g * ⟪X, X⟫ + e * ⟪X, Yv⟫ := by
      rw [hV_def, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 : g * (k * ⟪X, P⟫) ≤ g * ((c - k) * ⟪X, X⟫ + e * ⟪X, Yv⟫) :=
      mul_le_mul_of_nonneg_left hAX_id hg.le
    have h2 : g = 1 + (c - k) := by dsimp only [g]; ring
    have h3 : (c - k) * ⟪X, V⟫ - g * ((c - k) * ⟪X, X⟫ + e * ⟪X, Yv⟫) =
        -(e * ⟪X, Yv⟫) := by rw [hXV, h2]; ring
    linarith only [h1, h3, mul_nonneg H.he.le (neg_nonneg.2 hXY)]
  have hD_eq : D = (k - 1) • P - V := by
    rw [hD_def, hP_def, hV_def, hX_def, hYv_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]
    dsimp only [g]; module
  have hXD_ge : c * ⟪X, P⟫ ≤ (c - k) * (-⟪X, D⟫) := by
    have h1 : -⟪X, D⟫ = (1 - k) * ⟪X, P⟫ + ⟪X, V⟫ := by
      rw [hD_eq, inner_sub_right, real_inner_smul_right]; ring
    rw [h1]
    have h2 : (c - k) * (1 - k) + g * k = c := by dsimp only [g]; ring
    linarith only [hVX_ge, h2,
      show (c - k) * ((1 - k) * ⟪X, P⟫ + ⟪X, V⟫) =
        (c - k) * (1 - k) * ⟪X, P⟫ + (c - k) * ⟪X, V⟫ by ring]
  have hAD_ge : -(1 - k) * ⟪x 2 - x 1, P⟫ ≤ ⟪x 2 - x 1, D⟫ := by
    have h1 : ⟪x 2 - x 1, D⟫ = -(1 - k) * ⟪x 2 - x 1, P⟫ - ⟪x 2 - x 1, V⟫ := by
      rw [hD_eq, inner_sub_right, real_inner_smul_right]; ring
    linarith only [h1, hAV]
  have h24D_pos : 0 < ⟪x 2 - x 4, D⟫ := by
    have h1 : ⟪x 2 - x 4, D⟫ = ⟪x 2 - x 1, D⟫ - ⟪X, D⟫ := by
      rw [← inner_sub_left, hX_def]; congr 1; module
    have hck_pos := hck
    have hkh_pos := sub_pos.2 hhk
    have hXP_lo : (1 - t) * ⟪Yv, P⟫ ≤ s * ⟪X, P⟫ := hXP
    have hAP_hi : s * (k - h) * ⟪x 2 - x 1, P⟫ ≤ Lval * ⟪Yv, P⟫ := by
      have hmul := mul_le_mul_of_nonneg_left hAP H.hs.le
      have hsimp : s * (Lval * ⟪Yv, P⟫ / s) = Lval * ⟪Yv, P⟫ := mul_div_cancel₀ _ H.hs.ne'
      dsimp only [Lval] at hsimp ⊢
      linarith only [hmul, hsimp]
    -- Combine: s * (c - k) * (k - h) * (AD - XD) >= ((k - h)*c*(1 - t) - (1 - k)*(c - k)*Lval) * YP > 0
    have h_comb : ((k - h) * c * (1 - t) - (1 - k) * (c - k) * Lval) * ⟪Yv, P⟫ ≤
        s * (c - k) * (k - h) * (⟪x 2 - x 1, D⟫ - ⟪X, D⟫) := by
      have ha1 : (k - h) * c * ((1 - t) * ⟪Yv, P⟫) ≤ (k - h) * c * (s * ⟪X, P⟫) :=
        mul_le_mul_of_nonneg_left hXP_lo (mul_pos hkh_pos H.hc).le
      have ha2 : s * (k - h) * (c * ⟪X, P⟫) ≤ s * (k - h) * ((c - k) * (-⟪X, D⟫)) :=
        mul_le_mul_of_nonneg_left hXD_ge (mul_pos H.hs hkh_pos).le
      have ha3 : (1 - k) * (c - k) * (s * (k - h) * ⟪x 2 - x 1, P⟫) ≤
          (1 - k) * (c - k) * (Lval * ⟪Yv, P⟫) :=
        mul_le_mul_of_nonneg_left hAP_hi (mul_pos (sub_pos.2 hk1) hck_pos).le
      have ha4 : s * (c - k) * (k - h) * (-(1 - k) * ⟪x 2 - x 1, P⟫) ≤
          s * (c - k) * (k - h) * ⟪x 2 - x 1, D⟫ :=
        mul_le_mul_of_nonneg_left hAD_ge (mul_pos (mul_pos H.hs hck_pos) hkh_pos).le
      linarith only [ha1, ha2, ha3, ha4]
    have hpos : 0 < ((k - h) * c * (1 - t) - (1 - k) * (c - k) * Lval) * ⟪Yv, P⟫ :=
      mul_pos (by linarith only [heq10]) hYP
    rw [h1]
    exact pos_of_mul_pos_right (by linarith only [hpos, h_comb])
      (mul_pos (mul_pos H.hs hck_pos) hkh_pos).le
  have hkH : 0 < k - Hval := by
    have hid : g * (k - Hval) = k * ((1 + c - k) * (1 - b) - e * (a - h)) + e * (K - h) := by
      dsimp only [g, Hval, K]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact add_pos_of_pos_of_nonneg (mul_pos H.hk hm1)
        (mul_nonneg H.he.le (sub_nonneg.2 hK_ge))) hg.le
  have hED : 0 < ⟪x 0 - x 5, D⟫ := by
    have hE_id : k • (x 0 - x 5) = h • (x 2 - x 4) - (K - h) • X + (Hval - k) • Yv := by
      rw [hX_def, hYv_def, N.x0, N.x1, N.x2, N.x4, N.x5]; simp only [nfP]
      rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh,
          show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]
      dsimp only [K, Hval]; module
    have hkED : k * ⟪x 0 - x 5, D⟫ =
        h * ⟪x 2 - x 4, D⟫ - (K - h) * ⟪X, D⟫ + (Hval - k) * ⟪Yv, D⟫ := by
      rw [← real_inner_smul_left, hE_id, inner_add_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    have hpos : 0 < h * ⟪x 2 - x 4, D⟫ - (K - h) * ⟪X, D⟫ + (Hval - k) * ⟪Yv, D⟫ := by
      nlinarith only [H.hh, h24D_pos, hK_ge, hDX, hkH, hDY]
    exact pos_of_mul_pos_right (by linarith only [hkED, hpos]) H.hk.le
  exact not_le_of_gt h24D_pos (row_D N hN L hg hJ hk1 hDB hDC hED)

/-- **A182 §2b–2c**: On the tie `c = s * (k + d), e = t * (k + d)` (`0 ≤ d`), for `k < 1`,
    `m1 > 0`, `0 ≤ Z3`, and `MoveLt.neg`, `xy_nonpos_of_tie` + `Far.row_D` + `neg_lt` gives `False`. -/
theorem tie_klt1_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hc_eq : c = s * (k + d)) (he_eq : e = t * (k + d)) (hd : 0 ≤ d)
    (hk1 : k < 1) (ht1 : t < 1) (hs1 : 1 < s) (hh1 : h ≤ 1) (hhk : h < k) (hha : h < a)
    (hJ : a * (k - 1) - h * c < 0) (hK_ge : h ≤ k * a - h * c)
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (hZ3_nn : 0 ≤ (k - h) * (h * (1 + c - k) * (1 + c - k + 1) * k -
        (k * (h * c + a * (1 - k)) - (1 - k) * h * (1 + c - k)) * (1 + c - k)) +
      k * (1 - k) * (1 + c - k) * (k * a - h * c))
    (hneg : (a - h) * s * ((k - h) * (k * (h * c + a * (1 - k)) - (1 - k) * h * (1 + c - k)) * e +
        k * (1 - k) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) +
          (k - h) * ((1 + c - k) * (1 - b) - e * (a - h)))) <
      (a - h) * ((k - h) * (h * (1 + c - k) * (1 + c - k + 1) * k -
          (k * (h * c + a * (1 - k)) - (1 - k) * h * (1 + c - k)) * (1 + c - k)) +
        k * (1 - k) * (1 + c - k) * (k * a - h * c)) * (1 - t) +
      s * (k - h) * (h * (1 + c - k)) ^ 2 * e)
    (hXP : (1 - t) * ⟪x 5 - x 1, x 3 - x 4⟫ ≤ s * ⟪x 4 - x 1, x 3 - x 4⟫)
    (hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫)
    (hYT : ⟪x 5 - x 1, (h * (1 + c - k)) • (x 3 - x 4) - (a - h) • ((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))⟫ ≤ 0)
    (h20P : ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0)
    (hAX : ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0)
    (hDX : ⟪x 4 - x 1, x 2 - x 3⟫ < 0)
    (hDY : ⟪x 5 - x 1, x 2 - x 3⟫ < 0)
    (hDB : 0 < ⟪x 4 - x 6, x 2 - x 3⟫)
    (hDC : 0 < ⟪x 5 - x 6, x 2 - x 3⟫)
    (hAY : ⟪x 2 - x 1, x 5 - x 1⟫ ≤ 0) :
    False := by
  set g : ℝ := 1 + c - k with hg_def
  set K : ℝ := k * a - h * c with hK_def
  set Hval : ℝ := k * b + h * e with hH_def
  set kap : ℝ := h * (1 + e) - k * (1 - b) with hkap_def
  set al : ℝ := h * c + a * (1 - k) with hal_def
  set m1 : ℝ := g * (1 - b) - e * (a - h) with hm1_def
  set M0 : ℝ := k * al - (1 - k) * h * g with hM0_def
  set R0 : ℝ := g * kap + (k - h) * m1 with hR0_def
  set Z3 : ℝ := (k - h) * (h * g * (g + 1) * k - M0 * g) + k * (1 - k) * g * K with hZ3_def
  set X : ℝ³ := x 4 - x 1 with hX_def
  set Yv : ℝ³ := x 5 - x 1 with hYv_def
  set P : ℝ³ := x 3 - x 4 with hP_def
  set D : ℝ³ := x 2 - x 3 with hD_def
  set V : ℝ³ := g • X + e • Yv with hV_def
  set T : ℝ³ := (h * g) • P - (a - h) • V with hT_def
  have hg : 0 < g := by dsimp only [g]; linarith [H.hc, hk1]
  have hXY : ⟪X, Yv⟫ ≤ 0 :=
    xy_nonpos_of_tie N hN ha2 hb0 L H hc_eq he_eq hd hk1 ht1 hs1 hh1 hK_ge hm1 hAY
  have hD_eq : D = (k - 1) • P - V := by
    rw [hD_def, hP_def, hV_def, hX_def, hYv_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]
    dsimp only [g]; module
  have hfar_vec : (h * g) * ⟪x 2 - x 4, D⟫ =
      (h * g) * ⟪V, V⟫ - M0 * ⟪V, P⟫ - k * (1 - k) * ⟪T, P⟫ := by
    have h24 : x 2 - x 4 = (k - 1) • P - V + P := by
      have : x 2 - x 4 = D + P := by rw [hD_def, hP_def]; module
      rw [this, hD_eq]
    have h24' : x 2 - x 4 = k • P - V := by rw [h24]; module
    have hT_P : ⟪T, P⟫ = (h * g) * ⟪P, P⟫ - (a - h) * ⟪V, P⟫ := by
      rw [hT_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have h24D : ⟪x 2 - x 4, D⟫ = k * (k - 1) * ⟪P, P⟫ - (2 * k - 1) * ⟪V, P⟫ + ⟪V, V⟫ := by
      rw [h24', hD_eq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm P V]; ring
    have hM0_id : M0 = h * g * (2 * k - 1) + k * (1 - k) * (a - h) := by
      dsimp only [M0, al, g]; ring
    rw [h24D, hT_P, hM0_id]; ring
  -- Derive (x2 - x4)·D ≤ 0 from Far.row_D (by contradiction using E_id)
  have hkH : 0 < k - Hval := by
    have hid : g * (k - Hval) = k * m1 + e * (K - h) := by
      dsimp only [g, Hval, K, m1]; ring
    exact pos_of_mul_pos_right (by
      rw [hid]; exact add_pos_of_pos_of_nonneg (mul_pos H.hk hm1)
        (mul_nonneg H.he.le (sub_nonneg.2 hK_ge))) hg.le
  have h24D_le : ⟪x 2 - x 4, D⟫ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hE_id : k • (x 0 - x 5) = h • (x 2 - x 4) - (K - h) • X + (Hval - k) • Yv := by
      rw [hX_def, hYv_def, N.x0, N.x1, N.x2, N.x4, N.x5]; simp only [nfP]
      rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh,
          show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]
      dsimp only [K, Hval]; module
    have hkED : k * ⟪x 0 - x 5, D⟫ =
        h * ⟪x 2 - x 4, D⟫ - (K - h) * ⟪X, D⟫ + (Hval - k) * ⟪Yv, D⟫ := by
      rw [← real_inner_smul_left, hE_id, inner_add_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    have hED : 0 < ⟪x 0 - x 5, D⟫ :=
      pos_of_mul_pos_right (by nlinarith only [hkED, H.hh, hpos, hK_ge, hDX, hkH, hDY]) H.hk.le
    exact not_le_of_gt hpos (row_D N hN L hg hJ hk1 hDB hDC hED)
  -- (k - h) * TP + g * K * XP ≤ R0 * YP from (x2 - x0)·P ≤ 0
  have hz_ineq : (k - h) * ⟪T, P⟫ + g * K * ⟪X, P⟫ ≤ R0 * ⟪Yv, P⟫ := by
    have hgE : g • (x 0 - x 5) = T - m1 • Yv := by
      rw [hT_def, hP_def, hV_def, hX_def, hYv_def, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]
      rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh]
      dsimp only [g, m1]; module
    have hhgA : (h * g) • (x 2 - x 1) = k • T + (g * K) • X + (e * (K - h)) • Yv := by
      rw [hT_def, hP_def, hV_def, hX_def, hYv_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
      rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]
      dsimp only [g, K]; module
    have h1 : (h * g) • (x 2 - x 0) =
        (h * g) • (x 2 - x 1) - h • (g • (x 0 - x 5)) - (h * g) • Yv := by
      have h0 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 5) - (x 5 - x 1) := by module
      rw [h0, hYv_def]; module
    have hvec : (h * g) • (x 2 - x 0) =
        (k - h) • T + (g * K) • X + (h * m1 + e * (K - h) - h * g) • Yv := by
      rw [h1, hhgA, hgE]; module
    have hnn : (h * g) * ⟪x 2 - x 0, P⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos H.hh hg).le h20P
    rw [← real_inner_smul_left, hvec, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left] at hnn
    have hR0_id : -(h * m1 + e * (K - h) - h * g) = R0 := by
      dsimp only [R0, kap, m1, K, g]; ring
    linarith only [hnn, hR0_id]
  -- (x2 - x1)·X ≤ 0 gives k * XP ≤ (c - k) * XX + e * XY
  have hS_ineq : k * ⟪X, P⟫ ≤ (c - k) * ⟪X, X⟫ + e * ⟪X, Yv⟫ := by
    have hA_eq : x 2 - x 1 = k • P - (c - k) • X - e • Yv := by
      rw [hP_def, hX_def, hYv_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
      rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]; module
    have h1 : ⟪x 2 - x 1, X⟫ = k * ⟪X, P⟫ - (c - k) * ⟪X, X⟫ - e * ⟪X, Yv⟫ := by
      rw [hA_eq, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_comm P X, real_inner_comm Yv X]
    linarith only [hAX, h1]
  have hYP_ne : ⟪Yv, P⟫ ≠ 0 := hYP.ne'
  refine MoveRegion.neg_lt (xx := ⟪X, X⟫ / ⟪Yv, P⟫) (xy := ⟪X, Yv⟫ / ⟪Yv, P⟫) (yy := ⟪Yv, Yv⟫ / ⟪Yv, P⟫)
    (x := ⟪X, P⟫ / ⟪Yv, P⟫) (tt := ⟪T, P⟫ / ⟪Yv, P⟫)
    hk1 hs1 H.hh H.hk hhk H.he hg hha hZ3_def hZ3_nn hneg ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact div_nonneg real_inner_self_nonneg hYP.le
  · exact div_nonpos_of_nonpos_of_nonneg hXY hYP.le
  · have hdiv := div_le_div_of_nonneg_right hXP hYP.le
    rw [mul_div_cancel_right₀ _ hYP_ne, mul_div_assoc] at hdiv; exact hdiv
  · rw [hT_def, hV_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm X Yv] at hYT
    have hdiv := div_le_div_of_nonneg_right (by linarith only [hYT] :
      (h * g) * ⟪Yv, P⟫ ≤ (a - h) * (g * ⟪X, Yv⟫ + e * ⟪Yv, Yv⟫)) hYP.le
    rw [mul_div_cancel_right₀ _ hYP_ne] at hdiv
    have heq : (a - h) * (g * ⟪X, Yv⟫ + e * ⟪Yv, Yv⟫) / ⟪Yv, P⟫ =
        (a - h) * (g * (⟪X, Yv⟫ / ⟪Yv, P⟫) + e * (⟪Yv, Yv⟫ / ⟪Yv, P⟫)) := by ring
    linarith only [hdiv, heq]
  · have hdiv := div_le_div_of_nonneg_right hz_ineq hYP.le
    rw [mul_div_cancel_right₀ _ hYP_ne] at hdiv
    have heq : ((k - h) * ⟪T, P⟫ + g * K * ⟪X, P⟫) / ⟪Yv, P⟫ =
        (k - h) * (⟪T, P⟫ / ⟪Yv, P⟫) + g * K * (⟪X, P⟫ / ⟪Yv, P⟫) := by ring
    linarith only [hdiv, heq]
  · have hVV : ⟪V, V⟫ = g * (g * ⟪X, X⟫ + e * ⟪X, Yv⟫) + e * (g * ⟪X, Yv⟫ + e * ⟪Yv, Yv⟫) := by
      rw [hV_def, inner_add_left, inner_add_right, inner_add_right]
      simp only [real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm Yv X]; ring
    have hVP : ⟪V, P⟫ = g * ⟪X, P⟫ + e * ⟪Yv, P⟫ := by
      rw [hV_def, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hle : h * g * ⟪V, V⟫ ≤ M0 * ⟪V, P⟫ + k * (1 - k) * ⟪T, P⟫ := by
      have := mul_nonpos_of_nonneg_of_nonpos (mul_pos H.hh hg).le h24D_le
      linarith only [hfar_vec, this]
    have hdiv := div_le_div_of_nonneg_right hle hYP.le
    rw [hVV, hVP] at hdiv
    have hL_eq : h * g * (g * (g * ⟪X, X⟫ + e * ⟪X, Yv⟫) + e * (g * ⟪X, Yv⟫ + e * ⟪Yv, Yv⟫)) / ⟪Yv, P⟫ =
        h * g * (g * (g * (⟪X, X⟫ / ⟪Yv, P⟫) + e * (⟪X, Yv⟫ / ⟪Yv, P⟫)) +
          e * (g * (⟪X, Yv⟫ / ⟪Yv, P⟫) + e * (⟪Yv, Yv⟫ / ⟪Yv, P⟫))) := by ring
    have hR_eq : (M0 * (g * ⟪X, P⟫ + e * ⟪Yv, P⟫) + k * (1 - k) * ⟪T, P⟫) / ⟪Yv, P⟫ =
        M0 * (g * (⟪X, P⟫ / ⟪Yv, P⟫) + e) + k * (1 - k) * (⟪T, P⟫ / ⟪Yv, P⟫) := by
      field_simp [hYP_ne]
    linarith only [hdiv, hL_eq, hR_eq]
  · have hdiv := div_le_div_of_nonneg_right hS_ineq hYP.le
    have hL_eq : k * ⟪X, P⟫ / ⟪Yv, P⟫ = k * (⟪X, P⟫ / ⟪Yv, P⟫) := by ring
    have hR_eq : ((c - k) * ⟪X, X⟫ + e * ⟪X, Yv⟫) / ⟪Yv, P⟫ =
        (c - k) * (⟪X, X⟫ / ⟪Yv, P⟫) + e * (⟪X, Yv⟫ / ⟪Yv, P⟫) := by ring
    linarith only [hdiv, hL_eq, hR_eq]

/-- Elementary one-sided limit helper for affine functions `l ↦ c0 - l * c1`. -/
private lemma affine_nonneg_of_right {c0 c1 l0 r : ℝ} (hr : l0 < r)
    (h : ∀ l, l0 < l → l < r → 0 ≤ c0 - l * c1) : 0 ≤ c0 - l0 * c1 := by
  by_contra hlt; push Not at hlt
  set d : ℝ := l0 * c1 - c0
  have hd : 0 < d := by linarith only [hlt]
  set eps : ℝ := min ((r - l0) / 2) (d / (2 * (|c1| + 1)))
  have heps : 0 < eps := lt_min (by linarith only [hr]) (div_pos hd (by positivity))
  have hl_lt : l0 + eps < r := by
    have : eps ≤ (r - l0) / 2 := min_le_left _ _
    linarith only [hr, this]
  have h1 := h (l0 + eps) (by linarith only [heps]) hl_lt
  have h2 : -(eps * |c1|) ≤ eps * c1 := by
    have := neg_abs_le c1; nlinarith only [heps, this]
  have h3 : eps * |c1| ≤ d / 2 := by
    have he : eps ≤ d / (2 * (|c1| + 1)) := min_le_right _ _
    have hden : 0 < 2 * (|c1| + 1) := by positivity
    calc eps * |c1| ≤ d / (2 * (|c1| + 1)) * |c1| := mul_le_mul_of_nonneg_right he (abs_nonneg c1)
      _ = d * |c1| / (2 * (|c1| + 1)) := by ring
      _ ≤ d / 2 := by rw [div_le_div_iff₀ hden two_pos]; nlinarith [hd, abs_nonneg c1]
  have heq : c0 - (l0 + eps) * c1 = -d - eps * c1 := by dsimp only [d]; ring
  linarith only [h1, h2, h3, hd, heq]

private lemma affine_nonpos_of_left {c0 c1 l0 : ℝ} (hl0 : 0 < l0)
    (h : ∀ l, 0 < l → l < l0 → c0 - l * c1 ≤ 0) : c0 - l0 * c1 ≤ 0 := by
  by_contra hgt; push Not at hgt
  set d : ℝ := c0 - l0 * c1
  have hd : 0 < d := by linarith only [hgt]
  set eps : ℝ := min (l0 / 2) (d / (2 * (|c1| + 1)))
  have heps : 0 < eps := lt_min (by linarith only [hl0]) (div_pos hd (by positivity))
  have hl_pos : 0 < l0 - eps := by
    have : eps ≤ l0 / 2 := min_le_left _ _
    linarith only [hl0, this]
  have h1 := h (l0 - eps) hl_pos (by linarith only [heps])
  have h2 : -(eps * |c1|) ≤ eps * c1 := by
    have := neg_abs_le c1; nlinarith only [heps, this]
  have h3 : eps * |c1| ≤ d / 2 := by
    have he : eps ≤ d / (2 * (|c1| + 1)) := min_le_right _ _
    have hden : 0 < 2 * (|c1| + 1) := by positivity
    calc eps * |c1| ≤ d / (2 * (|c1| + 1)) * |c1| := mul_le_mul_of_nonneg_right he (abs_nonneg c1)
      _ = d * |c1| / (2 * (|c1| + 1)) := by ring
      _ ≤ d / 2 := by rw [div_le_div_iff₀ hden two_pos]; nlinarith [hd, abs_nonneg c1]
  have heq : c0 - (l0 - eps) * c1 = d + eps * c1 := by dsimp only [d]; ring
  linarith only [h1, h2, h3, hd, heq]

/-- **A182 §1 ((2), (3), (5)) + HT481e (`0 ≤ d` derived!)**: On the tie `c = s * (k + d), e = t * (k + d)`
    (no `0 ≤ d` hypothesis required — only `0 < 1 + c - k`!), assuming `⟪D, Q⟫ < 0`, `⟪C, P⟫ ≤ 0`,
    `0 < ⟪X, P⟫`, `0 < ⟪Y, P⟫`, and `⟪Y, T⟫ ≤ 0`, derives `0 ≤ d` AND returns `p0 ∈ [0, d / k]`
    plus all sign facts `(5)` needed by `tie_kge1_false`, `tie_klt1_eq10_false`, and `tie_klt1_false`. -/
theorem tie_proj_of_DQ_neg (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hc_eq : c = s * (k + d)) (he_eq : e = t * (k + d))
    (hg : 0 < 1 + c - k)
    (ht1 : t < 1) (hs1 : 1 < s) (hh1 : h ≤ 1) (hha : h < a) (hhk : h < k)
    (hq : a * (1 - k) - c * (1 - h) ≤ 0)
    (hal : 0 < h * c + a * (1 - k))
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hDQ : ⟪x 2 - x 3, QQ x h k⟫ < 0)
    (hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0)
    (hXP : 0 < ⟪x 4 - x 1, x 3 - x 4⟫)
    (hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫)
    (hYT : ⟪x 5 - x 1, (h * (1 + c - k)) • (x 3 - x 4) -
      (a - h) • ((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))⟫ ≤ 0) :
    ∃ p0 : ℝ,
      0 ≤ d ∧
      0 ≤ p0 ∧ k * p0 ≤ d ∧
      0 < ⟪x 6 - x 1, x 4 - x 1⟫ ∧
      0 < ⟪x 6 - x 1, x 5 - x 1⟫ ∧
      ⟪x 4 - x 1, x 2 - x 3⟫ < 0 ∧
      ⟪x 5 - x 1, x 2 - x 3⟫ < 0 ∧
      0 < ⟪x 4 - x 6, x 2 - x 3⟫ ∧
      0 < ⟪x 5 - x 6, x 2 - x 3⟫ ∧
      ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0 ∧
      ⟪x 2 - x 1, x 5 - x 1⟫ ≤ 0 := by
  have ha2 : N.a2 < 0 := by linarith [L.hc, H.hc]
  have hb0 : 0 < N.b0 := by linarith [L.hb, H.hb]
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) :=
    fun hlex => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj hlex)
  set g : ℝ := 1 + c - k with hg_def
  set K : ℝ := k * a - h * c with hK_def
  set Hval : ℝ := k * b + h * e with hH_def
  set Lval : ℝ := s * Hval - (1 - t) * K with hL_def
  set Nval : ℝ := t * K + (s - 1) * Hval with hN_def
  set S : ℝ := s + t - 1 with hS_def
  set X : ℝ³ := x 4 - x 1 with hX_def
  set Yv : ℝ³ := x 5 - x 1 with hYv_def
  set U : ℝ³ := x 3 - x 6 with hU_def
  set B : ℝ³ := x 4 - x 6 with hB_def
  set C : ℝ³ := x 5 - x 6 with hC_def
  set P : ℝ³ := x 3 - x 4 with hP_def
  set A : ℝ³ := x 2 - x 1 with hA_def
  set D : ℝ³ := x 2 - x 3 with hD_def
  set R : ℝ³ := x 6 - x 1 with hR_def
  have hK : 0 < K := H.x0F4
  have hH : 0 < Hval := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hNpos : 0 < Nval := add_pos (mul_pos H.ht hK) (mul_pos (sub_pos.2 hs1) hH)
  have hS : 0 < S := by dsimp only [S]; linarith only [hs1, H.ht]
  have hQ_eq : S • QQ x h k = Nval • C - Lval • B := by
    rw [hC_def, hB_def, hS_def, hN_def, hL_def, hK_def, hH_def]
    unfold QQ
    rw [N.x0, N.x1, N.x2, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh,
        show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk,
        ← L.hs, ← L.ht]; module
  have hSQ : S * ⟪D, QQ x h k⟫ = Nval * ⟪D, C⟫ - Lval * ⟪D, B⟫ := by
    rw [← real_inner_smul_right, hQ_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have h2C : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
    refine pos_of_mul_pos_right (a := a) ?_ H.ha.le
    have i1 := mul_nonneg H.x0F8.le (neg_nonneg.2 hq)
    have i2 := mul_nonneg H.hs.le (mul_nonneg (sub_nonneg.2 hh1) H.x5F2.le)
    rcases hh1.lt_or_eq with h' | h'
    · linarith [mul_pos H.hs (mul_pos (sub_pos.2 h') H.x5F2)]
    · have j : a * (1 - k) - c * (1 - h) < 0 := by
        rw [h']; linarith [mul_pos H.ha (show 0 < k - 1 by linarith)]
      linarith [mul_pos H.x0F8 (neg_pos.2 j)]
  have h2E : 0 < Nval * (s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) -
      Lval * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) := by
    have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
    have hid : Nval * (s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) -
        Lval * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) =
        S * (k - h) * (a * e + b * c) := by
      dsimp only [Nval, Lval, S, K, Hval]; ring
    rw [hid]
    exact mul_pos (mul_pos hS (sub_pos.2 hhk)) hM
  obtain ⟨hAC_nn, hDC_nn⟩ := rowsC N hN ha2 hb0 L H ht1 hg hL h2C
  have hDB_pos : 0 < ⟪D, B⟫ := by
    have : Nval * ⟪D, C⟫ < Lval * ⟪D, B⟫ := by
      linarith only [hSQ, mul_neg_of_pos_of_neg hS hDQ]
    exact pos_of_mul_pos_right (by linarith only [this, mul_nonneg hNpos.le hDC_nn]) hL.le
  set l0 : ℝ := ⟪D, C⟫ / ⟪D, B⟫ with hl0_def
  have hl0_nn : 0 ≤ l0 := div_nonneg hDC_nn hDB_pos.le
  have hl0_lt : l0 < Lval / Nval := by
    rw [hl0_def, div_lt_div_iff₀ hDB_pos hNpos]
    linarith only [hSQ, mul_neg_of_pos_of_neg hS hDQ]
  have hW_inner : ∀ (v : ℝ³) (l : ℝ), ⟪v, WW x l⟫ = ⟪v, C⟫ - l * ⟪v, B⟫ := by
    intro v l; unfold WW; rw [inner_sub_right, real_inner_smul_right, ← hC_def, ← hB_def]
  have hmov_all : ∀ l : ℝ, 0 < l → l * Nval < Lval →
      (0 < ⟪D, WW x l⟫ → ⟪U, WW x l⟫ ≤ 0 ∧ 0 ≤ ⟪A, WW x l⟫) ∧
      (⟪D, WW x l⟫ < 0 → 0 ≤ ⟪U, WW x l⟫ ∧ ⟪A, WW x l⟫ ≤ 0) := by
    intro l hl hl1
    have hρ : 0 < s - l * (s - 1) := by
      refine pos_of_mul_pos_right (a := Hval) ?_ hH.le
      have h1 : Hval * (s - l * (s - 1)) = s * Hval - l * (s - 1) * Hval := by ring
      have h2 : l * (t * K + (s - 1) * Hval) < s * Hval - (1 - t) * K := hl1
      have h3 : 0 < (l * t + (1 - t)) * K :=
        mul_pos (add_pos (mul_pos hl H.ht) (sub_pos.2 ht1)) hK
      linarith only [h1, h2, h3]
    have h2l : 0 < (s - l * (s - 1)) * (b * (1 - k) + e * (1 - h)) -
        (1 - t + l * t) * (a * (1 - k) - c * (1 - h)) := by
      refine pos_of_mul_pos_right (a := Lval) ?_ hL.le
      have haff : Lval * ((s - l * (s - 1)) * (b * (1 - k) + e * (1 - h)) -
            (1 - t + l * t) * (a * (1 - k) - c * (1 - h))) =
          (Lval - l * Nval) * (s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) +
          l * (Nval * (s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) -
            Lval * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))) := by ring
      rw [haff]
      exact add_pos (mul_pos (sub_pos.2 hl1) h2C) (mul_pos hl h2E)
    exact moving N hn hOB L H hNpos ht1 hg hhk hl hl1 h2l
  have hD_sign : ∀ l : ℝ, ⟪D, WW x l⟫ = (l0 - l) * ⟪D, B⟫ := by
    intro l; rw [hW_inner, hl0_def, sub_mul, div_mul_cancel₀ _ hDB_pos.ne']
  -- Right limit at l0 gives 0 ≤ UW0 and AW0 ≤ 0
  have hUW0_ge : 0 ≤ ⟪U, WW x l0⟫ := by
    rw [hW_inner]
    refine affine_nonneg_of_right hl0_lt fun l hl_gt hl_lt => ?_
    have hl_pos : 0 < l := lt_of_le_of_lt hl0_nn hl_gt
    have hl1 : l * Nval < Lval := (lt_div_iff₀ hNpos).1 hl_lt
    have hDn : ⟪D, WW x l⟫ < 0 := by rw [hD_sign]; exact mul_neg_of_neg_of_pos (by linarith) hDB_pos
    have hU := (hmov_all l hl_pos hl1).2 hDn |>.1
    rwa [hW_inner] at hU
  have hAW0_le : ⟪A, WW x l0⟫ ≤ 0 := by
    have : 0 ≤ -⟪A, C⟫ - l0 * (-⟪A, B⟫) := by
      refine affine_nonneg_of_right hl0_lt fun l hl_gt hl_lt => ?_
      have hl_pos : 0 < l := lt_of_le_of_lt hl0_nn hl_gt
      have hl1 : l * Nval < Lval := (lt_div_iff₀ hNpos).1 hl_lt
      have hDn : ⟪D, WW x l⟫ < 0 := by rw [hD_sign]; exact mul_neg_of_neg_of_pos (by linarith) hDB_pos
      have hA := (hmov_all l hl_pos hl1).2 hDn |>.2
      rw [hW_inner] at hA; linarith only [hA]
    rw [hW_inner]; linarith only [this]
  -- Left limit (or l0 = 0) gives UW0 ≤ 0 and 0 ≤ AW0
  have hUW0_le : ⟪U, WW x l0⟫ ≤ 0 := by
    rcases hl0_nn.eq_or_lt with h0 | hpos
    · rw [← h0, hW_inner]; simp only [zero_mul, sub_zero]; exact hOB.2.1
    · rw [hW_inner]
      refine affine_nonpos_of_left hpos fun l hl_p hl_lt => ?_
      have hl1 : l * Nval < Lval := (lt_div_iff₀ hNpos).1 (lt_trans hl_lt hl0_lt)
      have hDp : 0 < ⟪D, WW x l⟫ := by rw [hD_sign]; exact mul_pos (by linarith) hDB_pos
      have hU := (hmov_all l hl_p hl1).1 hDp |>.1
      rwa [hW_inner] at hU
  have hAW0_ge : 0 ≤ ⟪A, WW x l0⟫ := by
    rcases hl0_nn.eq_or_lt with h0 | hpos
    · rw [← h0, hW_inner]; simp only [zero_mul, sub_zero]; exact hAC_nn
    · have : (-⟪A, C⟫) - l0 * (-⟪A, B⟫) ≤ 0 := by
        refine affine_nonpos_of_left hpos fun l hl_p hl_lt => ?_
        have hl1 : l * Nval < Lval := (lt_div_iff₀ hNpos).1 (lt_trans hl_lt hl0_lt)
        have hDp : 0 < ⟪D, WW x l⟫ := by rw [hD_sign]; exact mul_pos (by linarith) hDB_pos
        have hA := (hmov_all l hl_p hl1).1 hDp |>.2
        rw [hW_inner] at hA; linarith only [hA]
      rw [hW_inner]; linarith only [this]
  have hUW0 : ⟪U, WW x l0⟫ = 0 := le_antisymm hUW0_le hUW0_ge
  have hAW0 : ⟪A, WW x l0⟫ = 0 := le_antisymm hAW0_le hAW0_ge
  have hDW0 : ⟪D, WW x l0⟫ = 0 := by rw [hD_sign]; ring
  have hRW0 : ⟪R, WW x l0⟫ = 0 := by
    have : R = A - D - U := by rw [hR_def, hA_def, hD_def, hU_def]; module
    rw [this, inner_sub_left, inner_sub_left, hAW0, hDW0, hUW0]; ring
  -- 2x2 basis of span(X, Y) using R and W0 = WW x l0
  have hR_eq : R = s • X + t • Yv := by
    rw [hR_def, hX_def, hYv_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
  have hA_tie : A = k • U - d • R := by
    rw [hA_def, hU_def, hR_def, N.x1, N.x2, N.x3, N.x6]; simp only [nfP]
    rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk,
        ← L.hs, ← L.ht, hc_eq, he_eq]; module
  have hD_tie : D = (k - 1) • U - (1 + d) • R := by
    rw [hD_def, hU_def, hR_def, N.x1, N.x2, N.x3, N.x6]; simp only [nfP]
    rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk,
        ← L.hs, ← L.ht, hc_eq, he_eq]; module
  have hR_ne : R ≠ 0 := sub_ne_zero.2 (N.inj.ne (by decide))
  have hRR : 0 < ⟪R, R⟫ := real_inner_self_pos.2 hR_ne
  set p0 : ℝ := ⟪U, R⟫ / ⟪R, R⟫ with hp0_def
  set ρ0 : ℝ := s - l0 * (s - 1) with hρ0_def
  set σ0 : ℝ := 1 - t + l0 * t with hσ0_def
  set det : ℝ := s + l0 * t with hdet_def
  have hdet : 0 < det := add_pos_of_pos_of_nonneg H.hs (mul_nonneg hl0_nn H.ht.le)
  have hW0_eq : WW x l0 = (-ρ0) • X + σ0 • Yv := by
    rw [WW_eq N L l0, hX_def, hYv_def, hρ0_def, hσ0_def]; module
  have hdetX : det • X = σ0 • R - t • WW x l0 := by
    rw [hR_eq, hW0_eq, hdet_def, hρ0_def, hσ0_def]; module
  have hdetY : det • Yv = ρ0 • R + s • WW x l0 := by
    rw [hR_eq, hW0_eq, hdet_def, hρ0_def, hσ0_def]; module
  have hUX : ⟪U, X⟫ = p0 * ⟪R, X⟫ := by
    have h1 : det * ⟪U, X⟫ = σ0 * ⟪U, R⟫ := by
      rw [← real_inner_smul_right, hdetX, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, hUW0]; ring
    have h2 : det * ⟪R, X⟫ = σ0 * ⟪R, R⟫ := by
      rw [← real_inner_smul_right, hdetX, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, hRW0]; ring
    apply mul_left_cancel₀ (mul_pos hdet hRR).ne'
    calc det * ⟪R, R⟫ * ⟪U, X⟫ = ⟪R, R⟫ * (det * ⟪U, X⟫) := by ring
      _ = σ0 * ⟪R, R⟫ * ⟪U, R⟫ := by rw [h1]; ring
      _ = det * ⟪R, X⟫ * ⟪U, R⟫ := by rw [h2]
      _ = det * ⟪R, R⟫ * (p0 * ⟪R, X⟫) := by rw [hp0_def]; field_simp [hRR.ne']
  have hUY : ⟪U, Yv⟫ = p0 * ⟪R, Yv⟫ := by
    have h1 : det * ⟪U, Yv⟫ = ρ0 * ⟪U, R⟫ := by
      rw [← real_inner_smul_right, hdetY, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hUW0]; ring
    have h2 : det * ⟪R, Yv⟫ = ρ0 * ⟪R, R⟫ := by
      rw [← real_inner_smul_right, hdetY, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hRW0]; ring
    apply mul_left_cancel₀ (mul_pos hdet hRR).ne'
    calc det * ⟪R, R⟫ * ⟪U, Yv⟫ = ⟪R, R⟫ * (det * ⟪U, Yv⟫) := by ring
      _ = ρ0 * ⟪R, R⟫ * ⟪U, R⟫ := by rw [h1]; ring
      _ = det * ⟪R, Yv⟫ * ⟪U, R⟫ := by rw [h2]
      _ = det * ⟪R, R⟫ * (p0 * ⟪R, Yv⟫) := by rw [hp0_def]; field_simp [hRR.ne']
  have hSR_eq : S • R = (-s) • B + (-t) • C := by
    rw [hS_def, hR_def, hB_def, hC_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, ← L.ht]; module
  have hp0_nn : 0 ≤ p0 := by
    have hSUR : 0 ≤ S * ⟪U, R⟫ := by
      rw [← real_inner_smul_right, hSR_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith [H.hs] : -s ≤ 0) hOB.1,
                mul_nonneg_of_nonpos_of_nonpos (by linarith [H.ht] : -t ≤ 0) hOB.2.1]
    exact div_nonneg (nonneg_of_mul_nonneg_right hSUR hS) hRR.le
  have hB_eq : B = (1 - s) • X - t • Yv := by
    rw [hB_def, hX_def, hYv_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
  have hC_eq : C = (-s) • X + (1 - t) • Yv := by
    rw [hC_def, hX_def, hYv_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
  have hUB_proj : ⟪U, B⟫ = p0 * ⟪R, B⟫ := by
    rw [hB_eq, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, hUX, hUY]; ring
  have hUC_proj : ⟪U, C⟫ = p0 * ⟪R, C⟫ := by
    rw [hC_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, hUX, hUY]; ring
  -- HT481e: derive ⟪R, B⟫ < 0, k * p0 ≤ d, and 0 ≤ d directly from W(l0) and midpoint l1 > l0!
  have hRB_neg : ⟪R, B⟫ < 0 := by
    have h1 : S * ⟪R, R⟫ = -s * ⟪R, B⟫ - t * ⟪R, C⟫ := by
      rw [← real_inner_smul_right, hSR_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have h2 : ⟪R, C⟫ = l0 * ⟪R, B⟫ := by
      have := hRW0; rw [hW_inner] at this; linarith only [this]
    have h3 : det * (-⟪R, B⟫) = S * ⟪R, R⟫ := by rw [h1, h2, hdet_def]; ring
    exact neg_of_mul_neg_right (by linarith only [h3, mul_pos hS hRR]) hdet.le
  have hkp0_le : k * p0 ≤ d := by
    set l1 : ℝ := (l0 + Lval / Nval) / 2 with hl1_def
    have hl1_gt : l0 < l1 := by dsimp only [l1]; linarith only [hl0_lt]
    have hl1_lt : l1 < Lval / Nval := by dsimp only [l1]; linarith only [hl0_lt]
    have hl1_pos : 0 < l1 := lt_of_le_of_lt hl0_nn hl1_gt
    have hl1_mul : l1 * Nval < Lval := (lt_div_iff₀ hNpos).1 hl1_lt
    have hD1 : ⟪D, WW x l1⟫ < 0 := by rw [hD_sign]; exact mul_neg_of_neg_of_pos (by linarith) hDB_pos
    have hA1 : ⟪A, WW x l1⟫ ≤ 0 := (hmov_all l1 hl1_pos hl1_mul).2 hD1 |>.2
    have hR1 : 0 < ⟪R, WW x l1⟫ := by
      have h0 : ⟪R, C⟫ = l0 * ⟪R, B⟫ := by
        have := hRW0; rw [hW_inner] at this; linarith only [this]
      rw [hW_inner, h0]
      nlinarith only [hl1_gt, hRB_neg]
    have hU1 : ⟪U, WW x l1⟫ = p0 * ⟪R, WW x l1⟫ := by
      rw [hW_inner, hW_inner, hUC_proj, hUB_proj]; ring
    have hA1_eq : ⟪A, WW x l1⟫ = (k * p0 - d) * ⟪R, WW x l1⟫ := by
      rw [hA_tie, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hU1]; ring
    nlinarith only [hA1, hA1_eq, hR1]
  have hd : 0 ≤ d := le_trans (mul_nonneg H.hk.le hp0_nn) hkp0_le
  -- Sign facts (5)
  have hRX_pos : 0 < ⟪R, X⟫ := by
    have hXP_eq : ⟪X, P⟫ = (1 + p0) * ⟪R, X⟫ - ⟪X, X⟫ := by
      have : P = U + R - X := by rw [hP_def, hU_def, hR_def, hX_def]; module
      rw [this, inner_sub_right, inner_add_right, real_inner_comm U X, hUX, real_inner_comm R X]; ring
    have : 0 < (1 + p0) * ⟪R, X⟫ := by linarith only [hXP, hXP_eq, real_inner_self_nonneg (x := X)]
    exact pos_of_mul_pos_right this (by linarith only [hp0_nn])
  set lam : ℝ := 1 + p0 + (d - k * p0) with hlam_def
  have hlam : 0 < lam := by dsimp only [lam]; linarith only [hp0_nn, hkp0_le]
  have hDY_eq : ⟪Yv, D⟫ = -(lam * ⟪R, Yv⟫) := by
    rw [hD_tie, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm U Yv, hUY, real_inner_comm R Yv]; dsimp only [lam]; ring
  have hRY_pos : 0 < ⟪R, Yv⟫ := by
    have hT_eq : (h * g) • P - (a - h) • (g • X + e • Yv) =
        (h * c + a * (1 - k)) • P + (a - h) • D := by
      rw [hD_def, hP_def, hX_def, hYv_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
      rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]
      dsimp only [g]; module
    rw [hT_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hYT
    have hYD_neg : ⟪Yv, D⟫ < 0 := by
      nlinarith only [hYT, hal, hYP, hha]
    rw [hDY_eq] at hYD_neg
    exact pos_of_mul_pos_right (by linarith only [hYD_neg]) hlam.le
  have hRC_neg : ⟪R, C⟫ < 0 := by
    have hRC_le : ⟪R, C⟫ ≤ 0 := by
      have h2 : ⟪R, C⟫ = l0 * ⟪R, B⟫ := by
        have := hRW0; rw [hW_inner] at this; linarith only [this]
      rw [h2]; exact mul_nonpos_of_nonneg_of_nonpos hl0_nn hRB_neg.le
    rcases hRC_le.lt_or_eq with hlt | h0
    · exact hlt
    · exfalso
      have hUC0 : ⟪U, C⟫ = 0 := by rw [hUC_proj, h0, mul_zero]
      have hBC0 : ⟪B, C⟫ = 0 := by
        have h1 : ⟪C, P⟫ = ⟪U, C⟫ - ⟪B, C⟫ := by
          rw [hP_def, show x 3 - x 4 = U - B by rw [hU_def, hB_def]; module,
            inner_sub_right, real_inner_comm C U, real_inner_comm C B]
        linarith only [hCP, h1, hUC0, hOB.2.2]
      have hSRC : S * ⟪R, C⟫ = -s * ⟪B, C⟫ - t * ⟪C, C⟫ := by
        rw [← real_inner_smul_left, hSR_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        ring
      have hC_ne : C ≠ 0 := sub_ne_zero.2 (N.inj.ne (by decide))
      rw [h0, hBC0] at hSRC
      linarith only [hSRC, mul_pos H.ht (real_inner_self_pos.2 hC_ne)]
  have hδ : 0 ≤ d - k * p0 := by linarith only [hkp0_le]
  refine ⟨p0, hd, hp0_nn, hkp0_le, hRX_pos, hRY_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [real_inner_comm, hD_tie, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hUX]
    dsimp only [lam] at hlam ⊢; nlinarith only [hlam, hRX_pos]
  · rw [hDY_eq]; exact neg_neg_of_pos (mul_pos hlam hRY_pos)
  · rw [real_inner_comm, hD_tie, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hUB_proj]
    dsimp only [lam] at hlam ⊢; nlinarith only [hlam, hRB_neg]
  · rw [real_inner_comm, hD_tie, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hUC_proj]
    dsimp only [lam] at hlam ⊢; nlinarith only [hlam, hRC_neg]
  · rw [hA_tie, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hUX]
    nlinarith only [hδ, hRX_pos]
  · rw [hA_tie, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hUY]
    nlinarith only [hδ, hRY_pos]

/-- **A182 §3 (combined endgame for `DQ < 0` on the tie `t * c = s * e`)**:
    Given the hypotheses of `exchange_of_tie` + `tie_proj_of_DQ_neg` and `⟪x 2 - x 3, Q⟫ < 0`,
    any of the three branches:
    * `1 ≤ k ∧ L ≤ s * k` (covers all `m1 ≥ 0`),
    * `k < 1 ∧ 0 < m1 ∧ (1 - k) * (c - k) * L < (k - h) * c * (1 - t)` (`A182 (10)`),
    * `k < 1 ∧ 0 < m1 ∧ 0 ≤ Z3 ∧ MoveLt.neg`
    yields `False`. Wire directly after `MoveRegion.belowM` (with `hne` removed). -/
theorem tie_endgame_union_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hc_eq : c = s * (k + d)) (he_eq : e = t * (k + d))
    (hg : 0 < 1 + c - k)
    (ht1 : t < 1) (hs1 : 1 < s) (hh1 : h ≤ 1) (hha : h < a) (hhk : h < k)
    (hHM : k * b + h * e < a * e + b * c)
    (hq : a * (1 - k) - c * (1 - h) ≤ 0)
    (hJ : a * (k - 1) - h * c < 0)
    (hK_ge : h ≤ k * a - h * c)
    (hal : 0 < h * c + a * (1 - k))
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hord : (1 - t) * (k * a - h * c) < s * (h * (1 + e) - k * (1 - b)))
    (hQP : 0 < ⟪QQ x h k, x 3 - x 4⟫)
    (hYT : ⟪x 5 - x 1, (h * (1 + c - k)) • (x 3 - x 4) -
      (a - h) • ((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1))⟫ ≤ 0)
    (hDQ : ⟪x 2 - x 3, QQ x h k⟫ < 0)
    (hunion :
      (1 ≤ k ∧ s * (k * b + h * e) - (1 - t) * (k * a - h * c) ≤ s * k) ∨
      (k < 1 ∧ 0 < (1 + c - k) * (1 - b) - e * (a - h) ∧
        (1 - k) * (c - k) * (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) <
          (k - h) * c * (1 - t)) ∨
      (k < 1 ∧ 0 < (1 + c - k) * (1 - b) - e * (a - h) ∧
        0 ≤ (k - h) * (h * (1 + c - k) * (1 + c - k + 1) * k -
            (k * (h * c + a * (1 - k)) - (1 - k) * h * (1 + c - k)) * (1 + c - k)) +
          k * (1 - k) * (1 + c - k) * (k * a - h * c) ∧
        (a - h) * s * ((k - h) * (k * (h * c + a * (1 - k)) - (1 - k) * h * (1 + c - k)) * e +
            k * (1 - k) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) +
              (k - h) * ((1 + c - k) * (1 - b) - e * (a - h)))) <
          (a - h) * ((k - h) * (h * (1 + c - k) * (1 + c - k + 1) * k -
              (k * (h * c + a * (1 - k)) - (1 - k) * h * (1 + c - k)) * (1 + c - k)) +
            k * (1 - k) * (1 + c - k) * (k * a - h * c)) * (1 - t) +
          s * (k - h) * (h * (1 + c - k)) ^ 2 * e)) :
    False := by
  have ha2 : N.a2 < 0 := by linarith [L.hc, H.hc]
  have hb0 : 0 < N.b0 := by linarith [L.hb, H.hb]
  obtain ⟨hCP, hXP_ge, hYP, hAP⟩ := exchange_of_tie N hN hOB L H hhk hs1 hha hHM hord hQP
  have hXP : 0 < ⟪x 4 - x 1, x 3 - x 4⟫ :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (sub_pos.2 ht1) hYP) hXP_ge) H.hs.le
  obtain ⟨_, hd, _, _, _, _, hDX, hDY, hDB, hDC, hAX, hAY⟩ :=
    tie_proj_of_DQ_neg N hN hOB L H hc_eq he_eq hg ht1 hs1 hh1 hha hhk hq hal hL hDQ hCP hXP hYP hYT
  have hBP : ⟪x 4 - x 6, x 3 - x 4⟫ < 0 := by
    have hB_ne : x 4 - x 6 ≠ 0 := sub_ne_zero.2 (N.inj.ne (by decide))
    have : ⟪x 4 - x 6, x 3 - x 4⟫ = ⟪x 3 - x 6, x 4 - x 6⟫ - ⟪x 4 - x 6, x 4 - x 6⟫ := by
      rw [show x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) by module, inner_sub_right,
        real_inner_comm (x 4 - x 6) (x 3 - x 6)]
    linarith [hOB.1, real_inner_self_pos.2 hB_ne]
  have h20P : ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0 := by
    have h01 : k • (x 0 - x 1) = h • (x 2 - x 1) + QQ x h k := by unfold QQ; module
    have h1 : k * ⟪x 0 - x 1, x 3 - x 4⟫ = h * ⟪x 2 - x 1, x 3 - x 4⟫ + ⟪QQ x h k, x 3 - x 4⟫ := by
      rw [← real_inner_smul_left, h01, inner_add_left, real_inner_smul_left]
    -- Re-derive directly from exchange2? Better: reuse hAP? No, use hex directly!
    have hex := exchange2 N hN hOB
      (by rw [← L.hh, show -N.a0 = a by linarith [L.ha]]; exact hha)
      (by rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh,
              show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]
          linarith only [hHM])
    rcases hex with ⟨hC_nn, h05_np, h02_np⟩ | ⟨_, h20_np, _⟩
    · exfalso
      have hCP_eq : ⟪x 5 - x 6, x 3 - x 4⟫ = -s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * ⟪x 5 - x 1, x 3 - x 4⟫ := by
        have : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
          rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
        rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hXP_eq_id : (k - h) • (x 0 - x 5) + h • (x 0 - x 2) =
          -(k * a - h * c) • (x 4 - x 1) + (h * (1 + e) - k * (1 - b)) • (x 5 - x 1) := by
        rw [N.x0, N.x1, N.x2, N.x4, N.x5]; simp only [nfP]
        rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh,
            show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]; module
      have h1' : ⟪(k - h) • (x 0 - x 5) + h • (x 0 - x 2), x 3 - x 4⟫ ≤ 0 := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hhk).le h05_np)
          (mul_nonpos_of_nonneg_of_nonpos H.hh.le h02_np)
      rw [hXP_eq_id, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1'
      have hsXP : s * ⟪x 4 - x 1, x 3 - x 4⟫ ≤ (1 - t) * ⟪x 5 - x 1, x 3 - x 4⟫ := by linarith only [hCP_eq, hC_nn]
      have ha1 := mul_le_mul_of_nonneg_left (by linarith only [h1'] :
        (h * (1 + e) - k * (1 - b)) * ⟪x 5 - x 1, x 3 - x 4⟫ ≤ (k * a - h * c) * ⟪x 4 - x 1, x 3 - x 4⟫) H.hs.le
      have ha2 := mul_le_mul_of_nonneg_left hsXP H.x0F4.le
      have ha3 := mul_lt_mul_of_pos_right hord hYP
      linarith only [ha1, ha2, ha3]
    · exact h20_np
  rcases hunion with ⟨hk1, hL_le⟩ | ⟨hk1, hm1, heq10⟩ | ⟨hk1, hm1, hZ3, hneg⟩
  · have hF_eq : -((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1)) =
        (x 2 - x 3) - (k - 1) • (x 3 - x 4) := by
      rw [N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
      rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]; module
    refine tie_kge1_false N hN L H hc_eq hd hk1 ht1 hs1 hh1 hK_ge hL_le ?_ ?_ ?_ ?_ ?_
    · rw [hF_eq, inner_sub_right, real_inner_smul_right]; nlinarith only [hDX, hk1, hXP]
    · rw [hF_eq, inner_sub_right, real_inner_smul_right]; nlinarith only [hDY, hk1, hYP]
    · rw [hF_eq, inner_sub_right, real_inner_smul_right]; nlinarith only [hDB, hk1, hBP]
    · rw [hF_eq, inner_sub_right, real_inner_smul_right]; nlinarith only [hDC, hk1, hCP]
    · rw [inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith [mul_nonpos_of_nonneg_of_nonpos hg.le hAX, mul_nonpos_of_nonneg_of_nonpos H.he.le hAY]
  · have hAP_s : (k - h) * ⟪x 2 - x 1, x 3 - x 4⟫ ≤
        (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) * ⟪x 5 - x 1, x 3 - x 4⟫ / s := by
      have hQ_eq : QQ x h k = -(k * a - h * c) • (x 4 - x 1) + (k * b + h * e) • (x 5 - x 1) := by
        unfold QQ; rw [N.x0, N.x1, N.x2, N.x4, N.x5]; simp only [nfP]
        rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh,
            show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]; module
      have hQP_le : s * ⟪QQ x h k, x 3 - x 4⟫ ≤
          (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) * ⟪x 5 - x 1, x 3 - x 4⟫ := by
        have h1 : ⟪QQ x h k, x 3 - x 4⟫ = -(k * a - h * c) * ⟪x 4 - x 1, x 3 - x 4⟫ +
            (k * b + h * e) * ⟪x 5 - x 1, x 3 - x 4⟫ := by
          rw [hQ_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have h2 := mul_le_mul_of_nonneg_left hXP_ge H.x0F4.le
        have h3 := congrArg (s * ·) h1
        linarith only [h2, h3]
      rw [le_div_iff₀ H.hs]
      have hmul := mul_le_mul_of_nonneg_left hAP H.hs.le
      nlinarith only [hmul, hQP_le]
    exact tie_klt1_eq10_false N hN ha2 hb0 L H hc_eq he_eq hd hk1 ht1 hs1 hh1 hhk hJ hK_ge hm1
      heq10 hXP_ge hYP hAP_s hAX hAY hDX hDY hDB hDC
  · exact tie_klt1_false N hN ha2 hb0 L H hc_eq he_eq hd hk1 ht1 hs1 hh1 hhk hha hJ hK_ge hm1
      hZ3 hneg hXP_ge hYP hYT h20P hAX hDX hDY hDB hDC hAY

end geom

section region
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- **Move on the tie `t c = s e`** (Astra A182): the fields of `RegionMove` without its guard `t c ≠ s e`, on the tie, with
and `h ≤ K` (`d ≥ 0` in `c = s (k + d)` comes out of the argument, HT481e). -/
structure RegionMoveTie (a b h c e k s t : ℝ) : Prop extends MoveRegion.RegionMove0 a b h c e k s t where
  htie : t * c = s * e
  hKh : h ≤ k * a - h * c

/-- **No Nopert in `RegionMoveTie`**: `MoveRegion.belowM` gives `DQ < 0`; then `tie_endgame_union_false`. -/
theorem moveTie_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionMoveTie a b h c e k s t) : False := by
  have G := R.toGuardT
  have hDQ := MoveRegion.belowM N hN hOB ha2 hb0 L H R.toRegionMove0
  obtain ⟨-, hYT, h34⟩ := rowsT' N hN ha2 hb0 L H G (by linarith [R.hm])
  have hQP := qP_pos N hN hOB L H G R.hL h34
  have hs0 : 0 < s := by linarith [G.hs]
  have hc_eq : c = s * (k + (c / s - k)) := by field_simp; ring
  have he_eq : e = t * (k + (c / s - k)) := by
    have := R.htie
    field_simp
    linarith
  refine tie_endgame_union_false N hN hOB L H hc_eq he_eq G.hg G.ht1 G.hs R.h1 G.hah G.hhk G.hHM R.hq (by linarith [G.hal]) R.hKh
    G.hal R.hL R.hor hQP (by
      have e : (h * (1 + c - k)) • (x 3 - x 4) - (a - h) • ((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1)) = TT x a h c e k := by
        simp only [TT]; module
      rw [e]; exact hYT) hDQ ?_
  rcases R.hE with E | E
  · left
    refine ⟨E.hk, ?_⟩
    have id : (1 + c - k) * (k - (k * b + h * e)) = k * ((1 + c - k) * (1 - b) - e * (a - h)) + e * (k * a - h * c - h) := by ring
    have h1 : 0 ≤ (1 + c - k) * (k - (k * b + h * e)) := by
      rw [id]; exact add_nonneg (mul_pos H.hk R.hm).le (mul_nonneg H.he.le (by linarith [R.hKh]))
    have h2 : k * b + h * e ≤ k := by
      by_contra hc; push Not at hc; nlinarith [G.hg]
    nlinarith [G.ht1, R.hKh, H.hh, G.hs]
  · exact Or.inr (Or.inr ⟨E.hk, R.hm, E.z3, E.neg⟩)

end region

section wall
open Finset
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2 Minimality.H29.PlanarEC Minimality.H29.SlideReduce Minimality.H29.PlanarS
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.SlideReduce Minimality.H29.PlanarS Minimality.H29.Consolidate Minimality.H29.WallH4U
variable {x : Fin 7 → ℝ³}

/-- `RegionMoveTie` in the letters of the normal form. -/
def RegionMoveTieN (N : NF29 x) : Prop := RegionMoveTie (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

/-- The open statement `WallH4U.StageGOpen29Q54` with one more hypothesis, the shape is not in `RegionMoveTieN`. -/
def StageGOpen29Q55 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → Coverage2.WallK2N N → PlanarEC.WallECN N → SlideReduce.WallSPN N → PlanarS.WallSZN N → WallE01.WallE01N N → TieD1.WallD1N N → OrdStrict.WallOrdSN N → Tie356.WallH4SN N → WallUSN N → WallFarSN N → WallK2SN N → WallECSN N → WallSPSN N → Consolidate.WallSZSN N → WallH4UN N → WallH4U.WallUUN N → ¬ RegionMoveTieN N → False

theorem stageGOpen29Q54_of_Q55 (hQ : StageGOpen29Q55) : WallH4U.StageGOpen29Q54 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1 hWOS hWH4S hCU hCF hCK2 hCEC hCSP hCSZ hH4U hUU
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1 hWOS hWH4S hCU hCF hCK2 hCEC hCSP hCSZ hH4U hUU
    (fun R => moveTie_false N hI hD.hOB hD.ha2 hD.hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N hD.ha2 hD.hb0) R)

end wall

end Minimality.H29.MoveTie
