module

public import Minimality.Type29Arc6
public import Minimality.Type29CoreRows
public import Minimality.Type29WallA185

/-!
# Type 29: Quadrilateral row `R* * D0 ≤ L0` (`WallQuadRowN`, Astra `A198` §1b `(3)`, `HT505a` step 1)

At the `035 / 234` boundary view `YDG` of the `1435` quadrilateral cone (`Type29Arc6.rows_DG`),
with `F = (s - 1) X + E Y`, `P = Z - X`, `g = 1 + c - k`, `ε = 1 / (s - 1)`, `u = g * ε`,
`E = e / u`, `f = e / g`, `r = ε * (a - h)`, `R = r / h`, `δ = 1 - b - r * E`, `τ = δ / h`:

  `R* = (R * (1 + f) + ε * τ) / (1 + f - τ)`   (`(4)`)

Whenever `τ < 1 + f` (automatic on `1 ≤ k` from `WallOrdSN` and `h ≤ 1`), we have:

  `R* * ⟪F, P⟫ ≤ ⟪P, P⟫`   (`(3)`)

Reusable on both `k < 1` and `1 ≤ k`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallQuadRow

def g_of (c k : ℝ) : ℝ := 1 + c - k
noncomputable def eps_of (s : ℝ) : ℝ := 1 / (s - 1)
noncomputable def u_of (c k s : ℝ) : ℝ := g_of c k * eps_of s
noncomputable def r_of (a h s : ℝ) : ℝ := (a - h) * eps_of s
noncomputable def R_of (a h s : ℝ) : ℝ := r_of a h s / h
noncomputable def E_of (c e k s : ℝ) : ℝ := e / u_of c k s
noncomputable def f_of (c e k : ℝ) : ℝ := e / g_of c k
noncomputable def del_of (a b h c e k : ℝ) : ℝ := 1 - b - (a - h) * e / g_of c k
noncomputable def tau_of (a b h c e k : ℝ) : ℝ := del_of a b h c e k / h
noncomputable def Rstar_of (a b h c e k s : ℝ) : ℝ :=
  (R_of a h s * (1 + f_of c e k) + eps_of s * tau_of a b h c e k) /
    (1 + f_of c e k - tau_of a b h c e k)

/-- The `N`-level quadrilateral row `(3)` (`HT505a` step 1). -/
def WallQuadRowN {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  tau_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 < 1 + f_of (-N.a2) (-N.b2) N.h2 →
    let F : ℝ³ := (N.s - 1) • (x 4 - x 1) +
      E_of (-N.a2) (-N.b2) N.h2 N.s • (x 5 - x 1)
    let P : ℝ³ := x 3 - x 4
    Rstar_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s * ⟪F, P⟫ ≤ ⟪P, P⟫

/-- The `N`-level quadrilateral row `(3)` (`HT505a` step 1). -/
def WallQuadRowNT {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  tau_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 < 1 + f_of (-N.a2) (-N.b2) N.h2 →
    let F : ℝ³ := (N.s - 1) • (x 4 - x 1) +
      E_of (-N.a2) (-N.b2) N.h2 N.s • (x 5 - x 1)
    let P : ℝ³ := x 3 - x 4
    Rstar_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s * ⟪F, P⟫ ≤ ⟪P, P⟫

/-- Exact facing identities proving `vDG3 > 0`, `ffp[0,1,2,4] < 0`, `ffp[7,8] > 0`,
and `YDG = vDG3 • (R* • F - P)` (Astra `A198` §1b). -/
theorem wallQuadRow_ofT {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x))
    (hD : StageGDomain N) (ht : N.t < 1)
    (hA : ChamberHA.WallHAN N)
    (hGN : WallA185.WallGNN N)
    (hUU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) +
        N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)))
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0))
    (hδ_pos : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        0 < del_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2)
    (hh_lt1 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < 1) :
    WallQuadRowNT N := by
  intro hs1 hq hJ hm1ne htau_lt
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith only [hq]) hhk
  obtain ⟨hgn1, hgn2⟩ := hGN hs1 hq hJ
  have hK_gt_h : h < k * a - h * c := (hK2S hs1 hq hJ hm1ne).1
  have hδp : 0 < del_of a b h c e k := hδ_pos hs1 hq hJ hm1ne
  have hh1 : h < 1 := hh_lt1 hs1 hq hJ hm1ne
  have hUU' : 0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)) :=
    hUU hs1 hq hJ
  have hs1_pos : 0 < s - 1 := by linarith only [hs1]
  have hε_pos : 0 < eps_of s := by dsimp only [eps_of]; positivity
  have hck : k < c := by
    have h1' : 0 < (s - 1) * e := mul_pos hs1_pos H.he
    have h2' : 0 < t * (c - k) := by linarith only [hgn1, h1']
    linarith only [pos_of_mul_pos_right h2' H.ht.le]
  have hg_pos : 0 < g_of c k := by dsimp only [g_of]; linarith only [hck]
  have hgn : 1 + c - k ≠ 0 := by linarith only [hck]
  have hu_pos : 0 < u_of c k s := mul_pos hg_pos hε_pos
  have hE_pos : 0 < E_of c e k s := div_pos H.he hu_pos
  have hR_gt1 : 1 < R_of a h s := by
    dsimp only [R_of, r_of, eps_of]; rw [one_lt_div H.hh]
    have : (a - h) * (1 / (s - 1)) = (a - h) / (s - 1) := by ring
    rw [this, lt_div_iff₀ hs1_pos]; linarith only [hgn2]
  have hJ_pos : 0 < t - E_of c e k s := by
    dsimp only [E_of, u_of, g_of, eps_of]
    have h1' : 0 < (1 + c - k) * (1 / (s - 1)) := mul_pos hg_pos hε_pos
    rw [sub_pos, div_lt_iff₀ h1']
    have : t * ((1 + c - k) * (1 / (s - 1))) = (t * (c - k) + t) / (s - 1) := by
      field_simp [hs1_pos.ne']; ring
    rw [this, lt_div_iff₀ hs1_pos]; linarith only [hgn1, H.ht]
  -- vDG3 = g * h * (1 + f - τ) > 0
  have hv3_eq : vDG3 a b h c e k =
      g_of c k * h * (1 + f_of c e k - tau_of a b h c e k) := by
    unfold vDG3; dsimp only [g_of, f_of, tau_of, del_of]
    field_simp [H.hh.ne', hgn]; ring
  have hv3_pos : 0 < vDG3 a b h c e k := by
    rw [hv3_eq]; exact mul_pos (mul_pos hg_pos H.hh) (by linarith only [htau_lt])
  have hRstar_gt_R : R_of a h s < Rstar_of a b h c e k s := by
    have hden_pos : 0 < 1 + f_of c e k - tau_of a b h c e k := by linarith only [htau_lt]
    dsimp only [Rstar_of]; rw [lt_div_iff₀ hden_pos]
    have htau_pos : 0 < tau_of a b h c e k := div_pos hδp H.hh
    nlinarith only [hR_gt1, hε_pos, htau_pos]
  -- Common factor: vDG3 * (1 + R*/ε) = -vDG1, vDG3 * R* * E = -vDG2
  have hv1_eq : vDG1 a c e k =
      -(vDG3 a b h c e k * (1 + Rstar_of a b h c e k s / eps_of s)) := by
    have hden_pos : 0 < 1 + f_of c e k - tau_of a b h c e k := by linarith only [htau_lt]
    have h1 : (1 + f_of c e k - tau_of a b h c e k) * (1 + Rstar_of a b h c e k s / eps_of s) =
        (1 + f_of c e k) * (1 + R_of a h s / eps_of s) := by
      dsimp only [Rstar_of]; field_simp [hden_pos.ne', hε_pos.ne']; ring
    have h2 : g_of c k * h * (1 + f_of c e k) * (1 + R_of a h s / eps_of s) =
        a * (c + e - k + 1) := by
      dsimp only [g_of, f_of, R_of, r_of, eps_of]
      field_simp [H.hh.ne', hgn, hs1_pos.ne']; ring
    rw [hv3_eq, mul_assoc, h1, ← mul_assoc, h2]; unfold vDG1; ring
  have hv2_eq : vDG2 a b h e =
      -(vDG3 a b h c e k * (Rstar_of a b h c e k s * E_of c e k s)) := by
    have hden_pos : 0 < 1 + f_of c e k - tau_of a b h c e k := by linarith only [htau_lt]
    have h1 : (1 + f_of c e k - tau_of a b h c e k) * (Rstar_of a b h c e k s * E_of c e k s) =
        (R_of a h s * (1 + f_of c e k) + eps_of s * tau_of a b h c e k) * E_of c e k s := by
      dsimp only [Rstar_of]; field_simp [hden_pos.ne']
    have h2 : g_of c k * h * ((R_of a h s * (1 + f_of c e k) + eps_of s * tau_of a b h c e k) * E_of c e k s) =
        e * (a - b - h + 1) := by
      dsimp only [g_of, f_of, R_of, r_of, eps_of, tau_of, del_of, E_of, u_of]
      field_simp [H.hh.ne', hgn, hs1_pos.ne']; ring
    rw [hv3_eq, mul_assoc, h1, h2]; unfold vDG2; ring
  -- Check the 6 strict facing signs for rows_DG
  have hf1 : ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 1 < 0 := by
    rw [ffp_1, hv1_eq]
    have h1' : vDG3 a b h c e k * (a - h * (1 + Rstar_of a b h c e k s / eps_of s)) < 0 := by
      have h2' : a - h * (1 + Rstar_of a b h c e k s / eps_of s) =
          -(h / eps_of s * (Rstar_of a b h c e k s - R_of a h s)) := by
        dsimp only [R_of, r_of, eps_of]; field_simp [H.hh.ne', hs1_pos.ne']; ring
      rw [h2']
      have hpos : 0 < vDG3 a b h c e k * (h / eps_of s * (Rstar_of a b h c e k s - R_of a h s)) :=
        mul_pos hv3_pos (mul_pos (div_pos H.hh hε_pos) (by linarith only [hRstar_gt_R]))
      linarith only [hpos]
    linarith only [h1']
  have hf4 : ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 4 < 0 := by
    rw [ffp_4, hv2_eq]
    have h1' : e - k * Rstar_of a b h c e k s * E_of c e k s =
        -E_of c e k s * (k * Rstar_of a b h c e k s - u_of c k s) := by
      dsimp only [E_of]; field_simp [hu_pos.ne']; ring
    have hku : u_of c k s < k * Rstar_of a b h c e k s := by
      have hK_eq : k * a - h * c = h * (1 + g_of c k * (k * R_of a h s / u_of c k s - 1)) := by
        dsimp only [R_of, r_of, u_of, g_of, eps_of]; field_simp [H.hh.ne', hs1_pos.ne', hgn]; ring
      have hp1 : 0 < h * (g_of c k * (k * R_of a h s / u_of c k s - 1)) := by
        linarith only [hK_gt_h, hK_eq]
      have hp2 : 0 < k * R_of a h s / u_of c k s - 1 :=
        pos_of_mul_pos_right (pos_of_mul_pos_right hp1 H.hh.le) hg_pos.le
      have hu_lt_kR : u_of c k s < k * R_of a h s := (one_lt_div hu_pos).mp (by linarith only [hp2])
      nlinarith only [hu_lt_kR, hRstar_gt_R, H.hk]
    have hpos : 0 < vDG3 a b h c e k * (E_of c e k s * (k * Rstar_of a b h c e k s - u_of c k s)) :=
      mul_pos hv3_pos (mul_pos hE_pos (by linarith only [hku]))
    calc -(vDG3 a b h c e k * (Rstar_of a b h c e k s * E_of c e k s)) * k -
          vDG3 a b h c e k * -e
        = vDG3 a b h c e k * (e - k * Rstar_of a b h c e k s * E_of c e k s) := by ring
      _ = -(vDG3 a b h c e k * (E_of c e k s * (k * Rstar_of a b h c e k s - u_of c k s))) := by
          rw [h1']; ring
      _ < 0 := by linarith only [hpos]
  have hf7 : 0 < ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 7 := by
    rw [ffp_7, hv1_eq, hv2_eq]
    have heq : -(vDG3 a b h c e k * (Rstar_of a b h c e k s * E_of c e k s)) * (s - 1) -
        (-(vDG3 a b h c e k * (1 + Rstar_of a b h c e k s / eps_of s)) +
          vDG3 a b h c e k) * t =
        vDG3 a b h c e k * (Rstar_of a b h c e k s / eps_of s * (t - E_of c e k s)) := by
      dsimp only [eps_of]; field_simp [hs1_pos.ne']; ring
    have hpos : 0 < vDG3 a b h c e k * (Rstar_of a b h c e k s / eps_of s * (t - E_of c e k s)) :=
      mul_pos hv3_pos (mul_pos (div_pos (by linarith only [hR_gt1, hRstar_gt_R]) hε_pos) hJ_pos)
    rw [heq]; exact hpos
  have hf0 : ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 0 < 0 := by
    rw [ffp_0, hv1_eq, hv2_eq]
    have hval_at_R : (k * b + h * e) * (1 + R_of a h s / eps_of s) +
        (k * a - h * c) * (R_of a h s * E_of c e k s) - (a * e + b * c) =
        (k * a - h * c) * (1 - del_of a b h c e k) / h := by
      dsimp only [R_of, r_of, eps_of, E_of, u_of, g_of, del_of]
      field_simp [H.hh.ne', hs1_pos.ne', hgn]; ring
    have hslope_pos : 0 < (k * b + h * e) / eps_of s + (k * a - h * c) * E_of c e k s := by
      have h1' : 0 < (k * b + h * e) / eps_of s := div_pos (by nlinarith only [H.hk, H.hb, H.hh, H.he]) hε_pos
      have h2' : 0 < (k * a - h * c) * E_of c e k s := mul_pos (by linarith only [hK_gt_h, H.hh]) hE_pos
      linarith only [h1', h2']
    have h1δ : 0 < 1 - del_of a b h c e k := by
      dsimp only [del_of]
      have hpos : 0 < b + (a - h) * e / g_of c k := by
        have h1' : 0 < (a - h) * e / g_of c k := div_pos (mul_pos (by linarith only [hha]) H.he) hg_pos
        linarith only [H.hb, h1']
      linarith only [hpos]
    have hbase_pos : 0 < (k * a - h * c) * (1 - del_of a b h c e k) / h :=
      div_pos (mul_pos (by linarith only [hK_gt_h, H.hh]) h1δ) H.hh
    have hbig : 0 < (k * b + h * e) * (1 + Rstar_of a b h c e k s / eps_of s) +
        (k * a - h * c) * (Rstar_of a b h c e k s * E_of c e k s) - (a * e + b * c) := by
      have hdiff := mul_pos hslope_pos (sub_pos.mpr hRstar_gt_R)
      have hsplit : (k * b + h * e) * (1 + Rstar_of a b h c e k s / eps_of s) +
          (k * a - h * c) * (Rstar_of a b h c e k s * E_of c e k s) - (a * e + b * c) =
          ((k * b + h * e) * (1 + R_of a h s / eps_of s) +
            (k * a - h * c) * (R_of a h s * E_of c e k s) - (a * e + b * c)) +
          ((k * b + h * e) / eps_of s + (k * a - h * c) * E_of c e k s) *
            (Rstar_of a b h c e k s - R_of a h s) := by ring
      linarith only [hsplit, hval_at_R, hbase_pos, hdiff]
    nlinarith only [hv3_pos, hbig]
  have hf2 : ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 2 < 0 := by
    have hid : -(ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 2) =
        (1 - h) * (a * e + a * (1 - k) - c * (1 - b - h)) * (c + e - k + 1) +
        vDG3 a b h c e k * (a * e + b * c + a * (1 - k) - c * (1 - h)) := by
      rw [ffp_2]; unfold vDG1 vDG2 vDG3; ring
    have hbr1 : 0 < a * e + a * (1 - k) - c * (1 - b - h) := by
      have := N.hE35; linarith [this]
    have hbr2 : 0 < a * e + b * c + a * (1 - k) - c * (1 - h) := by
      have := N.hDG5; linarith [this]
    have hpos1 : 0 < (1 - h) * (a * e + a * (1 - k) - c * (1 - b - h)) * (c + e - k + 1) :=
      mul_pos (mul_pos (by linarith only [hh1]) hbr1) (by dsimp only [g_of] at hg_pos; linarith only [H.he, hg_pos])
    have hpos2 : 0 < vDG3 a b h c e k * (a * e + b * c + a * (1 - k) - c * (1 - h)) :=
      mul_pos hv3_pos hbr2
    linarith only [hid, hpos1, hpos2]
  have hf8 : 0 < ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 8 := by
    have hbase_nn : 0 ≤ (1 - t) * (1 + R_of a h s / eps_of s) + s * (R_of a h s * E_of c e k s - 1) := by
      have hid : (1 - t) * (1 + R_of a h s / eps_of s) + s * (R_of a h s * E_of c e k s - 1) =
          ((1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k))) / (h * (1 + c - k)) := by
        dsimp only [R_of, r_of, eps_of, E_of, u_of, g_of]
        field_simp [H.hh.ne', hs1_pos.ne', hgn]; ring
      rw [hid]; exact div_nonneg hUU' (mul_pos H.hh hg_pos).le
    have hcoeff : 0 < (1 - t) / eps_of s + s * E_of c e k s := by
      have h1' : 0 < (1 - t) / eps_of s := div_pos (by linarith only [ht]) hε_pos
      have h2' : 0 < s * E_of c e k s := mul_pos (by linarith only [hs1]) hE_pos
      linarith only [h1', h2']
    have heq : ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 8 =
        vDG3 a b h c e k * ((1 - t) * (1 + Rstar_of a b h c e k s / eps_of s) +
          s * (Rstar_of a b h c e k s * E_of c e k s - 1)) := by
      rw [ffp_8, hv1_eq, hv2_eq]; ring
    have hbig : 0 < (1 - t) * (1 + Rstar_of a b h c e k s / eps_of s) +
        s * (Rstar_of a b h c e k s * E_of c e k s - 1) := by
      have hdiff := mul_pos hcoeff (sub_pos.mpr hRstar_gt_R)
      have hsplit : (1 - t) * (1 + Rstar_of a b h c e k s / eps_of s) +
          s * (Rstar_of a b h c e k s * E_of c e k s - 1) =
          ((1 - t) * (1 + R_of a h s / eps_of s) + s * (R_of a h s * E_of c e k s - 1)) +
          ((1 - t) / eps_of s + s * E_of c e k s) * (Rstar_of a b h c e k s - R_of a h s) := by ring
      linarith only [hsplit, hbase_nn, hdiff]
    rw [heq]; exact mul_pos hv3_pos hbig
  -- Apply rows_DG!
  obtain ⟨-, -, h34, -⟩ := rows_DG N hN LtN hv3_pos (Or.inl hf0) (Or.inl hf1) (Or.inl hf2)
    (Or.inl hf4) (Or.inl hf7) (Or.inl hf8)
  -- Express YDG = vDG3 • (R* • F - P)
  set F : ℝ³ := (s - 1) • (x 4 - x 1) + E_of c e k s • (x 5 - x 1)
  set P : ℝ³ := x 3 - x 4
  have hYDG_eq : YDG N a b h c e k =
      vDG3 a b h c e k • (Rstar_of a b h c e k s • F - P) := by
    unfold YDG Y
    rw [hv1_eq, hv2_eq]
    dsimp only [F, P, eps_of]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    field_simp [hs1_pos.ne']; ring
  have hraw : ⟪P, YDG N a b h c e k⟫ ≤ 0 := by
    dsimp only [P]; rw [show x 3 - x 4 = -(x 4 - x 3) by module, inner_neg_left, inner_sub_left]
    linarith only [h34]
  rw [hYDG_eq, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_comm F P] at hraw
  have hle : Rstar_of a b h c e k s * ⟪F, P⟫ - ⟪P, P⟫ ≤ 0 := by
    by_contra hc; push Not at hc
    linarith only [hraw, mul_pos hv3_pos hc]
  linarith only [hle]


/-- Exact facing identities proving `vDG3 > 0`, `ffp[0,1,2,4] < 0`, `ffp[7,8] > 0`,
and `YDG = vDG3 • (R* • F - P)` (Astra `A198` §1b). -/
theorem wallQuadRow_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x))
    (hD : StageGDomain N) (ht : N.t < 1)
    (hA : ChamberHA.WallHAN N)
    (hGN : WallA185.WallGNN N)
    (hUU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) +
        N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)))
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0))
    (hδ_pos : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        0 < del_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2)
    (hh_lt1 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < 1) :
    WallQuadRowN N := by
  intro hs1 hq hJ htcse hm1ne htau_lt
  exact wallQuadRow_ofT N hN hD ht hA hGN hUU (fun a b c => hK2S a b c htcse) (fun a b c => hδ_pos a b c htcse)
    (fun a b c => hh_lt1 a b c htcse) hs1 hq hJ hm1ne htau_lt

end Minimality.H29.WallQuadRow
