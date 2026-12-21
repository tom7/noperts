module

public import Minimality.Type29WallG10
public import Minimality.Type29P3WallQuadRow
public import Minimality.Type29P3WallTau
public import Minimality.Type29P3CoreRows

/-!
# Type 29, P3 replay: `G10Glue` / `WallG10` without the tie guard `t c ≠ s e`

Whole-file copy of `Type29G10Glue.lean` and `wallG10_of` into the namespace `Minimality.H29.WallG10T`
(local declarations shadow the opened originals), with `Branch` minus its tie conjunct.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallG10T
open Minimality.H29.WallG10

/-- The branch hypotheses (A202 1a, main side, off both ties). -/
def Branch {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s ∧ -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 ∧ -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 ∧
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2

/-- `WallG10NT`: main side, off both ties, `k < 1` gives `g < 10`. -/
def WallG10NT {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    N.h2 < 1 → 1 + -N.a2 - N.h2 < 10


end Minimality.H29.WallG10T

namespace Minimality.H29.WallG10T
open Minimality.H29.WallG10 Minimality.H29.WallG10

section
variable {x : Fin 7 → ℝ³}

theorem parOf_h (N : NF29 x) : (parOf N).h = N.h0 := rfl
theorem parOf_k (N : NF29 x) : (parOf N).k = N.h2 := rfl
theorem parOf_l (N : NF29 x) : (parOf N).l = N.h0 / (-N.a0 - N.h0) := rfl
theorem parOf_g (N : NF29 x) : (parOf N).g = 1 + -N.a2 - N.h2 := rfl
theorem parOf_f (N : NF29 x) : (parOf N).f = -N.b2 / (1 + -N.a2 - N.h2) := rfl
theorem parOf_r (N : NF29 x) : (parOf N).r = (N.s - 1) * (N.h0 / (-N.a0 - N.h0)) := rfl
theorem parOf_J (N : NF29 x) : (parOf N).J = N.t - (N.s - 1) * (-N.b2 / (1 + -N.a2 - N.h2)) := rfl
theorem parOf_δ (N : NF29 x) : (parOf N).δ =
    1 - N.b0 - (-N.a0 - N.h0) * (-N.b2 / (1 + -N.a2 - N.h2)) := rfl

theorem parOf_a (N : NF29 x) (h0 : 0 < N.h0) (hha : N.h0 < -N.a0) : (parOf N).a = -N.a0 := by
  have : -N.a0 - N.h0 ≠ 0 := by linarith
  simp only [G10.Par.a, G10.Par.S, parOf_h, parOf_l]
  field_simp; ring

theorem parOf_b (N : NF29 x) (h0 : 0 < N.h0) (hha : N.h0 < -N.a0) : (parOf N).b = N.b0 := by
  have : -N.a0 - N.h0 ≠ 0 := by linarith
  simp only [G10.Par.b, parOf_h, parOf_l, parOf_δ, parOf_f]
  field_simp; ring

theorem parOf_c (N : NF29 x) : (parOf N).c = -N.a2 := by
  simp only [G10.Par.c, parOf_g, parOf_k]; ring

theorem parOf_e (N : NF29 x) (hg : 1 + -N.a2 - N.h2 ≠ 0) : (parOf N).e = -N.b2 := by
  simp only [G10.Par.e, parOf_g, parOf_f]
  field_simp

theorem parOf_s (N : NF29 x) (h0 : 0 < N.h0) (hha : N.h0 < -N.a0) : (parOf N).s = N.s := by
  have : -N.a0 - N.h0 ≠ 0 := by linarith
  simp only [G10.Par.s, parOf_r, parOf_l]
  field_simp; ring

theorem parOf_t (N : NF29 x) (h0 : 0 < N.h0) (hha : N.h0 < -N.a0) : (parOf N).t = N.t := by
  have : -N.a0 - N.h0 ≠ 0 := by linarith
  simp only [G10.Par.t, parOf_r, parOf_l, parOf_J, parOf_f]
  field_simp; ring

theorem parOf_z (N : NF29 x) : (parOf N).z = 1 / (1 + -N.a2 - N.h2) := rfl

theorem fld_hh0 (N : NF29 x) (hD : StageGDomain N) : 0 < (parOf N).h := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  exact H.hh

theorem fld_hhk (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (hB : Branch N) : (parOf N).h < (parOf N).k := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  exact Edge34.hk_of H h1 hB.2.1

theorem fld_hk1 (N : NF29 x) (hk : N.h2 < 1) : (parOf N).k < 1 := hk

theorem fld_hl0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (hB : Branch N) (hA : ChamberHA.WallHAN N) : 0 < (parOf N).l := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  rw [parOf_l]; exact div_pos H.hh (by linarith)

theorem fld_hg1 (N : NF29 x) (hB : Branch N) (hGN : WallA185.WallGNN N)
    (hD : StageGDomain N) : 1 < (parOf N).g := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  obtain ⟨hgn1, _⟩ := hGN hB.1 hB.2.1 hB.2.2.1
  have h1' : 0 < (N.s - 1) * -N.b2 := mul_pos (by linarith only [hB.1]) H.he
  have h2' : 0 < N.t * (-N.a2 - N.h2) := by linarith only [hgn1, h1']
  have := pos_of_mul_pos_right h2' H.ht.le
  rw [parOf_g]; linarith

theorem fld_hf0 (N : NF29 x) (hB : Branch N) (hGN : WallA185.WallGNN N)
    (hD : StageGDomain N) : 0 < (parOf N).f := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have hg := fld_hg1 N hB hGN hD
  rw [parOf_g] at hg
  rw [parOf_f]; exact div_pos H.he (by linarith)

theorem fld_hr0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (hB : Branch N) (hA : ChamberHA.WallHAN N) : 0 < (parOf N).r := by
  have hl := fld_hl0 N hN hD hB hA
  rw [parOf_l] at hl
  rw [parOf_r]; exact mul_pos (by linarith only [hB.1]) hl

theorem fld_hr1 (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (hB : Branch N) (hA : ChamberHA.WallHAN N) (hGN : WallA185.WallGNN N) :
    (parOf N).r < 1 := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  obtain ⟨_, hgn2⟩ := hGN hB.1 hB.2.1 hB.2.2.1
  have hp : 0 < -N.a0 - N.h0 := by linarith
  rw [parOf_r, ← mul_div_assoc, div_lt_one hp]
  nlinarith only [hgn2]

theorem fld_hd0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (hB : Branch N) (hA : ChamberHA.WallHAN N) (hK2S : Consolidate.WallK2SNT N) : 0 < (parOf N).d := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  have hK := (hK2S hB.1 hB.2.1 hB.2.2.1 hB.2.2.2).1
  have hp : 0 < -N.a0 - N.h0 := by linarith
  simp only [G10.Par.d, G10.Par.m, parOf_k, parOf_g, parOf_l]
  have key : N.h2 - (1 + -N.a2 - N.h2) * (N.h0 / (-N.a0 - N.h0)) =
      (N.h2 * -N.a0 - N.h0 * -N.a2 - N.h0) / (-N.a0 - N.h0) := by
    field_simp; ring
  rw [key]; exact div_pos (by linarith) hp

theorem fld_hδ0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (hB : Branch N) (hA : ChamberHA.WallHAN N) (hGN : WallA185.WallGNN N)
    (hK2S : Consolidate.WallK2SNT N) (hM : WallM.WallMN1T N)
    (hUU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) +
        N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2))) :
    0 < (parOf N).δ := by
  have hg1 := fld_hg1 N hB hGN hD
  rw [parOf_g] at hg1
  have hK := (hK2S hB.1 hB.2.1 hB.2.2.1 hB.2.2.2).1
  have hck : N.h2 ≤ -N.a2 := by linarith
  have hh5 : N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 := by nlinarith only [hK]
  have hm := hM hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 hck hh5 (hUU hB.1 hB.2.1 hB.2.2.1)
  rw [parOf_δ]
  have hgp : 0 < 1 + -N.a2 - N.h2 := by linarith
  have key : 1 - N.b0 - (-N.a0 - N.h0) * (-N.b2 / (1 + -N.a2 - N.h2)) =
      -((1 + -N.a2 - N.h2) * (N.b0 - 1) + -N.b2 * (-N.a0 - N.h0)) / (1 + -N.a2 - N.h2) := by
    field_simp; ring
  rw [key]; exact div_pos (by linarith) hgp

theorem fld_hqJ (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (hB : Branch N) (hA : ChamberHA.WallHAN N) (hGN : WallA185.WallGNN N) :
    (parOf N).r * (parOf N).f < (parOf N).q * (parOf N).J := by
  have hl := fld_hl0 N hN hD hB hA
  have hg1 := fld_hg1 N hB hGN hD
  rw [parOf_g] at hg1
  obtain ⟨hgn1, _⟩ := hGN hB.1 hB.2.1 hB.2.2.1
  have key : (parOf N).q * (parOf N).J - (parOf N).r * (parOf N).f =
      (parOf N).l * (N.t * (-N.a2 - N.h2) - (N.s - 1) * -N.b2) := by
    simp only [G10.Par.q, G10.Par.m, parOf_g, parOf_l, parOf_r, parOf_J, parOf_f]
    have : 1 + -N.a2 - N.h2 ≠ 0 := by linarith
    field_simp; ring
  have := mul_pos hl hgn1
  linarith

theorem fld_hca (N : NF29 x) (hB : Branch N) (hk : N.h2 < 1) (hK2S : Consolidate.WallK2SNT N)
    (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hA : ChamberHA.WallHAN N) :
    (parOf N).c < (parOf N).a := by
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  have h0 := fld_hh0 N hD
  rw [parOf_c, parOf_a N h0 hha]
  exact ((hK2S hB.1 hB.2.1 hB.2.2.1 hB.2.2.2).2 hk).2.1

theorem fld_hb0 (N : NF29 x) (hD : StageGDomain N) (hN : IsNopert (univ.image x))
    (hB : Branch N) (hA : ChamberHA.WallHAN N) : 0 < (parOf N).b := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  rw [parOf_b N (fld_hh0 N hD) hha]; exact H.hb

theorem fld_hba (N : NF29 x) (hD : StageGDomain N) (hN : IsNopert (univ.image x))
    (hB : Branch N) (hk : N.h2 < 1) (hA : ChamberHA.WallHAN N) (hK2S : Consolidate.WallK2SNT N) :
    (parOf N).b < (parOf N).a := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  have h0 := fld_hh0 N hD
  rw [parOf_b N h0 hha, parOf_a N h0 hha]
  have h2 := ((hK2S hB.1 hB.2.1 hB.2.2.1 hB.2.2.2).2 hk).1
  have hkp : 0 < N.h2 := H.hk
  have : N.h2 * N.b0 < N.h2 * -N.a0 := by nlinarith only [h2, H.he, H.hc, mul_pos H.hh H.he, mul_pos H.hh H.hc]
  exact lt_of_mul_lt_mul_left this hkp.le

theorem fld_ht1 (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (hB : Branch N) (hA : ChamberHA.WallHAN N) (ht : N.t < 1) : (parOf N).t < 1 := by
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  rw [parOf_t N (fld_hh0 N hD) hha]; exact ht

theorem fld_hden (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (hB : Branch N) (hA : ChamberHA.WallHAN N) :
    0 < (parOf N).c * (1 - (parOf N).h) - (parOf N).a * (parOf N).n := by
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  simp only [G10.Par.n, parOf_k, parOf_h]
  rw [parOf_c, parOf_a N (fld_hh0 N hD) hha]
  have := hB.2.1
  nlinarith only [this]

end
end Minimality.H29.WallG10T

namespace Minimality.H29.WallG10T
open Minimality.H29.WallG10 Minimality.H29.WallG10
open G10

variable {x : Fin 7 → ℝ³}

theorem YY_pos (N : NF29 x) : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
  real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))

theorem pl (N : NF29 x) : (parOf N).l = N.h0 / (-N.a0 - N.h0) := rfl
theorem pg (N : NF29 x) : (parOf N).g = 1 + -N.a2 - N.h2 := rfl
theorem pf (N : NF29 x) : (parOf N).f = -N.b2 / (1 + -N.a2 - N.h2) := rfl
theorem ph (N : NF29 x) : (parOf N).h = N.h0 := rfl
theorem pk (N : NF29 x) : (parOf N).k = N.h2 := rfl
theorem pr (N : NF29 x) : (parOf N).r = (N.s - 1) * (parOf N).l := rfl
theorem pJ (N : NF29 x) : (parOf N).J = N.t - (N.s - 1) * (parOf N).f := rfl
theorem pδ (N : NF29 x) : (parOf N).δ = 1 - N.b0 - (-N.a0 - N.h0) * (parOf N).f := rfl

theorem ne_l (N : NF29 x) (hha : N.h0 < -N.a0) : (parOf N).l ≠ 0 := by
  rw [pl]; exact div_ne_zero N.hh0.ne' (sub_pos.2 hha).ne'

theorem pos_g (N : NF29 x) (hck : N.h2 < -N.a2) : 0 < 1 + -N.a2 - N.h2 := by linarith

theorem sa (N : NF29 x) (hha : N.h0 < -N.a0) : (parOf N).a = -N.a0 := by
  have h1 : -N.a0 - N.h0 ≠ 0 := (sub_pos.2 hha).ne'
  have h2 := N.hh0.ne'
  simp only [Par.a, Par.S, pl, ph]; field_simp; ring

theorem sb (N : NF29 x) (hha : N.h0 < -N.a0) : (parOf N).b = N.b0 := by
  have h1 : -N.a0 - N.h0 ≠ 0 := (sub_pos.2 hha).ne'
  have h2 := N.hh0.ne'
  simp only [Par.b, pδ, pl, ph]; field_simp; ring

theorem sc (N : NF29 x) : (parOf N).c = -N.a2 := by
  simp only [Par.c, pg, pk]; ring

theorem se (N : NF29 x) (hck : N.h2 < -N.a2) : (parOf N).e = -N.b2 := by
  have h1 := (pos_g N hck).ne'
  simp only [Par.e, pg, pf]; field_simp

theorem sq' (N : NF29 x) : (parOf N).q = ((parOf N).g - 1) * (parOf N).l := by
  simp only [Par.q, Par.m]; ring

/-- The frame vector `F`. -/
noncomputable def Fv (N : NF29 x) : ℝ³ := (1 / (parOf N).l) • ((x 4 - x 1) + (parOf N).f • (x 5 - x 1))

noncomputable def vec (N : NF29 x) (u : Fin 3 → ℝ) : ℝ³ :=
  u 0 • Fv N + u 1 • (x 3 - x 4) + u 2 • (x 5 - x 1)

theorem vec_add (N : NF29 x) (u v : Fin 3 → ℝ) : vec N (u + v) = vec N u + vec N v := by
  simp only [vec, Pi.add_apply]; module
theorem vec_sub (N : NF29 x) (u v : Fin 3 → ℝ) : vec N (u - v) = vec N u - vec N v := by
  simp only [vec, Pi.sub_apply]; module
theorem vec_smul (N : NF29 x) (c : ℝ) (u : Fin 3 → ℝ) : vec N (c • u) = c • vec N u := by
  simp only [vec, Pi.smul_apply, smul_eq_mul]; module
theorem vec_mk (N : NF29 x) (a b c : ℝ) :
    vec N ![a, b, c] = a • Fv N + b • (x 3 - x 4) + c • (x 5 - x 1) := by
  simp [vec]

theorem gram_eq (N : NF29 x) (u v : Fin 3 → ℝ) :
    (parOf N).gram u v = ⟪vec N u, vec N v⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := by
  have e1 : (parOf N).N = ⟪Fv N, Fv N⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := rfl
  have e2 : (parOf N).M = ⟪Fv N, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := rfl
  have e3 : (parOf N).L = ⟪x 3 - x 4, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := rfl
  have e4 : (parOf N).x = ⟪Fv N, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := rfl
  have e5 : (parOf N).w = ⟪x 3 - x 4, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := rfl
  have c1 : ⟪x 3 - x 4, Fv N⟫ = ⟪Fv N, x 3 - x 4⟫ := real_inner_comm _ _
  have c2 : ⟪x 5 - x 1, Fv N⟫ = ⟪Fv N, x 5 - x 1⟫ := real_inner_comm _ _
  have c3 : ⟪x 5 - x 1, x 3 - x 4⟫ = ⟪x 3 - x 4, x 5 - x 1⟫ := real_inner_comm _ _
  simp only [Par.gram, e1, e2, e3, e4, e5, vec, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, c1, c2, c3]
  have hY := (YY_pos N).ne'
  field_simp
  ring

theorem hlF (N : NF29 x) (hha : N.h0 < -N.a0) :
    (parOf N).l • Fv N = (x 4 - x 1) + (parOf N).f • (x 5 - x 1) := by
  simp only [Fv, smul_smul, mul_one_div_cancel (ne_l N hha), one_smul]

theorem hx0 (N : NF29 x) : x 0 - x 1 =
    N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by
  rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [Minimality.nfP]; module
theorem hx2 (N : NF29 x) : x 2 - x 1 =
    N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by
  rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [Minimality.nfP]; module
theorem hx6 (N : NF29 x) : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by
  rw [N.x6, N.x1, N.x4, N.x5]; simp only [Minimality.nfP]; module

section dict
variable (N : NF29 x) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
include hha

theorem dX : vec N (parOf N).Xv = x 4 - x 1 := by
  have : (parOf N).Xv = ![(parOf N).l, 0, -(parOf N).f] := rfl
  rw [this, vec_mk, hlF N hha]; module

theorem dZ : vec N (parOf N).Zv = x 3 - x 1 := by
  have : (parOf N).Zv = ![(parOf N).l, 1, -(parOf N).f] := rfl
  rw [this, vec_mk, hlF N hha]; module

theorem dY : vec N (parOf N).Yv = x 5 - x 1 := by
  have : (parOf N).Yv = ![0, 0, 1] := rfl
  rw [this, vec_mk]; module

theorem dP : vec N (parOf N).Pv = x 3 - x 4 := by
  have : (parOf N).Pv = ![0, 1, 0] := rfl
  rw [this, vec_mk]; module

include hck in
theorem dA : vec N (parOf N).Av = x 2 - x 1 := by
  have h1 := (pos_g N hck).ne'
  have hl := ne_l N hha
  have hd : -N.a0 - N.h0 ≠ 0 := (sub_pos.2 hha).ne'
  have hh := N.hh0.ne'
  have : (parOf N).Av = ![-(parOf N).q, (parOf N).k, -(parOf N).f] := rfl
  have key : vec N (parOf N).Av = (-(parOf N).q / (parOf N).l - (parOf N).k) • (x 4 - x 1) +
      (-(parOf N).q * (parOf N).f / (parOf N).l - (parOf N).f) • (x 5 - x 1) +
      (parOf N).k • (x 3 - x 1) := by
    rw [this, vec_mk]; simp only [Fv]; module
  have c1 : -(parOf N).q / (parOf N).l - (parOf N).k = N.a2 := by
    simp only [Par.q, Par.m, pg, pl, pk]; field_simp; ring
  have c2 : -(parOf N).q * (parOf N).f / (parOf N).l - (parOf N).f = N.b2 := by
    simp only [Par.q, Par.m, pg, pl, pf]; field_simp; ring
  rw [key, c1, c2, hx2 N]; rfl

theorem dO : vec N (parOf N).Ov = x 0 - x 1 := by
  have hl := ne_l N hha
  have hd : -N.a0 - N.h0 ≠ 0 := (sub_pos.2 hha).ne'
  have hh := N.hh0.ne'
  have : (parOf N).Ov = ![-(parOf N).h, (parOf N).h, 1 - (parOf N).δ] := rfl
  have key : vec N (parOf N).Ov = (-(parOf N).h / (parOf N).l - (parOf N).h) • (x 4 - x 1) +
      (-(parOf N).h * (parOf N).f / (parOf N).l + (1 - (parOf N).δ)) • (x 5 - x 1) +
      (parOf N).h • (x 3 - x 1) := by
    rw [this, vec_mk]; simp only [Fv]; module
  have c1 : -(parOf N).h / (parOf N).l - (parOf N).h = N.a0 := by
    simp only [pl, ph]; field_simp; ring
  have c2 : -(parOf N).h * (parOf N).f / (parOf N).l + (1 - (parOf N).δ) = N.b0 := by
    simp only [pl, ph, pδ]; field_simp; ring
  rw [key, c1, c2, hx0 N]; rfl

theorem dQ : vec N (parOf N).Qv = x 6 - x 1 := by
  have hl := ne_l N hha
  have hd : -N.a0 - N.h0 ≠ 0 := (sub_pos.2 hha).ne'
  have hh := N.hh0.ne'
  have : (parOf N).Qv = ![(parOf N).l + (parOf N).r, 0, (parOf N).J - (parOf N).f] := rfl
  have key : vec N (parOf N).Qv = (((parOf N).l + (parOf N).r) / (parOf N).l) • (x 4 - x 1) +
      (((parOf N).l + (parOf N).r) * (parOf N).f / (parOf N).l + ((parOf N).J - (parOf N).f)) •
        (x 5 - x 1) := by
    rw [this, vec_mk]; simp only [Fv]; module
  have c1 : ((parOf N).l + (parOf N).r) / (parOf N).l = N.s := by
    simp only [pr]; field_simp; ring
  have c2 : ((parOf N).l + (parOf N).r) * (parOf N).f / (parOf N).l + ((parOf N).J - (parOf N).f)
      = N.t := by
    simp only [pr, pJ]; field_simp; ring
  rw [key, c1, c2, hx6 N]

/-- `V` as in `CoreRowsNT` / `WallPerpVNT`. -/
noncomputable def Vl : ℝ³ :=
  (1 / N.h0) • ((x 0 - x 1) - (⟪x 0 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) • (x 5 - x 1))

theorem dV : vec N (parOf N).Vv = Vl N := by
  have hh := N.hh0.ne'
  have hY := (YY_pos N).ne'
  have hz : ⟪x 0 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ =
      -(parOf N).h * (parOf N).x + (parOf N).h * (parOf N).w + (1 - (parOf N).δ) := by
    have : (parOf N).gram (parOf N).Ov (parOf N).Yv = ⟪x 0 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := by
      rw [gram_eq, dO N hha, dY N hha]
    rw [← this]
    simp [Par.gram, Par.Ov, Par.Yv]
  have hv : (parOf N).Vv = ![-1, 1, (parOf N).x - (parOf N).w] := rfl
  have hO := dO N hha
  have hFO : (parOf N).h • vec N (parOf N).Vv = (x 0 - x 1) -
      (⟪x 0 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) • (x 5 - x 1) := by
    rw [hz, ← hO, hv, vec_mk]
    have : (parOf N).Ov = ![-(parOf N).h, (parOf N).h, 1 - (parOf N).δ] := rfl
    rw [this, vec_mk]; module
  have hne : (parOf N).h ≠ 0 := N.hh0.ne'
  unfold Vl
  rw [← hFO, smul_smul, ph, one_div, inv_mul_cancel₀ hh, one_smul]
end dict


/-! ### Fields -/

theorem fld_psd (N : NF29 x) : ∀ u : Fin 3 → ℝ, 0 ≤ (parOf N).gram u u := fun u => by
  rw [gram_eq]; exact div_nonneg real_inner_self_nonneg (YY_pos N).le

theorem fld_hN0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2) :
    0 < (parOf N).N := by
  have e1 : (parOf N).N = ⟪Fv N, Fv N⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := rfl
  rw [e1]
  refine div_pos (real_inner_self_pos.2 ?_) (YY_pos N)
  intro h0
  have hl := ne_l N hha
  have h1 : (x 4 - x 1) + (parOf N).f • (x 5 - x 1) = 0 := by
    have := congrArg (fun v => (parOf N).l • v) h0
    simp only [Fv, smul_smul, mul_one_div_cancel hl, one_smul, smul_zero] at this
    exact this
  have hE : N.E₁ + (parOf N).f • N.E₂ = 0 := by
    rw [N.x4, N.x1, N.x5] at h1
    simp only [Minimality.nfP] at h1
    rw [← h1]; module
  have c : ∀ i, N.E₁ i = -(parOf N).f * N.E₂ i := fun i => by
    have := congrArg (fun v => v i) hE
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at this
    linarith
  apply N.hD
  simp only [det3_expand, c 0, c 1, c 2]; ring

theorem fld_hQZ (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hCR : CoreRows.CoreRowsNT N) :
    (parOf N).r * (parOf N).x + (parOf N).J ≤ (parOf N).w := by
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, hUY, -⟩ := hC
  have h1 : (parOf N).gram ((parOf N).Zv - (parOf N).Qv) (parOf N).Yv =
      (parOf N).w - (parOf N).r * (parOf N).x - (parOf N).J := by
    simp [Par.gram, Par.Zv, Par.Qv, Par.Yv]; ring
  have hv : vec N ((parOf N).Zv - (parOf N).Qv) = x 3 - x 6 := by
    rw [vec_sub, dZ N hha, dQ N hha]; abel
  have h2 : 0 ≤ (parOf N).gram ((parOf N).Zv - (parOf N).Qv) (parOf N).Yv := by
    rw [gram_eq, hv, dY N hha]; exact div_nonneg hUY (YY_pos N).le
  linarith

theorem fld_hwx (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hCR : CoreRows.CoreRowsNT N) :
    (parOf N).w ≤ (parOf N).x := by
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨hTT, -⟩ := hC
  have hg := pos_g N hck
  have hg0 := hg.ne'
  have hh := N.hh0
  have hh0 := hh.ne'
  have hd : -N.a0 - N.h0 ≠ 0 := (sub_pos.2 hha).ne'
  have hid : TT x (-N.a0) N.h0 (-N.a2) (-N.b2) N.h2 =
      (N.h0 * (1 + -N.a2 - N.h2)) • ((x 3 - x 4) - Fv N) := by
    simp only [TT, Fv, pl, pf]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp; ring
  rw [hid, real_inner_smul_right, inner_sub_right] at hTT
  have hle : ⟪x 5 - x 1, x 3 - x 4⟫ ≤ ⟪x 5 - x 1, Fv N⟫ := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (mul_pos hh hg) (sub_pos.2 hc)]
  have hY := (YY_pos N).le
  show ⟪x 3 - x 4, x 5 - x 1⟫ / _ ≤ ⟪Fv N, x 5 - x 1⟫ / _
  rw [real_inner_comm (x 5 - x 1) (x 3 - x 4), real_inner_comm (x 5 - x 1) (Fv N)]
  exact div_le_div_of_nonneg_right hle hY

theorem fld_haZ (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hCR : CoreRows.CoreRowsNT N) :
    (parOf N).a * (parOf N).gram (parOf N).Zv (parOf N).Yv ≤ (parOf N).b := by
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, haZ, -⟩ := hC
  have hY := (YY_pos N)
  rw [gram_eq, dZ N hha, dY N hha, sa N hha, sb N hha]
  have e1 : -N.a0 * (⟪x 3 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) =
      (-N.a0 * ⟪x 3 - x 1, x 5 - x 1⟫) / ⟪x 5 - x 1, x 5 - x 1⟫ := by ring
  have e2 : N.b0 = (N.b0 * ⟪x 5 - x 1, x 5 - x 1⟫) / ⟪x 5 - x 1, x 5 - x 1⟫ := by
    field_simp
  rw [e1]; conv_rhs => rw [e2]
  exact div_le_div_of_nonneg_right haZ hY.le

theorem fld_hOYP (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hCR : CoreRows.CoreRowsNT N) :
    0 ≤ (parOf N).gram ((parOf N).Ov - (parOf N).Yv) (parOf N).Pv := by
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, -, hEP, -⟩ := hC
  have hv : vec N ((parOf N).Ov - (parOf N).Yv) = x 0 - x 5 := by
    rw [vec_sub, dO N hha, dY N hha]; abel
  rw [gram_eq, hv, dP N hha]; exact div_nonneg hEP (YY_pos N).le

theorem fld_hOAP (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hCR : CoreRows.CoreRowsNT N) :
    0 ≤ (parOf N).gram ((parOf N).Ov - (parOf N).Av) (parOf N).Pv := by
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, -, -, hOAP, -⟩ := hC
  have hv : vec N ((parOf N).Ov - (parOf N).Av) = x 0 - x 2 := by
    rw [vec_sub, dO N hha, dA N hha hck]; abel
  rw [gram_eq, hv, dP N hha]; exact div_nonneg hOAP (YY_pos N).le

theorem fld_hYQP (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0) :
    (parOf N).gram ((parOf N).Yv - (parOf N).Qv) (parOf N).Pv ≤ 0 := by
  have hv : vec N ((parOf N).Yv - (parOf N).Qv) = x 5 - x 6 := by
    rw [vec_sub, dY N hha, dQ N hha]; abel
  rw [gram_eq, hv, dP N hha]; exact div_nonpos_of_nonpos_of_nonneg hCP (YY_pos N).le

theorem fld_hXQ (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2) :
    (parOf N).gram ((parOf N).Xv - (parOf N).Qv) ((parOf N).Yv - (parOf N).Qv) ≤ 0 := by
  have hv1 : vec N ((parOf N).Xv - (parOf N).Qv) = x 4 - x 6 := by
    rw [vec_sub, dX N hha, dQ N hha]; abel
  have hv2 : vec N ((parOf N).Yv - (parOf N).Qv) = x 5 - x 6 := by
    rw [vec_sub, dY N hha, dQ N hha]; abel
  rw [gram_eq, hv1, hv2]
  exact div_nonpos_of_nonpos_of_nonneg hD.hOB.2.2 (YY_pos N).le

theorem fld_hZV (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hCR : CoreRows.CoreRowsNT N) :
    (parOf N).gram (parOf N).Zv (parOf N).Vv ≤ 0 := by
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hZV, -⟩ := hC
  rw [gram_eq, dZ N hha, dV N hha]
  exact div_nonpos_of_nonpos_of_nonneg hZV (YY_pos N).le

theorem fld_hXV (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hPV : PerpV.WallPerpVNT N) :
    (parOf N).a * (parOf N).h * (- (parOf N).gram (parOf N).Xv (parOf N).Vv) ≤
      (1 - (parOf N).gram (parOf N).Ov (parOf N).Yv) * ((parOf N).b - (parOf N).a * (parOf N).nu) := by
  have hC := hPV hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, hXV, -⟩ := hC
  have hY := YY_pos N
  have hnu : (parOf N).nu = ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := by
    have : (parOf N).gram (parOf N).Xv (parOf N).Yv = (parOf N).nu := by
      simp [Par.gram, Par.Xv, Par.Yv, Par.nu]; ring
    rw [← this, gram_eq, dX N hha, dY N hha]
  rw [hnu, gram_eq N (parOf N).Xv, gram_eq N (parOf N).Ov, dX N hha, dV N hha, dO N hha, dY N hha,
    sa N hha, sb N hha, ph]
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫ with hYY
  set z := ⟪x 0 - x 1, x 5 - x 1⟫ / YY with hz
  have e1 : -N.a0 * N.h0 * -(⟪x 4 - x 1, Vl N⟫ / YY) = (-N.a0 * N.h0 * -⟪x 4 - x 1, Vl N⟫) / YY := by
    ring
  have e2 : (1 - z) * (N.b0 - -N.a0 * (⟪x 4 - x 1, x 5 - x 1⟫ / YY)) =
      ((1 - z) * (N.b0 * YY - -N.a0 * ⟪x 4 - x 1, x 5 - x 1⟫)) / YY := by
    field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right hXV hY.le

theorem fld_hAZOA (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hCR : CoreRows.CoreRowsNT N) :
    0 ≤ (parOf N).gram ((parOf N).Av - (parOf N).Zv)
      ((parOf N).k • (parOf N).Ov - (parOf N).h • (parOf N).Av) := by
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, -, -, -, -, -, -, -, hQQ, -⟩ := hC
  have hv1 : vec N ((parOf N).Av - (parOf N).Zv) = x 2 - x 3 := by
    rw [vec_sub, dA N hha hck, dZ N hha]; abel
  have hv2 : vec N ((parOf N).k • (parOf N).Ov - (parOf N).h • (parOf N).Av) =
      QQ x N.h0 N.h2 := by
    rw [vec_sub, vec_smul, vec_smul, dO N hha, dA N hha hck]; rfl
  rw [gram_eq, hv1, hv2]; exact div_nonneg hQQ (YY_pos N).le

theorem fld_hAXAZ (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hCR : CoreRows.CoreRowsNT N) :
    (parOf N).gram ((parOf N).Av - (parOf N).Xv) ((parOf N).Av - (parOf N).Zv) ≤ 0 := by
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hAXAZ, -⟩ := hC
  have hv1 : vec N ((parOf N).Av - (parOf N).Xv) = x 2 - x 4 := by
    rw [vec_sub, dA N hha hck, dX N hha]; abel
  have hv2 : vec N ((parOf N).Av - (parOf N).Zv) = x 2 - x 3 := by
    rw [vec_sub, dA N hha hck, dZ N hha]; abel
  rw [gram_eq, hv1, hv2]
  exact div_nonpos_of_nonpos_of_nonneg (hAXAZ hk) (YY_pos N).le

theorem nu_eq (N : NF29 x) (hha : N.h0 < -N.a0) :
    (parOf N).nu = ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := by
  have : (parOf N).gram (parOf N).Xv (parOf N).Yv = (parOf N).nu := by
    simp [Par.gram, Par.Xv, Par.Yv, Par.nu]; ring
  rw [← this, gram_eq, dX N hha, dY N hha]

theorem fld_hnuneg (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hCR : CoreRows.CoreRowsNT N) :
    (parOf N).nu ≤ 0 → (parOf N).gram (parOf N).Av (parOf N).Xv ≤ 0 := by
  intro hnu
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, -, -, -, hAXn, -⟩ := hC
  have hY := YY_pos N
  rw [nu_eq N hha] at hnu
  have h1 : ⟪x 4 - x 1, x 5 - x 1⟫ ≤ 0 := by
    have := (div_le_iff₀ hY).1 hnu; linarith
  rw [gram_eq, dA N hha hck, dX N hha]
  exact div_nonpos_of_nonpos_of_nonneg (hAXn h1) hY.le

theorem fld_hnupos (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hCR : CoreRows.CoreRowsNT N) :
    0 ≤ (parOf N).nu → 0 ≤ (parOf N).gram (parOf N).Av ((parOf N).nu • (parOf N).Yv - (parOf N).Xv) := by
  intro hnu
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, -, -, -, -, hAXp, -⟩ := hC
  have hY := YY_pos N
  have hYne := hY.ne'
  have hnu' := nu_eq N hha
  have h1 : 0 ≤ ⟪x 4 - x 1, x 5 - x 1⟫ := by
    rw [hnu'] at hnu; exact (div_nonneg_iff.1 hnu).elim (fun h => h.1) (fun h => by linarith [h.2, hY])
  have hv : vec N ((parOf N).nu • (parOf N).Yv - (parOf N).Xv) =
      (1 / ⟪x 5 - x 1, x 5 - x 1⟫) •
        (⟪x 4 - x 1, x 5 - x 1⟫ • (x 5 - x 1) - ⟪x 5 - x 1, x 5 - x 1⟫ • (x 4 - x 1)) := by
    rw [vec_sub, vec_smul, dY N hha, dX N hha, hnu']
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [gram_eq, dA N hha hck, hv, real_inner_smul_right]
  have := hAXp h1
  apply div_nonneg _ hY.le
  exact mul_nonneg (by positivity) this

theorem fld_hW18 (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hCR : CoreRows.CoreRowsNT N) :
    (parOf N).gram ((parOf N).Ov - (parOf N).Zv) ((parOf N).Xv + (parOf N).lam18 • (parOf N).Yv) ≤ 0 := by
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, -, -, -, -, -, -, h18, -⟩ := hC
  have hlam : (parOf N).lam18 = (N.b0 * (1 - N.h2) + -N.b2 * (1 - N.h0)) /
      -(-N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0)) := by
    simp only [Par.lam18, Par.n, sa N hha, sb N hha, sc N, se N hck, pk, ph]
    congr 1; ring
  have hv1 : vec N ((parOf N).Ov - (parOf N).Zv) = x 0 - x 3 := by
    rw [vec_sub, dO N hha, dZ N hha]; abel
  have hv2 : vec N ((parOf N).Xv + (parOf N).lam18 • (parOf N).Yv) =
      (x 4 - x 1) + (parOf N).lam18 • (x 5 - x 1) := by
    rw [vec_add, vec_smul, dX N hha, dY N hha]
  rw [gram_eq, hv1, hv2, hlam]
  exact div_nonpos_of_nonpos_of_nonneg (h18 hk) (YY_pos N).le

theorem fld_hτ (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hTau : WallTau.WallTauNT N) :
    (parOf N).tau < 1 + (parOf N).f := by
  have hv := hTau hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 hk
  have hg := pos_g N hck
  have hg0 := hg.ne'
  have hh := N.hh0
  have hh0 := hh.ne'
  have hid : vDG3 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t =
      (1 + -N.a2 - N.h2) * N.h0 * (1 + (parOf N).f - (parOf N).tau) := by
    simp only [vDG3, Par.tau, pδ, pf, ph]; field_simp; ring
  rw [hid] at hv
  have := (mul_pos_iff_of_pos_left (mul_pos hg hh)).1 hv
  linarith

theorem dg_alg (Rs R ε τ f l r M L : ℝ) (hD : 0 < 1 + f - τ)
    (hRsD : Rs * (1 + f - τ) = R * (1 + f) + ε * τ) (hRr : R * r = 1) (hεr : ε * r = l)
    (hq : Rs * r * M ≤ L) : (1 + l) * τ * M ≤ (L - M) * (1 + f - τ) := by
  have h1 := mul_le_mul_of_nonneg_right hq hD.le
  have h2 : Rs * r * M * (1 + f - τ) = ((1 + f) + l * τ) * M := by
    linear_combination (r * M) * hRsD + ((1 + f) * M) * hRr + (τ * M) * hεr
  nlinarith [h1, h2]

theorem fld_hDG (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hQ : WallQuadRow.WallQuadRowNT N) (hτ : (parOf N).tau < 1 + (parOf N).f) :
    (parOf N).S * (parOf N).tau * (parOf N).M ≤
      ((parOf N).L - (parOf N).M) * (1 + (parOf N).f - (parOf N).tau) := by
  have hY := YY_pos N
  have hYne := hY.ne'
  have hg := pos_g N hck
  have hg0 := hg.ne'
  have hh0 := N.hh0.ne'
  have hd : -N.a0 - N.h0 ≠ 0 := (sub_pos.2 hha).ne'
  have hs1 : N.s - 1 ≠ 0 := (sub_pos.2 hB.1).ne'
  have e1 : WallQuadRow.tau_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 = (parOf N).tau := by
    simp only [WallQuadRow.tau_of, WallQuadRow.del_of, WallQuadRow.g_of, Par.tau, pδ, pf, ph]
    ring
  have e2 : WallQuadRow.f_of (-N.a2) (-N.b2) N.h2 = (parOf N).f := by
    simp only [WallQuadRow.f_of, WallQuadRow.g_of, pf]
  have hq : WallQuadRow.Rstar_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s *
      ⟪(N.s - 1) • (x 4 - x 1) + WallQuadRow.E_of (-N.a2) (-N.b2) N.h2 N.s • (x 5 - x 1),
        x 3 - x 4⟫ ≤ ⟪x 3 - x 4, x 3 - x 4⟫ :=
    hQ hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 (by rw [e1, e2]; exact hτ)
  have hE : WallQuadRow.E_of (-N.a2) (-N.b2) N.h2 N.s = (N.s - 1) * (parOf N).f := by
    simp only [WallQuadRow.E_of, WallQuadRow.u_of, WallQuadRow.g_of, WallQuadRow.eps_of, pf]
    field_simp
  have hFH : (N.s - 1) • (x 4 - x 1) + WallQuadRow.E_of (-N.a2) (-N.b2) N.h2 N.s • (x 5 - x 1) =
      (parOf N).r • Fv N := by
    rw [hE, pr, mul_smul (N.s - 1) (parOf N).l (Fv N), hlF N hha]; module
  have hM : (parOf N).M * ⟪x 5 - x 1, x 5 - x 1⟫ = ⟪Fv N, x 3 - x 4⟫ := by
    show ⟪Fv N, x 3 - x 4⟫ / _ * _ = _; field_simp
  have hL : (parOf N).L * ⟪x 5 - x 1, x 5 - x 1⟫ = ⟪x 3 - x 4, x 3 - x 4⟫ := by
    show ⟪x 3 - x 4, x 3 - x 4⟫ / _ * _ = _; field_simp
  rw [hFH, real_inner_smul_left, ← hM, ← hL] at hq
  have hq' : WallQuadRow.Rstar_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s * (parOf N).r *
      (parOf N).M ≤ (parOf N).L := by
    refine le_of_mul_le_mul_right ?_ hY
    nlinarith [hq]
  have hDpos : 0 < 1 + (parOf N).f - (parOf N).tau := by linarith
  have hDne : 1 + WallQuadRow.f_of (-N.a2) (-N.b2) N.h2 -
      WallQuadRow.tau_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 ≠ 0 := by
    rw [e1, e2]; exact hDpos.ne'
  have hRsD : WallQuadRow.Rstar_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s *
      (1 + (parOf N).f - (parOf N).tau) =
      WallQuadRow.R_of (-N.a0) N.h0 N.s * (1 + (parOf N).f) +
        WallQuadRow.eps_of N.s * (parOf N).tau := by
    rw [← e1, ← e2]; unfold WallQuadRow.Rstar_of; field_simp
  have hRr : WallQuadRow.R_of (-N.a0) N.h0 N.s * (parOf N).r = 1 := by
    simp only [WallQuadRow.R_of, WallQuadRow.r_of, WallQuadRow.eps_of, pr, pl]
    field_simp
  have hεr : WallQuadRow.eps_of N.s * (parOf N).r = (parOf N).l := by
    simp only [WallQuadRow.eps_of, pr]
    field_simp
  have := dg_alg _ _ _ _ _ _ _ _ _ hDpos hRsD hRr hεr hq'
  simpa only [Par.S] using this

end Minimality.H29.WallG10T

namespace Minimality.H29.WallG10T.LB
open Minimality.H29.WallG10 Minimality.H29.WallG10.LB

lemma sup'_div (f : Fin 7 → ℝ) {m : ℝ} (hm : 0 < m) :
    univ.sup' univ_nonempty (fun i => f i / m) = univ.sup' univ_nonempty f / m := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty f
  apply le_antisymm
  · apply Finset.sup'_le; intro j hj
    exact div_le_div_of_nonneg_right (Finset.le_sup' f hj) hm.le
  · rw [hi]; exact Finset.le_sup' (fun i => f i / m) (Finset.mem_univ i)

lemma inf'_div (f : Fin 7 → ℝ) {m : ℝ} (hm : 0 < m) :
    univ.inf' univ_nonempty (fun i => f i / m) = univ.inf' univ_nonempty f / m := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' univ_nonempty f
  apply le_antisymm
  · rw [hi]; exact Finset.inf'_le (fun i => f i / m) (Finset.mem_univ i)
  · apply Finset.le_inf'; intro j hj
    exact div_le_div_of_nonneg_right (Finset.inf'_le f hj) hm.le

lemma expand3 (X Y P : ℝ³) (α β γ α' β' γ' : ℝ) :
    ⟪α • X + β • Y + γ • P, α' • X + β' • Y + γ' • P⟫ =
      α * α' * ⟪X, X⟫ + (α * β' + β * α') * ⟪X, Y⟫ + (α * γ' + γ * α') * ⟪X, P⟫
      + β * β' * ⟪Y, Y⟫ + (β * γ' + γ * β') * ⟪Y, P⟫ + γ * γ' * ⟪P, P⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm X Y, real_inner_comm X P, real_inner_comm Y P]
  ring

lemma ival_eq (P : G10.Par) (a b c e s t : ℝ) (hg : P.g = 1 + c - P.k) (hf : P.f = e / P.g)
    (hl : P.l = P.h / (a - P.h)) (hr : P.r = (s - 1) * P.l) (hJ : P.J = t - (s - 1) * P.f)
    (hδ : P.δ = 1 - b - (a - P.h) * P.f) (hh : 0 < P.h) (hg0 : 0 < P.g) (hl0 : 0 < P.l)
    (i : Fin 7) :
    Minimality.H29.WallNeedle.Ival a b P.h c e P.k s t (P.t0 / P.m) (P.m * P.x) P.w
      (P.Yp / P.m) i = P.Ivec i / P.m := by
  have hah : a - P.h = P.h / P.l := by
    have : a - P.h ≠ 0 := by
      intro h0; rw [h0, div_zero] at hl; linarith
    rw [hl]; field_simp
  have hm : P.m = P.g * P.l := rfl
  have hq : P.q = P.m - P.l := rfl
  have hnu : P.nu = P.l * P.x - P.f := rfl
  have hgo : Minimality.H29.WallNeedle.g_of c P.k = P.g := by
    simp [Minimality.H29.WallNeedle.g_of, hg]
  have hgl : P.g ≠ 0 := hg0.ne'
  have hll : P.l ≠ 0 := hl0.ne'
  have hhh : P.h ≠ 0 := hh.ne'
  have hmo : Minimality.H29.WallNeedle.m_of a P.h c P.k = P.h / (P.l * P.g) := by
    simp only [Minimality.H29.WallNeedle.m_of, hgo, hah]; field_simp
  have hfo : Minimality.H29.WallNeedle.f_of c P.k = 1 / P.g := by
    simp only [Minimality.H29.WallNeedle.f_of, hgo]
  have hlo : Minimality.H29.WallNeedle.l_of c P.k = 1 - 1 / P.g := by
    simp only [Minimality.H29.WallNeedle.l_of, hfo]
  have hSo : Minimality.H29.WallNeedle.S_of c P.k s = s / P.g := by
    simp only [Minimality.H29.WallNeedle.S_of, hgo]
  have hδo : Minimality.H29.WallNeedle.δ_of a b P.h c e P.k = P.δ := by
    simp only [Minimality.H29.WallNeedle.δ_of, hmo, hδ, hah, hf]; field_simp
  fin_cases i
  · simp only [Minimality.H29.WallNeedle.Ival, hmo, hδo, hfo, hlo, hSo, G10.Par.Ivec]
    simp [hm, hnu]
    field_simp
    try ring
  · simp [Minimality.H29.WallNeedle.Ival, G10.Par.Ivec]
  · simp only [Minimality.H29.WallNeedle.Ival, hmo, hδo, hfo, hlo, hSo, G10.Par.Ivec]
    simp [hm, hnu, hq, hf]
    field_simp
    try ring
  · simp only [Minimality.H29.WallNeedle.Ival, hmo, hδo, hfo, hlo, hSo, G10.Par.Ivec]
    simp [hm, hnu, hq, hf]
    field_simp
    try ring
  · simp only [Minimality.H29.WallNeedle.Ival, hmo, hδo, hfo, hlo, hSo, G10.Par.Ivec]
    simp [hm, hnu, hq, hf]
    field_simp
    try ring
  · simp only [Minimality.H29.WallNeedle.Ival, hmo, hδo, hfo, hlo, hSo, G10.Par.Ivec]
    simp [hm, hnu, hq, hf]
    try field_simp
  · simp only [Minimality.H29.WallNeedle.Ival, hmo, hδo, hfo, hlo, hSo, G10.Par.Ivec]
    simp [hm, hnu, hq, hf, hr, hJ]
    field_simp
    try ring


set_option maxHeartbeats 1600000 in
theorem close_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (hB : Branch N) (hk : N.h2 < 1) (hH : G10.Par.Hyp (parOf N))
    (hz : 10 ≤ 1 + -N.a2 - N.h2) : False := by
  have hz' : (parOf N).z ≤ 1 / 10 := by
    have : (parOf N).z = 1 / (1 + -N.a2 - N.h2) := rfl
    rw [this, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h1 : N.h0 ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have LtN : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hgpos : 0 < 1 + -N.a2 - N.h2 := by linarith
  have hS2 := G10.Stub2.needle_second hH hz'
  have hS3 := G10.Stub2.needle_outer hH hz'
  have hS1 := G10.Stub2.needle_inner hH hz'
  have hTr := G10.Stub.transv_pos hH
  have hMpos := G10.Stub.M_pos hH
  have hnuneg := G10.Stub2.nu_neg hH hz'
  have hp1 := G10.Stub2.p_lt1 hH hz'
  have hh0 := hH.hh0
  have hl0 := hH.hl0
  have hg1 := hH.hg1
  generalize hPa : parOf N = Pa at hH hz' hS2 hS3 hS1 hTr hMpos hnuneg hp1 hh0 hl0 hg1
  have eg : Pa.g = 1 + -N.a2 - N.h2 := by rw [← hPa]; rfl
  have ef : Pa.f = -N.b2 / Pa.g := by rw [← hPa]; rfl
  have el : Pa.l = N.h0 / (-N.a0 - N.h0) := by rw [← hPa]; rfl
  have er : Pa.r = (N.s - 1) * Pa.l := by rw [← hPa]; rfl
  have eJ : Pa.J = N.t - (N.s - 1) * Pa.f := by rw [← hPa]; rfl
  have eδ : Pa.δ = 1 - N.b0 - (-N.a0 - N.h0) * Pa.f := by rw [← hPa]; rfl
  have eh : Pa.h = N.h0 := by rw [← hPa]; rfl
  have ek : Pa.k = N.h2 := by rw [← hPa]; rfl
  have eN : Pa.N = ⟪(1 / Pa.l) • ((x 4 - x 1) + Pa.f • (x 5 - x 1)),
      (1 / Pa.l) • ((x 4 - x 1) + Pa.f • (x 5 - x 1))⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := by
    rw [← hPa]; rfl
  have eM : Pa.M = ⟪(1 / Pa.l) • ((x 4 - x 1) + Pa.f • (x 5 - x 1)), x 3 - x 4⟫
      / ⟪x 5 - x 1, x 5 - x 1⟫ := by rw [← hPa]; rfl
  have eL : Pa.L = ⟪x 3 - x 4, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := by rw [← hPa]; rfl
  have ex_ : Pa.x = ⟪(1 / Pa.l) • ((x 4 - x 1) + Pa.f • (x 5 - x 1)), x 5 - x 1⟫
      / ⟪x 5 - x 1, x 5 - x 1⟫ := by rw [← hPa]; rfl
  have ew : Pa.w = ⟪x 3 - x 4, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := by rw [← hPa]; rfl
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫ with hYYd
  set X : ℝ³ := x 4 - x 1 with hXd
  set Y : ℝ³ := x 5 - x 1 with hYd
  set Z : ℝ³ := x 3 - x 1 with hZd
  set P : ℝ³ := x 3 - x 4 with hPd
  have hZXP : Z = X + P := by rw [hZd, hXd, hPd]; abel
  have hYYne : YY ≠ 0 := hYY_pos.ne'
  set e : ℝ := -N.b2 with hed
  set g : ℝ := 1 + -N.a2 - N.h2 with hgd
  set nu : ℝ := ⟪X, Y⟫ / YY with hnud
  set v : ℝ := ⟪Z, Y⟫ / YY with hvd
  set w : ℝ := v - nu with hwd
  set x_ : ℝ := g * nu + e with hx_d
  set B : ℝ³ := (g • X + e • Y) - x_ • Y with hBd
  set H : ℝ³ := P - w • Y with hHd
  set Nn : ℝ := ⟪B, B⟫ / YY with hNnd
  set Dn : ℝ := ⟪B, H⟫ / YY with hDnd
  set Ln : ℝ := ⟪H, H⟫ / YY with hLnd
  set pn : ℝ := ⟪P, P⟫ / YY with hpnd
  set qn : ℝ := ⟪Y - X, P⟫ / YY with hqnd
  set y : ℝ := Dn / Nn with hyd
  set xx : ℝ := ⟪X, X⟫ / YY with hxxd
  set xp : ℝ := ⟪X, P⟫ / YY with hxpd
  have hXX : ⟪X, X⟫ = xx * YY := (div_mul_cancel₀ _ hYYne).symm
  have hXY : ⟪X, Y⟫ = nu * YY := (div_mul_cancel₀ _ hYYne).symm
  have hXP : ⟪X, P⟫ = xp * YY := (div_mul_cancel₀ _ hYYne).symm
  have hPP : ⟪P, P⟫ = pn * YY := (div_mul_cancel₀ _ hYYne).symm
  have hYY' : ⟪Y, Y⟫ = YY := rfl
  have hPY : ⟪P, Y⟫ = w * YY := by
    have h1 : ⟪Z, Y⟫ = v * YY := (div_mul_cancel₀ _ hYYne).symm
    have h2 : ⟪P, Y⟫ = ⟪Z, Y⟫ - ⟪X, Y⟫ := by rw [hZXP, inner_add_left]; ring
    rw [h2, h1, hXY, hwd]; ring
  have hYP : ⟪Y, P⟫ = w * YY := by rw [real_inner_comm]; exact hPY
  have ex : ∀ α β γ α' β' γ' : ℝ,
      ⟪α • X + β • Y + γ • P, α' • X + β' • Y + γ' • P⟫ / YY =
        α * α' * xx + (α * β' + β * α') * nu + (α * γ' + γ * α') * xp + β * β'
        + (β * γ' + γ * β') * w + γ * γ' * pn := by
    intro α β γ α' β' γ'
    rw [expand3, hXX, hXY, hXP, hYY', hYP, hPP]
    field_simp
  -- Lean-side quantities
  have hBc : B = g • X + (e - x_) • Y + (0 : ℝ) • P := by rw [hBd]; module
  have hHc : H = (0 : ℝ) • X + (-w) • Y + (1 : ℝ) • P := by rw [hHd]; module
  have hPc : P = (0 : ℝ) • X + (0 : ℝ) • Y + (1 : ℝ) • P := by module
  have hYc : Y = (0 : ℝ) • X + (1 : ℝ) • Y + (0 : ℝ) • P := by module
  have hYXc : Y - X = (-1 : ℝ) • X + (1 : ℝ) • Y + (0 : ℝ) • P := by module
  have hexn : e - x_ = -(g * nu) := by rw [hx_d]; ring
  have hNnE : Nn = g ^ 2 * (xx - nu ^ 2) := by
    rw [hNnd, hBc, ex, hexn]; ring
  have hDnE : Dn = g * (xp - nu * w) := by
    rw [hDnd, hBc, hHc, ex, hexn]; ring
  have hLnE : Ln = pn - w ^ 2 := by
    rw [hLnd, hHc, ex]; ring
  have hqnE : qn = w - xp := by
    have : ⟪Y - X, P⟫ = ⟪Y, P⟫ - ⟪X, P⟫ := inner_sub_left _ _ _
    rw [hqnd, this, hYP, hXP]; field_simp
  -- Astra-side quantities
  have hF : (1 / Pa.l) • (X + Pa.f • Y) = (1 / Pa.l) • X + (Pa.f / Pa.l) • Y + (0 : ℝ) • P := by
    module
  have hlN : Pa.l ^ 2 * Pa.N = xx + 2 * Pa.f * nu + Pa.f ^ 2 := by
    rw [eN, hF, ex]; field_simp; ring
  have hlM : Pa.l * Pa.M = xp + Pa.f * w := by
    have h := ex (1 / Pa.l) (Pa.f / Pa.l) 0 0 0 1
    rw [← hPc] at h
    rw [eM, hF, h]; field_simp; ring
  have hlx : Pa.l * Pa.x = nu + Pa.f := by
    have h := ex (1 / Pa.l) (Pa.f / Pa.l) 0 0 1 0
    rw [← hYc] at h
    rw [ex_, hF, h]; field_simp; ring
  have hLA : Pa.L = pn := by rw [eL]
  have hwA : Pa.w = w := by
    rw [ew, hPY]; field_simp
  have hm_def : Pa.m = Pa.g * Pa.l := rfl
  have hmpos : 0 < Pa.m := by rw [hm_def]; exact mul_pos (by linarith) hl0
  have hgf : g * Pa.f = e := by rw [ef, ← eg]; field_simp
  have hNpE : Pa.l ^ 2 * Pa.Np = xx - nu ^ 2 := by
    have : Pa.Np = Pa.N - Pa.x ^ 2 := rfl
    rw [this]; linear_combination hlN - (Pa.l * Pa.x + nu + Pa.f) * hlx
  have hMpE : Pa.l * Pa.Mp = xp - nu * w := by
    have : Pa.Mp = Pa.M - Pa.x * Pa.w := rfl
    rw [this, hwA]; linear_combination hlM - w * hlx
  have hLpE : Pa.Lp = pn - w ^ 2 := by
    show Pa.L - Pa.w ^ 2 = _
    rw [hLA, hwA]
  have hNnA : Nn = Pa.m ^ 2 * Pa.Np := by
    rw [hNnE, hm_def, eg]; linear_combination (-(g ^ 2)) * hNpE
  have hDnA : Nn = Nn → Dn = Pa.m * Pa.Mp := fun _ => by
    rw [hDnE, hm_def, eg]; linear_combination (-g) * hMpE
  have hDnA' := hDnA rfl
  have hxe : x_ = Pa.m * Pa.x := by
    rw [hx_d, hm_def, eg]; linear_combination (-g) * hlx - hgf
  have hwe : w = Pa.w := hwA.symm
  have hye : y = Pa.Yp / Pa.m := by
    have : Pa.Yp = Pa.Mp / Pa.Np := rfl
    have hNp := hS2.1
    rw [hyd, hDnA', hNnA, this]; field_simp
  have hIval : Minimality.H29.WallNeedle.Ival (-N.a0) N.b0 N.h0 (-N.a2) e N.h2 N.s N.t
      (Pa.t0 / Pa.m) x_ w y = fun i => Pa.Ivec i / Pa.m := by
    funext i
    rw [hxe, hwe, hye]
    have hIv := ival_eq Pa (-N.a0) N.b0 (-N.a2) e N.s N.t (by rw [ek]; exact eg) ef
      (by rw [eh]; exact el) er eJ (by rw [eh]; exact eδ) hh0 (by linarith) hl0 i
    rw [eh, ek] at hIv
    exact hIv
  have hΔ : Minimality.H29.WallNeedle.Δ_of (-N.a0) N.b0 N.h0 (-N.a2) e N.h2 N.s N.t
      (Pa.t0 / Pa.m) x_ w y
      = (univ.sup' univ_nonempty Pa.Ivec - univ.inf' univ_nonempty Pa.Ivec) / Pa.m := by
    simp only [Minimality.H29.WallNeedle.Δ_of]
    rw [hIval, sup'_div _ hmpos, inf'_div _ hmpos]; ring
  have hNp := hS2.1
  have hMp := hTr.2.1
  have hy_pos : 0 < Pa.y := div_pos hMpos hH.hN0
  have hρpos : 0 < Pa.rhoLo := by
    unfold G10.Par.rhoLo
    exact mul_pos (by unfold G10.Par.nu at hnuneg ⊢; linarith) (Real.sqrt_pos.2 (by linarith [hp1.2]))
  have hmu : √(Dn / (y + (Pa.t0 / Pa.m) ^ 2 * Dn)) *
      Minimality.H29.WallNeedle.Δ_of (-N.a0) N.b0 N.h0 (-N.a2) e N.h2 N.s N.t
      (Pa.t0 / Pa.m) x_ w y ≤ 543 / 1000 * Pa.y * Pa.rhoLo := by
    rw [hΔ]
    have hkey : Dn / (y + (Pa.t0 / Pa.m) ^ 2 * Dn) =
        Pa.m ^ 2 * (Pa.Np / (1 + Pa.t0 ^ 2 * Pa.Np)) := by
      have hd : 0 < 1 + Pa.t0 ^ 2 * Pa.Np := by positivity
      rw [hyd, hDnA', hNnA]
      field_simp
    rw [hkey, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmpos.le]
    calc Pa.m * √(Pa.Np / (1 + Pa.t0 ^ 2 * Pa.Np)) *
          ((univ.sup' univ_nonempty Pa.Ivec - univ.inf' univ_nonempty Pa.Ivec) / Pa.m)
        = √(Pa.Np / (1 + Pa.t0 ^ 2 * Pa.Np)) *
          (univ.sup' univ_nonempty Pa.Ivec - univ.inf' univ_nonempty Pa.Ivec) := by
          field_simp
      _ ≤ _ := hS1
  have hQ : (max (1 : ℝ) N.h2) ^ 2 * (Ln - Dn ^ 2 / Nn) ≤
      (1 - 5435 / 10000 * Pa.y) ^ 2 * pn := by
    have h2 : (Pa.m * Pa.Mp) ^ 2 / (Pa.m ^ 2 * Pa.Np) = Pa.Mp ^ 2 / Pa.Np := by
      field_simp
    have h3 : Ln - Dn ^ 2 / Nn = Pa.Lp - Pa.Mp ^ 2 / Pa.Np := by
      rw [hDnA', hNnA, h2, hLnE, hLpE]
    rw [max_eq_left hk.le, one_pow, one_mul, h3, ← hLA]
    exact hS2.2.2.2
  have hq : (1 + Pa.f) * Pa.w - Pa.l * Pa.M = w - xp := by
    rw [hwA]; linear_combination (-1) * hlM
  have hpnpos : 0 < pn := by rw [← hLA]; exact hS2.2.1
  have hρ : Pa.rhoLo ≤ √(⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P,
      (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P⟫ / YY) := by
    have hc : ⟪Y - X, P⟫ / ⟪P, P⟫ = (w - xp) / pn := by
      have : ⟪Y - X, P⟫ = (w - xp) * YY := by rw [inner_sub_left, hYP, hXP]; ring
      rw [this, hPP]; field_simp
    have hvec : (Y - X) - ((w - xp) / pn) • P =
        (-1 : ℝ) • X + (1 : ℝ) • Y + (-((w - xp) / pn)) • P := by module
    rw [hc, hvec, ex]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    have h := hS3.2.2.2
    have hgram : Pa.gram (Pa.Yv - Pa.Xv) (Pa.Yv - Pa.Xv) = xx - 2 * nu + 1 := by
      simp [G10.Par.gram, G10.Par.Yv, G10.Par.Xv]
      linear_combination hlN - 2 * (1 + Pa.f) * hlx
    rw [hgram, hq, hLA] at h
    refine le_trans h (le_of_eq ?_)
    field_simp
    ring
  have hE : max (1 : ℝ) (qn / pn) - min 0 (qn / pn) ≤ 1 := by
    have hq0 : 0 ≤ qn := by rw [hqnE, ← hq]; exact hS3.2.1
    have hq1 : qn ≤ pn := by rw [hqnE, ← hq, ← hLA]; exact hS3.2.2.1
    have h0 : 0 ≤ qn / pn := div_nonneg hq0 hpnpos.le
    have h1' : qn / pn ≤ 1 := (div_le_one hpnpos).2 hq1
    rw [max_eq_left h1', min_eq_left h0]; norm_num
  have hgap : (1 - 5435 / 10000 * Pa.y) * Pa.rhoLo + 543 / 1000 * Pa.y * Pa.rhoLo * 1 <
      Pa.rhoLo := by
    linarith [mul_pos hy_pos hρpos]
  have hNnpos : 0 < Nn := by rw [hNnA]; exact mul_pos (pow_pos hmpos 2) hNp
  have hDnpos : 0 < Dn := by rw [hDnA']; exact mul_pos hmpos hMp
  have hBA : BoxApplies (univ.image x) :=
    WallNeedle.boxApplies_of_needle_gram N LtN (by rw [← eh]; exact hh0.le) h1
      (by have := hH.hhk; rw [eh, ek] at this; linarith) hgpos
      (lam := Pa.t0 / Pa.m) (μ_fac := 543 / 1000 * Pa.y * Pa.rhoLo)
      (w_fac := 1 - 5435 / 10000 * Pa.y) (ρ_lo := Pa.rhoLo) (E_fac := 1)
      (mul_pos (mul_pos (by norm_num) hy_pos) hρpos).le hS2.2.2.1 hρpos (le_refl 1) hYY_pos
      hNnpos hDnpos hpnpos hQ hmu hρ hE hgap
  exact hN.2 (Minimality.isRupert_of_boxApplies (univ.image x)
    ((not_coplanar_iff_interior_convexHull_nonempty _).mp hN.1) hBA)

end Minimality.H29.WallG10T.LB

namespace Minimality.H29.WallG10T
open Minimality.H29.WallG10

set_option maxHeartbeats 1600000 in
theorem wallG10_ofT {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x))
    (hD : StageGDomain N) (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGN : WallA185.WallGNN N)
    (hOS : OrdStrict.WallOrdSN N) (hK2S : Consolidate.WallK2SNT N) (hM : WallM.WallMN1T N)
    (hUU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) +
        N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)))
    (hCR : CoreRows.CoreRowsNT N) (hPV : PerpV.WallPerpVNT N) (hTau : WallTau.WallTauNT N) :
    WallG10NT N := by
  intro hs1 hq hJ hm1ne hk
  have hB : Branch N := ⟨hs1, hq, hJ, hm1ne⟩
  by_contra hz
  push Not at hz
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have h1 : N.h0 ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := Edge34.hk_of H h1 hq
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hq]) hhk
  obtain ⟨hgn1, hgn2⟩ := hGN hs1 hq hJ
  have hck : N.h2 < -N.a2 := by
    have h1' : 0 < (N.s - 1) * -N.b2 := mul_pos (by linarith only [hs1]) H.he
    have h2' : 0 < N.t * (-N.a2 - N.h2) := by linarith only [hgn1, h1']
    linarith only [pos_of_mul_pos_right h2' H.ht.le]
  have hHM : N.h2 * N.b0 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    have := hMH (by linarith only [hs1]) (by linarith only [hq]) hhk
    linarith [mul_comm N.b0 N.h2]
  have hordS : (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) <
      N.s * (N.h2 * N.b0 + N.h0 * -N.b2 - N.h2 + N.h0) := by
    have := hOS (by linarith only [hs1]) hq hJ; linarith
  have hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 := by
    have LtN : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact WallGN.CP_nonpos N hN hD.hOB LtN H (by linarith only [hs1]) ht hhk hha hHM hordS
  have hK2S' : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0) :=
    fun a b c e => ⟨(hK2S a b c e).1, fun hk' => ⟨((hK2S a b c e).2 hk').1, ((hK2S a b c e).2 hk').2.1⟩⟩
  have hδ := fld_hδ0 N hN hD hB hA hGN hK2S hM hUU
  have hQ : WallQuadRow.WallQuadRowNT N :=
    WallQuadRow.wallQuadRow_ofT N hN hD ht hA hGN hUU hK2S'
      (fun _ _ _ _ => by
        have := hδ
        rw [parOf_δ] at this
        simp only [WallQuadRow.del_of, WallQuadRow.g_of, mul_div_assoc]
        exact this)
      (fun _ _ _ _ => by linarith only [hhk, hk])
  have hτ := fld_hτ N hN hD ht hB hk hha hck hTau
  have hH : G10.Par.Hyp (parOf N) :=
    ⟨fld_hh0 N hD, fld_hhk N hN hD hB, fld_hk1 N hk, fld_hl0 N hN hD hB hA, fld_hg1 N hB hGN hD,
     fld_hf0 N hB hGN hD, fld_hr0 N hN hD hB hA, fld_hr1 N hN hD hB hA hGN,
     fld_hd0 N hN hD hB hA hK2S, hδ, fld_hqJ N hN hD hB hA hGN, fld_hca N hB hk hK2S hN hD hA,
     fld_hb0 N hD hN hB hA, fld_hba N hD hN hB hk hA hK2S, fld_ht1 N hN hD hB hA ht,
     fld_hden N hN hD hB hA, fld_psd N, fld_hN0 N hN hD ht hB hk hha hck,
     fld_hQZ N hN hD ht hB hk hha hck hCR, fld_hwx N hN hD ht hB hk hha hck hCR,
     fld_haZ N hN hD ht hB hk hha hck hCR, fld_hOYP N hN hD ht hB hk hha hck hCR,
     fld_hOAP N hN hD ht hB hk hha hck hCR, fld_hYQP N hN hD ht hB hk hha hck hCP,
     fld_hXQ N hN hD ht hB hk hha hck, fld_hZV N hN hD ht hB hk hha hck hCR,
     fld_hXV N hN hD ht hB hk hha hck hPV, fld_hAZOA N hN hD ht hB hk hha hck hCR,
     fld_hAXAZ N hN hD ht hB hk hha hck hCR, fld_hnuneg N hN hD ht hB hk hha hck hCR,
     fld_hnupos N hN hD ht hB hk hha hck hCR, hτ,
     fld_hDG N hN hD ht hB hk hha hck hQ hτ, fld_hW18 N hN hD ht hB hk hha hck hCR⟩
  exact LB.close_of N hN hD ht hB hk hH hz

end Minimality.H29.WallG10T
