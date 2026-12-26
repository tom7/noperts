module

public import MathlibSubset
public import Minimality.Type29.G10Chain
public import Minimality.Type29.G10LeanDefs
public import Minimality.Type29.Transport
public import Minimality.Type29.WallQuadRow
public import Minimality.Type29.WallTau

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallG10

section
variable {x : Fin 7 → ℝ³}

private theorem parOf_h (N : NF29 x) : (parOf N).h = N.h0 := rfl
private theorem parOf_k (N : NF29 x) : (parOf N).k = N.h2 := rfl

private theorem parOf_l (N : NF29 x) : (parOf N).l = N.h0 / (-N.a0 - N.h0) := rfl
private theorem parOf_g (N : NF29 x) : (parOf N).g = 1 + -N.a2 - N.h2 := rfl
private theorem parOf_f (N : NF29 x) : (parOf N).f = -N.b2 / (1 + -N.a2 - N.h2) := rfl
private theorem parOf_r (N : NF29 x) : (parOf N).r = (N.s - 1) * (N.h0 / (-N.a0 - N.h0)) := rfl
private theorem parOf_J (N : NF29 x) : (parOf N).J = N.t - (N.s - 1) * (-N.b2 / (1 + -N.a2 - N.h2)) := rfl
theorem parOf_δ (N : NF29 x) : (parOf N).δ =
    1 - N.b0 - (-N.a0 - N.h0) * (-N.b2 / (1 + -N.a2 - N.h2)) := rfl

private theorem parOf_a (N : NF29 x) (h0 : 0 < N.h0) (hha : N.h0 < -N.a0) : (parOf N).a = -N.a0 := by
  have : -N.a0 - N.h0 ≠ 0 := by linarith
  simp only [G10.Par.a, G10.Par.S, parOf_h, parOf_l]
  field_simp; ring

private theorem parOf_b (N : NF29 x) (h0 : 0 < N.h0) (hha : N.h0 < -N.a0) : (parOf N).b = N.b0 := by
  have : -N.a0 - N.h0 ≠ 0 := by linarith
  simp only [G10.Par.b, parOf_h, parOf_l, parOf_δ, parOf_f]
  field_simp; ring

private theorem parOf_c (N : NF29 x) : (parOf N).c = -N.a2 := by
  simp only [G10.Par.c, parOf_g, parOf_k]; ring

private theorem parOf_t (N : NF29 x) (h0 : 0 < N.h0) (hha : N.h0 < -N.a0) : (parOf N).t = N.t := by
  have : -N.a0 - N.h0 ≠ 0 := by linarith
  simp only [G10.Par.t, parOf_r, parOf_l, parOf_J, parOf_f]
  field_simp; ring

theorem fld_hh0 (N : NF29 x) (hD : StageGDomain N) : 0 < (parOf N).h := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  exact H.hh

theorem fld_hhk (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (hB : WallG10T.Branch N) : (parOf N).h < (parOf N).k := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  exact Edge34.hk_of H h1 hB.2.1

theorem fld_hk1 (N : NF29 x) (hk : N.h2 < 1) : (parOf N).k < 1 := hk

theorem fld_hl0 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (hB : WallG10T.Branch N) (hA : ChamberHA.WallHAN N) : 0 < (parOf N).l := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  rw [parOf_l]; exact div_pos H.hh (by linarith)

theorem fld_hg1 (N : NF29 x) (hB : WallG10T.Branch N) (hGN : WallA185.WallGNN N)
    (hD : StageGDomain N) : 1 < (parOf N).g := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  obtain ⟨hgn1, _⟩ := hGN hB.1 hB.2.1 hB.2.2.1
  have h1' : 0 < (N.s - 1) * -N.b2 := mul_pos (by linarith only [hB.1]) H.he
  have h2' : 0 < N.t * (-N.a2 - N.h2) := by linarith only [hgn1, h1']
  have := pos_of_mul_pos_right h2' H.ht.le
  rw [parOf_g]; linarith

theorem fld_hf0 (N : NF29 x) (hB : WallG10T.Branch N) (hGN : WallA185.WallGNN N)
    (hD : StageGDomain N) : 0 < (parOf N).f := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have hg := fld_hg1 N hB hGN hD
  rw [parOf_g] at hg
  rw [parOf_f]; exact div_pos H.he (by linarith)

theorem fld_hr0 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (hB : WallG10T.Branch N) (hA : ChamberHA.WallHAN N) : 0 < (parOf N).r := by
  have hl := fld_hl0 N hN hD hB hA
  rw [parOf_l] at hl
  rw [parOf_r]; exact mul_pos (by linarith only [hB.1]) hl

theorem fld_hr1 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (hB : WallG10T.Branch N) (hA : ChamberHA.WallHAN N) (hGN : WallA185.WallGNN N) :
    (parOf N).r < 1 := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  obtain ⟨_, hgn2⟩ := hGN hB.1 hB.2.1 hB.2.2.1
  have hp : 0 < -N.a0 - N.h0 := by linarith
  rw [parOf_r, ← mul_div_assoc, div_lt_one hp]
  nlinarith only [hgn2]

theorem fld_hd0 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (hB : WallG10T.Branch N) (hA : ChamberHA.WallHAN N) (hK2S : Consolidate.WallK2SNT N) : 0 < (parOf N).d := by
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

theorem fld_hδ0 (N : NF29 x) (hD : StageGDomain N)
    (hB : WallG10T.Branch N) (hGN : WallA185.WallGNN N)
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

theorem fld_hqJ (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (hB : WallG10T.Branch N) (hA : ChamberHA.WallHAN N) (hGN : WallA185.WallGNN N) :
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

theorem fld_hca (N : NF29 x) (hB : WallG10T.Branch N) (hk : N.h2 < 1) (hK2S : Consolidate.WallK2SNT N)
    (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (hA : ChamberHA.WallHAN N) :
    (parOf N).c < (parOf N).a := by
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  have h0 := fld_hh0 N hD
  rw [parOf_c, parOf_a N h0 hha]
  exact ((hK2S hB.1 hB.2.1 hB.2.2.1 hB.2.2.2).2 hk).2.1

theorem fld_hb0 (N : NF29 x) (hD : StageGDomain N) (hN : IsFirstOrderNopert (univ.image x))
    (hB : WallG10T.Branch N) (hA : ChamberHA.WallHAN N) : 0 < (parOf N).b := by
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  rw [parOf_b N (fld_hh0 N hD) hha]; exact H.hb

theorem fld_hba (N : NF29 x) (hD : StageGDomain N) (hN : IsFirstOrderNopert (univ.image x))
    (hB : WallG10T.Branch N) (hk : N.h2 < 1) (hA : ChamberHA.WallHAN N) (hK2S : Consolidate.WallK2SNT N) :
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

theorem fld_ht1 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (hB : WallG10T.Branch N) (hA : ChamberHA.WallHAN N) (ht : N.t < 1) : (parOf N).t < 1 := by
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  rw [parOf_t N (fld_hh0 N hD) hha]; exact ht

theorem fld_hden (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (hB : WallG10T.Branch N) (hA : ChamberHA.WallHAN N) :
    0 < (parOf N).c * (1 - (parOf N).h) - (parOf N).a * (parOf N).n := by
  have hhk := fld_hhk N hN hD hB
  have hha : N.h0 < -N.a0 := hA.ha (by linarith only [hB.2.1]) hhk
  simp only [G10.Par.n, parOf_k, parOf_h]
  rw [parOf_c, parOf_a N (fld_hh0 N hD) hha]
  have := hB.2.1
  nlinarith only [this]

end
end Minimality.H29.WallG10

namespace Minimality.H29.WallG10
open G10

variable {x : Fin 7 → ℝ³}

private theorem YY_pos (N : NF29 x) : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
  real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))

private theorem pl (N : NF29 x) : (parOf N).l = N.h0 / (-N.a0 - N.h0) := rfl
private theorem pg (N : NF29 x) : (parOf N).g = 1 + -N.a2 - N.h2 := rfl
private theorem pf (N : NF29 x) : (parOf N).f = -N.b2 / (1 + -N.a2 - N.h2) := rfl
private theorem pk (N : NF29 x) : (parOf N).k = N.h2 := rfl
private theorem pJ (N : NF29 x) : (parOf N).J = N.t - (N.s - 1) * (parOf N).f := rfl
private theorem pδ (N : NF29 x) : (parOf N).δ = 1 - N.b0 - (-N.a0 - N.h0) * (parOf N).f := rfl
private theorem ph (N : NF29 x) : (parOf N).h = N.h0 := rfl
theorem pr (N : NF29 x) : (parOf N).r = (N.s - 1) * (parOf N).l := rfl

private theorem ne_l (N : NF29 x) (hha : N.h0 < -N.a0) : (parOf N).l ≠ 0 := by
  rw [pl]; exact div_ne_zero N.hh0.ne' (sub_pos.2 hha).ne'

private theorem pos_g (N : NF29 x) (hck : N.h2 < -N.a2) : 0 < 1 + -N.a2 - N.h2 := by linarith

private theorem sa (N : NF29 x) (hha : N.h0 < -N.a0) : (parOf N).a = -N.a0 := by
  have h1 : -N.a0 - N.h0 ≠ 0 := (sub_pos.2 hha).ne'
  have h2 := N.hh0.ne'
  simp only [Par.a, Par.S, pl, ph]; field_simp; ring

private theorem sb (N : NF29 x) (hha : N.h0 < -N.a0) : (parOf N).b = N.b0 := by
  have h1 : -N.a0 - N.h0 ≠ 0 := (sub_pos.2 hha).ne'
  have h2 := N.hh0.ne'
  simp only [Par.b, pδ, pl, ph]; field_simp; ring

private theorem sc (N : NF29 x) : (parOf N).c = -N.a2 := by
  simp only [Par.c, pg, pk]; ring

private theorem se (N : NF29 x) (hck : N.h2 < -N.a2) : (parOf N).e = -N.b2 := by
  have h1 := (pos_g N hck).ne'
  simp only [Par.e, pg, pf]; field_simp

/-- The frame vector `F`. -/
noncomputable def Fv (N : NF29 x) : ℝ³ := (1 / (parOf N).l) • ((x 4 - x 1) + (parOf N).f • (x 5 - x 1))

noncomputable def vec (N : NF29 x) (u : Fin 3 → ℝ) : ℝ³ :=
  u 0 • Fv N + u 1 • (x 3 - x 4) + u 2 • (x 5 - x 1)

private theorem vec_add (N : NF29 x) (u v : Fin 3 → ℝ) : vec N (u + v) = vec N u + vec N v := by
  simp only [vec, Pi.add_apply]; module
private theorem vec_sub (N : NF29 x) (u v : Fin 3 → ℝ) : vec N (u - v) = vec N u - vec N v := by
  simp only [vec, Pi.sub_apply]; module
private theorem vec_smul (N : NF29 x) (c : ℝ) (u : Fin 3 → ℝ) : vec N (c • u) = c • vec N u := by
  simp only [vec, Pi.smul_apply, smul_eq_mul]; module
private theorem vec_mk (N : NF29 x) (a b c : ℝ) :
    vec N ![a, b, c] = a • Fv N + b • (x 3 - x 4) + c • (x 5 - x 1) := by
  simp [vec]

private theorem gram_eq (N : NF29 x) (u v : Fin 3 → ℝ) :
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

private theorem hlF (N : NF29 x) (hha : N.h0 < -N.a0) :
    (parOf N).l • Fv N = (x 4 - x 1) + (parOf N).f • (x 5 - x 1) := by
  simp only [Fv, smul_smul, mul_one_div_cancel (ne_l N hha), one_smul]

theorem hx0 (N : NF29 x) : x 0 - x 1 =
    N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by
  rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [Minimality.nfP]; module
theorem hx2 (N : NF29 x) : x 2 - x 1 =
    N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by
  rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [Minimality.nfP]; module
private theorem hx6 (N : NF29 x) : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by
  rw [N.x6, N.x1, N.x4, N.x5]; simp only [Minimality.nfP]; module

section dict
variable (N : NF29 x) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
include hha

private theorem dX : vec N (parOf N).Xv = x 4 - x 1 := by
  have : (parOf N).Xv = ![(parOf N).l, 0, -(parOf N).f] := rfl
  rw [this, vec_mk, hlF N hha]; module

private theorem dZ : vec N (parOf N).Zv = x 3 - x 1 := by
  have : (parOf N).Zv = ![(parOf N).l, 1, -(parOf N).f] := rfl
  rw [this, vec_mk, hlF N hha]; module

omit hha in
private theorem dY : vec N (parOf N).Yv = x 5 - x 1 := by
  have : (parOf N).Yv = ![0, 0, 1] := rfl
  rw [this, vec_mk]; module

omit hha in
private theorem dP : vec N (parOf N).Pv = x 3 - x 4 := by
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

private theorem dO : vec N (parOf N).Ov = x 0 - x 1 := by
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

private theorem dQ : vec N (parOf N).Qv = x 6 - x 1 := by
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

private theorem dV : vec N (parOf N).Vv = Vl N := by
  have hh := N.hh0.ne'
  have hY := (YY_pos N).ne'
  have hz : ⟪x 0 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ =
      -(parOf N).h * (parOf N).x + (parOf N).h * (parOf N).w + (1 - (parOf N).δ) := by
    have : (parOf N).gram (parOf N).Ov (parOf N).Yv = ⟪x 0 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := by
      rw [gram_eq, dO N hha, dY N]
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

theorem fld_hN0 (N : NF29 x) (hha : N.h0 < -N.a0) :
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

theorem fld_hQZ (N : NF29 x) (hB : WallG10T.Branch N) (hha : N.h0 < -N.a0)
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
    rw [gram_eq, hv, dY N]; exact div_nonneg hUY (YY_pos N).le
  linarith

theorem fld_hwx (N : NF29 x) (hB : WallG10T.Branch N) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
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

theorem fld_haZ (N : NF29 x) (hB : WallG10T.Branch N) (hha : N.h0 < -N.a0)
    (hCR : CoreRows.CoreRowsNT N) :
    (parOf N).a * (parOf N).gram (parOf N).Zv (parOf N).Yv ≤ (parOf N).b := by
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, haZ, -⟩ := hC
  have hY := (YY_pos N)
  rw [gram_eq, dZ N hha, dY N, sa N hha, sb N hha]
  have e1 : -N.a0 * (⟪x 3 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) =
      (-N.a0 * ⟪x 3 - x 1, x 5 - x 1⟫) / ⟪x 5 - x 1, x 5 - x 1⟫ := by ring
  have e2 : N.b0 = (N.b0 * ⟪x 5 - x 1, x 5 - x 1⟫) / ⟪x 5 - x 1, x 5 - x 1⟫ := by
    field_simp
  rw [e1]; conv_rhs => rw [e2]
  exact div_le_div_of_nonneg_right haZ hY.le

theorem fld_hOYP (N : NF29 x) (hB : WallG10T.Branch N) (hha : N.h0 < -N.a0)
    (hCR : CoreRows.CoreRowsNT N) :
    0 ≤ (parOf N).gram ((parOf N).Ov - (parOf N).Yv) (parOf N).Pv := by
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, -, hEP, -⟩ := hC
  have hv : vec N ((parOf N).Ov - (parOf N).Yv) = x 0 - x 5 := by
    rw [vec_sub, dO N hha, dY N]; abel
  rw [gram_eq, hv, dP N]; exact div_nonneg hEP (YY_pos N).le

theorem fld_hOAP (N : NF29 x) (hB : WallG10T.Branch N) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
    (hCR : CoreRows.CoreRowsNT N) :
    0 ≤ (parOf N).gram ((parOf N).Ov - (parOf N).Av) (parOf N).Pv := by
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, -, -, hOAP, -⟩ := hC
  have hv : vec N ((parOf N).Ov - (parOf N).Av) = x 0 - x 2 := by
    rw [vec_sub, dO N hha, dA N hha hck]; abel
  rw [gram_eq, hv, dP N]; exact div_nonneg hOAP (YY_pos N).le

theorem fld_hYQP (N : NF29 x) (hha : N.h0 < -N.a0)
    (hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0) :
    (parOf N).gram ((parOf N).Yv - (parOf N).Qv) (parOf N).Pv ≤ 0 := by
  have hv : vec N ((parOf N).Yv - (parOf N).Qv) = x 5 - x 6 := by
    rw [vec_sub, dY N, dQ N hha]; abel
  rw [gram_eq, hv, dP N]; exact div_nonpos_of_nonpos_of_nonneg hCP (YY_pos N).le

theorem fld_hXQ (N : NF29 x) (hD : StageGDomain N)
    (hha : N.h0 < -N.a0) :
    (parOf N).gram ((parOf N).Xv - (parOf N).Qv) ((parOf N).Yv - (parOf N).Qv) ≤ 0 := by
  have hv1 : vec N ((parOf N).Xv - (parOf N).Qv) = x 4 - x 6 := by
    rw [vec_sub, dX N hha, dQ N hha]; abel
  have hv2 : vec N ((parOf N).Yv - (parOf N).Qv) = x 5 - x 6 := by
    rw [vec_sub, dY N, dQ N hha]; abel
  rw [gram_eq, hv1, hv2]
  exact div_nonpos_of_nonpos_of_nonneg hD.hOB.2.2 (YY_pos N).le

theorem fld_hZV (N : NF29 x) (hB : WallG10T.Branch N) (hha : N.h0 < -N.a0)
    (hCR : CoreRows.CoreRowsNT N) :
    (parOf N).gram (parOf N).Zv (parOf N).Vv ≤ 0 := by
  have hC := hCR hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  dsimp only at hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hZV, -⟩ := hC
  rw [gram_eq, dZ N hha, dV N hha]
  exact div_nonpos_of_nonpos_of_nonneg hZV (YY_pos N).le

theorem fld_hXV (N : NF29 x) (hB : WallG10T.Branch N) (hha : N.h0 < -N.a0)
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
    rw [← this, gram_eq, dX N hha, dY N]
  rw [hnu, gram_eq N (parOf N).Xv, gram_eq N (parOf N).Ov, dX N hha, dV N hha, dO N hha, dY N,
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

theorem fld_hAZOA (N : NF29 x) (hB : WallG10T.Branch N) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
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

theorem fld_hAXAZ (N : NF29 x) (hB : WallG10T.Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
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

private theorem nu_eq (N : NF29 x) (hha : N.h0 < -N.a0) :
    (parOf N).nu = ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := by
  have : (parOf N).gram (parOf N).Xv (parOf N).Yv = (parOf N).nu := by
    simp [Par.gram, Par.Xv, Par.Yv, Par.nu]; ring
  rw [← this, gram_eq, dX N hha, dY N]

theorem fld_hnuneg (N : NF29 x) (hB : WallG10T.Branch N) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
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

theorem fld_hnupos (N : NF29 x) (hB : WallG10T.Branch N) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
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
    rw [vec_sub, vec_smul, dY N, dX N hha, hnu']
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [gram_eq, dA N hha hck, hv, real_inner_smul_right]
  have := hAXp h1
  apply div_nonneg _ hY.le
  exact mul_nonneg (by positivity) this

theorem fld_hW18 (N : NF29 x) (hB : WallG10T.Branch N) (hk : N.h2 < 1) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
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
    rw [vec_add, vec_smul, dX N hha, dY N]
  rw [gram_eq, hv1, hv2, hlam]
  exact div_nonpos_of_nonpos_of_nonneg (h18 hk) (YY_pos N).le

theorem fld_hτ (N : NF29 x) (hB : WallG10T.Branch N) (hk : N.h2 < 1) (hck : N.h2 < -N.a2)
    (hTau : WallTau.WallTauNT N) :
    (parOf N).tau < 1 + (parOf N).f := by
  have hv := hTau hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 hk
  have hg := pos_g N hck
  have hg0 := hg.ne'
  have hh := N.hh0
  have hh0 := hh.ne'
  have hid : vDG3 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 =
      (1 + -N.a2 - N.h2) * N.h0 * (1 + (parOf N).f - (parOf N).tau) := by
    simp only [vDG3, Par.tau, pδ, pf, ph]; field_simp; ring
  rw [hid] at hv
  have := (mul_pos_iff_of_pos_left (mul_pos hg hh)).1 hv
  linarith

private theorem dg_alg (Rs R ε τ f l r M L : ℝ) (hD : 0 < 1 + f - τ)
    (hRsD : Rs * (1 + f - τ) = R * (1 + f) + ε * τ) (hRr : R * r = 1) (hεr : ε * r = l)
    (hq : Rs * r * M ≤ L) : (1 + l) * τ * M ≤ (L - M) * (1 + f - τ) := by
  have h1 := mul_le_mul_of_nonneg_right hq hD.le
  have h2 : Rs * r * M * (1 + f - τ) = ((1 + f) + l * τ) * M := by
    linear_combination (r * M) * hRsD + ((1 + f) * M) * hRr + (τ * M) * hεr
  nlinarith [h1, h2]

theorem fld_hDG (N : NF29 x) (hB : WallG10T.Branch N) (hha : N.h0 < -N.a0) (hck : N.h2 < -N.a2)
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

end Minimality.H29.WallG10

namespace Minimality.H29.WallG10.LB

end Minimality.H29.WallG10.LB
