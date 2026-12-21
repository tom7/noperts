module

public import Minimality.Type29CoreRows
public import Minimality.Type29PerpV
public import Minimality.Type29WallA185
public import Minimality.Type29WallHKClose
public import Minimality.Type29BranchK1

/-!
# Type 29: the `k ≥ 1` lex wall `WallAKN` (`HT494b`, Astra `A192` §1a)

On the main side, off the two ties, with `1 ≤ k` (and `nu < 0`, `X.V < 0`):
- First proves metric row `(5)`: `p₀ ≥ (-q₀)(-ν)` (hence `0 < p₀`), by contradiction
  with the moving lex views `(W, -Y, Z)` on rim `05642` (when `z₂ ≤ z₄`) and
  `(W, -Y, -Z)` on rim `05142` (when `z₂ > z₄`), where `W = X + r Y`, `r = -ν > 0`.
- Then deduces the purely letter wall `(10)`: `a (k - 1) < k (1 - h)`.

Follows `Type29WallXLex.lean` (`rim` + `exists_sep` + `lexKey` + `LexAny29`).
No `sorry`, no `native_decide`.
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

namespace Minimality.H29.WallAK

variable {x : Fin 7 → ℝ³}

/-- **Wall `WallAKN`** (`A192` §1a `(10)`): on the main side, off ties, `1 ≤ k` implies
    `0 < b(1 - k) + e(1 - h)` and `a(k - 1) < k(1 - h)`. -/
def WallAKN (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  1 ≤ N.h2 →
    0 < N.b0 * (1 - N.h2) + -N.b2 * (1 - N.h0) ∧
    -N.a0 * (N.h2 - 1) < N.h2 * (1 - N.h0)

/-- Strict lexicographic key inequality from a weak first level and a strict second level on ties. -/
private theorem lexKey_lt_of {q q2 q3 u v : ℝ³} (h1 : ⟪u, q⟫ ≤ ⟪v, q⟫)
    (h2 : ⟪u, q⟫ = ⟪v, q⟫ → ⟪u, q2⟫ < ⟪v, q2⟫) :
    lexKey u q q2 q3 < lexKey v q q2 q3 := by
  rw [lexKey, lexKey, Prod.Lex.lt_iff]
  rcases h1.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    rw [Prod.Lex.lt_iff]
    exact Or.inl (h2 h)

/-- **Rim `05642`** (`A192` §1a, `z₂ ≤ z₄`):
    outward signs `- - + + - 0 + + +` with `f5'' < 0` (`U = {2, 3, 6, 7, 8}`, `Dn = {0, 1, 4, 5}`),
    depths `0 < 5 < 6` and `2 < 4 < 6` (with `2 < 4` strict at level 2 if tied). -/
private theorem rim05642 (N : NF29 x) {q q2 q3 : ℝ³}
    (f0 : ⟪(s0x_fac29 N.facets).N 0, q⟫ < 0)
    (f1 : ⟪(s0x_fac29 N.facets).N 1, q⟫ < 0)
    (f2 : 0 < ⟪(s0x_fac29 N.facets).N 2, q⟫)
    (f3 : 0 < ⟪(s0x_fac29 N.facets).N 3, q⟫)
    (f4 : ⟪(s0x_fac29 N.facets).N 4, q⟫ < 0)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f5' : ⟪(s0x_fac29 N.facets).N 5, q2⟫ = 0)
    (f5'' : ⟪(s0x_fac29 N.facets).N 5, q3⟫ < 0)
    (f6 : 0 < ⟪(s0x_fac29 N.facets).N 6, q⟫)
    (f7 : 0 < ⟪(s0x_fac29 N.facets).N 7, q⟫)
    (f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, q⟫)
    (z05 : ⟪x 0, q⟫ < ⟪x 5, q⟫)
    (z56 : ⟪x 5, q⟫ < ⟪x 6, q⟫)
    (z46 : ⟪x 4, q⟫ < ⟪x 6, q⟫)
    (z24 : lexKey (x 2) q q2 q3 < lexKey (x 4) q q2 q3) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![0, 5, 6, 4, 2] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 5, 6, 4, 2] : Fin 5 → Fin 7) := by decide
        exact h)
    (U := {2, 3, 6, 7, 8}) (Dn := {0, 1, 4, 5})
    (by unfold S0xCycUD; decide) q q2 q3
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl f2
        | exact Or.inl f3
        | exact Or.inl f6
        | exact Or.inl f7
        | exact Or.inl f8)
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl (neg_pos.2 f0)
        | exact Or.inl (neg_pos.2 f1)
        | exact Or.inl (neg_pos.2 f4)
        | exact Or.inr ⟨by dsimp only; exact by simpa using f5,
            Or.inr ⟨by dsimp only; exact by simpa using f5', by dsimp only; change 0 < -⟪F.N 5, q3⟫; linarith only [f5'']⟩⟩)
  -- The 5-vertex cycle `0 - 5 - 6 - 4 - 2` has depths `0 < 5 < 6 > 4 > 2`: no alternating 4-tuple!
  have hlt (a b : Fin 7) (hab : ⟪x a, q⟫ < ⟪x b, q⟫) : lexKey (x a) q q2 q3 < lexKey (x b) q q2 q3 := by
    rw [lexKey, lexKey, Prod.Lex.lt_iff]; exact Or.inl hab
  have k05 := hlt 0 5 z05
  have k56 := hlt 5 6 z56
  have k46 := hlt 4 6 z46
  have k06 := lt_trans k05 k56
  have k26 := lt_trans z24 k46
  rcases hc with hc | hc <;>
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have := key_base m1; have := key_base m2; have := key_base m3; have := key_base m4
    have hcases : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨
        (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
        (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨
        (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
        (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
    rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp at m1 m2 m3 m4 <;>
      first
      | exact absurd k05 (not_lt.2 m1) | exact absurd k05 (not_lt.2 m2)
      | exact absurd k05 (not_lt.2 m3) | exact absurd k05 (not_lt.2 m4)
      | exact absurd k56 (not_lt.2 m1) | exact absurd k56 (not_lt.2 m2)
      | exact absurd k56 (not_lt.2 m3) | exact absurd k56 (not_lt.2 m4)
      | exact absurd k46 (not_lt.2 m1) | exact absurd k46 (not_lt.2 m2)
      | exact absurd k46 (not_lt.2 m3) | exact absurd k46 (not_lt.2 m4)
      | exact absurd z24 (not_lt.2 m1) | exact absurd z24 (not_lt.2 m2)
      | exact absurd z24 (not_lt.2 m3) | exact absurd z24 (not_lt.2 m4)
      | exact absurd k06 (not_lt.2 m1) | exact absurd k06 (not_lt.2 m2)
      | exact absurd k06 (not_lt.2 m3) | exact absurd k06 (not_lt.2 m4)
      | exact absurd k26 (not_lt.2 m1) | exact absurd k26 (not_lt.2 m2)
      | exact absurd k26 (not_lt.2 m3) | exact absurd k26 (not_lt.2 m4)

/-- **Rim `05142`** (`A192` §1a, `z₂ > z₄`):
    outward signs `- - + + - 0 + + +` with `f5'' > 0` (`U = {2, 3, 5, 6, 7, 8}`, `Dn = {0, 1, 4}`),
    depths `0 < 5 < 1 < 4 < 2` (with `5 < 1` settled by `q2 = -Y`). -/
private theorem rim05142 (N : NF29 x) {q q2 q3 : ℝ³}
    (f0 : ⟪(s0x_fac29 N.facets).N 0, q⟫ < 0)
    (f1 : ⟪(s0x_fac29 N.facets).N 1, q⟫ < 0)
    (f2 : 0 < ⟪(s0x_fac29 N.facets).N 2, q⟫)
    (f3 : 0 < ⟪(s0x_fac29 N.facets).N 3, q⟫)
    (f4 : ⟪(s0x_fac29 N.facets).N 4, q⟫ < 0)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f5' : ⟪(s0x_fac29 N.facets).N 5, q2⟫ = 0)
    (f5'' : 0 < ⟪(s0x_fac29 N.facets).N 5, q3⟫)
    (f6 : 0 < ⟪(s0x_fac29 N.facets).N 6, q⟫)
    (f7 : 0 < ⟪(s0x_fac29 N.facets).N 7, q⟫)
    (f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, q⟫)
    (z05 : ⟪x 0, q⟫ < ⟪x 5, q⟫)
    (z51 : lexKey (x 5) q q2 q3 < lexKey (x 1) q q2 q3)
    (z14 : ⟪x 1, q⟫ < ⟪x 4, q⟫)
    (z42 : ⟪x 4, q⟫ < ⟪x 2, q⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![0, 5, 1, 4, 2] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 5, 1, 4, 2] : Fin 5 → Fin 7) := by decide
        exact h)
    (U := {2, 3, 5, 6, 7, 8}) (Dn := {0, 1, 4})
    (by unfold S0xCycUD; decide) q q2 q3
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl f2
        | exact Or.inl f3
        | exact Or.inr ⟨f5, Or.inr ⟨f5', f5''⟩⟩
        | exact Or.inl f6
        | exact Or.inl f7
        | exact Or.inl f8)
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl (neg_pos.2 f0)
        | exact Or.inl (neg_pos.2 f1)
        | exact Or.inl (neg_pos.2 f4))
  -- Strictly monotone chain `0 < 5 < 1 < 4 < 2`: no alternating 4-tuple!
  have hlt (a b : Fin 7) (hab : ⟪x a, q⟫ < ⟪x b, q⟫) : lexKey (x a) q q2 q3 < lexKey (x b) q q2 q3 := by
    rw [lexKey, lexKey, Prod.Lex.lt_iff]; exact Or.inl hab
  have k05 := hlt 0 5 z05
  have k14 := hlt 1 4 z14
  have k42 := hlt 4 2 z42
  have k01 := lt_trans k05 z51
  have k54 := lt_trans z51 k14
  have k12 := lt_trans k14 k42
  have k04 := lt_trans k01 k14
  have k52 := lt_trans k54 k42
  have k02 := lt_trans k04 k42
  rcases hc with hc | hc <;>
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have hcases : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨
        (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
        (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨
        (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
        (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
    rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp at m1 m2 m3 m4 <;>
      first
      | exact absurd k05 (not_lt.2 m1) | exact absurd k05 (not_lt.2 m2)
      | exact absurd k05 (not_lt.2 m3) | exact absurd k05 (not_lt.2 m4)
      | exact absurd z51 (not_lt.2 m1) | exact absurd z51 (not_lt.2 m2)
      | exact absurd z51 (not_lt.2 m3) | exact absurd z51 (not_lt.2 m4)
      | exact absurd k14 (not_lt.2 m1) | exact absurd k14 (not_lt.2 m2)
      | exact absurd k14 (not_lt.2 m3) | exact absurd k14 (not_lt.2 m4)
      | exact absurd k42 (not_lt.2 m1) | exact absurd k42 (not_lt.2 m2)
      | exact absurd k42 (not_lt.2 m3) | exact absurd k42 (not_lt.2 m4)
      | exact absurd k01 (not_lt.2 m1) | exact absurd k01 (not_lt.2 m2)
      | exact absurd k01 (not_lt.2 m3) | exact absurd k01 (not_lt.2 m4)
      | exact absurd k54 (not_lt.2 m1) | exact absurd k54 (not_lt.2 m2)
      | exact absurd k54 (not_lt.2 m3) | exact absurd k54 (not_lt.2 m4)
      | exact absurd k12 (not_lt.2 m1) | exact absurd k12 (not_lt.2 m2)
      | exact absurd k12 (not_lt.2 m3) | exact absurd k12 (not_lt.2 m4)
      | exact absurd k04 (not_lt.2 m1) | exact absurd k04 (not_lt.2 m2)
      | exact absurd k04 (not_lt.2 m3) | exact absurd k04 (not_lt.2 m4)
      | exact absurd k52 (not_lt.2 m1) | exact absurd k52 (not_lt.2 m2)
      | exact absurd k52 (not_lt.2 m3) | exact absurd k52 (not_lt.2 m4)
      | exact absurd k02 (not_lt.2 m1) | exact absurd k02 (not_lt.2 m2)
      | exact absurd k02 (not_lt.2 m3) | exact absurd k02 (not_lt.2 m4)

set_option maxHeartbeats 400000 in
/-- **`wallAK_of`** (`A192` §1a `(5)–(10)`): proves `WallAKN` on `1 ≤ k` using
    `CoreRows.CoreRowsN`, `PerpV.WallPerpVN` (for `X.V < 0`), `WallA185.WallGNN`
    (for `a > h * s` and `c > k`), and `OrdStrict` (for `κ > 0`). -/
theorem wallAK_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsN N) (hPV : PerpV.WallPerpVN N)
    (hBK1 : BranchK1.WallBranchK1N N) :
    WallAKN N := by
  intro hs hq hJ htcse hm1ne hk1
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith) hhk
  have hgn := hGN hs hq hJ
  have hsa : h * s < a := hgn.2
  have hck_pos : 0 < c - k := by
    have : 0 < (s - 1) * e := mul_pos (by linarith) H.he
    exact pos_of_mul_pos_right (by linarith [hgn.1, this]) H.ht.le
  set g := 1 + c - k
  have hg1 : 1 < g := by dsimp only [g]; linarith
  have hg_pos : 0 < g := by linarith
  have hK_pos : 0 < k * a - h * c := by
    have := N.hF5; dsimp only [a, c, h, k]; linarith only [this]
  set p0 := b * (1 - k) + e * (1 - h)
  set q0 := a * (1 - k) - c * (1 - h)
  have hq0_neg : q0 < 0 := hq
  have hκ_pos : 0 < h * (1 + e) - k * (1 - b) := by
    have ho := hOS hs.le hq hJ
    have : 0 < (1 - t) * (k * a - h * c) := mul_pos (by linarith) hK_pos
    exact pos_of_mul_pos_right (lt_trans this ho) H.hs.le
  -- Normalized coordinates (YY = 1)
  have hYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  have hYY_ne : YY ≠ 0 := hYY_pos.ne'
  have hXY0 := hBK1 hs hq hJ htcse hm1ne hk1
  set X := x 4 - x 1; set Y_v := x 5 - x 1; set Z := x 3 - x 1; set P := x 3 - x 4
  set nu := ⟪X, Y_v⟫ / YY; set v := ⟪Z, Y_v⟫ / YY; set w := v - nu; set x_ := g * nu + e
  have hC := hCR hs hq hJ htcse hm1ne
  dsimp only at hC
  obtain ⟨hYT_raw, hUY_raw, -, -, hAXb_raw, -, -, -, -, -, -, hv_raw, -, hfge_raw⟩ := hC
  have hP_raw := hPV hs hq hJ htcse hm1ne
  dsimp only at hP_raw
  obtain ⟨hXV_raw, -, -, -⟩ := hP_raw
  -- Scalar core bounds (3): w ≤ M x_, t + (s-1) nu ≤ w, a v ≤ b
  have hYT_sc : h * g * w ≤ (a - h) * x_ := by
    have hev : ⟪Y_v, TT x a h c e k⟫ = (h * g * w - (a - h) * x_) * YY := by
      unfold TT
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_comm Z Y_v, real_inner_comm X Y_v]
      have hZY : ⟪Z, Y_v⟫ = v * YY := by dsimp only [v]; exact (div_mul_cancel₀ _ hYY_ne).symm
      have hXY : ⟪X, Y_v⟫ = nu * YY := by dsimp only [nu]; exact (div_mul_cancel₀ _ hYY_ne).symm
      rw [hZY, hXY, show ⟪Y_v, Y_v⟫ = YY from rfl]; dsimp only [w, x_, g]; ring
    rw [hev] at hYT_raw
    by_contra hc; push Not at hc
    have hpos : 0 < (h * g * w - (a - h) * x_) * YY := mul_pos (by linarith only [hc]) hYY_pos
    linarith only [hYT_raw, hpos]
  have hUY_sc : t + (s - 1) * nu ≤ w := by
    have eU : x 3 - x 6 = Z + (-s) • X + (-t) • Y_v := by
      dsimp only [Z, X, Y_v]; rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hev : ⟪x 3 - x 6, Y_v⟫ = (w - t - (s - 1) * nu) * YY := by
      rw [eU, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hZY : ⟪Z, Y_v⟫ = v * YY := by dsimp only [v]; exact (div_mul_cancel₀ _ hYY_ne).symm
      have hXY : ⟪X, Y_v⟫ = nu * YY := by dsimp only [nu]; exact (div_mul_cancel₀ _ hYY_ne).symm
      rw [hZY, hXY, show ⟪Y_v, Y_v⟫ = YY from rfl]; dsimp only [w]; ring
    rw [hev] at hUY_raw
    by_contra hc; push Not at hc
    have hneg : (w - t - (s - 1) * nu) * YY < 0 := mul_neg_of_neg_of_pos (by linarith only [hc]) hYY_pos
    linarith only [hUY_raw, hneg]
  have hv_le : a * v ≤ b := by
    have hZY : ⟪Z, Y_v⟫ = v * YY := by dsimp only [v]; exact (div_mul_cancel₀ _ hYY_ne).symm
    change a * ⟪Z, Y_v⟫ ≤ b * YY at hv_raw
    rw [hZY] at hv_raw
    by_contra hc; push Not at hc
    have hgt : b * YY < (a * v) * YY := mul_lt_mul_of_pos_right hc hYY_pos
    linarith only [hv_raw, hgt]
  have hnu_neg : nu < 0 := div_neg_of_neg_of_pos hXY0 hYY_pos
  have hx_pos : 0 < x_ := by
    have h1' : h * g * (t + (s - 1) * nu) ≤ (a - h) * x_ :=
      le_trans (mul_le_mul_of_nonneg_left hUY_sc (mul_pos H.hh hg_pos).le) hYT_sc
    have h2' : (a - h * s) * x_ ≥ h * (g * t - (s - 1) * e) := by
      have : h * g * (t + (s - 1) * nu) = h * (g * t - (s - 1) * e) + h * (s - 1) * x_ := by
        dsimp only [x_]; ring
      linarith [h1', this]
    have hJ_pos : 0 < g * t - (s - 1) * e := by dsimp only [g]; linarith [hgn.1, H.ht]
    exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos H.hh hJ_pos) h2') (by linarith [hsa])
  have hw_pos : 0 < w := by
    have h1' : (a - h * s) * w ≥ (a - h) * (t - (s - 1) * e / g) := by
      have h2' : g * (a - h * s) * w ≥ (a - h) * (g * t - (s - 1) * e) := by
        have h3' := mul_le_mul_of_nonneg_left hUY_sc (by linarith [hha] : 0 ≤ a - h)
        have h4' : (a - h) * g * nu = (a - h) * (x_ - e) := by dsimp only [x_]; ring
        have h5' : (s - 1) * (h * g * w) ≤ (s - 1) * ((a - h) * x_) :=
          mul_le_mul_of_nonneg_left hYT_sc (by linarith)
        nlinarith [h3', h4', h5']
      have := div_le_div_of_nonneg_right h2' hg_pos.le
      have hl : g * (a - h * s) * w / g = (a - h * s) * w := by field_simp [hg_pos.ne']
      have hr : (a - h) * (g * t - (s - 1) * e) / g = (a - h) * (t - (s - 1) * e / g) := by
        field_simp [hg_pos.ne']
      linarith [this, hl, hr]
    have hJ_pos : 0 < t - (s - 1) * e / g := by
      rw [sub_pos, div_lt_iff₀ hg_pos]; dsimp only [g]; linarith [hgn.1, H.ht]
    exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (by linarith [hha]) hJ_pos) h1') (by linarith [hsa])
  -- (7): kw - x_ > 0 from F.F ≤ k F.P and A.X ≤ 0
  have hAX_raw : ⟪x 2 - x 1, X⟫ ≤ 0 :=
    hAXb_raw (by have : ⟪X, Y_v⟫ = nu * YY := (div_mul_cancel₀ _ hYY_ne).symm; rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hnu_neg.le hYY_pos.le)
  have hF_ne_0 : g • X + e • Y_v ≠ 0 := by
    intro h0
    have hpar : N.E₁ = (-(e / g)) • N.E₂ := by
      have hXE : X = N.E₁ := by dsimp only [X]; rw [N.x4, N.x1]; simp only [nfP]; module
      have hYE : Y_v = N.E₂ := by dsimp only [Y_v]; rw [N.x5, N.x1]; simp only [nfP]; module
      rw [hXE, hYE] at h0
      have : g • N.E₁ = (-e) • N.E₂ := eq_neg_of_add_eq_zero_left h0 |>.trans (by module)
      calc N.E₁ = (1 / g) • (g • N.E₁) := by rw [smul_smul, one_div_mul_cancel hg_pos.ne', one_smul]
        _ = (1 / g) • ((-e) • N.E₂) := by rw [this]
        _ = (-(e / g)) • N.E₂ := by rw [smul_smul]; congr 1; ring
    have hdet0 : det3 N.E₁ N.E₂ N.E₃ = 0 := by
      rw [hpar]
      simp only [det3, cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        star_trivial, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    exact N.hD hdet0
  have h7 : x_ < k * w := by
    have hF_pos : 0 < ⟪g • X + e • Y_v, g • X + e • Y_v⟫ := real_inner_self_pos.2 hF_ne_0
    have hFA : 0 ≤ ⟪g • X + e • Y_v, x 2 - x 4⟫ := by
      have eA : x 2 - x 1 = (-c) • X + (-e) • Y_v + k • Z := by
        dsimp only [X, Y_v, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have eAX : x 2 - x 4 = k • (x 3 - x 4) - (g • X + e • Y_v) := by
        rw [show x 2 - x 4 = (x 2 - x 1) - X by dsimp only [X]; module, eA]
        dsimp only [g, X, Y_v, Z]; module
      rw [eAX, inner_sub_right, real_inner_smul_right]
      linarith only [hfge_raw hk1]
    have hAX_strict : ⟪X, x 2 - x 4⟫ < 0 := by
      rw [show x 2 - x 4 = (x 2 - x 1) - X by dsimp only [X]; module, inner_sub_right, real_inner_comm (x 2 - x 1) X]
      have hXX : 0 < ⟪X, X⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
      linarith [hAX_raw, hXX]
    have hFA_exp : ⟪g • X + e • Y_v, x 2 - x 4⟫ =
        g * ⟪X, x 2 - x 4⟫ + e * ((k * w - x_) * YY) := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hAY : ⟪Y_v, x 2 - x 4⟫ = (k * w - x_) * YY := by
        have eA : x 2 - x 1 = (-c) • X + (-e) • Y_v + k • Z := by
          dsimp only [X, Y_v, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
        rw [show x 2 - x 4 = (x 2 - x 1) - X by dsimp only [X]; module, eA]
        simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
        have hZY : ⟪Z, Y_v⟫ = v * YY := by dsimp only [v]; exact (div_mul_cancel₀ _ hYY_ne).symm
        have hXY : ⟪X, Y_v⟫ = nu * YY := by dsimp only [nu]; exact (div_mul_cancel₀ _ hYY_ne).symm
        have hYZ : ⟪Y_v, Z⟫ = v * YY := by rw [real_inner_comm]; exact hZY
        have hYX : ⟪Y_v, X⟫ = nu * YY := by rw [real_inner_comm]; exact hXY
        rw [hYZ, hYX, show ⟪Y_v, Y_v⟫ = YY from rfl]; dsimp only [w, x_, g]; ring
      rw [hAY]
    rw [hFA_exp] at hFA
    have hpos : 0 < e * ((k * w - x_) * YY) := by linarith [mul_neg_of_pos_of_neg hg_pos hAX_strict]
    have := pos_of_mul_pos_right hpos H.he.le
    have := pos_of_mul_pos_left this hYY_pos.le
    linarith
  -- (5): prove p₀ ≥ (-q₀)(-ν) by contradiction with lex views (W, -Y, ±Z)
  have h5 : (-q0) * (-nu) ≤ p0 := by
    by_contra hfail
    push Not at hfail
    set r := -nu
    have hr_pos : 0 < r := by linarith [hnu_neg]
    have h8a : p0 + q0 * r < 0 := by linarith [hfail]
    have h8b : r < e / g := by
      have : 0 < g * nu + e := hx_pos
      rw [lt_div_iff₀ hg_pos]; dsimp only [r]; linarith
    have h8c : r < t / (s - 1) := by
      rw [lt_div_iff₀ (by linarith : 0 < s - 1)]
      have h1' : (s - 1) * e < t * g := by dsimp only [g]; linarith [hgn.1, H.ht]
      have h2' : (s - 1) * r < (s - 1) * (e / g) := mul_lt_mul_of_pos_left h8b (by linarith)
      have h3' : (s - 1) * (e / g) < t := by
        rw [mul_div_assoc', div_lt_iff₀ hg_pos]; linarith [h1']
      linarith
    -- (9): 1 - b - h - a * r < 0
    have h9 : 1 - b - h - a * r < 0 := by
      rcases le_or_gt 1 (b + h) with hbh | hbh
      · nlinarith [mul_pos H.ha hr_pos]
      · set n := 1 - b - h
        have hn_pos : 0 < n := by linarith
        have hκ' : k * n < h * (e - k + 1) := by
          dsimp only [n]; linarith [hκ_pos]
        have hid : a * p0 + n * q0 = (1 - h) * (a * (e - k + 1) - c * n) := by
          dsimp only [p0, q0, n]; ring
        have hpos_r : 0 < a * (e - k + 1) - c * n := by
          have h1' : h * c * n < k * a * n := mul_lt_mul_of_pos_right (by linarith only [hK_pos]) hn_pos
          have h2' : k * a * n < a * (h * (e - k + 1)) := by
            have := mul_lt_mul_of_pos_left hκ' H.ha
            have heq : a * (k * n) = k * a * n := by ring
            linarith only [this, heq]
          have h3' : h * (c * n) < h * (a * (e - k + 1)) := by linarith only [h1', h2']
          linarith only [lt_of_mul_lt_mul_left h3' H.hh.le]
        have h_ap0 : 0 ≤ a * p0 + n * q0 := by rw [hid]; exact mul_nonneg (by linarith only [h1]) hpos_r.le
        have : n < a * r := by
          have hq_mul : a * (p0 + q0 * r) < 0 := mul_neg_of_pos_of_neg H.ha h8a
          have : q0 * (a * r - n) < 0 := by linarith only [hq_mul, h_ap0]
          have : 0 < a * r - n := pos_of_mul_neg_right this hq0_neg.le
          linarith only [this]
        linarith only [this]
    -- View vectors: W = X + r Y = Y N (-1) (-r) 0, q2 = -Y = Y N 0 1 0, q3 = ±Z = Y N 0 0 (∓1)
    set W := X + r • Y_v
    have hWY : ⟪W, Y_v⟫ = 0 := by
      dsimp only [W]; rw [inner_add_left, real_inner_smul_left]
      have hXY : ⟪X, Y_v⟫ = nu * YY := by dsimp only [nu]; exact (div_mul_cancel₀ _ hYY_ne).symm
      rw [hXY, show ⟪Y_v, Y_v⟫ = YY from rfl]; dsimp only [r]; ring
    have hWW : 0 < ⟪W, W⟫ := by
      refine real_inner_self_pos.2 ?_
      intro hW0
      have hpar : N.E₁ = (-r) • N.E₂ := by
        have hXE : X = N.E₁ := by dsimp only [X]; rw [N.x4, N.x1]; simp only [nfP]; module
        have hYE : Y_v = N.E₂ := by dsimp only [Y_v]; rw [N.x5, N.x1]; simp only [nfP]; module
        rw [← hXE, ← hYE]; exact eq_neg_of_add_eq_zero_left hW0 |>.trans (by module)
      have hdet0 : det3 N.E₁ N.E₂ N.E₃ = 0 := by
        rw [hpar]
        simp only [det3, cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          star_trivial, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring
      exact N.hD hdet0
    have eqW : W = Y N (-1) (-r) 0 := by simp only [Y, W, X, Y_v]; module
    have eq2 : -Y_v = Y N 0 1 0 := by simp only [Y, Y_v]; module
    have eq3p : Z = Y N 0 0 (-1) := by simp only [Y, Z]; module
    have eq3m : -Z = Y N 0 0 1 := by simp only [Y, Z]; module
    have FW := fun i => inner_N_Y LtN (-1) (-r) 0 i
    have F2 := fun i => inner_N_Y LtN 0 1 0 i
    have F3p := fun i => inner_N_Y LtN 0 0 (-1) i
    have F3m := fun i => inner_N_Y LtN 0 0 1 i
    rw [← eqW] at FW; rw [← eq2] at F2; rw [← eq3p] at F3p; rw [← eq3m] at F3m
    -- Facet signs at W: - - + + - 0 + + +
    have f0 : ⟪(s0x_fac29 N.facets).N 0, W⟫ < 0 := by
      rw [FW 0, ffp_0]; refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
      have h1' : (k * b + h * e) + (k * a - h * c) * r > 0 := by
        nlinarith only [mul_pos H.hk H.hb, mul_pos H.hh H.he, mul_pos hK_pos hr_pos]
      dsimp only [a, b, h, c, e, k] at h1'; linarith only [h1']
    have f1 : ⟪(s0x_fac29 N.facets).N 1, W⟫ < 0 := by
      rw [FW 1, ffp_1]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) (by linarith [H.hh])
    have f2 : 0 < ⟪(s0x_fac29 N.facets).N 2, W⟫ := by
      rw [FW 2, ffp_2]; exact mul_pos (stageG_D2pos N) (by dsimp only [p0, q0] at h8a; linarith)
    have f3 : 0 < ⟪(s0x_fac29 N.facets).N 3, W⟫ := by
      rw [FW 3, ffp_3]; exact mul_pos (stageG_D2pos N) (by linarith [h9])
    have f4 : ⟪(s0x_fac29 N.facets).N 4, W⟫ < 0 := by
      rw [FW 4, ffp_4]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) (by nlinarith [H.hk, hr_pos])
    have f5 : ⟪(s0x_fac29 N.facets).N 5, W⟫ = 0 := by rw [FW 5, ffp_5]; simp
    have f5' : ⟪(s0x_fac29 N.facets).N 5, -Y_v⟫ = 0 := by rw [F2 5, ffp_5]; simp
    have f6 : 0 < ⟪(s0x_fac29 N.facets).N 6, W⟫ := by
      rw [FW 6, ffp_6]; refine mul_pos (stageG_D2pos N) ?_
      have : r * g < e := (lt_div_iff₀ hg_pos).mp h8b
      dsimp only [g] at this; linarith
    have f7 : 0 < ⟪(s0x_fac29 N.facets).N 7, W⟫ := by
      rw [FW 7, ffp_7]; refine mul_pos (stageG_D2pos N) ?_
      have : r * (s - 1) < t := (lt_div_iff₀ (by linarith : 0 < s - 1)).mp h8c
      linarith
    have f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, W⟫ := by
      rw [FW 8, ffp_8]; exact mul_pos (stageG_D2pos N) (by nlinarith [H.ht, H.hs, hr_pos])
    -- Depths at W (shifted by ⟪x 1, W⟫)
    have hYW : ⟪Y_v, W⟫ = 0 := by rw [real_inner_comm]; exact hWY
    have hX_W : ⟪X, W⟫ = ⟪W, W⟫ := by
      have hXY : ⟪X, Y_v⟫ = nu * YY := by dsimp only [nu]; exact (div_mul_cancel₀ _ hYY_ne).symm
      have hYX : ⟪Y_v, X⟫ = nu * YY := by rw [real_inner_comm]; exact hXY
      dsimp only [W]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hYX, hXY,
          show ⟪Y_v, Y_v⟫ = YY from rfl]; dsimp only [r]; ring
    have h0_W : ⟪x 0 - x 1, W⟫ < 0 := by
      set z_v := ⟪x 0 - x 1, Y_v⟫ / YY
      have hV_eq : x 0 - x 1 = h • ((1 / h) • ((x 0 - x 1) - z_v • Y_v)) + z_v • Y_v := by
        rw [smul_smul, mul_one_div_cancel H.hh.ne', one_smul]; module
      have hVW : ⟪(1 / h) • ((x 0 - x 1) - z_v • Y_v), W⟫ = ⟪X, (1 / h) • ((x 0 - x 1) - z_v • Y_v)⟫ := by
        dsimp only [W]; rw [inner_add_right, real_inner_smul_right, real_inner_comm _ X]
        have hVY : ⟪(1 / h) • ((x 0 - x 1) - z_v • Y_v), Y_v⟫ = 0 := by
          rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left]
          dsimp only [z_v]; rw [show ⟪Y_v, Y_v⟫ = YY from rfl]; field_simp [hYY_ne]; ring
        rw [hVY, mul_zero, add_zero]
      rw [hV_eq]; simp only [inner_add_left, real_inner_smul_left, hYW, mul_zero, add_zero, hVW]
      exact mul_neg_of_pos_of_neg H.hh hXV_raw
    have z05 : ⟪x 0, W⟫ < ⟪x 5, W⟫ := by
      have d0 : ⟪x 0 - x 1, W⟫ = ⟪x 0, W⟫ - ⟪x 1, W⟫ := inner_sub_left _ _ _
      have d5 : ⟪Y_v, W⟫ = ⟪x 5, W⟫ - ⟪x 1, W⟫ := inner_sub_left _ _ _
      rw [hYW] at d5; linarith only [h0_W, d0, d5]
    have z56 : ⟪x 5, W⟫ < ⟪x 6, W⟫ := by
      have eR : x 6 - x 1 = s • X + t • Y_v := by
        dsimp only [X, Y_v]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
      have d6 : ⟪x 6 - x 1, W⟫ = s * ⟪W, W⟫ := by
        rw [eR, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hX_W, hYW]; ring
      have d5 : ⟪Y_v, W⟫ = ⟪x 5, W⟫ - ⟪x 1, W⟫ := inner_sub_left _ _ _
      have d6' : ⟪x 6 - x 1, W⟫ = ⟪x 6, W⟫ - ⟪x 1, W⟫ := inner_sub_left _ _ _
      rw [hYW] at d5
      linarith only [d5, d6, d6', mul_pos H.hs hWW]
    have z46 : ⟪x 4, W⟫ < ⟪x 6, W⟫ := by
      have eR : x 6 - x 1 = s • X + t • Y_v := by
        dsimp only [X, Y_v]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
      have d6 : ⟪x 6 - x 1, W⟫ = s * ⟪W, W⟫ := by
        rw [eR, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hX_W, hYW]; ring
      have d4 : ⟪X, W⟫ = ⟪x 4, W⟫ - ⟪x 1, W⟫ := inner_sub_left _ _ _
      have d6' : ⟪x 6 - x 1, W⟫ = ⟪x 6, W⟫ - ⟪x 1, W⟫ := inner_sub_left _ _ _
      have hsW : 1 * ⟪W, W⟫ < s * ⟪W, W⟫ := mul_lt_mul_of_pos_right hs hWW
      linarith only [hX_W, d4, d6, d6', hsW]
    have z14 : ⟪x 1, W⟫ < ⟪x 4, W⟫ := by
      have d4 : ⟪X, W⟫ = ⟪x 4, W⟫ - ⟪x 1, W⟫ := inner_sub_left _ _ _
      linarith only [hX_W, hWW, d4]
    rcases le_or_gt ⟪x 2, W⟫ ⟪x 4, W⟫ with hz24 | hz42
    · -- Case 1: (W, -Y, Z), rim 05642
      have f5'' : ⟪(s0x_fac29 N.facets).N 5, Z⟫ < 0 := by
        rw [F3p 5, ffp_5]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) (by simp)
      have z24 : lexKey (x 2) W (-Y_v) Z < lexKey (x 4) W (-Y_v) Z := by
        refine lexKey_lt_of hz24 (fun _ => ?_)
        have eA : x 2 - x 1 = (-c) • X + (-e) • Y_v + k • Z := by
          dsimp only [X, Y_v, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
        have d24 : ⟪x 4 - x 2, -Y_v⟫ = (k * w - x_) * YY := by
          rw [show x 4 - x 2 = X - (x 2 - x 1) by dsimp only [X]; module, eA, inner_neg_right]
          simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
          have hZY : ⟪Z, Y_v⟫ = v * YY := by dsimp only [v]; exact (div_mul_cancel₀ _ hYY_ne).symm
          have hXY : ⟪X, Y_v⟫ = nu * YY := by dsimp only [nu]; exact (div_mul_cancel₀ _ hYY_ne).symm
          rw [hZY, hXY, show ⟪Y_v, Y_v⟫ = YY from rfl]; dsimp only [w, x_, g]; ring
        have hpos24 : 0 < ⟪x 4 - x 2, -Y_v⟫ := by
          rw [d24]; exact mul_pos (by linarith only [h7]) hYY_pos
        rw [inner_sub_left] at hpos24; linarith only [hpos24]
      exact hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj
        (rim05642 N f0 f1 f2 f3 f4 f5 f5' f5'' f6 f7 f8 z05 z56 z46 z24))
    · -- Case 2: (W, -Y, -Z), rim 05142
      have f5'' : 0 < ⟪(s0x_fac29 N.facets).N 5, -Z⟫ := by
        rw [F3m 5, ffp_5]; exact mul_pos (stageG_D2pos N) (by simp)
      have z51 : lexKey (x 5) W (-Y_v) (-Z) < lexKey (x 1) W (-Y_v) (-Z) := by
        refine lexKey_lt_of ?_ (fun _ => ?_)
        · have d5 : ⟪Y_v, W⟫ = ⟪x 5, W⟫ - ⟪x 1, W⟫ := inner_sub_left _ _ _
          rw [hYW] at d5; linarith only [d5]
        · have d5 : ⟪Y_v, -Y_v⟫ = ⟪x 5, -Y_v⟫ - ⟪x 1, -Y_v⟫ := inner_sub_left _ _ _
          rw [inner_neg_right] at d5; linarith only [d5, hYY_pos]
      exact hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj
        (rim05142 N f0 f1 f2 f3 f4 f5 f5' f5'' f6 f7 f8 z05 z51 z14 hz42))
  -- (10): p₀ > 0 and a(k - 1) < k(1 - h)
  have hp0_pos : 0 < p0 := lt_of_lt_of_le (mul_pos (by linarith [hq0_neg]) (by linarith [hnu_neg])) h5
  have h10 : a * (k - 1) < k * (1 - h) := by
    have hd_nn : 0 ≤ k - 1 := by linarith only [hk1]
    have h1' : (k - 1) * (b - a * nu) ≤ (1 - h) * (e + c * nu) := by
      dsimp only [p0, q0] at h5; linarith only [h5]
    have h2' : e + c * nu = x_ + (k - 1) * nu := by dsimp only [x_, g]; ring
    have h3' : e + c * nu ≤ x_ := by rw [h2']; nlinarith only [hd_nn, hnu_neg]
    have h4' : a * w ≤ b - a * nu := by dsimp only [w]; linarith only [hv_le]
    have h5' : (k - 1) * (a * w) ≤ (1 - h) * x_ := by
      have ha_step := mul_le_mul_of_nonneg_left h4' hd_nn
      have hh_step := mul_le_mul_of_nonneg_left h3' (by linarith only [h1] : 0 ≤ 1 - h)
      linarith only [ha_step, h1', hh_step]
    have h6' : (1 - h) * x_ < (1 - h) * (k * w) := by
      rcases eq_or_lt_of_le h1 with heq | hlt
      · exfalso
        have hp_le : p0 ≤ 0 := by dsimp only [p0]; rw [heq]; nlinarith only [H.hb, hk1]
        linarith only [hp0_pos, hp_le]
      · exact mul_lt_mul_of_pos_left h7 (by linarith only [hlt])
    have h7' : (a * (k - 1)) * w < (k * (1 - h)) * w := by linarith only [h5', h6']
    exact lt_of_mul_lt_mul_right h7' hw_pos.le
  exact ⟨hp0_pos, h10⟩

end Minimality.H29.WallAK
