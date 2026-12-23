module

public import Minimality.Type29WallGN
public import Minimality.Type29Transport
public import Minimality.Type29EndgameTie

/-!
# Type 29: Perpendicular rows `(4)`, `(5)`, `(7)` from Astra `A186` §1 (`HT486a` (b))

For any main-side Type 29 Nopert off `tc = se` and `m1 = 0`, let
`YY = ⟪Y, Y⟫`, `z = ⟪O, Y⟫ / YY`, `V = (1 / h) • (O - z • Y)` (so `V.Y = 0`).
We prove:

1. `dq_nonneg`  : `0 ≤ ⟪D, Q⟫` (equation `(1)`).
2. `neg_XV_pos` : `⟪X, V⟫ < 0` (equation `(5)`).
3. `rowE` / `eq7` : `(a X - b Y).E ≥ 0`, hence `a h (-X.V) ≤ (1 - z)(b YY - a X.Y)`
   (equations `(6)`, `(7)`), and `0 < z < 1`.
4. `ZV_nonpos`  : `⟪Z, V⟫ ≤ 0` via lex view `(V, Y, -X)` on rims `14235` / `1235`
   (equation `(4)` first half).
5. `v_le_ba`    : `a ⟪Z, Y⟫ ≤ b YY` via `PRows.exchange2` (equation `(4)` second half).

Packaged as the N-level wall `WallPerpVN` / `wallPerpV_of` using only `Q58` antecedents.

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

namespace Minimality.H29.PerpV

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- **`WallPerpVNT`**: equations `(4)`, `(5)`, `(7)` of Astra `A186` §1. -/
def WallPerpVNT (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    let YY := ⟪x 5 - x 1, x 5 - x 1⟫
    let z := ⟪x 0 - x 1, x 5 - x 1⟫ / YY
    let V := (1 / N.h0) • ((x 0 - x 1) - z • (x 5 - x 1))
    ⟪x 4 - x 1, V⟫ < 0 ∧
    -N.a0 * N.h0 * (-⟪x 4 - x 1, V⟫) ≤ (1 - z) * (N.b0 * YY - -N.a0 * ⟪x 4 - x 1, x 5 - x 1⟫) ∧
    ⟪x 3 - x 1, V⟫ ≤ 0 ∧
    -N.a0 * ⟪x 3 - x 1, x 5 - x 1⟫ ≤ N.b0 * YY


/-- **`WallPerpVN`**: equations `(4)`, `(5)`, `(7)` of Astra `A186` §1. -/
def WallPerpVN (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    let YY := ⟪x 5 - x 1, x 5 - x 1⟫
    let z := ⟪x 0 - x 1, x 5 - x 1⟫ / YY
    let V := (1 / N.h0) • ((x 0 - x 1) - z • (x 5 - x 1))
    ⟪x 4 - x 1, V⟫ < 0 ∧
    -N.a0 * N.h0 * (-⟪x 4 - x 1, V⟫) ≤ (1 - z) * (N.b0 * YY - -N.a0 * ⟪x 4 - x 1, x 5 - x 1⟫) ∧
    ⟪x 3 - x 1, V⟫ ≤ 0 ∧
    -N.a0 * ⟪x 3 - x 1, x 5 - x 1⟫ ≤ N.b0 * YY

/-- Strict 2-level comparison contradicts reverse `lexKey ≤`. -/
private lemma key_not_rev {q q2 q3 u v : ℝ³}
    (h1 : ⟪u, q⟫ = ⟪v, q⟫) (h2 : ⟪u, q2⟫ < ⟪v, q2⟫)
    (hle : lexKey v q q2 q3 ≤ lexKey u q q2 q3) : False := by
  have hlt : lexKey u q q2 q3 < lexKey v q q2 q3 := by
    rw [lexKey, lexKey, Prod.Lex.lt_iff]
    refine Or.inr ⟨h1, ?_⟩
    rw [Prod.Lex.lt_iff]
    exact Or.inl h2
  exact not_lt_of_ge hle hlt

/-- **Rim `14235`** (5-cycle): `U = {5, 6, 7, 8}`, `Dn = {0, 1, 2, 3, 4}`,
    depths `z2 < z1 = z5 < z4`, `z3 < z1`, and `z5 < z1` at `q2`. -/
theorem rim14235 (N : NF29 x) {q q2 q3 : ℝ³}
    (f0 : ⟪(s0x_fac29 N.facets).N 0, q⟫ < 0)
    (f1 : ⟪(s0x_fac29 N.facets).N 1, q⟫ = 0)
    (f1' : ⟪(s0x_fac29 N.facets).N 1, q2⟫ = 0)
    (f1'' : ⟪(s0x_fac29 N.facets).N 1, q3⟫ < 0)
    (f2 : ⟪(s0x_fac29 N.facets).N 2, q⟫ < 0)
    (f3 : ⟪(s0x_fac29 N.facets).N 3, q⟫ < 0)
    (f4 : ⟪(s0x_fac29 N.facets).N 4, q⟫ < 0)
    (f5 : 0 < ⟪(s0x_fac29 N.facets).N 5, q⟫)
    (f6 : 0 < ⟪(s0x_fac29 N.facets).N 6, q⟫ ∨
      (⟪(s0x_fac29 N.facets).N 6, q⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 6, q2⟫))
    (f7 : 0 < ⟪(s0x_fac29 N.facets).N 7, q⟫)
    (f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, q⟫)
    (z14 : ⟪x 1, q⟫ < ⟪x 4, q⟫)
    (z21 : ⟪x 2, q⟫ < ⟪x 1, q⟫)
    (z31 : ⟪x 3, q⟫ < ⟪x 1, q⟫)
    (z51 : ⟪x 5, q⟫ = ⟪x 1, q⟫) (z51' : ⟪x 5, q2⟫ < ⟪x 1, q2⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![1, 4, 2, 3, 5] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![1, 4, 2, 3, 5] : Fin 5 → Fin 7) := by decide
        exact h) (U := {5, 6, 7, 8}) (Dn := {0, 1, 2, 3, 4})
    (by unfold S0xCycUD; decide) q q2 q3
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl f5
        | (rcases f6 with h6 | ⟨h6, h6'⟩
           · exact Or.inl h6
           · exact Or.inr ⟨h6, Or.inl h6'⟩)
        | exact Or.inl f7
        | exact Or.inl f8)
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl (neg_pos.2 f0)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f1,
            Or.inr ⟨by rw [neg_eq_zero]; exact f1', neg_pos.2 f1''⟩⟩
        | exact Or.inl (neg_pos.2 f2)
        | exact Or.inl (neg_pos.2 f3)
        | exact Or.inl (neg_pos.2 f4))
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
      simp at b1 b2 b3 b4 m1 m2 m3 m4
      first
      | linarith
      | exact key_not_rev z51 z51' m2

/-- **Rim `1235`** (4-cycle): `U = {4, 5, 6, 7, 8}`, `Dn = {0, 1, 2, 3}`,
    depths `z2 < z1 = z5`, `z3 < z1`, and `z5 < z1` at `q2`. -/
theorem rim1235 (N : NF29 x) {q q2 q3 : ℝ³}
    (f0 : ⟪(s0x_fac29 N.facets).N 0, q⟫ < 0)
    (f1 : ⟪(s0x_fac29 N.facets).N 1, q⟫ = 0)
    (f1' : ⟪(s0x_fac29 N.facets).N 1, q2⟫ = 0)
    (f1'' : ⟪(s0x_fac29 N.facets).N 1, q3⟫ < 0)
    (f2 : ⟪(s0x_fac29 N.facets).N 2, q⟫ < 0)
    (f3 : ⟪(s0x_fac29 N.facets).N 3, q⟫ < 0)
    (f4 : 0 < ⟪(s0x_fac29 N.facets).N 4, q⟫ ∨
      (⟪(s0x_fac29 N.facets).N 4, q⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 4, q2⟫))
    (f5 : 0 < ⟪(s0x_fac29 N.facets).N 5, q⟫)
    (f6 : 0 < ⟪(s0x_fac29 N.facets).N 6, q⟫ ∨
      (⟪(s0x_fac29 N.facets).N 6, q⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 6, q2⟫))
    (f7 : 0 < ⟪(s0x_fac29 N.facets).N 7, q⟫)
    (f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, q⟫)
    (z21 : ⟪x 2, q⟫ < ⟪x 1, q⟫)
    (z31 : ⟪x 3, q⟫ < ⟪x 1, q⟫)
    (z51 : ⟪x 5, q⟫ = ⟪x 1, q⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr4, hc⟩ := exists_sep F hn (k := 4) (by norm_num)
    (c := (![1, 2, 3, 5] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 5] : Fin 4 → Fin 7) := by decide
        exact h) (U := {4, 5, 6, 7, 8}) (Dn := {0, 1, 2, 3})
    (by unfold S0xCycUD; decide) q q2 q3
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | (rcases f4 with h4 | ⟨h4, h4'⟩
           · exact Or.inl h4
           · exact Or.inr ⟨h4, Or.inl h4'⟩)
        | exact Or.inl f5
        | (rcases f6 with h6 | ⟨h6, h6'⟩
           · exact Or.inl h6
           · exact Or.inr ⟨h6, Or.inl h6'⟩)
        | exact Or.inl f7
        | exact Or.inl f8)
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl (neg_pos.2 f0)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f1,
            Or.inr ⟨by rw [neg_eq_zero]; exact f1', neg_pos.2 f1''⟩⟩
        | exact Or.inl (neg_pos.2 f2)
        | exact Or.inl (neg_pos.2 f3))
  have hcase : i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3 := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩
  rcases hc with hc | hc <;>
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
    simp at b1 b2 b3 b4 m1 m2 m3 m4
    first
    | linarith

/-- **`rimM0143`** (4-cycle): `U = {0, 2, 4, 6}`, `Dn = {1, 3, 5, 7, 8}`. -/
private theorem rimM0143_local (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v0 v1 : ℝ³}
    (hU : ∀ t ∈ ({0, 2, 4, 6} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, v1⟫)
    (hDn : ∀ t ∈ ({1, 3, 5, 7, 8} : Finset (Fin 9)),
      0 < -⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, v1⟫)
    (z41 : ⟪x 4, v0⟫ < ⟪x 1, v0⟫)
    (hz : ⟪x 1, v0⟫ < ⟪x 0, v0⟫ ∨ ⟪x 3, v0⟫ < ⟪x 0, v0⟫) : False := by
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr4, hc⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 4) (by norm_num)
    (c := (![0, 1, 4, 3] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![0, 1, 4, 3] : Fin 4 → Fin 7) := by decide
        exact h) (U := {0, 2, 4, 6}) (Dn := {1, 3, 5, 7, 8})
    (by unfold S0xCycUD; decide) v0 v1 0
    (fun m hm => (hU m hm).imp id (fun ⟨h0, h1⟩ => ⟨h0, Or.inl h1⟩))
    (fun m hm => (hDn m hm).imp id (fun ⟨h0, h1⟩ => ⟨h0, Or.inl h1⟩))
  have hcase : i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3 := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩
  rcases hc with hc | hc <;>
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
    simp at b1 b2 b3 b4
    rcases hz with h01 | h03 <;> linarith

/-- **`rimM01463`** (5-cycle): `U = {0, 2, 4, 6, 7}`, `Dn = {1, 3, 5, 8}`. -/
private theorem rimM01463_local (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v0 v1 : ℝ³}
    (hU : ∀ t ∈ ({0, 2, 4, 6, 7} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, v1⟫)
    (hDn : ∀ t ∈ ({1, 3, 5, 8} : Finset (Fin 9)),
      0 < -⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, v1⟫)
    (z41 : ⟪x 4, v0⟫ < ⟪x 1, v0⟫)
    (z64 : ⟪x 6, v0⟫ < ⟪x 4, v0⟫)
    (hz : ⟪x 1, v0⟫ < ⟪x 0, v0⟫ ∨ ⟪x 3, v0⟫ < ⟪x 0, v0⟫) : False := by
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 5) (by norm_num)
    (c := (![0, 1, 4, 6, 3] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 1, 4, 6, 3] : Fin 5 → Fin 7) := by decide
        exact h) (U := {0, 2, 4, 6, 7}) (Dn := {1, 3, 5, 8})
    (by unfold S0xCycUD; decide) v0 v1 0
    (fun m hm => (hU m hm).imp id (fun ⟨h0, h1⟩ => ⟨h0, Or.inl h1⟩))
    (fun m hm => (hDn m hm).imp id (fun ⟨h0, h1⟩ => ⟨h0, Or.inl h1⟩))
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
      simp at b1 b2 b3 b4
      rcases hz with h01 | h03 <;> linarith

/-- Local copy of `PlanarRegion.rowE` (equation `(6)`). -/
theorem rowE_local (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t)
    (hs : 0 ≤ s - 1) (ht : 0 < t)
    (g4 : h * e < k * (1 - b)) (g6 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (h5 : ⟪x 5 - x 1, x 0 - x 5⟫ < 0) :
    0 ≤ ⟪x 4 - x 1, x 0 - x 5⟫ ∨ ⟪x 0 - x 1, x 0 - x 5⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 0, x 0 - x 5⟫ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h4, h03⟩ := hcon
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun hlex => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj hlex)
  have hD : 0 < N.D ^ 2 := stageG_D2pos N
  have eW : x 0 - x 5 = Y N a (1 - b) (-h) := by
    simp only [Y]; rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have F := fun i => inner_N_Y L a (1 - b) (-h) i
  rw [← eW] at F
  have p4 : 0 < ⟪(s0x_fac29 N.facets).N 4, x 0 - x 5⟫ := by
    rw [F 4, ffp_4]; exact mul_pos hD (by linarith)
  have p6 : 0 < ⟪(s0x_fac29 N.facets).N 6, x 0 - x 5⟫ := by
    rw [F 6, ffp_6]; exact mul_pos hD (by linarith)
  have z41 : ⟪x 4, x 0 - x 5⟫ < ⟪x 1, x 0 - x 5⟫ := by rw [inner_sub_left] at h4; linarith
  have hz : ⟪x 1, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ ∨ ⟪x 3, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ := by
    simp only [inner_sub_left (x _) (x _) (x 0 - x 5)] at h03
    rcases le_or_gt ⟪x 0, x 0 - x 5⟫ ⟪x 1, x 0 - x 5⟫ with h' | h'
    · right; linarith [h03 (by linarith)]
    · exact Or.inl h'
  rcases lt_or_ge ⟪(s0x_fac29 N.facets).N 7, x 0 - x 5⟫ 0 with n7 | p7
  · exact rimM0143_local N hn (v0 := x 0 - x 5) (v1 := x 4 - x 0)
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact Or.inl p4
          | exact Or.inl p6
          | exact Or.inl (edge_pos _ _ (by decide) (by decide)))
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact Or.inl (neg_pos.2 n7)
          | exact Or.inl (neg_pos.2 (edge_neg _ _ (by decide) (by decide)))
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact edge_zero _ _ (by decide) (by decide),
              neg_pos.2 (edge_neg _ _ (by decide) (by decide))⟩) z41 hz
  · have z64 : ⟪x 6, x 0 - x 5⟫ < ⟪x 4, x 0 - x 5⟫ := by
      have e6 : x 6 - x 4 = (s - 1) • (x 4 - x 1) + t • (x 5 - x 1) := by
        rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have f : ⟪x 6 - x 4, x 0 - x 5⟫ =
          (s - 1) * ⟪x 4 - x 1, x 0 - x 5⟫ + t * ⟪x 5 - x 1, x 0 - x 5⟫ := by
        rw [e6, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rw [inner_sub_left (x 6) (x 4)] at f
      linarith [mul_nonneg hs (neg_pos.2 h4).le, mul_pos ht (neg_pos.2 h5)]
    exact rimM01463_local N hn (v0 := x 0 - x 5) (v1 := x 4 - x 0)
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact Or.inl p4
          | exact Or.inl p6
          | exact p7.lt_or_eq.imp id fun h => ⟨h.symm, edge_pos _ _ (by decide) (by decide)⟩
          | exact Or.inl (edge_pos _ _ (by decide) (by decide)))
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact Or.inl (neg_pos.2 (edge_neg _ _ (by decide) (by decide)))
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact edge_zero _ _ (by decide) (by decide),
              neg_pos.2 (edge_neg _ _ (by decide) (by decide))⟩) z41 z64 hz

set_option maxHeartbeats 1600000 in
/-- Step 3 of `perpV_core`, equation `(5)`: the inner product `X . V` is negative. -/
private lemma perpV_xv_neg
    (x : Fin 7 → Euc(3)) (a b h c e k s t : ℝ) (N : NF29 x) :
    (Lt N a b h c e k s t) →
    (Cvx a b h c e k s t) →
    (h < a) →
    (0 ≤ ⟪x 2 - x 3, QQ x h k⟫) →
    (a * (k - 1) - h * c < 0) →
    (⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0) →
    (0 < ⟪x 5 - x 6, x 5 - x 1⟫) →
    (0 < ⟪QQ x h k, x 3 - x 4⟫) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    let z : ℝ := ⟪x 0 - x 1, x 5 - x 1⟫ / YY
    let V : Euc(3) := (1 / h) • (x 0 - x 1 - z • (x 5 - x 1))
    let g : ℝ := 1 + c - k
    (0 < g) →
    let K : ℝ := k * a - h * c
    (0 < K) →
    (0 < YY) →
    let nu : ℝ := ⟪x 4 - x 1, x 5 - x 1⟫
    let vY : ℝ := ⟪x 3 - x 1, x 5 - x 1⟫
    let wY : ℝ := vY - nu
    (wY = ⟪x 5 - x 1, x 3 - x 4⟫) →
    (0 < wY) →
    let fY : ℝ := g * nu + e * YY
    let sig : ℝ := (a - h) * fY - h * g * wY
    (sig = (a - h) * fY - h * g * wY) →
    (0 ≤ sig) →
    (0 < fY) →
    (x 0 - x 1 = -a • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1)) →
    (g * (z * YY) = (g * b + e * (a - h)) * YY - sig) →
    (h • V = x 0 - x 1 - z • (x 5 - x 1)) →
    (⟪V, x 5 - x 1⟫ = 0) →
    ⟪x 4 - x 1, V⟫ < 0 := by
  intro L H hha hDQ hJ hCP hCY hQP YY z V g hg K hK_pos hYY nu vY wY hw_eq hwY_pos fY sig hsig_def
    hsig_nn hfY_pos h0_eq hz_eq hhV_eq hVY
  let H' : ℝ := k * b + h * e
  have hXV_neg : ⟪x 4 - x 1, V⟫ < 0 := by
    set F := g • (x 4 - x 1) + e • (x 5 - x 1) with hF_def
    have hD_eq : x 2 - x 3 = -F - (1 - k) • (x 3 - x 4) := by
      dsimp only [F, g]; rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hQg : g • QQ x h k = (g * H' + e * K) • (x 5 - x 1) - K • F := by
      unfold QQ; dsimp only [F, K, H', g]
      rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x2, N.x4, N.x5]; simp only [nfP]; module
    have hFF_ineq : K * ⟪F, F⟫ ≥ (g * H' + e * K) * fY + (1 - k) * (g * ⟪QQ x h k, x 3 - x 4⟫) := by
      have hdD : ⟪x 2 - x 3, QQ x h k⟫ = -⟪F, QQ x h k⟫ - (1 - k) * ⟪x 3 - x 4, QQ x h k⟫ := by
        rw [hD_eq, inner_sub_left, inner_neg_left, real_inner_smul_left]
      have hdFQ : g * ⟪F, QQ x h k⟫ = (g * H' + e * K) * fY - K * ⟪F, F⟫ := by
        have hFY' : ⟪F, x 5 - x 1⟫ = fY := by
          dsimp only [F, fY, nu, YY]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        calc g * ⟪F, QQ x h k⟫
            = ⟪F, g • QQ x h k⟫ := (real_inner_smul_right _ _ _).symm
          _ = ⟪F, (g * H' + e * K) • (x 5 - x 1) - K • F⟫ := by rw [hQg]
          _ = (g * H' + e * K) * fY - K * ⟪F, F⟫ := by
              rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hFY']
      rw [real_inner_comm (QQ x h k) (x 3 - x 4)] at hdD
      have hdDg := congrArg (g * ·) hdD
      linarith only [hdDg, hdFQ, mul_nonneg hg.le hDQ]
    have hFP_lt : K * ⟪F, x 3 - x 4⟫ < (g * H' + e * K) * wY := by
      have hd : g * ⟪QQ x h k, x 3 - x 4⟫ = (g * H' + e * K) * wY - K * ⟪F, x 3 - x 4⟫ := by
        calc g * ⟪QQ x h k, x 3 - x 4⟫
            = ⟪g • QQ x h k, x 3 - x 4⟫ := (real_inner_smul_left _ _ _).symm
          _ = ⟪(g * H' + e * K) • (x 5 - x 1) - K • F, x 3 - x 4⟫ := by rw [hQg]
          _ = (g * H' + e * K) * wY - K * ⟪F, x 3 - x 4⟫ := by
              rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← hw_eq]
      have hpos := mul_pos hg hQP; linarith
    have hCY_eq : (g * (1 - t) + e * s) * YY > s * fY := by
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have hd : ⟪x 5 - x 6, x 5 - x 1⟫ = -s * nu + (1 - t) * YY := by
        calc ⟪x 5 - x 6, x 5 - x 1⟫
            = ⟪(-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1), x 5 - x 1⟫ := by rw [hC_eq]
          _ = -s * nu + (1 - t) * YY := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hpos : 0 < g * (-s * nu + (1 - t) * YY) := by rw [← hd]; exact mul_pos hg hCY
      dsimp only [fY]; linarith
    have hCP_eq : s * ⟪F, x 3 - x 4⟫ ≥ (g * (1 - t) + e * s) * wY := by
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have hd : ⟪x 5 - x 6, x 3 - x 4⟫ = -s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * wY := by
        calc ⟪x 5 - x 6, x 3 - x 4⟫
            = ⟪(-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1), x 3 - x 4⟫ := by rw [hC_eq]
          _ = -s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * wY := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ← hw_eq]
      have hdF : ⟪F, x 3 - x 4⟫ = g * ⟪x 4 - x 1, x 3 - x 4⟫ + e * wY := by
        calc ⟪F, x 3 - x 4⟫
            = ⟪g • (x 4 - x 1) + e • (x 5 - x 1), x 3 - x 4⟫ := by rw [hF_def]
          _ = g * ⟪x 4 - x 1, x 3 - x 4⟫ + e * wY := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ← hw_eq]
      have hnp : g * (-s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * wY) ≤ 0 := by
        rw [← hd]; exact mul_nonpos_of_nonneg_of_nonpos hg.le hCP
      have hsF : s * ⟪F, x 3 - x 4⟫ = s * (g * ⟪x 4 - x 1, x 3 - x 4⟫ + e * wY) := by rw [hdF]
      linarith
    -- Compare rho * YY > fY:
    have hrho_gt_fY : (g * H' + e * K) * YY > K * fY := by
      have h1' : s * (g * H' + e * K) * wY > s * K * ⟪F, x 3 - x 4⟫ := by
        have := mul_lt_mul_of_pos_left hFP_lt H.hs; linarith
      have h2' : s * K * ⟪F, x 3 - x 4⟫ ≥ K * (g * (1 - t) + e * s) * wY := by
        have := mul_le_mul_of_nonneg_left hCP_eq hK_pos.le; linarith
      have hpos : 0 < s * (g * H' + e * K) - K * (g * (1 - t) + e * s) :=
        pos_of_mul_pos_left (by linarith : 0 < (s * (g * H' + e * K) - K * (g * (1 - t) + e * s)) * wY) hwY_pos.le
      have h3' : s * (g * H' + e * K) * YY > K * (g * (1 - t) + e * s) * YY := by
        have := mul_pos hpos hYY; linarith
      have h4' : K * (g * (1 - t) + e * s) * YY > K * s * fY := by
        have := mul_lt_mul_of_pos_left hCY_eq hK_pos; linarith
      have h5' : s * ((g * H' + e * K) * YY - K * fY) > 0 := by linarith
      linarith [pos_of_mul_pos_right h5' H.hs.le]
    -- Exact expansion of g * h * YY * (-⟪F, V⟫):
    have hFV_eq : g * h * YY * (-⟪F, V⟫) =
        (a - h) * YY * ⟪F, F⟫ - h * g * YY * ⟪F, x 3 - x 4⟫ - sig * fY := by
      have hcoef : g * (b - z) + e * (a - h) = sig / YY := by
        rw [eq_div_iff hYY.ne']; linarith [hz_eq]
      have hgVh : g • (h • V) =
          (h * g) • (x 3 - x 4) - (a - h) • F + (sig / YY) • (x 5 - x 1) := by
        rw [hhV_eq, h0_eq, ← hcoef]; dsimp only [F]; module
      have hFY' : ⟪F, x 5 - x 1⟫ = fY := by
        dsimp only [F, fY, nu, YY]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hd' : g * h * ⟪F, V⟫ =
          h * g * ⟪F, x 3 - x 4⟫ - (a - h) * ⟪F, F⟫ + (sig / YY) * fY := by
        have hstep : g * h * ⟪F, V⟫ = ⟪F, g • (h • V)⟫ := by
          rw [real_inner_smul_right (r := g), real_inner_smul_right (r := h)]; ring
        rw [hstep, hgVh, inner_add_right, inner_sub_right,
            real_inner_smul_right (r := h * g), real_inner_smul_right (r := a - h),
            real_inner_smul_right (r := sig / YY), hFY']
      have hYYne : YY ≠ 0 := hYY.ne'
      have hmul : g * h * ⟪F, V⟫ * YY =
          h * g * ⟪F, x 3 - x 4⟫ * YY - (a - h) * ⟪F, F⟫ * YY + sig * fY := by
        have := congrArg (· * YY) hd'
        simp only [add_mul, sub_mul] at this
        have hcan : sig / YY * fY * YY = sig * fY := by field_simp [hYYne]
        linarith
      linarith
    have hK_sig : 0 < K * (g * h * YY * (-⟪F, V⟫)) := by
      have hterm1 : 0 ≤ sig * ((g * H' + e * K) * YY - K * fY) :=
        mul_nonneg hsig_nn (by linarith)
      have hAK : 0 < h * g + (1 - k) * (a - h) := by
        have : h * g + (1 - k) * (a - h) = -(a * (k - 1) - h * c) := by dsimp only [g]; ring
        linarith
      have hdQP : g * ⟪QQ x h k, x 3 - x 4⟫ = (g * H' + e * K) * wY - K * ⟪F, x 3 - x 4⟫ := by
        calc g * ⟪QQ x h k, x 3 - x 4⟫
            = ⟪g • QQ x h k, x 3 - x 4⟫ := (real_inner_smul_left _ _ _).symm
          _ = ⟪(g * H' + e * K) • (x 5 - x 1) - K • F, x 3 - x 4⟫ := by rw [hQg]
          _ = (g * H' + e * K) * wY - K * ⟪F, x 3 - x 4⟫ := by
              rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← hw_eq]
      have hcomb : K * (g * h * YY * (-⟪F, V⟫)) ≥
          sig * ((g * H' + e * K) * YY - K * fY) +
          (h * g + (1 - k) * (a - h)) * YY * (g * ⟪QQ x h k, x 3 - x 4⟫) := by
        have h1' : (a - h) * YY * (K * ⟪F, F⟫) ≥
            (a - h) * YY * ((g * H' + e * K) * fY + (1 - k) * (g * ⟪QQ x h k, x 3 - x 4⟫)) :=
          mul_le_mul_of_nonneg_left hFF_ineq (mul_pos (sub_pos.2 hha) hYY).le
        have h2' : K * (g * h * YY * (-⟪F, V⟫)) =
            (a - h) * YY * (K * ⟪F, F⟫) - h * g * YY * (K * ⟪F, x 3 - x 4⟫) - sig * (K * fY) := by
          rw [hFV_eq]; ring
        have h3' : K * ⟪F, x 3 - x 4⟫ = (g * H' + e * K) * wY - g * ⟪QQ x h k, x 3 - x 4⟫ := by linarith
        rw [h2', h3']
        have h4' : sig = (a - h) * fY - h * g * wY := hsig_def
        linarith
      have hterm2 : 0 < (h * g + (1 - k) * (a - h)) * YY * (g * ⟪QQ x h k, x 3 - x 4⟫) :=
        mul_pos (mul_pos hAK hYY) (mul_pos hg hQP)
      linarith
    have hFV_neg : ⟪F, V⟫ < 0 := by
      have hpos : 0 < g * h * YY * (-⟪F, V⟫) := pos_of_mul_pos_right hK_sig hK_pos.le
      have hneg : 0 < -⟪F, V⟫ := pos_of_mul_pos_right hpos (mul_pos (mul_pos hg H.hh) hYY).le
      linarith
    have hgXV : g * ⟪x 4 - x 1, V⟫ = ⟪F, V⟫ := by
      rw [hF_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm V (x 5 - x 1), hVY]; ring
    exact neg_of_mul_neg_right (by linarith : g * ⟪x 4 - x 1, V⟫ < 0) hg.le
  exact hXV_neg

set_option maxHeartbeats 1600000 in
/-- Step 5 of `perpV_core`: `Z . V <= 0`, by the lex view `(V, Y, -X)` on rims 14235 and 1235. -/
private lemma perpV_zv_nonpos
    (x : Fin 7 → Euc(3)) (a b h c e k s t : ℝ) (N : NF29 x) :
    (IsNopert (image x univ)) →
    (Lt N a b h c e k s t) →
    (Cvx a b h c e k s t) →
    (1 < s) →
    (h < a) →
    (h * e < k * (1 - b)) →
    (0 < t * (c - k) - (s - 1) * e) →
    (h * s < a) →
    (0 < ⟪x 5 - x 6, x 5 - x 1⟫) →
    (0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    let z : ℝ := ⟪x 0 - x 1, x 5 - x 1⟫ / YY
    let V : Euc(3) := (1 / h) • (x 0 - x 1 - z • (x 5 - x 1))
    let g : ℝ := 1 + c - k
    (0 < g) →
    let K : ℝ := k * a - h * c
    let H' : ℝ := k * b + h * e
    let M : ℝ := a * e + b * c
    let q : ℝ := a * (1 - k) - c * (1 - h)
    (0 < K) →
    (0 < H') →
    (0 < M) →
    (0 < M + q) →
    (0 < YY) →
    (z * YY = ⟪x 0 - x 1, x 5 - x 1⟫) →
    let nu : ℝ := ⟪x 4 - x 1, x 5 - x 1⟫
    let vY : ℝ := ⟪x 3 - x 1, x 5 - x 1⟫
    let wY : ℝ := vY - nu
    (wY = ⟪x 5 - x 1, x 3 - x 4⟫) →
    let fY : ℝ := g * nu + e * YY
    let sig : ℝ := (a - h) * fY - h * g * wY
    (0 ≤ sig) →
    (x 0 - x 1 = -a • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1)) →
    (g * (z * YY) = (g * b + e * (a - h)) * YY - sig) →
    (0 < 1 - z) →
    (h • V = x 0 - x 1 - z • (x 5 - x 1)) →
    (⟪V, x 5 - x 1⟫ = 0) →
    (⟪x 4 - x 1, V⟫ < 0) →
    (0 < z) →
    ⟪x 3 - x 1, V⟫ ≤ 0 := by
  intro hN L H hs hha hg4 hGpos hahs hCY hUY YY z V g hg K H' M q hK_pos hH_pos hM_pos hMq hYY
    hz_mul nu vY wY hw_eq fY sig hsig_nn h0_eq hz_eq h1mz_pos hhV_eq hVY hXV_neg hz_pos
  have hZV : ⟪x 3 - x 1, V⟫ ≤ 0 := by
    by_contra hZV_pos
    push Not at hZV_pos
    have hAV_pos : 0 < ⟪x 2 - x 1, V⟫ := by
      have hA_eq : x 2 - x 1 = (-c) • (x 4 - x 1) - e • (x 5 - x 1) + k • (x 3 - x 1) := by
        rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [hA_eq, inner_add_left, inner_sub_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_comm V (x 5 - x 1), hVY]
      linarith [mul_pos H.hk hZV_pos, mul_pos H.hc (neg_pos.2 hXV_neg)]
    have hD : 0 < N.D ^ 2 := stageG_D2pos N
    have eqq : -(h • V) = Y N (-a) (b - z) h := by
      rw [hhV_eq, h0_eq]; simp only [Y]; rw [N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have eqq2 : -(x 5 - x 1) = Y N 0 1 0 := by
      simp only [Y]; rw [N.x1, N.x5]; simp only [nfP]; module
    have eqq3 : x 4 - x 1 = Y N (-1) 0 0 := by
      simp only [Y]; rw [N.x1, N.x4]; simp only [nfP]; module
    have Fq : ∀ i, ⟪(s0x_fac29 N.facets).N i, -(h • V)⟫ =
        N.D ^ 2 * ffp a b h c e k s t (-a) (b - z) h i := by
      intro i; rw [eqq, inner_N_Y L (-a) (b - z) h i]
    have Fq2 : ∀ i, ⟪(s0x_fac29 N.facets).N i, -(x 5 - x 1)⟫ =
        N.D ^ 2 * ffp a b h c e k s t 0 1 0 i := by
      intro i; rw [eqq2, inner_N_Y L 0 1 0 i]
    have Fq3 : ∀ i, ⟪(s0x_fac29 N.facets).N i, x 4 - x 1⟫ =
        N.D ^ 2 * ffp a b h c e k s t (-1) 0 0 i := by
      intro i; rw [eqq3, inner_N_Y L (-1) 0 0 i]
    have hf0 : ⟪(s0x_fac29 N.facets).N 0, -(h • V)⟫ < 0 := by
      rw [Fq 0, ffp_0]
      have h0_val : (-a) * (k * b - h * -e) + (b - z) * (h * -c - k * -a) + h * (-a * -e - -c * b) =
          -(K * z) := by dsimp only [K]; ring
      rw [h0_val]; exact mul_neg_of_pos_of_neg hD (by linarith [mul_pos hK_pos hz_pos])
    have hf1 : ⟪(s0x_fac29 N.facets).N 1, -(h • V)⟫ = 0 := by
      rw [Fq 1, ffp_1]; ring
    have hf1' : ⟪(s0x_fac29 N.facets).N 1, -(x 5 - x 1)⟫ = 0 := by
      rw [Fq2 1, ffp_1]; ring
    have hf1'' : ⟪(s0x_fac29 N.facets).N 1, x 4 - x 1⟫ < 0 := by
      rw [Fq3 1, ffp_1]; exact mul_neg_of_pos_of_neg hD (by linarith [H.hh])
    have hf2 : ⟪(s0x_fac29 N.facets).N 2, -(h • V)⟫ < 0 := by
      rw [Fq 2, ffp_2]
      have h2_val : (-a) * (b * (1 - k) - -e * (1 - h)) + (b - z) * (-c * (1 - h) - -a * (1 - k)) -
          h * (-a * -e - -c * b) = -(M + q * z) := by dsimp only [M, q]; ring
      rw [h2_val]
      have hpos : 0 < M + q * z := by
        have : M + q * z = (1 - z) * M + z * (M + q) := by ring
        rw [this]; linarith [mul_pos h1mz_pos hM_pos, mul_pos hz_pos hMq]
      exact mul_neg_of_pos_of_neg hD (by linarith)
    have hf3 : ⟪(s0x_fac29 N.facets).N 3, -(h • V)⟫ < 0 := by
      rw [Fq 3, ffp_3]
      have h3_val : (-a) * (1 - b - h) + (b - z + h) * -a = -(a * (1 - z)) := by ring
      rw [h3_val]; exact mul_neg_of_pos_of_neg hD (by linarith [mul_pos H.ha h1mz_pos])
    have hf5 : 0 < ⟪(s0x_fac29 N.facets).N 5, -(h • V)⟫ := by
      rw [Fq 5, ffp_5]; exact mul_pos hD H.hh
    have h6_val : (-a + h) * -e + (b - z) * (1 - -c - k) = sig / YY := by
      rw [eq_div_iff hYY.ne']
      have : g = 1 - -c - k := by dsimp only [g]; ring
      rw [← this]; linarith [hz_eq]
    have hf6 : 0 < ⟪(s0x_fac29 N.facets).N 6, -(h • V)⟫ ∨
        (⟪(s0x_fac29 N.facets).N 6, -(h • V)⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 6, -(x 5 - x 1)⟫) := by
      rcases lt_or_eq_of_le hsig_nn with hs' | hs'
      · left; rw [Fq 6, ffp_6, h6_val]
        exact mul_pos hD (div_pos hs' hYY)
      · right; refine ⟨?_, ?_⟩
        · rw [Fq 6, ffp_6, h6_val, ← hs']; ring
        · rw [Fq2 6, ffp_6]
          have : (0 + 0) * -e + 1 * (1 - -c - k) = g := by dsimp only [g]; ring
          rw [this]; exact mul_pos hD hg
    have hf7 : 0 < ⟪(s0x_fac29 N.facets).N 7, -(h • V)⟫ := by
      rw [Fq 7, ffp_7]
      have h7_eq : g * ((b - z) * (s - 1) - (-a + h) * t) * YY =
          (a - h) * (t * g - (s - 1) * e) * YY + (s - 1) * sig := by
        have hbz : g * (b - z) * YY = -e * (a - h) * YY + sig := by linarith [hz_eq]
        have hstep : g * ((b - z) * (s - 1) - (-a + h) * t) * YY =
            (s - 1) * (g * (b - z) * YY) + (a - h) * t * g * YY := by ring
        rw [hstep, hbz]; ring
      have htg : 0 < t * g - (s - 1) * e := by
        have : t * g - (s - 1) * e = t + (t * (c - k) - (s - 1) * e) := by dsimp only [g]; ring
        linarith [H.ht, hGpos]
      have hpos : 0 < (a - h) * (t * g - (s - 1) * e) * YY :=
        mul_pos (mul_pos (sub_pos.2 hha) htg) hYY
      have hnn : 0 ≤ (s - 1) * sig := mul_nonneg (sub_pos.2 hs).le hsig_nn
      have hprod : 0 < g * ((b - z) * (s - 1) - (-a + h) * t) * YY := by linarith
      exact mul_pos hD (pos_of_mul_pos_right (pos_of_mul_pos_left hprod hYY.le) hg.le)
    have hf8 : 0 < ⟪(s0x_fac29 N.facets).N 8, -(h • V)⟫ := by
      rw [Fq 8, ffp_8]
      have hUY_eq : (s - 1) * nu + t * YY ≤ wY := by
        have hU_eq : x 3 - x 6 = (x 3 - x 4) - (s - 1) • (x 4 - x 1) - t • (x 5 - x 1) := by
          rw [L.hs, L.ht, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
        have hd : ⟪x 3 - x 6, x 5 - x 1⟫ = wY - (s - 1) * nu - t * YY := by
          calc ⟪x 3 - x 6, x 5 - x 1⟫
              = ⟪(x 3 - x 4) - (s - 1) • (x 4 - x 1) - t • (x 5 - x 1), x 5 - x 1⟫ := by rw [hU_eq]
            _ = wY - (s - 1) * nu - t * YY := by
                rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
                    real_inner_comm (x 5 - x 1) (x 3 - x 4), ← hw_eq]
        linarith
      have hCY_raw : 0 < (1 - t) * YY - s * nu := by
        have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
          rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
        have hd : ⟪x 5 - x 6, x 5 - x 1⟫ = -s * nu + (1 - t) * YY := by
          calc ⟪x 5 - x 6, x 5 - x 1⟫
              = ⟪(-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1), x 5 - x 1⟫ := by rw [hC_eq]
            _ = -s * nu + (1 - t) * YY := by
                rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        linarith
      have hz_raw : z * YY = b * YY - (a - h) * nu + h * wY := by
        calc z * YY = ⟪x 0 - x 1, x 5 - x 1⟫ := hz_mul
          _ = ⟪(-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1), x 5 - x 1⟫ := by rw [h0_eq]
          _ = -a * nu + b * YY + h * vY := by
              rw [inner_add_left, inner_add_left, real_inner_smul_left (r := -a),
                  real_inner_smul_left (r := b), real_inner_smul_left (r := h)]
          _ = b * YY - (a - h) * nu + h * wY := by dsimp only [wY]; ring
      have h8_ineq : (a - h * s) * ((1 - t) * YY - s * nu) ≤
          ((-a) * (t - 1) - (b - z + h) * s) * YY := by
        have hstep : ((-a) * (t - 1) - (b - z + h) * s) * YY =
            a * (1 - t) * YY - s * (b + h) * YY + s * (z * YY) := by ring
        rw [hstep, hz_raw]
        have hs' := mul_le_mul_of_nonneg_left hUY_eq (mul_pos H.hs H.hh).le
        linarith
      have hpos : 0 < (a - h * s) * ((1 - t) * YY - s * nu) :=
        mul_pos (sub_pos.2 hahs) hCY_raw
      exact mul_pos hD (pos_of_mul_pos_left (by linarith) hYY.le)
    -- Depth comparisons at q = -(h • V):
    have z14 : ⟪x 1, -(h • V)⟫ < ⟪x 4, -(h • V)⟫ := by
      have : ⟪x 4 - x 1, -(h • V)⟫ = -h * ⟪x 4 - x 1, V⟫ := by
        rw [inner_neg_right, real_inner_smul_right (r := h)]; ring
      rw [inner_sub_left] at this; linarith [mul_pos H.hh (neg_pos.2 hXV_neg)]
    have z21 : ⟪x 2, -(h • V)⟫ < ⟪x 1, -(h • V)⟫ := by
      have : ⟪x 2 - x 1, -(h • V)⟫ = -h * ⟪x 2 - x 1, V⟫ := by
        rw [inner_neg_right, real_inner_smul_right (r := h)]; ring
      rw [inner_sub_left] at this; linarith [mul_pos H.hh hAV_pos]
    have z31 : ⟪x 3, -(h • V)⟫ < ⟪x 1, -(h • V)⟫ := by
      have : ⟪x 3 - x 1, -(h • V)⟫ = -h * ⟪x 3 - x 1, V⟫ := by
        rw [inner_neg_right, real_inner_smul_right (r := h)]; ring
      rw [inner_sub_left] at this; linarith [mul_pos H.hh hZV_pos]
    have z51 : ⟪x 5, -(h • V)⟫ = ⟪x 1, -(h • V)⟫ := by
      have : ⟪x 5 - x 1, -(h • V)⟫ = -h * ⟪V, x 5 - x 1⟫ := by
        rw [inner_neg_right, real_inner_smul_right (r := h), real_inner_comm V (x 5 - x 1)]; ring
      rw [hVY, mul_zero, inner_sub_left] at this; linarith
    have z51' : ⟪x 5, -(x 5 - x 1)⟫ < ⟪x 1, -(x 5 - x 1)⟫ := by
      have : ⟪x 5 - x 1, -(x 5 - x 1)⟫ = -YY := by rw [inner_neg_right]
      rw [inner_sub_left] at this; linarith
    rcases lt_or_ge ⟪(s0x_fac29 N.facets).N 4, -(h • V)⟫ 0 with hf4_lt | hf4_ge
    · exact hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj
        (rim14235 N hf0 hf1 hf1' hf1'' hf2 hf3 hf4_lt hf5 hf6 hf7 hf8 z14 z21 z31 z51 z51'))
    · have hf4 : 0 < ⟪(s0x_fac29 N.facets).N 4, -(h • V)⟫ ∨
          (⟪(s0x_fac29 N.facets).N 4, -(h • V)⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 4, -(x 5 - x 1)⟫) :=
        hf4_ge.lt_or_eq.imp id fun heq => ⟨heq.symm, by
          rw [Fq2 4, ffp_4]; exact mul_pos hD (by linarith [H.hk])⟩
      exact hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj
        (rim1235 N hf0 hf1 hf1' hf1'' hf2 hf3 hf4 hf5 hf6 hf7 hf8 z21 z31 z51))
  exact hZV

set_option maxHeartbeats 1600000 in
/-- Step 6 of `perpV_core`: `a v_Y <= b |Y|^2` (that is, `v <= b / a`), by `PRows.exchange2`. -/
private lemma perpV_v_le
    (x : Fin 7 → Euc(3)) (a b h c e k s t : ℝ) (N : NF29 x) :
    (IsNopert (image x univ)) →
    (OB6 x) →
    (Lt N a b h c e k s t) →
    (Cvx a b h c e k s t) →
    (h < k) →
    (h < a) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    let z : ℝ := ⟪x 0 - x 1, x 5 - x 1⟫ / YY
    let V : Euc(3) := (1 / h) • (x 0 - x 1 - z • (x 5 - x 1))
    let K : ℝ := k * a - h * c
    let H' : ℝ := k * b + h * e
    ((1 - t) * K < s * (H' - k + h)) →
    (H' = k * b + h * e) →
    let M : ℝ := a * e + b * c
    (H' < M) →
    (M = a * e + b * c) →
    (0 < K) →
    let nu : ℝ := ⟪x 4 - x 1, x 5 - x 1⟫
    let vY : ℝ := ⟪x 3 - x 1, x 5 - x 1⟫
    let wY : ℝ := vY - nu
    (wY = ⟪x 5 - x 1, x 3 - x 4⟫) →
    (0 < wY) →
    (0 < 1 - z) →
    (x 0 - x 5 = h • V - (1 - z) • (x 5 - x 1)) →
    (a * h * -⟪x 4 - x 1, V⟫ ≤ (1 - z) * (b * YY - a * nu)) →
    (⟪x 3 - x 1, V⟫ ≤ 0) →
    a * vY ≤ b * YY := by
  intro hN hOB L H hhk hha YY z V K H' hordS hH_def M hHM hM_def hK_pos nu vY wY hw_eq hwY_pos
    h1mz_pos hE_eq heq7 hZV
  -- Step 6: v ≤ b/a via PRows.exchange2
  have hEP : 0 ≤ ⟪x 0 - x 5, x 3 - x 4⟫ := by
    have h1 : N.h0 < -N.a0 := by linarith [L.ha, L.hh]
    have h2 : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0 := by
      have : N.h2 * N.b0 - N.h0 * N.b2 - (N.a0 * N.b2 - N.a2 * N.b0) = H' - M := by
        have ea : N.a0 = -a := by linarith only [L.ha]
        have ec : N.a2 = -c := by linarith only [L.hc]
        have ee : N.b2 = -e := by linarith only [L.he]
        rw [ea, ← L.hb, ← L.hh, ec, ee, ← L.hk, hH_def, hM_def]; ring
      linarith
    rcases PRows.exchange2 N hN hOB h1 h2 with ⟨hcp, h05, h02⟩ | ⟨-, -, h50⟩
    · exfalso
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have h2_ineq : s * ⟪x 4 - x 1, x 3 - x 4⟫ ≤ (1 - t) * wY := by
        have hd : ⟪x 5 - x 6, x 3 - x 4⟫ = -s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * wY := by
          calc ⟪x 5 - x 6, x 3 - x 4⟫
              = ⟪(-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1), x 3 - x 4⟫ := by rw [hC_eq]
            _ = -s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * wY := by
                rw [inner_add_left, real_inner_smul_left (r := -s),
                    real_inner_smul_left (r := 1 - t), ← hw_eq]
        linarith
      have hK_eq : (k - h) • (x 0 - x 5) + h • (x 0 - x 2) =
          (-K) • (x 4 - x 1) + (H' - k + h) • (x 5 - x 1) := by
        dsimp only [K, H']; rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
        simp only [nfP]; module
      have hKx : (H' - k + h) * wY ≤ K * ⟪x 4 - x 1, x 3 - x 4⟫ := by
        have hd : (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ + h * ⟪x 0 - x 2, x 3 - x 4⟫ =
            -K * ⟪x 4 - x 1, x 3 - x 4⟫ + (H' - k + h) * wY := by
          calc (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ + h * ⟪x 0 - x 2, x 3 - x 4⟫
              = ⟪(k - h) • (x 0 - x 5) + h • (x 0 - x 2), x 3 - x 4⟫ := by
                  rw [inner_add_left, real_inner_smul_left (r := k - h), real_inner_smul_left (r := h)]
            _ = ⟪(-K) • (x 4 - x 1) + (H' - k + h) • (x 5 - x 1), x 3 - x 4⟫ := by rw [hK_eq]
            _ = -K * ⟪x 4 - x 1, x 3 - x 4⟫ + (H' - k + h) * wY := by
                rw [inner_add_left, real_inner_smul_left (r := -K),
                    real_inner_smul_left (r := H' - k + h), ← hw_eq]
        have hlhs : (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ + h * ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0 := by
          linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hhk).le h05,
                    mul_nonpos_of_nonneg_of_nonpos H.hh.le h02]
        linarith
      have hc1 : s * (H' - k + h) * wY ≤ K * (s * ⟪x 4 - x 1, x 3 - x 4⟫) := by
        have := mul_le_mul_of_nonneg_left hKx H.hs.le; linarith
      have hc2 : K * (s * ⟪x 4 - x 1, x 3 - x 4⟫) ≤ (1 - t) * K * wY := by
        have := mul_le_mul_of_nonneg_left h2_ineq hK_pos.le; linarith
      have hc3 : s * (H' - k + h) ≤ (1 - t) * K :=
        le_of_mul_le_mul_right (by linarith) hwY_pos
      linarith
    · rw [← neg_sub (x 0) (x 5), inner_neg_left] at h50; linarith
  have hvl : a * vY ≤ b * YY := by
    have hVP : ⟪V, x 3 - x 4⟫ ≤ -⟪x 4 - x 1, V⟫ := by
      have : x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) := by module
      rw [this, inner_sub_right, real_inner_comm (x 3 - x 1) V, real_inner_comm (x 4 - x 1) V]
      linarith
    have h1' : (1 - z) * wY ≤ h * ⟪V, x 3 - x 4⟫ := by
      have hd : ⟪x 0 - x 5, x 3 - x 4⟫ = h * ⟪V, x 3 - x 4⟫ - (1 - z) * wY := by
        calc ⟪x 0 - x 5, x 3 - x 4⟫
            = ⟪h • V - (1 - z) • (x 5 - x 1), x 3 - x 4⟫ := by rw [hE_eq]
          _ = h * ⟪V, x 3 - x 4⟫ - (1 - z) * wY := by
              rw [inner_sub_left, real_inner_smul_left (r := h),
                  real_inner_smul_left (r := 1 - z), ← hw_eq]
      linarith
    have ha1 : a * ((1 - z) * wY) ≤ a * (h * ⟪V, x 3 - x 4⟫) :=
      mul_le_mul_of_nonneg_left h1' H.ha.le
    have ha2 : a * (h * ⟪V, x 3 - x 4⟫) ≤ a * h * (-⟪x 4 - x 1, V⟫) := by
      have := mul_le_mul_of_nonneg_left hVP (mul_pos H.ha H.hh).le; linarith
    have h3' : a * wY ≤ b * YY - a * nu :=
      le_of_mul_le_mul_left (by linarith [heq7]) h1mz_pos
    dsimp only [wY] at h3'; linarith
  exact hvl

set_option maxHeartbeats 1600000 in
/-- Core proof of equations `(4)`, `(5)`, `(7)` of Astra `A186` §1, with `DQ ≥ 0` and `h e < k (1 - b)`
    as hypotheses; used by `perpV`, `perpVT` and `PerpV0.perpV0`. -/
theorem perpV_core (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs : 1 < s) (hh1 : h ≤ 1) (hhk : h < k) (hha : h < a)
    (hg : 0 < 1 + c - k) (hHM : k * b + h * e < a * e + b * c)
    (hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h))
    (hDQ : 0 ≤ ⟪x 2 - x 3, QQ x h k⟫)
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (hg4 : h * e < k * (1 - b))
    (hGpos : 0 < t * (c - k) - (s - 1) * e)
    (hJ : a * (k - 1) - h * c < 0)
    (hahs : h * s < a)
    (hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0)
    (hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫)
    (hCY : 0 < ⟪x 5 - x 6, x 5 - x 1⟫)
    (hUY : 0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫)
    (hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0)
    (hQP : 0 < ⟪QQ x h k, x 3 - x 4⟫) :
    let YY := ⟪x 5 - x 1, x 5 - x 1⟫
    let z := ⟪x 0 - x 1, x 5 - x 1⟫ / YY
    let V := (1 / h) • ((x 0 - x 1) - z • (x 5 - x 1))
    ⟪x 4 - x 1, V⟫ < 0 ∧
    a * h * (-⟪x 4 - x 1, V⟫) ≤ (1 - z) * (b * YY - a * ⟪x 4 - x 1, x 5 - x 1⟫) ∧
    ⟪x 3 - x 1, V⟫ ≤ 0 ∧
    a * ⟪x 3 - x 1, x 5 - x 1⟫ ≤ b * YY := by
  intro YY z V
  set g := 1 + c - k with hg_def
  set K := k * a - h * c with hK_def
  set H' := k * b + h * e with hH_def
  set M := a * e + b * c with hM_def
  set q := a * (1 - k) - c * (1 - h) with hq_def
  set m1 := g * (1 - b) - e * (a - h) with hm1_def
  have hK_pos : 0 < K := H.x0F4
  have hH_pos : 0 < H' := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hM_pos : 0 < M := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hMq : 0 < M + q := by have := H.x5F2; dsimp only [M, q]; linarith
  have hYY : 0 < YY := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hz_mul : z * YY = ⟪x 0 - x 1, x 5 - x 1⟫ := div_mul_cancel₀ _ hYY.ne'
  -- Step 1: DQ ≥ 0 (equation (1))
  -- Step 2: shorthands in unnormalized inner products
  set nu := ⟪x 4 - x 1, x 5 - x 1⟫ with hnu_def
  set vY := ⟪x 3 - x 1, x 5 - x 1⟫ with hvY_def
  set wY := vY - nu with hwY_def
  have hw_eq : wY = ⟪x 5 - x 1, x 3 - x 4⟫ := by
    dsimp only [wY, vY, nu]
    rw [real_inner_comm (x 3 - x 4) (x 5 - x 1)]
    have hsub : x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) := by module
    calc ⟪x 3 - x 1, x 5 - x 1⟫ - ⟪x 4 - x 1, x 5 - x 1⟫
        = ⟪(x 3 - x 1) - (x 4 - x 1), x 5 - x 1⟫ := (inner_sub_left _ _ _).symm
      _ = ⟪x 3 - x 4, x 5 - x 1⟫ := by rw [← hsub]
  have hwY_pos : 0 < wY := by rw [hw_eq]; exact hYP
  -- T = hg P - (a - h)(g X + e Y)
  have hT_eq : TT x a h c e k =
      (h * g) • (x 3 - x 4) - (a - h) • (g • (x 4 - x 1) + e • (x 5 - x 1)) := by
    unfold TT; dsimp only [g]; module
  set fY := g * nu + e * YY with hfY_def
  set sig := (a - h) * fY - h * g * wY with hsig_def
  have hsig_nn : 0 ≤ sig := by
    have hd : ⟪x 5 - x 1, TT x a h c e k⟫ = h * g * wY - (a - h) * fY := by
      calc ⟪x 5 - x 1, TT x a h c e k⟫
          = ⟪x 5 - x 1, (h * g) • (x 3 - x 4) - (a - h) • (g • (x 4 - x 1) + e • (x 5 - x 1))⟫ := by rw [hT_eq]
        _ = (h * g) * ⟪x 5 - x 1, x 3 - x 4⟫ -
              (a - h) * (g * ⟪x 5 - x 1, x 4 - x 1⟫ + e * ⟪x 5 - x 1, x 5 - x 1⟫) := by
            rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
                inner_add_right, real_inner_smul_right, real_inner_smul_right]
        _ = h * g * wY - (a - h) * fY := by
            rw [← hw_eq, real_inner_comm (x 4 - x 1) (x 5 - x 1)]
    linarith
  have hfY_pos : 0 < fY := by
    have : 0 < (a - h) * fY := by linarith [mul_pos (mul_pos H.hh hg) hwY_pos]
    exact pos_of_mul_pos_right this (sub_pos.2 hha).le
  -- Relation between z * YY and sig:
  have h0_eq : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by
    rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have hz_eq : g * (z * YY) = (g * b + e * (a - h)) * YY - sig := by
    have hd : ⟪x 0 - x 1, x 5 - x 1⟫ = -a * nu + b * YY + h * vY := by
      calc ⟪x 0 - x 1, x 5 - x 1⟫
          = ⟪(-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1), x 5 - x 1⟫ := by rw [h0_eq]
        _ = -a * nu + b * YY + h * vY := by
            rw [inner_add_left, inner_add_left, real_inner_smul_left,
                real_inner_smul_left, real_inner_smul_left]
    rw [hz_mul, hd]; dsimp only [sig, fY, wY]; ring
  have h1mz_eq : g * ((1 - z) * YY) = m1 * YY + sig := by
    dsimp only [m1]; linarith [hz_eq]
  have h1mz_pos : 0 < 1 - z := by
    have hprod : 0 < g * ((1 - z) * YY) := by
      rw [h1mz_eq]; linarith [mul_pos hm1 hYY, hsig_nn]
    have hpos : 0 < (1 - z) * YY := pos_of_mul_pos_right hprod hg.le
    exact pos_of_mul_pos_left hpos hYY.le
  -- Express h * V = h • P - (a - h) • F + (sig / (g * YY)) • Y:
  have hhV_eq : h • V = (x 0 - x 1) - z • (x 5 - x 1) := by
    dsimp only [V]; rw [smul_smul, mul_one_div_cancel H.hh.ne', one_smul]
  have hVY : ⟪V, x 5 - x 1⟫ = 0 := by
    have hd : h * ⟪V, x 5 - x 1⟫ = ⟪x 0 - x 1, x 5 - x 1⟫ - z * YY := by
      rw [← real_inner_smul_left, hhV_eq, inner_sub_left, real_inner_smul_left]
    have : h * ⟪V, x 5 - x 1⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left H.hh.ne'
  -- Step 3: prove -⟪X, V⟫ > 0 (equation (5))
  have hXV_neg : ⟪x 4 - x 1, V⟫ < 0 :=
    perpV_xv_neg x a b h c e k s t N L H hha hDQ hJ hCP hCY hQP hg hK_pos hYY hw_eq hwY_pos hsig_def
      hsig_nn hfY_pos h0_eq hz_eq hhV_eq hVY
  -- Step 4: (a X - b Y).E ≥ 0 and equation (7)
  have hE_eq : x 0 - x 5 = h • V - (1 - z) • (x 5 - x 1) := by
    have : x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) := by module
    rw [this, show x 0 - x 1 = h • V + z • (x 5 - x 1) by rw [hhV_eq]; module]; module
  have hYE_neg : ⟪x 5 - x 1, x 0 - x 5⟫ < 0 := by
    have hYE : ⟪x 5 - x 1, x 0 - x 5⟫ = -(1 - z) * YY := by
      calc ⟪x 5 - x 1, x 0 - x 5⟫
          = ⟪x 5 - x 1, h • V - (1 - z) • (x 5 - x 1)⟫ := by rw [hE_eq]
        _ = h * ⟪V, x 5 - x 1⟫ - (1 - z) * YY := by
            rw [inner_sub_right, real_inner_smul_right (r := h),
                real_inner_smul_right (r := 1 - z), real_inner_comm V (x 5 - x 1)]
        _ = -(1 - z) * YY := by rw [hVY]; ring
    rw [hYE]; have := mul_pos h1mz_pos hYY; linarith
  have hrowE : 0 ≤ a * ⟪x 4 - x 1, x 0 - x 5⟫ - b * ⟪x 5 - x 1, x 0 - x 5⟫ := by
    rcases rowE_local N hN L (by linarith) H.ht hg4 hm1 hYE_neg with hXE | ⟨hOE, hZE⟩
    · have h1' := mul_nonneg H.ha.le hXE
      have h2' := mul_pos H.hb (neg_pos.2 hYE_neg)
      linarith
    · have hv : a • (x 4 - x 1) - b • (x 5 - x 1) = h • (x 3 - x 0) - (1 - h) • (x 0 - x 1) := by
        have h30 : x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) := by module
        rw [h30, h0_eq]; module
      have hd' : a * ⟪x 4 - x 1, x 0 - x 5⟫ - b * ⟪x 5 - x 1, x 0 - x 5⟫ =
          h * ⟪x 3 - x 0, x 0 - x 5⟫ - (1 - h) * ⟪x 0 - x 1, x 0 - x 5⟫ := by
        have hl : ⟪a • (x 4 - x 1) - b • (x 5 - x 1), x 0 - x 5⟫ =
            a * ⟪x 4 - x 1, x 0 - x 5⟫ - b * ⟪x 5 - x 1, x 0 - x 5⟫ := by
          rw [inner_sub_left, real_inner_smul_left (r := a), real_inner_smul_left (r := b)]
        have hr : ⟪h • (x 3 - x 0) - (1 - h) • (x 0 - x 1), x 0 - x 5⟫ =
            h * ⟪x 3 - x 0, x 0 - x 5⟫ - (1 - h) * ⟪x 0 - x 1, x 0 - x 5⟫ := by
          rw [inner_sub_left, real_inner_smul_left (r := h), real_inner_smul_left (r := 1 - h)]
        rw [← hl, hv, hr]
      rw [hd']
      have h1' := mul_nonneg H.hh.le hZE
      have h2' := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - h) hOE
      linarith
  have heq7 : a * h * (-⟪x 4 - x 1, V⟫) ≤ (1 - z) * (b * YY - a * nu) := by
    have hXE : ⟪x 4 - x 1, x 0 - x 5⟫ = h * ⟪x 4 - x 1, V⟫ - (1 - z) * nu := by
      calc ⟪x 4 - x 1, x 0 - x 5⟫
          = ⟪x 4 - x 1, h • V - (1 - z) • (x 5 - x 1)⟫ := by rw [hE_eq]
        _ = h * ⟪x 4 - x 1, V⟫ - (1 - z) * nu := by
            rw [inner_sub_right, real_inner_smul_right (r := h), real_inner_smul_right (r := 1 - z)]
    have hYE : ⟪x 5 - x 1, x 0 - x 5⟫ = -(1 - z) * YY := by
      calc ⟪x 5 - x 1, x 0 - x 5⟫
          = ⟪x 5 - x 1, h • V - (1 - z) • (x 5 - x 1)⟫ := by rw [hE_eq]
        _ = h * ⟪V, x 5 - x 1⟫ - (1 - z) * YY := by
            rw [inner_sub_right, real_inner_smul_right (r := h), real_inner_smul_right (r := 1 - z),
                real_inner_comm V (x 5 - x 1)]
        _ = -(1 - z) * YY := by rw [hVY]; ring
    rw [hXE, hYE] at hrowE; linarith
  have hnu_lt : a * nu < b * YY := by
    have : 0 < (1 - z) * (b * YY - a * nu) := by
      exact (mul_pos (mul_pos H.ha H.hh) (neg_pos.2 hXV_neg)).trans_le heq7
    exact sub_pos.mp (pos_of_mul_pos_right this h1mz_pos.le)
  have hz_pos : 0 < z := by
    have : 0 < z * YY := by
      rw [hz_mul]
      have hd : ⟪x 0 - x 1, x 5 - x 1⟫ = b * YY - (a - h) * nu + h * wY := by
        calc ⟪x 0 - x 1, x 5 - x 1⟫
            = ⟪(-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1), x 5 - x 1⟫ := by rw [h0_eq]
          _ = -a * nu + b * YY + h * vY := by
              rw [inner_add_left, inner_add_left, real_inner_smul_left (r := -a),
                  real_inner_smul_left (r := b), real_inner_smul_left (r := h)]
          _ = b * YY - (a - h) * nu + h * wY := by dsimp only [wY]; ring
      rw [hd]
      rcases le_or_gt 0 nu with hnu | hnu
      · linarith [mul_nonneg H.hh.le hnu, mul_pos H.hh hwY_pos]
      · linarith [mul_pos H.hb hYY, mul_neg_of_pos_of_neg (sub_pos.2 hha) hnu, mul_pos H.hh hwY_pos]
    exact pos_of_mul_pos_left this hYY.le
  -- Step 5: Z.V ≤ 0 via lex view (V, Y, -X) on rims 14235 / 1235
  have hZV : ⟪x 3 - x 1, V⟫ ≤ 0 :=
    perpV_zv_nonpos x a b h c e k s t N hN L H hs hha hg4 hGpos hahs hCY hUY hg hK_pos hH_pos hM_pos
      hMq hYY hz_mul hw_eq hsig_nn h0_eq hz_eq h1mz_pos hhV_eq hVY hXV_neg hz_pos
  have hvl : a * vY ≤ b * YY :=
    perpV_v_le x a b h c e k s t N hN hOB L H hhk hha hordS hH_def hHM hM_def hK_pos hw_eq hwY_pos
      h1mz_pos hE_eq heq7 hZV
  exact ⟨hXV_neg, heq7, hZV, hvl⟩


/-- Core proof of equations `(4)`, `(5)`, `(7)` of Astra `A186` §1. -/
theorem perpV (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs : 1 < s) (ht : t < 1) (hh1 : h ≤ 1) (hhk : h < k) (hha : h < a)
    (hg : 0 < 1 + c - k) (hHM : k * b + h * e < a * e + b * c)
    (hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h))
    (hLpos : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hF8 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)))
    (htcse : t * c ≠ s * e)
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (hKh : h < k * a - h * c)
    (hGpos : 0 < t * (c - k) - (s - 1) * e)
    (hJ : a * (k - 1) - h * c < 0)
    (hahs : h * s < a)
    (hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0)
    (hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫)
    (hCY : 0 < ⟪x 5 - x 6, x 5 - x 1⟫)
    (hUY : 0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫)
    (hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0)
    (hQP : 0 < ⟪QQ x h k, x 3 - x 4⟫) :
    let YY := ⟪x 5 - x 1, x 5 - x 1⟫
    let z := ⟪x 0 - x 1, x 5 - x 1⟫ / YY
    let V := (1 / h) • ((x 0 - x 1) - z • (x 5 - x 1))
    ⟪x 4 - x 1, V⟫ < 0 ∧
    a * h * (-⟪x 4 - x 1, V⟫) ≤ (1 - z) * (b * YY - a * ⟪x 4 - x 1, x 5 - x 1⟫) ∧
    ⟪x 3 - x 1, V⟫ ≤ 0 ∧
    a * ⟪x 3 - x 1, x 5 - x 1⟫ ≤ b * YY := by
  have hDQ : 0 ≤ ⟪x 2 - x 3, QQ x h k⟫ := by
    by_contra hlt
    push Not at hlt
    have hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e) :=
      add_pos (mul_pos H.ht H.x0F4)
        (mul_pos (sub_pos.2 hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)))
    exact Transport.endgame N hN hOB (by linarith [L.hc, H.hc]) (by linarith [L.hb, H.hb])
      L H hNn ht hg hhk hLpos hlt (Or.inr ⟨htcse, hF8⟩)
  have hg4 : h * e < k * (1 - b) := by
    have : (1 + c - k) * (k * (1 - b) - h * e) =
        k * ((1 + c - k) * (1 - b) - e * (a - h)) + e * (k * a - h * c - h) := by ring
    have hpos : 0 < (1 + c - k) * (k * (1 - b) - h * e) := by
      rw [this]; linarith [mul_pos H.hk hm1, mul_pos H.he (sub_pos.2 hKh)]
    linarith [pos_of_mul_pos_right hpos hg.le]
  exact perpV_core N hN hOB L H hs hh1 hhk hha hg hHM hordS hDQ hm1 hg4 hGpos hJ hahs hCP hYP hCY hUY hYT hQP

/-- Core proof of equations `(4)`, `(5)`, `(7)` of Astra `A186` §1. -/
theorem perpVT (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs : 1 < s) (ht : t < 1) (hh1 : h ≤ 1) (hhk : h < k) (hha : h < a)
    (hg : 0 < 1 + c - k) (hHM : k * b + h * e < a * e + b * c)
    (hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h))
    (hLpos : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hF8 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)))
    (hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h))
    (hKh : h < k * a - h * c)
    (hGpos : 0 < t * (c - k) - (s - 1) * e)
    (hJ : a * (k - 1) - h * c < 0)
    (hahs : h * s < a)
    (hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0)
    (hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫)
    (hCY : 0 < ⟪x 5 - x 6, x 5 - x 1⟫)
    (hUY : 0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫)
    (hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0)
    (hQP : 0 < ⟪QQ x h k, x 3 - x 4⟫) :
    let YY := ⟪x 5 - x 1, x 5 - x 1⟫
    let z := ⟪x 0 - x 1, x 5 - x 1⟫ / YY
    let V := (1 / h) • ((x 0 - x 1) - z • (x 5 - x 1))
    ⟪x 4 - x 1, V⟫ < 0 ∧
    a * h * (-⟪x 4 - x 1, V⟫) ≤ (1 - z) * (b * YY - a * ⟪x 4 - x 1, x 5 - x 1⟫) ∧
    ⟪x 3 - x 1, V⟫ ≤ 0 ∧
    a * ⟪x 3 - x 1, x 5 - x 1⟫ ≤ b * YY := by
  have hDQ : 0 ≤ ⟪x 2 - x 3, QQ x h k⟫ := by
    by_contra hlt
    push Not at hlt
    have hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e) :=
      add_pos (mul_pos H.ht H.x0F4)
        (mul_pos (sub_pos.2 hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)))
    exact EndgameTie.endgame' N hN hOB (by linarith [L.hc, H.hc]) (by linarith [L.hb, H.hb])
      L H hNn ht hg hhk hLpos hlt (Or.inr hF8)
  have hg4 : h * e < k * (1 - b) := by
    have : (1 + c - k) * (k * (1 - b) - h * e) =
        k * ((1 + c - k) * (1 - b) - e * (a - h)) + e * (k * a - h * c - h) := by ring
    have hpos : 0 < (1 + c - k) * (k * (1 - b) - h * e) := by
      rw [this]; linarith [mul_pos H.hk hm1, mul_pos H.he (sub_pos.2 hKh)]
    linarith [pos_of_mul_pos_right hpos hg.le]
  exact perpV_core N hN hOB L H hs hh1 hhk hha hg hHM hordS hDQ hm1 hg4 hGpos hJ hahs hCP hYP hCY hUY hYT hQP

/-- **`wallPerpV_ofT`**: proves `WallPerpVNT` from `Q58` antecedents. -/
theorem wallPerpV_ofT (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCK : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2)
    (hH4 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0)
    (hU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)))
    (hM : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (-N.a0 - N.h0) * -N.b2 ≤ (1 - N.b0) * (1 + -N.a2 - N.h2))
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
        (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0 ∧
          N.h0 * (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) < N.h2 * (-N.a0 - N.h0) * (N.h2 * -N.a0 - N.h0 * -N.a2))) :
    WallPerpVNT N := by
  intro hs hq hJ hm1ne
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have L : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith) hhk
  have hHM : k * b + h * e < a * e + b * c := by
    have := hMH hs.le (by linarith) hhk; linarith [mul_comm b k]
  have hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) := by
    have := hOS hs.le hq hJ; linarith
  have hLpos : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    nlinarith [mul_pos H.hs (sub_pos.2 hhk)]
  have hck : k ≤ c := hCK hs hq
  have hg : 0 < 1 + c - k := by linarith
  have h4' : h * (1 + c) ≤ k * a := hH4 hs hq hJ
  have hu : 0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)) := hU hs hq hJ
  have hal : 0 < h * c + a * (1 - k) := by linarith
  have hJ' : a * (k - 1) - h * c < 0 := by linarith
  have hG : GuardT a b h c e k s t := ⟨hs, ht, hg, hhk, hha, hHM, hck, h4', hal, hu⟩
  have hF8 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
    have := Edge34.F8_aux H ht h1 hq; linarith
  have hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
    WallGN.CP_nonpos N hN hD.hOB L H hs hhk hha hHM hordS
  obtain ⟨hAC, -⟩ := Transport.rowsC N hN hD.ha2 hD.hb0 L H ht hg hLpos hF8
  have hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0 :=
    WallGN.UC_neg N hN hD.hOB hD.hZ L H ht hg hLpos hF8 hCP hAC
  have hGpos : 0 < t * (c - k) - (s - 1) * e :=
    WallGN.G_pos N L H ht hck hD.hOB.2.2 hUC hCP hAC
  have hhs : h * s ≤ a := (hGA hs.le (by linarith) hhk).has
  obtain ⟨hYP, hCY, -, hUY, -, -⟩ :=
    WallGN.wallGN_signs N hN hD.hOB hD.ha2 hD.hb0 L H hG hLpos hq hJ' hUC hhs
  have hm1_le := hM hs hq hJ
  have hm1 : 0 < (1 + c - k) * (1 - b) - e * (a - h) := by
    rcases lt_or_eq_of_le hm1_le with hlt | heq
    · linarith
    · exfalso; exact hm1ne (by linarith)
  have hKh : h < k * a - h * c := (hK2S hs hq hJ hm1ne).1
  have hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
    rcases le_or_gt 0 ((1 + c - k) * (b - 1) + e * (a - h)) with hm | hm
    · exfalso; linarith
    · exact (Transport.rowsT' N hN hD.ha2 hD.hb0 L H hG hm).2.1
  have hPT : 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫ := by
    have hm : (1 + c - k) * (b - 1) + e * (a - h) < 0 := by linarith
    exact (Transport.rowsT' N hN hD.ha2 hD.hb0 L H hG hm).2.2
  have hQP : 0 < ⟪QQ x h k, x 3 - x 4⟫ :=
    Transport.qP_pos N hN hD.hOB L H hG hLpos hPT
  have hahs : h * s < a := by
    obtain ⟨-, -, -, -, -, hahs'⟩ :=
      WallGN.wallGN_signs N hN hD.hOB hD.ha2 hD.hb0 L H hG hLpos hq hJ' hUC hhs
    exact hahs'
  exact perpVT N hN hD.hOB L H hs ht h1 hhk hha hg hHM hordS hLpos hF8 hm1 hKh hGpos hJ' hahs hCP hYP hCY hUY hYT hQP

/-- **`wallPerpV_of`**: proves `WallPerpVN` from `Q58` antecedents. -/
theorem wallPerpV_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCK : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2)
    (hH4 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0)
    (hU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)))
    (hM : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 →
      (-N.a0 - N.h0) * -N.b2 ≤ (1 - N.b0) * (1 + -N.a2 - N.h2))
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
        (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0 ∧
          N.h0 * (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) < N.h2 * (-N.a0 - N.h0) * (N.h2 * -N.a0 - N.h0 * -N.a2))) :
    WallPerpVN N := by
  intro hs hq hJ htcse hm1ne
  exact wallPerpV_ofT N hN hD ht hMH hA hGA hOS hCK hH4 hU (fun h1 h2 h3 => hM h1 h2 h3 htcse)
    (fun h1 h2 h3 => hK2S h1 h2 h3 htcse) hs hq hJ hm1ne

end Minimality.H29.PerpV
