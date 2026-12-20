module

public import Minimality.Type29TiePar

/-!
# Type 29: the walls `H ≤ M` for `s < 1`, and `h < a`

Letters as in `Type29Chamber`; `f07 = t a + (s - 1) b - t h + t`, `Y2 = t (1 + c - k) - (s - 1) e` (the facet 346 at `x0` and `x2`), `ga = t (k - c) - (1 - s) e`, `n = 1 - b - h`.
The edge cell `E02a` gives `Y2 ≤ f07` if `h < k`.  Suppose `s < 1`, `q ≤ 0`, `h < k`, `M ≤ H`, not both `M = H` and `f07 = Y2`.  Then the shape is in `RegionW9`:
* `(b + e) ga = e (f07 - Y2) + t (H - M) > 0`, so `c < k`;
* `s e < t c`: by the wall `P1456N` if `c ≤ k s`, and by `(1 - s)(t c - s e) = s ga + t (c - k s)` if not;
* `s (a k + c n - a e) = a (s k - (1 - t) c - s e) + c ((1 - t) a + s n) > 0`;
* the determinant `g0` of the facets 012, 035, 346 is `a (f07 - Y2) + F3 (t - f07) = a ga + (a k + c n - a e)(f07 - t)`, with `F3 > 0` the facet 035 at `x2`.
If `M = H` and `f07 = Y2`, then the facets 012 and 346 are parallel: `TiePar.par_lex` and `TiePar.par_closed`.
Then `h < a` follows for every `s`: `a ≤ h` and `h c < k a` give `c < k`, so `M < H`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.ChamberHA
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie

section scalar
variable {a b h c e k s t : ℝ}

theorem w9_of_lt (H : Cvx a b h c e k s t) (ht1 : t < 1) (hs : s < 1)
    (hV : h * (1 + c + e) < k * (1 + a - b)) (hM : a * e + b * c ≤ b * k + h * e) (hq : a * (1 - k) ≤ c * (1 - h))
    (hP : c ≤ k * s → s * e ≤ t * c) (hY : t * (1 + c - k) - (s - 1) * e ≤ t * a + (s - 1) * b - t * h + t)
    (hne : a * e + b * c < b * k + h * e ∨ t * (1 + c - k) - (s - 1) * e < t * a + (s - 1) * b - t * h + t) :
    RegionW9 a b h c e k s t := by
  have hs1 := sub_pos.2 hs
  have ht0 := sub_pos.2 ht1
  have hS : 0 < s + t - 1 := by linarith [H.hst]
  have hga : 0 < t * (k - c) - (1 - s) * e := by
    have j : 0 < (b + e) * (t * (k - c) - (1 - s) * e) := by
      rcases hne with h' | h'
      · linarith [mul_nonneg H.he.le (sub_nonneg.2 hY), mul_pos H.ht (sub_pos.2 h')]
      · linarith [mul_pos H.he (sub_pos.2 h'), mul_nonneg H.ht.le (sub_nonneg.2 hM)]
    exact pos_of_mul_pos_right j (add_pos H.hb H.he).le
  have i1 := mul_pos H.hs hga
  have hE : s * e ≤ t * c := by
    rcases le_total c (k * s) with h' | h'
    · exact hP h'
    · have j : 0 < (1 - s) * (t * c - s * e) := by linarith [mul_nonneg H.ht.le (sub_nonneg.2 h')]
      linarith [pos_of_mul_pos_right j hs1.le]
  have hbe : 0 < s * k - (1 - t) * c - s * e := by
    rcases lt_or_ge c (k * s) with h' | h'
    · linarith
    · have j : 0 < (1 - s) * (s * k - (1 - t) * c - s * e) := by linarith [mul_nonneg hS.le (sub_nonneg.2 h')]
      exact pos_of_mul_pos_right j hs1.le
  have hte : e < t * k := by linarith
  have hn : b + h ≤ 1 → 0 ≤ 1 - b - h := fun h => by linarith
  have hbt : 0 < t * a - (s - 1) * (1 - b - h) := by
    rcases le_or_gt 0 (1 - b - h) with hn0 | hn0
    · linarith [mul_pos H.ht H.ha, mul_nonneg hs1.le hn0]
    · have j : 0 < (1 - t) * (t * a - (s - 1) * (1 - b - h)) := by linarith [mul_pos H.ht H.x0F8, mul_pos hS (neg_pos.2 hn0)]
      exact pos_of_mul_pos_right j ht0.le
  have hF3 : 0 < a * k + (1 - b - h) * c - a * e := by
    have j : 0 < s * (a * k + (1 - b - h) * c - a * e) := by linarith [mul_pos H.ha hbe, mul_pos H.hc H.x0F8]
    exact pos_of_mul_pos_right j H.hs.le
  refine ⟨hbe, hga, by linarith, hte, hbt, ?_, ?_, fun hn1 => ?_, fun _ => ?_⟩
  · rcases lt_or_ge (t * a + (s - 1) * b - t * h + t) t with h' | h'
    · linarith [mul_nonneg H.ha.le (sub_nonneg.2 hY), mul_pos H.x2F3 (sub_pos.2 h')]
    · linarith [mul_pos H.ha hga, mul_nonneg hF3.le (sub_nonneg.2 h')]
  · linarith [mul_pos H.x2F3 H.x0F7]
  · have h1 : h ≤ 1 := by linarith [H.hb]
    have j : 0 < a * (b * (1 - k) + e * (1 - h)) := by
      linarith [mul_pos H.hb H.x2F3, mul_nonneg (sub_nonneg.2 h1) H.x2F3.le, mul_nonneg (sub_nonneg.2 hq) (hn hn1), mul_nonneg H.x5F2.le (hn hn1)]
    exact (pos_of_mul_pos_right j H.ha.le).le
  · linarith [mul_pos hs1 (sub_pos.2 hV), mul_pos hs1 H.hh, mul_pos hS H.x0F4]

end scalar

section geom
variable {x : Fin 7 → ℝ³}

/-- **Walls `H < M` for `s < 1`, and `h < a`** (if `q ≤ 0`, `h < k`). -/
structure WallHAN (N : NF29 x) : Prop where
  hM : N.s < 1 → -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) → N.h0 < N.h2 → N.b0 * N.h2 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2
  ha : -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) → N.h0 < N.h2 → N.h0 < -N.a0

/-- The edge cell `E02a`: the facet 346 at `x0` is not below its value at `x2`. -/
theorem y2_le (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hk : N.h0 < N.h2) :
    N.t * (1 + -N.a2 - N.h2) - (N.s - 1) * -N.b2 ≤ N.t * -N.a0 + (N.s - 1) * N.b0 - N.t * N.h0 + N.t := by
  by_contra hY
  push Not at hY
  refine (Minimality.EdgeStrata.no_edge_cell_live_of_nopert N hN hD).2.2.2.1 ⟨?_, ?_⟩
  · rw [facing_eq, slk_1456, slk_1456]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
  · rw [facing_eq, slk_346, slk_346]; exact mul_pos (stageG_D2pos N) (by simp; linarith)

theorem wallHA_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht1 : N.t < 1)
    (hg : N.a2 + N.h2 ≤ 1) (hP : P1456N N) (hMH : ChamberMH.WallMHN N) : WallHAN N := by
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have H := cvx_of N hD.ha2 hD.hb0
  have hV : N.h0 * (1 + -N.a2 + -N.b2) < N.h2 * (1 + -N.a0 - N.b0) := by
    have := hD.hV
    unfold NF29.V at this
    linarith
  have key : N.s < 1 → -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) → N.h0 < N.h2 → N.b0 * N.h2 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 ∨
    N.b0 * N.h2 + N.h0 * -N.b2 = -N.a0 * -N.b2 + N.b0 * -N.a2 ∧
      N.t * (1 + -N.a2 - N.h2) - (N.s - 1) * -N.b2 = N.t * -N.a0 + (N.s - 1) * N.b0 - N.t * N.h0 + N.t := by
    intro hs hq hkh
    by_contra hc
    push Not at hc
    obtain ⟨hM, hne⟩ := hc
    have hY := y2_le N hN hD hkh
    refine regionW9_false N hN hD.ha2 hD.hb0 hD.hOB ht1 h1 hg (w9_of_lt H ht1 hs hV hM hq (hP (by linarith) hkh) hY ?_)
    rcases lt_or_eq_of_le hM with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_ne hY (hne h.symm))
  have hLa : -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) → N.h0 < N.h2 → N.h0 < -N.a0 := by
    intro hq hkh
    by_contra hL
    push Not at hL
    have hck : -N.a2 < N.h2 := by
      by_contra hc
      push Not at hc
      linarith [H.x0F4, mul_le_mul hL hc H.hk.le H.hh.le]
    have hlt : -N.a0 * -N.b2 + N.b0 * -N.a2 < N.b0 * N.h2 + N.h0 * -N.b2 := by
      linarith [mul_pos H.hb (sub_pos.2 hck), mul_nonneg H.he.le (sub_nonneg.2 hL)]
    rcases lt_or_ge N.s 1 with hs | hs
    · rcases key hs hq hkh with h | ⟨h, -⟩ <;> linarith
    · linarith [hMH hs hq hkh]
  refine ⟨fun hs hq hkh => ?_, hLa⟩
  rcases key hs hq hkh with h | ⟨hM, hY⟩
  · exact h
  exfalso
  have hL := hLa hq hkh
  have hbe1 := add_pos H.hb H.he
  have hX : N.t * (-N.a0 - N.h0) = (1 - N.s) * N.b0 := by
    have j : (N.b0 + -N.b2) * (N.t * (-N.a0 - N.h0) - (1 - N.s) * N.b0) = 0 := by linear_combination (-N.t) * hM - N.b0 * hY
    linarith [(mul_eq_zero.1 j).resolve_left hbe1.ne']
  have hV' : N.b0 * (N.h2 - -N.a2) = -N.b2 * (-N.a0 - N.h0) := by linear_combination hM
  have hgz : N.t * (N.h2 - -N.a2) = (1 - N.s) * -N.b2 := by linear_combination -hX - hY
  have hs1 := sub_pos.2 hs
  have hbt : 0 < N.t * -N.a0 - (N.s - 1) * (1 - N.b0 - N.h0) := by
    have e : N.t * -N.a0 - (N.s - 1) * (1 - N.b0 - N.h0) = (1 - N.s) * (1 - N.h0) + N.t * N.h0 := by linear_combination hX
    rw [e]; exact add_pos_of_nonneg_of_pos (mul_nonneg hs1.le (sub_nonneg.2 h1)) (mul_pos H.ht H.hh)
  have hbe : 0 ≤ N.s * N.h2 - (1 - N.t) * -N.a2 - N.s * -N.b2 := by
    rcases le_total (-N.a2) (N.h2 * N.s) with h' | h'
    · linarith [hP (by linarith) hkh h']
    · have j : 0 ≤ (1 - N.s) * (N.s * N.h2 - (1 - N.t) * -N.a2 - N.s * -N.b2) := by
        have := mul_nonneg (show (0 : ℝ) ≤ N.s + N.t - 1 by linarith [H.hst]) (sub_nonneg.2 h')
        linear_combination this - N.s * hgz
      exact nonneg_of_mul_nonneg_right j hs1
  refine hN.2 (Minimality.Gen.lexAny_isRupert (s0x_fac29 N.facets) N.inj ?_)
  rcases hD.hOB.1.lt_or_eq with hUB | hUB
  · exact TiePar.par_lex N hD.hb0 H.hst hs hkh hX hV' hgz hbt hbe hUB
  · exact TiePar.par_closed N hD.hb0 H.hst hs ht1 hkh hX hV' hgz hbe hUB hD.hOB

end geom

/-- The open statement `ChamberMH.StageGOpen29Q25` with one more hypothesis, the walls `WallHAN`. -/
def StageGOpen29Q26 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → WallHAN N → False

theorem stageGOpen29Q25_of_Q26 (hQ : StageGOpen29Q26) : ChamberMH.StageGOpen29Q25 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM
    (wallHA_of N hI hD ht ha hP1 hWM)

end Minimality.H29.ChamberHA
