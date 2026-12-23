module

public import Minimality.Type29.Edge34

/-!
# Type 29: the edge 34 at the common direction of the facets 015 and 346

Same method as Type29/Edge34.lean, with `v = (a (s - 1), t (a - h), -h (s - 1))`, the common direction of the facets 015 and 346.  For `1 < s`, `D3 > 0`, `D4 < 0`:

* case A is impossible: `(s - 1) (x0 - x5) + v = (0, -D4, 0)` (found by Hydrogen);
* case B is impossible when `G > 0`: `h (s - 1) (x2 - x0) + (k - h) v` is horizontal, and `G > 0` puts it behind the facet 356.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView

namespace Minimality.H29.Edge34

/-- The signs of the facets on the cone of the rim 0143, oriented so that `⟪v, x3 - x4⟫ ≤ 0`. -/
def sg34 : Fin 9 → ℝ := ![1, -1, 1, -1, 1, -1, 1, -1, -1]

theorem exists_K {n : ℕ} (A B : Fin n → ℝ) (h : ∀ i, 0 < A i ∨ (0 ≤ A i ∧ 0 < B i)) : ∃ K : ℝ, 0 < K ∧ ∀ i, 0 < K * A i + B i := by
  have h1 : ∀ i, ∀ᶠ K : ℝ in Filter.atTop, 0 < K * A i + B i := by
    intro i
    rcases h i with hA | ⟨hA, hB⟩
    · filter_upwards [Filter.eventually_gt_atTop (-(B i) / A i)] with K hK
      rw [div_lt_iff₀ hA] at hK; linarith
    · filter_upwards [Filter.eventually_ge_atTop 0] with K hK
      linarith [mul_nonneg hK hA]
  obtain ⟨K, hK, h0⟩ := ((Filter.eventually_all.2 h1).and (Filter.eventually_gt_atTop 0)).exists
  exact ⟨K, h0, hK⟩

section geom
variable {x : Fin 7 → ℝ³}

/-- **The row of the rim 0143 on the pair 3, 4** at any view `v` of the closed cone, with a direction `d` that enters the open cone from `v`. -/
theorem row34_gen (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < sg34 i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ sg34 i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧ 0 < sg34 i * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) :
    0 ≤ ⟪x 3 - x 4, Y N (v 0) (v 1) (v 2)⟫ := by
  obtain ⟨K, hK, hKi⟩ := exists_K _ _ hv
  have sgn : ∀ i, rimSgn 0 i = -sg34 i := by intro i; fin_cases i <;> simp [rimSgn, sg34]
  have hW : ConeW (rimSgn 0) a b h c e k s t ![-v 0, -v 1, -v 2] := by
    intro i
    show 0 ≤ rimSgn 0 i * ffp a b h c e k s t (-v 0) (-v 1) (-v 2) i
    have e : ffp a b h c e k s t (-v 0) (-v 1) (-v 2) i = -ffp a b h c e k s t (v 0) (v 1) (v 2) i := by
      fin_cases i <;> simp [ffp] <;> ring
    rw [e, sgn i, neg_mul_neg]
    rcases hv i with h | h
    exacts [h.le, h.1]
  have hI : ConeS (rimSgn 0) a b h c e k s t ![-(K * v 0 + d 0), -(K * v 1 + d 1), -(K * v 2 + d 2)] := by
    intro i
    show 0 < rimSgn 0 i * ffp a b h c e k s t (-(K * v 0 + d 0)) (-(K * v 1 + d 1)) (-(K * v 2 + d 2)) i
    have e : ffp a b h c e k s t (-(K * v 0 + d 0)) (-(K * v 1 + d 1)) (-(K * v 2 + d 2)) i =
        -(K * ffp a b h c e k s t (v 0) (v 1) (v 2) i + ffp a b h c e k s t (d 0) (d 1) (d 2) i) := by
      fin_cases i <;> simp [ffp] <;> ring
    rw [e, sgn i, neg_mul_neg]
    have := hKi i
    linarith
  have r := weak_rows N hN ha2 hb0 L 0 hI hW 3
  have e1 : Y N (-v 0) (-v 1) (-v 2) = -Y N (v 0) (v 1) (v 2) := by unfold Y; module
  simp [rimPair, e1, inner_neg_right] at r
  rw [inner_sub_left]; linarith

/-- **The region of the facets 015 and 346**, in the shape letters. -/
structure Region34B (a b h c e k s t : ℝ) : Prop where
  hL : h < a
  hM : b * k + h * e < a * e + b * c
  hs : 1 < s
  hk : h ≤ k
  hD3 : 0 < D3 a b h c e k s t
  hD4 : (1 - b) * (s - 1) < (a - h) * t
  hF4 : e * h * (s - 1) < k * t * (a - h)
  hN : t * (1 + c - k) - (s - 1) * e ≤ t * a + (s - 1) * b - t * h + t
  hG : 0 < (1 - t) * ((k * a - h * c) * (s - 1)) + s * ((k - h) * (t * (a - h)) - h * (s - 1) * (e + b))

/-- The common direction of the facets 015 and 346 is in the closed cone of the rim 0143. -/
theorem row_B (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : Region34B a b h c e k s t) :
    0 ≤ ⟪x 3 - x 4, Y N (a * (s - 1)) (t * (a - h)) (-(h * (s - 1)))⟫ := by
  have hs1 : 0 < s - 1 := sub_pos.2 R.hs
  have hLp : 0 < a - h := sub_pos.2 R.hL
  have hd : (s - 1) * (-(2 * t / (s - 1))) = -(2 * t) := by field_simp
  have ha := H.ha
  have ht := H.ht
  have f0 : 0 < (k * a - h * c) * (b * (s - 1) + t * (a - h)) :=
    mul_pos H.x0F4 (add_pos (mul_pos H.hb hs1) (mul_pos ht hLp))
  have f3 : 0 < a * ((a - h) * t - (1 - b) * (s - 1)) := mul_pos ha (by linarith [R.hD4])
  have f5 : 0 < h * (s - 1) := mul_pos H.hh hs1
  have f6 : 0 < (a - h) * (t * (1 + c - k) - (s - 1) * e) := mul_pos hLp H.x2F7
  have f8 : 0 < (1 - t) * (a * (s - 1)) + s * (t * (a - h)) - s * (h * (s - 1)) := by
    have e8 : a * h * ((1 - t) * (a * (s - 1)) + s * (t * (a - h)) - s * (h * (s - 1))) =
        s * h * (a * ((a - h) * t - (1 - b) * (s - 1))) + a * ((1 - t) * a - s * b - s * h + s) * (h * (s - 1)) := by ring
    refine (mul_pos_iff_of_pos_left (mul_pos ha H.hh)).1 ?_
    rw [e8]
    exact add_pos (mul_pos (mul_pos H.hs H.hh) f3) (mul_pos (mul_pos ha H.x0F8) f5)
  have hD3 := R.hD3
  unfold D3 at hD3
  refine row34_gen N hN ha2 hb0 L (v := ![a * (s - 1), t * (a - h), -(h * (s - 1))]) (d := ![0, -(2 * t / (s - 1)), -1]) ?_
  intro i
  fin_cases i
  · left; simp [sg34, ffp]; nlinarith
  · right; constructor <;> simp [sg34, ffp]
    · nlinarith
    · exact ha
  · left; simp [sg34, ffp]; nlinarith
  · left; simp [sg34, ffp]; nlinarith
  · left; simp [sg34, ffp]; nlinarith [R.hF4]
  · left; simp [sg34, ffp]; nlinarith
  · left; simp [sg34, ffp]; nlinarith
  · right; constructor <;> simp [sg34, ffp]
    · nlinarith
    · nlinarith
  · left; simp [sg34, ffp]; nlinarith

/-- The region is not empty (an open shape of the sample, rounded). -/
example : Region34B (209/2) (1/2) (1/4) (455/4) (1/2) (1) (307/2) (3/4) := by
  constructor <;> norm_num [D3]

end geom
end Minimality.H29.Edge34
