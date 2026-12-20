module

public import Minimality.Type29Edge34

/-!
# Type 29: the edge 34 at the common direction of the facets 015 and 346

Same method as Type29Edge34.lean, with `v = (a (s - 1), t (a - h), -h (s - 1))`, the common direction of the facets 015 and 346.  For `1 < s`, `D3 > 0`, `D4 < 0`:

* case A is impossible: `(s - 1) (x0 - x5) + v = (0, -D4, 0)` (found by Hydrogen);
* case B is impossible when `G > 0`: `h (s - 1) (x2 - x0) + (k - h) v` is horizontal, and `G > 0` puts it behind the facet 356.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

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

theorem caseA_falseB (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : Region34B a b h c e k s t)
    (hC : 0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫) (h05 : ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0) : False := by
  have r := row_B N hN ha2 hb0 L H R
  have hs1 : 0 < s - 1 := sub_pos.2 R.hs
  have d1 := diff_Y N L 0 5
  simp [rimCpt] at d1
  rw [← neg_sub (x 0) (x 5)] at d1
  have hD : 0 < (a - h) * t - (1 - b) * (s - 1) := by linarith [R.hD4]
  have e1 : Y N 0 ((a - h) * t - (1 - b) * (s - 1)) 0 =
      (s - 1) • Y N (-a) (b - 1) h + Y N (a * (s - 1)) (t * (a - h)) (-(h * (s - 1))) := by unfold Y; module
  have k1 : 0 ≤ ⟪x 3 - x 4, Y N 0 ((a - h) * t - (1 - b) * (s - 1)) 0⟫ := by
    rw [e1, d1, inner_add_right, real_inner_smul_right, inner_neg_right, real_inner_comm (x 0 - x 5) (x 3 - x 4)]
    exact add_nonneg (mul_nonneg hs1.le (by linarith)) r
  have f8 : ffp a b h c e k s t 0 ((a - h) * t - (1 - b) * (s - 1)) 0 8 = -(s * ((a - h) * t - (1 - b) * (s - 1))) := by
    simp [ffp]; ring
  have f7 : ffp a b h c e k s t 0 ((a - h) * t - (1 - b) * (s - 1)) 0 7 = (s - 1) * ((a - h) * t - (1 - b) * (s - 1)) := by
    simp [ffp]; ring
  have p8 := mul_pos H.hs hD
  refine absurd k1 (not_le.2 (sep N hOB L H le_rfl (by rw [f8]; linarith) (Or.inr (by rw [f8]; linarith)) ?_))
  rw [f7]; exact mul_nonneg (mul_pos hs1 hD).le hC

theorem caseB_falseB (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : Region34B a b h c e k s t)
    (hC : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0) (h20 : ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0) : False := by
  have r := row_B N hN ha2 hb0 L H R
  have hs1 : 0 < s - 1 := sub_pos.2 R.hs
  have d1 := diff_Y N L 2 0
  simp [rimCpt] at d1
  rw [← neg_sub (x 2) (x 0)] at d1
  have hβ : 0 < h * (s - 1) := mul_pos H.hh hs1
  have e1 : Y N ((k * a - h * c) * (s - 1)) ((k - h) * (t * (a - h)) - h * (s - 1) * (e + b)) 0 =
      (h * (s - 1)) • Y N (-c + a) (-e - b) (k - h) + (k - h) • Y N (a * (s - 1)) (t * (a - h)) (-(h * (s - 1))) := by
    unfold Y; module
  have k1 : 0 ≤ ⟪x 3 - x 4, Y N ((k * a - h * c) * (s - 1)) ((k - h) * (t * (a - h)) - h * (s - 1) * (e + b)) 0⟫ := by
    rw [e1, d1, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right,
      real_inner_comm (x 2 - x 0) (x 3 - x 4)]
    exact add_nonneg (mul_nonneg hβ.le (by linarith)) (mul_nonneg (sub_nonneg.2 R.hk) r)
  have f8 : ffp a b h c e k s t ((k * a - h * c) * (s - 1)) ((k - h) * (t * (a - h)) - h * (s - 1) * (e + b)) 0 8 =
      -((1 - t) * ((k * a - h * c) * (s - 1)) + s * ((k - h) * (t * (a - h)) - h * (s - 1) * (e + b))) := by simp [ffp]; ring
  have f7 : ffp a b h c e k s t ((k * a - h * c) * (s - 1)) ((k - h) * (t * (a - h)) - h * (s - 1) * (e + b)) 0 7 =
      (h * (s - 1)) * ((t * (1 + c - k) - (s - 1) * e) - (t * a + (s - 1) * b - t * h + t)) := by simp [ffp]; ring
  have hG := R.hG
  refine absurd k1 (not_le.2 (sep N hOB L H le_rfl (by rw [f8]; linarith) (Or.inr (by rw [f8]; linarith)) ?_))
  refine mul_nonneg_of_nonpos_of_nonpos ?_ hC
  rw [f7]; exact mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith [R.hN])

/-- The region is not empty (an open shape of the sample, rounded). -/
example : Region34B (209/2) (1/2) (1/4) (455/4) (1/2) (1) (307/2) (3/4) := by
  constructor <;> norm_num [D3]

def Region34BN (N : NF29 x) : Prop := Region34B (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem region34B_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (R : Region34BN N) : False := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have H := cvx_of N ha2 hb0
  rcases cases34 N hN hOB R.hL (by nlinarith [R.hM]) with ⟨hC, h05⟩ | ⟨hC, h20⟩
  · exact caseA_falseB N hN ha2 hb0 hOB L H R hC h05
  · exact caseB_falseB N hN ha2 hb0 hOB L H R hC h20

end geom
end Minimality.H29.Edge34
