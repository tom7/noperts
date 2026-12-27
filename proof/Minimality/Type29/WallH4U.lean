module

public import Minimality.Type29.TieHK
public import Minimality.Type29.ChamberHA
public import Minimality.Type29.Tie356

/-!
# Type 29: `h (1 + c) ≤ k a` and `u ≥ 0` on the main side

For `b ≥ 1` the class inequality `h (1 + c + e) < k (1 + a - b)` gives `h (1 + c) < k a` at once.  For `b < 1` the edge cell `E24a2` with the plane wall `P356N`
give it off the tie of the facet 356 with the edge 24 (`h4_or_tie`), and there it is `Tie356.h4_le`.  With `P356N` again `u ≥ 0` follows.
-/

@[expose] public section

set_option autoImplicit false
open Finset
open Minimality.H21 Minimality.H29 Minimality.H29.SlabT Minimality.H29.StageG Minimality.H29.Edge34 Minimality.H29.Planes Minimality.EdgeTie

namespace Minimality.H29.WallH4U

section scalar
variable {a b h c e k s t : ℝ}

/-- **`h4_or_tie`**: pure real algebra from `b < 1`, `h < a`, `1 < s + t`, `V < 0`,
    `E24a2`, and `P356N`.
    Two one-line identities drive the proof when `a * k < h * (1 + c)`:
    1. `h * (n * (1 + c) + a * (k - e)) = a * (-V) + (h * (1 + c) - a * k) * (1 + a - b - h) > 0`,
       which fires `E24a2` to give `P ≤ k * (s + t - 1)`.
    2. `h * s * (g + e) - a * P = (s + t - 1) * (h * (1 + c) - a * k) + (a - h) * (k * (s + t - 1) - P) > 0`,
       which fires `P356N` to give `k * (s + t - 1) ≤ P`. -/
private theorem h4_or_tie
    (ha : 0 < a) (hh : 0 < h) (hb1 : b < 1) (hah : h < a) (hst : 1 < s + t)
    (hV : h * (1 + c + e) - k * (1 + a - b) < 0)
    (hE24a2 : a * k < h * (1 + c) → 0 < (1 - b - h) * (1 + c) + a * (k - e) →
      (1 - t) * (1 + c) + s * e ≤ s * k)
    (hP356N : a * (e * s + (1 + c - k) * (1 - t)) < h * s * ((1 + c - k) + e) →
      k * (s + t - 1) ≤ e * s + (1 + c - k) * (1 - t)) :
    h * (1 + c) ≤ k * a ∨ (1 - t) * (1 + c) + s * e = s * k := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hka, hne⟩ := hnot
  have hka' : a * k < h * (1 + c) := by linarith only [hka]
  have hn_pos : 0 < (1 - b - h) * (1 + c) + a * (k - e) := by
    have id1 : h * ((1 - b - h) * (1 + c) + a * (k - e)) =
        a * (-(h * (1 + c + e) - k * (1 + a - b))) +
          (h * (1 + c) - a * k) * ((1 - b) + (a - h)) := by ring
    have p1 : 0 < a * (-(h * (1 + c + e) - k * (1 + a - b))) := mul_pos ha (neg_pos.2 hV)
    have p2 : 0 < (h * (1 + c) - a * k) * ((1 - b) + (a - h)) :=
      mul_pos (sub_pos.2 hka') (add_pos (sub_pos.2 hb1) (sub_pos.2 hah))
    exact pos_of_mul_pos_right (by linarith only [id1, p1, p2]) hh.le
  have hPle : e * s + (1 + c - k) * (1 - t) ≤ k * (s + t - 1) := by
    have h1 := hE24a2 hka' hn_pos
    linarith only [h1]
  have hP356_hyp : a * (e * s + (1 + c - k) * (1 - t)) < h * s * ((1 + c - k) + e) := by
    have id2 : h * s * ((1 + c - k) + e) - a * (e * s + (1 + c - k) * (1 - t)) =
        (s + t - 1) * (h * (1 + c) - a * k) +
          (a - h) * (k * (s + t - 1) - (e * s + (1 + c - k) * (1 - t))) := by ring
    have p1 : 0 < (s + t - 1) * (h * (1 + c) - a * k) :=
      mul_pos (sub_pos.2 hst) (sub_pos.2 hka')
    have p2 : 0 ≤ (a - h) * (k * (s + t - 1) - (e * s + (1 + c - k) * (1 - t))) :=
      mul_nonneg (sub_pos.2 hah).le (sub_nonneg.2 hPle)
    linarith only [id2, p1, p2]
  have hPge : k * (s + t - 1) ≤ e * s + (1 + c - k) * (1 - t) := hP356N hP356_hyp
  exact hne (by linarith only [hPle, hPge])

/-- `u ≥ 0` from `h (1 + c) ≤ k a` and the plane wall `P356N`:
`h s (g + e) - a P + (a - h)(P - k (s + t - 1)) = (s + t - 1)(h (1 + c) - k a)`, `P = e s + g (1 - t)`. -/
private theorem u_of_h4 (hah : h < a) (hst : 1 < s + t) (h4 : h * (1 + c) ≤ k * a)
    (hP : a * (e * s + (1 + c - k) * (1 - t)) < h * s * ((1 + c - k) + e) → k * (s + t - 1) ≤ e * s + (1 + c - k) * (1 - t)) :
    0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)) := by
  by_contra hu
  push Not at hu
  have hlt : a * (e * s + (1 + c - k) * (1 - t)) < h * s * ((1 + c - k) + e) := by linarith
  have id : h * s * ((1 + c - k) + e) - a * (e * s + (1 + c - k) * (1 - t)) + (a - h) * (e * s + (1 + c - k) * (1 - t) - k * (s + t - 1)) =
      (s + t - 1) * (h * (1 + c) - k * a) := by ring
  linarith only [hu, mul_nonneg (sub_pos.2 hah).le (sub_nonneg.2 (hP hlt)), mul_nonneg (sub_pos.2 hst).le (sub_nonneg.2 h4)]

end scalar

variable {x : Fin 7 → ℝ³}

/-- **Wall h4 without exceptions**: `h (1 + c) ≤ k a` on the main side. -/
def WallH4UN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0

/-- **Wall `u ≥ 0` without exceptions**. -/
def WallUUN (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2))

theorem wallH4U_of (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1) (hP : P356N N)
    (hA : ChamberHA.WallHAN N) : WallH4UN N := by
  intro hs hq hJ
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.EdgeStrata.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := TieHK.hk_lt N hN hD hq
  have hV : N.h0 * (1 + -N.a2 + -N.b2) - N.h2 * (1 + -N.a0 - N.b0) < 0 := by
    have := hD.hV
    unfold NF29.V at this
    linarith
  by_cases hb : N.b0 < 1
  · have hE : ¬ LiveE24a2 N := (Minimality.EdgeStrata.no_edge_cell_live_of_nopert N hN hD).2.2.2.2.1
    have hE' : -N.a0 * N.h2 < N.h0 * (1 + -N.a2) → 0 < (1 - N.b0 - N.h0) * (1 + -N.a2) + -N.a0 * (N.h2 - -N.b2) →
        (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 ≤ N.s * N.h2 := by
      intro h4 hn
      by_contra hc
      push Not at hc
      refine hE ⟨?_, ?_, ?_⟩
      · rw [facing_eq, slk_015, slk_015]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
      · rw [facing_eq, slk_035, slk_035]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
      · rw [facing_eq, slk_356, slk_356]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) (by simp; linarith)
    rcases h4_or_tie H.ha H.hh hb (hA.ha (by linarith) hhk) H.hst hV hE' (fun h => hP hs (by rw [← mul_assoc]; exact h)) with h | h
    · linarith
    · exact Tie356.h4_le N hN hD ht hs (hA.ha (by linarith) hhk) h
  · push Not at hb
    nlinarith only [hhk, hV, hb, H.hh, H.he]

theorem wallUU_of (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (hP : P356N N)
    (hA : ChamberHA.WallHAN N) (hH : WallH4UN N) : WallUUN N := by
  intro hs hq hJ
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.EdgeStrata.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := TieHK.hk_lt N hN hD hq
  exact u_of_h4 (hA.ha (by linarith) hhk) H.hst (by linarith [hH hs hq hJ]) (fun h => hP hs (by rw [← mul_assoc]; exact h))

end Minimality.H29.WallH4U
