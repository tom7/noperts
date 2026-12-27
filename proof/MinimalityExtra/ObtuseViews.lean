module

public import MinimalityExtra.MirrorSlide
public import MinimalityExtra.TiltedOutline

/-!
# Two views that are not in the mirror plane, for a solid with an obtuse angle at the tip

* `viewSA`: the view along the edge from `S` to the chord over `A`.
* `viewLine`: a view such that `R` is just inside the side of the outline between the ends of the chord over `B`.
-/

@[expose] public section

namespace MinimalityExtra.MirrorSection

open Minimality hiding pt
open MinimalityExtra.SliceMirror
open MinimalityExtra.ChordWalls (dot)
open MinimalityExtra.TiltedOutline

variable {L a b p q y z u w : ℝ}

/-- The solid is not opened by a view. -/
abbrev NoView (L a b : ℝ) (B A R : ℝ × ℝ) : Prop := ¬ HasInwardMotion (Finset.univ.image fun i => pt (hts a b i) (pts L B A R i))

/-- Evaluate the points, the images and the heights. -/
macro "evo" : tactic =>
  `(tactic| simp only [pts, hts, orient, det2, dot, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sub_zero, zero_sub,
      Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul, add_zero, zero_add, neg_zero])

/-- **The view along the edge from `S` to the chord over `A`.** The point `R` is not outside the side next to this edge (`hR`). -/
theorem viewSA (h : Obtuse L a b p q y z u w) (D : 0 < y * (w - q) - (z - L) * (u - p))
    (hR : a * (((u - y) * (z - q) - (w - z) * (y - p)) - (y * (z - q) - (z - L) * (y - p))) ≤ (b - a) * ((u - y) * (z - L) - (w - z) * y))
    (hN : NoView L a b (p, q) (y, z) (u, w)) :
    a * b ≤ y * p + (z - L) * q ∧ a * (b - a) ≤ -(y * (y - p) + (z - L) * (z - q)) := by
  have hS := h.sec
  have sB := h.sB
  obtain ⟨p0, y0, u0, Be, G, P, N, Q, K, Bm⟩ := h.areas
  obtain ⟨sec, hab, HB, q0, qz, Bs⟩ := h
  have hL := sec.hL
  have a0 := sec.ha
  have b0 := sec.hb
  obtain ⟨g1, hg1⟩ : ∃ g1, y = a * g1 := ⟨y / a, by field_simp⟩
  obtain ⟨g2, hg2⟩ : ∃ g2, z = L + a * g2 := ⟨(z - L) / a, by field_simp; ring⟩
  have cn : ∀ {x : ℝ}, 0 < a * x → 0 < x := fun hx => pos_of_mul_pos_right hx a0.le
  have g10 : 0 < g1 := cn (by rwa [← hg1])
  have HB' : p < b * g1 := by
    have : 0 < a * (b * g1 - p) := by rw [hg1] at HB; linarith
    linarith [cn this]
  have P' : 0 < g1 * (z - q) - g2 * (y - p) := cn (by
    have e : a * (g1 * (z - q) - g2 * (y - p)) = y * (z - q) - (z - L) * (y - p) := by linear_combination (-(z - q)) * hg1 + (y - p) * hg2
    rw [e]; exact P)
  have Q' : 0 < (u - y) * g2 - (w - z) * g1 := cn (by
    have e : a * ((u - y) * g2 - (w - z) * g1) = (u - y) * (z - L) - (w - z) * y := by linear_combination (w - z) * hg1 - (u - y) * hg2
    rw [e]; exact Q)
  have R' : 0 < p * w - q * u + b * (g1 * w - g2 * u) := by
    have e : a * (g1 * w - g2 * u) = (y * (w - q) - (z - L) * (u - p)) - (p * (z - L) - q * y) := by linear_combination (-w) * hg1 + u * hg2
    have := cn (by rw [e]; linarith : 0 < a * (g1 * w - g2 * u))
    linarith [mul_pos b0 this]
  have hR' : 0 ≤ (y - p + (b - a) * -g1) * (w - q - b * g2) - (z - q + (b - a) * -g2) * (u - p - b * g1) := by
    have e : a * ((y - p + (b - a) * -g1) * (w - q - b * g2) - (z - q + (b - a) * -g2) * (u - p - b * g1)) =
        (b - a) * ((u - y) * (z - L) - (w - z) * y) - a * (((u - y) * (z - q) - (w - z) * (y - p)) - (y * (z - q) - (z - L) * (y - p))) := by
      rw [hg1, hg2]; ring
    exact nonneg_of_mul_nonneg_right (by rw [e]; linarith only [hR]) a0
  obtain ⟨Y', D', gen, lO, nx, lD, alt⟩ := exists_tilted_outline (n := 7) (h := hts a b) (P := pts L (p, q) (y, z) (u, w))
    (Y := ![(0, 0), (0, L), (u, w), (p - b * g1, q - b * g2), (p + b * g1, q + b * g2), (0, L), (y + a * g1, z + a * g2)]) (g := (g1, g2))
    (D := ![0, g2 * L, g1 * u + g2 * w, b + (g1 * p + g2 * q), -b + (g1 * p + g2 * q), a + (g1 * y + g2 * z), -a + (g1 * y + g2 * z)]) (u, w - L)
    (by
      intro i
      fin_cases i <;> ext <;> simp [pts, hts] <;> linarith)
    (by
      intro i
      fin_cases i <;> simp [pts, hts, dot])
    (not_on_line hS) (pts_injective hS) hN
  have o65 : ∀ k, k ≠ 6 → k ≠ 5 → 0 < orient (Y' 6) (Y' 5) (Y' k) := by
    intro k k6 k5
    fin_cases k
    · exact lO 6 5 0 (Or.inl (by evo; nlinarith only [D, p0, Be, Q, Bs, hg1]))
    · refine lO 6 5 1 (Or.inr ⟨?_, ?_⟩)
      · evo; rw [hg1, hg2]; ring
      · evo; linarith [mul_pos a0 Q]
    · exact lO 6 5 2 (Or.inl (by evo; rw [hg1, hg2] at Q' ⊢; linarith [mul_pos a0 Q']))
    · exact lO 6 5 3 (Or.inl (by evo; rw [hg1, hg2] at P' ⊢; linarith [mul_pos a0 P']))
    · exact lO 6 5 4 (Or.inl (by evo; rw [hg1, hg2] at P' ⊢; linarith [mul_pos a0 P']))
    · exact absurd rfl k5
    · exact absurd rfl k6
  have r5 : Rim Y' 5 := nx 6 5 ⟨by decide, o65⟩
  have h1 : ¬ Rim Y' 1 := not_rim (a := 5) (b := 3) (e := 6)
    (lO 5 3 1 (Or.inr ⟨by evo; ring, by evo; linarith [mul_pos a0 P, mul_pos a0 N, mul_pos (sub_pos.2 hab) Q]⟩))
    (lO 3 6 1 (Or.inl (by evo; rw [hg1, hg2] at P' ⊢; linarith [mul_pos a0 P']))) (o65 1 (by decide) (by decide))
  have h2 : ¬ Rim Y' 2 := by
    have l1 : 0 < orient (Y' 0) (Y' 4) (Y' 2) := lO 0 4 2 (Or.inl (by evo; linarith))
    have l2 : 0 < orient (Y' 4) (Y' 6) (Y' 2) := by
      refine lO 4 6 2 ?_
      have e : orient ((![(0, 0), (0, L), (u, w), (p - b * g1, q - b * g2), (p + b * g1, q + b * g2), (0, L), (y + a * g1, z + a * g2)] : Fin 7 → ℝ × ℝ) 4)
          ((![(0, 0), (0, L), (u, w), (p - b * g1, q - b * g2), (p + b * g1, q + b * g2), (0, L), (y + a * g1, z + a * g2)] : Fin 7 → ℝ × ℝ) 6)
          ((![(0, 0), (0, L), (u, w), (p - b * g1, q - b * g2), (p + b * g1, q + b * g2), (0, L), (y + a * g1, z + a * g2)] : Fin 7 → ℝ × ℝ) 2) =
          (y - p + (b - a) * -g1) * (w - q - b * g2) - (z - q + (b - a) * -g2) * (u - p - b * g1) := by evo; ring
      rw [e]
      rcases hR'.lt_or_eq with g | g
      · exact Or.inl g
      · refine Or.inr ⟨g.symm, ?_⟩
        evo; linarith [mul_pos a0 P, mul_pos a0 N, mul_pos (sub_pos.2 hab) Q]
    have l3 := o65 2 (by decide) (by decide)
    have l4 : 0 < orient (Y' 5) (Y' 0) (Y' 2) := lO 5 0 2 (Or.inl (by evo; linarith [mul_pos u0 hL]))
    have fl : orient (Y' 6) (Y' 0) (Y' 2) = -orient (Y' 0) (Y' 6) (Y' 2) := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    rcases (gen 0 6 2 (by decide) (by decide) (by decide)).lt_or_gt with g | g
    · exact not_rim l1 l2 (by rw [fl]; linarith)
    · exact not_rim g l3 l4
  have four := chain (Y := Y') (D := D') (t := 5) 3 0 4 6 (fun i i5 hi => by
      fin_cases i
      · exact Or.inr (Or.inl rfl)
      · exact absurd hi h1
      · exact absurd hi h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd rfl i5
      · exact Or.inr (Or.inr (Or.inr rfl)))
    (fun _ _ => lO 5 3 0 (Or.inl (by evo; linarith [mul_pos hL (sub_pos.2 HB')])))
    (lO 5 3 4 (Or.inl (by evo; rw [hg1, hg2] at P' ; linarith [mul_pos b0 P'])))
    (lO 5 3 6 (Or.inl (by evo; rw [hg1, hg2] at P' ⊢; linarith [mul_pos a0 P'])))
    (fun _ _ => lO 5 0 4 (Or.inl (by evo; linarith [mul_pos hL (add_pos p0 (mul_pos b0 g10))])))
    (lO 5 0 6 (Or.inl (by evo; linarith [mul_pos hL (add_pos y0 (mul_pos a0 g10))])))
    (lO 5 4 6 (Or.inl (by evo; rw [hg1, hg2] at P' ⊢; linarith [mul_pos a0 P']))) (alt 5 1 r5 h1)
  have gB : 0 < g1 * p + g2 * q := cn (by
    have e : a * (g1 * p + g2 * q) = y * p + (z - L) * q := by linear_combination (-p) * hg1 - q * hg2
    rw [e]; exact sB)
  have d65 := lD 6 5 (Or.inl (by simp only [Matrix.cons_val]; linarith))
  have d03 := lD 0 3 (Or.inl (by simp only [Matrix.cons_val]; linarith))
  have d43 := lD 4 3 (Or.inl (by simp only [Matrix.cons_val]; linarith))
  simp only [Alt] at four
  constructor
  · by_contra hc
    have : 0 < b - (g1 * p + g2 * q) := cn (by
      have e : a * (b - (g1 * p + g2 * q)) = a * b - (y * p + (z - L) * q) := by linear_combination p * hg1 + q * hg2
      rw [e]; linarith)
    have d40 := lD 4 0 (Or.inl (by simp only [Matrix.cons_val]; linarith))
    rcases four with (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) | (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) | (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) | (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) <;> linarith
  · by_contra hc
    have : 0 < (b - a) + (g1 * (y - p) + g2 * (z - q)) := cn (by
      have e : a * ((b - a) + (g1 * (y - p) + g2 * (z - q))) = a * (b - a) + (y * (y - p) + (z - L) * (z - q)) := by
        linear_combination (-(y - p)) * hg1 - (z - q) * hg2
      rw [e]; linarith)
    have d46 := lD 4 6 (Or.inl (by simp only [Matrix.cons_val]; linarith))
    rcases four with (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) | (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) | (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) | (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) <;> linarith

/-- **A view such that `R` is inside, but next to the segment between the images of the longer chord.** -/
theorem viewLine (h : Obtuse L a b p q y z u w) (r1 : 0 < u - p) (D : 0 < y * (w - q) - (z - L) * (u - p))
    (re : 0 ≤ (u - p) * (y - p) + (w - q) * (z - q)) (rs : 0 ≤ (u - p) * y + (w - q) * (z - L)) (rs' : (u - p) * y + (w - q) * (z - L) < a * b)
    (hN : NoView L a b (p, q) (y, z) (u, w)) : a * b * (u - p) ≤ ((u - p) * y + (w - q) * (z - L)) * p := by
  have hS := h.sec
  obtain ⟨p0, y0, u0, Be, G, P, N, Q, K, Bm⟩ := h.areas
  obtain ⟨sec, hab, HB, q0, qz, Bs⟩ := h
  have hL := sec.hL
  have a0 := sec.ha
  have b0 := sec.hb
  by_contra hc
  rw [not_le] at hc
  obtain ⟨r, hr⟩ : ∃ r, u = p + r := ⟨u - p, by ring⟩
  obtain ⟨r', hr'⟩ : ∃ r', w = q + r' := ⟨w - q, by ring⟩
  subst hr hr'
  simp only [add_sub_cancel_left] at *
  obtain ⟨t, ht⟩ : ∃ t, t = r * y + r' * (z - L) := ⟨_, rfl⟩
  rw [← ht] at rs rs' hc
  -- the direction of the view
  obtain ⟨k, k0, k1, k2, k3⟩ : ∃ k, 0 < k ∧ 1 < b * k ∧ p < b * k * r ∧ k * t < a := by
    have ev : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < (a - max (1 / b) (p / (b * r)) * t) + η * -t := by
      refine eventually_pos (Or.inl ?_)
      rw [sub_pos, max_mul_of_nonneg _ _ rs, max_lt_iff]
      constructor
      · rw [div_mul_eq_mul_div, div_lt_iff₀ b0]; linarith only [rs']
      · rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos b0 r1)]; linarith
    obtain ⟨η, η0, hη⟩ := ex_pos ev
    have m1 : 1 / b < max (1 / b) (p / (b * r)) + η := lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ η0)
    have m2 : p / (b * r) < max (1 / b) (p / (b * r)) + η := lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ η0)
    refine ⟨max (1 / b) (p / (b * r)) + η, lt_trans (by positivity) m1, ?_, ?_, by linarith only [hη]⟩
    · rw [div_lt_iff₀ b0] at m1; linarith only [m1]
    · rw [div_lt_iff₀ (mul_pos b0 r1)] at m2; linarith only [m2]
  have rr : 0 < r * r + r' * r' := by linarith only [mul_pos r1 r1, mul_self_nonneg r']
  have bk := mul_pos b0 k0
  have ak := mul_pos a0 k0
  obtain ⟨Y', D', gen, lO, nx, lD, alt⟩ := exists_tilted_outline (n := 7) (h := hts a b) (P := pts L (p, q) (y, z) (p + r, q + r'))
    (Y := ![(0, 0), (0, L), (p + r, q + r'), (p + b * k * r, q + b * k * r'), (p - b * k * r, q - b * k * r'), (y + a * k * r, z + a * k * r'),
      (y - a * k * r, z - a * k * r')]) (g := (-(k * r), -(k * r')))
    (D := ![0, -(k * r') * L, -(k * r) * (p + r) + -(k * r') * (q + r'), b + (-(k * r) * p + -(k * r') * q), -b + (-(k * r) * p + -(k * r') * q),
      a + (-(k * r) * y + -(k * r') * z), -a + (-(k * r) * y + -(k * r') * z)]) (-r', r)
    (by
      intro i
      fin_cases i <;> ext <;> simp [pts, hts] <;> ring)
    (by
      intro i
      fin_cases i <;> simp [pts, hts, dot])
    (not_on_line hS) (pts_injective hS) hN
  have o43 : ∀ i, i ≠ 4 → i ≠ 3 → 0 < orient (Y' 4) (Y' 3) (Y' i) := by
    intro i i4 i3
    fin_cases i
    · exact lO 4 3 0 (Or.inl (by evo; linarith [mul_pos bk G]))
    · exact lO 4 3 1 (Or.inl (by evo; linarith [mul_pos bk K]))
    · refine lO 4 3 2 (Or.inr ⟨?_, ?_⟩)
      · evo; ring
      · evo; linarith [mul_pos b0 rr]
    · exact absurd rfl i3
    · exact absurd rfl i4
    · exact lO 4 3 5 (Or.inl (by evo; linarith [mul_pos bk N]))
    · exact lO 4 3 6 (Or.inl (by evo; linarith [mul_pos bk N]))
  have r3 : Rim Y' 3 := nx 4 3 ⟨by decide, o43⟩
  have bkL : 0 < (b * k * r - p) * L := mul_pos (sub_pos.2 k2) hL
  have h0 : ¬ Rim Y' 0 := not_rim (o43 0 (by decide) (by decide))
    (lO 3 1 0 (Or.inl (by evo; linarith [mul_pos p0 hL]))) (lO 1 4 0 (Or.inl (by evo; linarith)))
  have h2 : ¬ Rim Y' 2 := not_rim (o43 2 (by decide) (by decide))
    (lO 3 1 2 (Or.inl (by evo; linarith [mul_pos (sub_pos.2 k1) K]))) (lO 1 4 2 (Or.inl (by evo; linarith [mul_pos bk K])))
  have akN := mul_pos ak N
  have akD := mul_pos ak D
  have o356 : 0 < orient (Y' 3) (Y' 5) (Y' 6) := lO 3 5 6 (Or.inl (by evo; linarith))
  have o516 : 0 < orient (Y' 5) (Y' 1) (Y' 6) := lO 5 1 6 (Or.inl (by evo; linarith))
  have cy : ∀ i j k, orient (Y' i) (Y' j) (Y' k) = orient (Y' j) (Y' k) (Y' i) := fun i j k => by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have fl : ∀ i j k, orient (Y' i) (Y' k) (Y' j) = -orient (Y' i) (Y' j) (Y' k) := fun i j k => by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have o351 : Rim Y' 5 → Rim Y' 1 → 0 < orient (Y' 3) (Y' 5) (Y' 1) := fun hi _ => by
    rcases (gen 3 5 1 (by decide) (by decide) (by decide)).lt_or_gt with g | g
    · refine absurd hi (not_rim (a := 3) (b := 1) (e := 6) (by rw [fl]; linarith) (by rw [← cy]; exact o516) (by rw [cy]; exact o356))
    · exact g
  have o316 : Rim Y' 1 → Rim Y' 6 → 0 < orient (Y' 3) (Y' 1) (Y' 6) := fun _ hi => by
    rcases (gen 3 1 6 (by decide) (by decide) (by decide)).lt_or_gt with g | g
    · refine absurd hi (not_rim (a := 3) (b := 5) (e := 1) o356 o516 ?_)
      rw [cy, fl]; linarith
    · exact g
  have four := chain (Y := Y') (D := D') (t := 3) 5 1 6 4 (fun i i5 hi => by
      fin_cases i
      · exact absurd hi h0
      · exact Or.inr (Or.inl rfl)
      · exact absurd hi h2
      · exact absurd rfl i5
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))) o351 o356
    (by rw [← cy]; exact o43 5 (by decide) (by decide)) o316 (by rw [← cy]; exact o43 1 (by decide) (by decide))
    (by rw [← cy]; exact o43 6 (by decide) (by decide)) (alt 3 0 r3 h0)
  have kre := mul_nonneg k0.le re
  have krs := mul_nonneg k0.le rs
  rw [ht] at krs k3
  have d53 := lD 5 3 (Or.inl (by simp only [Matrix.cons_val]; linarith))
  have d43 := lD 4 3 (Or.inl (by simp only [Matrix.cons_val]; linarith))
  have d15 := lD 1 5 (Or.inl (by simp only [Matrix.cons_val]; linarith))
  have d61 := lD 6 1 (Or.inl (by simp only [Matrix.cons_val]; linarith))
  simp only [Alt] at four
  rcases four with (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) | (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) | (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) | (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) <;> linarith

end MinimalityExtra.MirrorSection
