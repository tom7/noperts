module

public import MinimalityExtra.AcuteRegion
public import MinimalityExtra.TiltedView

/-!
# An acute angle at the tip: the views along four edges

The setting is `MirrorSection.Acute` with `a = l b`. Let `e = A - B`, `r = R - B`, `m = R - A`.

* `viewTB`: the view along the edge from the tip to `(b, B)`.
* `viewBA`: the view along the edge from `(b, B)` to `(a, A)`.
* `viewRB`, `viewRB'`: the view along the edge from `R` to `(b, B)`.
* `viewRA`: the view along the edge from `R` to `(a, A)`. It always opens the solid, if the other views do not.
-/

@[expose] public section

namespace MinimalityExtra.MirrorSection

open Minimality hiding pt
open MinimalityExtra.SliceMirror MinimalityExtra.EdgeViewPlane MinimalityExtra.TiltedView
open MinimalityExtra.ChordWalls (dot)

variable {L b l p q y z u w : ℝ}

/-- The solid is not opened by a view. -/
abbrev Shut (L a b : ℝ) (B A R : ℝ × ℝ) : Prop := ¬ HasInwardMotion (Finset.univ.image fun i => pt (hts a b i) (pts L B A R i))

/-- The areas of the triangles. -/
structure Areas (L p q y z u w : ℝ) : Prop where
  D : 0 < p * z - q * y
  ρ : 0 < p * w - q * u
  σ : 0 < u * z - w * y
  N : 0 < (u - p) * (z - q) - (w - q) * (y - p)
  Q : 0 < (z - w) * y - (L - z) * (u - y)
  K : 0 < (u - p) * (L - q) + (w - q) * p
  P : 0 < (y - p) * (L - q) + (z - q) * p
  F : 0 < (u - p) * (L - z) + (w - q) * y
  G : p * w - q * u < p * z - q * y
  zL : z < L
  qz : q < z

theorem Acute.areas {a : ℝ} (h : Acute L a b p q y z u w) : Areas L p q y z u w := by
  obtain ⟨hL, ha, hab, p0, q0, py, yu, qw, wz, HB, HA, se, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := h
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, sub_zero, mul_zero] at h012 h013 h014 h023 h024 h034 h123 h124 h134 h234
  have zL : z < L := by
    by_contra hc
    push Not at hc
    linarith only [se, mul_pos (p0.trans py) (sub_pos.2 py), mul_nonneg (sub_nonneg.2 hc) (by linarith only [qw, wz] : 0 ≤ z - q)]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, zL, by linarith⟩
  · have := mul_pos (sub_pos.2 (py.trans yu)) (sub_pos.2 zL)
    have := mul_pos (sub_pos.2 qw) (p0.trans py)
    linarith
  · have := mul_nonneg p0.le (sub_nonneg.2 wz)
    have := mul_pos q0 (sub_pos.2 yu)
    linarith

theorem Acute.section {a : ℝ} (h : Acute L a b p q y z u w) : Section L a b (p, q) (y, z) (u, w) := ⟨h.hL, h.ha, h.ha.trans h.hab, h.pent⟩

theorem Acute.l0 (h : Acute L (l * b) b p q y z u w) : 0 < b ∧ 0 < l ∧ l < 1 := by
  have b0 := h.ha.trans h.hab
  refine ⟨b0, pos_of_mul_pos_left h.ha b0.le, ?_⟩
  by_contra hc
  push Not at hc
  have := h.hab
  nlinarith

/-- Evaluate the points, the images and the heights. -/
macro "ev" : tactic =>
  `(tactic| simp only [pts, hts, orient, det2, dot, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sub_zero, zero_sub,
      Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul, add_zero, zero_add, neg_zero])

/-! ## The view along the edge from the tip to `(b, B)` -/

def imTB (L l p q y z u w : ℝ) : Fin 7 → ℝ × ℝ :=
  ![(0, 0), (0, L), (u, w), (0, 0), (2 * p, 2 * q), (y - l * p, z - l * q), (y + l * p, z + l * q)]

def htTB (L l b p q y z u w : ℝ) : Fin 7 → ℝ :=
  ![0, L * q, u * p + w * q, b ^ 2 + (p * p + q * q), p * p + q * q - b ^ 2, y * p + z * q + l * b ^ 2, y * p + z * q - l * b ^ 2]

/-- **The view along the edge from the tip to `(b, B)`.** The tip is the corner. -/
theorem viewTB (h : Acute L (l * b) b p q y z u w) (hN : Shut L (l * b) b (p, q) (y, z) (u, w)) :
    (y - (2 - l) * p) * (w - 2 * q) - (z - (2 - l) * q) * (u - 2 * p) ≤ 0 ∧ (y - u) * p + (z - w) * q ≤ l * b ^ 2 ∧ y * p + (z - L) * q ≤ l * b ^ 2 := by
  obtain ⟨b0, l0, l1⟩ := h.l0
  have hS := h.section
  obtain ⟨D, ρ, σ, N, Q, K, P, F, G, zL, qz⟩ := h.areas
  obtain ⟨hL, ha, hab, p0, q0, py, yu, qw, wz, HB, HA, se, hp⟩ := h
  have HB' : l * p < y := lt_of_mul_lt_mul_left (by linarith : b * (l * p) < b * y) b0.le
  have lp := mul_pos l0 p0
  have lq := mul_pos l0 q0
  have lq' : l * q < q := by nlinarith only [l1, q0]
  have lD := mul_pos l0 D
  have lρ := mul_pos l0 ρ
  have b2 : 0 < b ^ 2 := by positivity
  have lb : l * b ^ 2 < b ^ 2 := by nlinarith only [b0, hab]
  have pL := mul_pos p0 hL
  have yL := mul_pos (p0.trans py) hL
  have uL := mul_pos (p0.trans (py.trans yu)) hL
  have lpL := mul_pos lp hL
  have yL' := mul_pos (sub_pos.2 HB') hL
  have Bs : 0 < p * (L - z) + q * y := add_pos (mul_pos p0 (sub_pos.2 zL)) (mul_pos q0 (p0.trans py))
  have lBs := mul_pos l0 Bs
  have BR : 0 < l * (p * (L - w) + q * u) := mul_pos l0 (add_pos (mul_pos p0 (by linarith)) (mul_pos q0 (by linarith)))
  have pp := mul_lt_mul_of_pos_right py p0
  have qq := mul_lt_mul_of_pos_right qz q0
  have pu := mul_lt_mul_of_pos_right (py.trans yu) p0
  have qw' := mul_lt_mul_of_pos_right qw q0
  have Lq := mul_pos hL q0
  obtain ⟨x, x', x'', a1, a2, a3, b1, b2', b3, c1, c2, c3, vis, o1, o2, o3, -, hh⟩ := fan_plane (n := 7) (by norm_num) (h := hts (l * b) b)
    (P := pts L (p, q) (y, z) (u, w)) (Y := imTB L l p q y z u w) (g := (p / b, q / b)) (d := (1, -1)) (D := htTB L l b p q y z u w) b0
    (by
      intro i
      fin_cases i <;> ext <;> simp [imTB, pts, hts] <;> field_simp <;> ring)
    (by
      intro i
      fin_cases i <;> simp [htTB, pts, hts] <;> field_simp <;> ring)
    (not_on_line hS) (pts_injective hS) (m := 0) (m' := 3) (t := 0) (by decide) (by simp [imTB]) (by decide)
    (by
      intro i hi
      fin_cases i
      · exact absurd rfl hi
      · left; simp [imTB, det2]; exact hL
      · left; simp [imTB, det2]; linarith
      · right; exact ⟨rfl, rfl⟩
      · left; simp [imTB, det2]; linarith
      · left; simp [imTB, det2]; linarith
      · left; simp [imTB, det2]; linarith) ⟨0, 4, 6, by simp [imTB, orient, det2]; intro hc; linarith⟩ hN
  let W : Fin 7 → Prop := fun i => ∃ j, j ≠ i ∧ j ≠ 3 ∧ ∀ k, 0 ≤ orient (imTB L l p q y z u w i) (imTB L l p q y z u w j) (imTB L l p q y z u w k)
  let R : Fin 7 → Fin 7 → Prop := fun i j => htTB L l b p q y z u w i ≤ htTB L l b p q y z u w j
  let Al : Fin 7 → Fin 7 → Fin 7 → Prop := fun x y' z' => R x y' ∧ R x 0 ∧ R z' y' ∧ R z' 0 ∨ R y' x ∧ R 0 x ∧ R y' z' ∧ R 0 z'
  have fan : ∃ x y' z', x ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧ x ≠ 3 ∧ y' ≠ 3 ∧ z' ≠ 3 ∧ x ≠ y' ∧ y' ≠ z' ∧ x ≠ z' ∧ W x ∧ W y' ∧ W z' ∧
      0 ≤ orient (imTB L l p q y z u w 0) (imTB L l p q y z u w x) (imTB L l p q y z u w y') ∧ 0 ≤ orient (imTB L l p q y z u w 0) (imTB L l p q y z u w y') (imTB L l p q y z u w z') ∧
      0 ≤ orient (imTB L l p q y z u w 0) (imTB L l p q y z u w x) (imTB L l p q y z u w z') ∧ Al x y' z' :=
    ⟨x, x', x'', a1, a2, a3, b1, b2', b3, c1, c2, c3, vis _ (Or.inl rfl), vis _ (Or.inr (Or.inl rfl)), vis _ (Or.inr (Or.inr rfl)), o1, o2, o3, hh⟩
  -- the point `(a, A)` is inside
  have h5 : ¬ W 5 := by
    rintro ⟨j, j5, j3, hj⟩
    have e := not_weak_of_quad (a := imTB L l p q y z u w 0) (b := imTB L l p q y z u w 4) (c := imTB L l p q y z u w 6) (e := imTB L l p q y z u w 1)
      (by simp only [imTB]; ev; linarith) (by simp only [imTB]; ev; linarith) (by simp only [imTB]; ev; linarith)
      (by simp only [imTB]; ev; linarith) (by simp only [imTB]; ev; linarith) (by simp only [imTB]; ev; linarith) (hj 0) (hj 4) (hj 6) (hj 1)
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    fin_cases j <;> simp only [imTB, Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at e1 e2 j5 j3
    · linarith only [HB', e1]
    · linarith
    · rw [← e1, ← e2] at G; linarith
    · exact j3 rfl
    · have : p * z - q * y = 0 := by linear_combination p * e2 - q * e1
      linarith only [ρ, G, this]
    · exact j5 rfl
    · linarith only [lp, e1]
  have o42 : 0 < orient (imTB L l p q y z u w 0) (imTB L l p q y z u w 4) (imTB L l p q y z u w 2) := by
    simp only [imTB]; ev; linarith only [ρ]
  have o46 : 0 < orient (imTB L l p q y z u w 0) (imTB L l p q y z u w 4) (imTB L l p q y z u w 6) := by
    simp only [imTB]; ev; linarith only [ρ, G]
  have o41 : 0 < orient (imTB L l p q y z u w 0) (imTB L l p q y z u w 4) (imTB L l p q y z u w 1) := by simp only [imTB]; ev; linarith
  have o21 : 0 < orient (imTB L l p q y z u w 0) (imTB L l p q y z u w 2) (imTB L l p q y z u w 1) := by simp only [imTB]; ev; linarith
  have o61 : 0 < orient (imTB L l p q y z u w 0) (imTB L l p q y z u w 6) (imTB L l p q y z u w 1) := by
    simp only [imTB]; ev; linarith only [Q, F, lpL, Bs]
  have r10 : ¬ R 1 0 := by simp only [R, htTB, Matrix.cons_val]; linarith only [Lq]
  have r64 : ¬ R 6 4 := by simp only [R, htTB, Matrix.cons_val]; linarith only [lb, pp, qq]
  have r24 : ¬ R 2 4 := by simp only [R, htTB, Matrix.cons_val]; linarith only [b2, pu, qw']
  have hV : (y - (2 - l) * p) * (w - 2 * q) - (z - (2 - l) * q) * (u - 2 * p) ≤ 0 := by
    by_contra hV
    push Not at hV
    have h2 : ¬ W 2 := by
      rintro ⟨j, j5, j3, hj⟩
      have e := not_weak_of_quad (a := imTB L l p q y z u w 0) (b := imTB L l p q y z u w 4) (c := imTB L l p q y z u w 6) (e := imTB L l p q y z u w 1)
        (by simp only [imTB]; ev; linarith only [ρ, G]) (by simp only [imTB]; ev; linarith only [Q, F, lpL, Bs])
          (by simp only [imTB]; ev; linarith only [ρ])
        (by simp only [imTB]; ev; linarith only [hV]) (by simp only [imTB]; ev; linarith only [Q, BR]) (by simp only [imTB]; ev; linarith)
          (hj 0) (hj 4) (hj 6) (hj 1)
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      fin_cases j <;> simp only [imTB, Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at e1 e2 j5 j3
      · linarith only [p0, py, yu, e1]
      · linarith only [p0, py, yu, e1]
      · exact j5 rfl
      · exact j3 rfl
      · rw [e1, e2] at ρ; linarith only [ρ]
      · rw [e1, e2] at G; linarith only [G]
      · rw [e1, e2] at G; linarith only [G]
    rcases chain3 (S := W) (Q := Al) (m' := 3) 4 6 1 (fun i i0 i3 hi => by
      fin_cases i
      · exact absurd rfl i0
      · exact Or.inr (Or.inr rfl)
      · exact absurd hi h2
      · exact absurd rfl i3
      · exact Or.inl rfl
      · exact absurd hi h5
      · exact Or.inr (Or.inl rfl)) o46 o41 o61 fan with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
    · exact r10 g4
    · exact r64 g1
  have o26 : 0 < orient (imTB L l p q y z u w 0) (imTB L l p q y z u w 2) (imTB L l p q y z u w 6) := by
    simp only [imTB]; ev; linarith only [G, hV]
  have four := chain4 (S := W) (Q := Al) (m' := 3) 4 2 6 1 (fun i i0 i3 hi => by
      fin_cases i
      · exact absurd rfl i0
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl i3
      · exact Or.inl rfl
      · exact absurd hi h5
      · exact Or.inr (Or.inr (Or.inl rfl))) o42 o46 o41 (fun _ => o26) o21 o61 fan
  refine ⟨hV, ?_, ?_⟩
  · by_contra hc
    have r62 : ¬ R 6 2 := by simp only [R, htTB, Matrix.cons_val]; linarith only [hc]
    rcases four with (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) | (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) | (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) |
      (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) <;> first | exact r62 g3 | exact r24 g1 | exact r10 g4 | exact r64 g1 | exact r62 g1
  · by_contra hc
    have r60 : ¬ R 6 0 := by simp only [R, htTB, Matrix.cons_val]; linarith only [Lq, hc]
    have r61 : ¬ R 6 1 := by simp only [R, htTB, Matrix.cons_val]; linarith only [hc]
    rcases four with (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) | (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) | (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) |
      (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) <;> first | exact r60 g4 | exact r24 g1 | exact r10 g4 | exact r64 g1 | exact r61 g3

/-- What the first inequality of `viewTB` says about `A` and `R`. -/
theorem wide (h : Acute L (l * b) b p q y z u w) (hV : (y - (2 - l) * p) * (w - 2 * q) - (z - (2 - l) * q) * (u - 2 * p) ≤ 0) :
    (2 - l) * p ≤ y ∧ 2 * p ≤ u ∧ ((2 - l) * p < y → 2 * p < u) := by
  obtain ⟨b0, l0, l1⟩ := h.l0
  obtain ⟨D, ρ, σ, N, Q, K, P, F, G, zL, qz⟩ := h.areas
  have HA : u - y ≤ l * (u - p) := le_of_mul_le_mul_left (by linarith only [h.HA] : b * (u - y) ≤ b * (l * (u - p))) b0
  have p0 := h.p0
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = p * z - q * y := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = p * w - q * u := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = y - (2 - l) * p := ⟨_, rfl⟩
  rw [← hΔ, ← hr] at G
  rw [← hΔ] at D
  rw [← hr] at ρ
  have k1 : Δ * (2 * p) + r * t ≤ Δ * u := by
    have e : Δ * u - Δ * (2 * p) - r * t = -p * ((y - (2 - l) * p) * (w - 2 * q) - (z - (2 - l) * q) * (u - 2 * p)) := by rw [hΔ, hr, ht]; ring
    have := mul_nonneg p0.le (neg_nonneg.2 hV)
    linarith
  have k2 : (1 - l) * u ≤ 2 * (1 - l) * p + t := by linarith
  have t0 : 0 ≤ t := by
    have k3 := mul_le_mul_of_nonneg_left k1 (sub_pos.2 l1).le
    have k4 := mul_le_mul_of_nonneg_left k2 D.le
    have : 0 ≤ (Δ - (1 - l) * r) * t := by linarith
    refine nonneg_of_mul_nonneg_right this ?_
    have := mul_pos l0 ρ
    linarith
  refine ⟨by linarith, ?_, fun ht' => ?_⟩
  · exact le_of_mul_le_mul_left (by linarith [mul_nonneg ρ.le t0]) D
  · exact lt_of_mul_lt_mul_left (by linarith [mul_pos ρ (by linarith only [ht, ht'] : 0 < t)]) D.le

/-! ## The tip is inside -/

/-- The tip is between `(-b, B)` and `S`, or on the right of the line through them. In the first case, the tilt moves it inside. -/
theorem tip_hidden {h : Fin 7 → ℝ} {P Y : Fin 7 → ℝ × ℝ} {m m' : Fin 7} (hL : 0 < L) (Y0 : Y 0 = (0, 0)) (Y1 : Y 1 = (0, L)) (P0 : P 0 = (0, 0)) (P1 : P 1 = (0, L))
    (h0 : h 0 = 0) (h1 : h 1 = 0) (hM : 0 < (Y m).1) (y4 : (Y 4).1 ≤ 0) (hd : 0 < det2 (Y 4) (Y m)) (hT : ∀ j, j ≠ 0 → j ≠ m' → Y j ≠ (0, 0))
    (edge : (Y 4).1 = 0 → (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → j ≠ m' → 0 < (Y j).1) ∧ 0 < (h m' - h m) * h 4) : ¬ Seen h P Y m m' 0 := by
  intro hs
  obtain ⟨j, j0, jm, H⟩ := hs
  have W : ∀ k, 0 ≤ det2 (Y j) (Y k) := fun k => by
    have : 0 ≤ orient (Y 0) (Y j) (Y k) := (H k).elim le_of_lt fun h => h.1.ge
    rw [Y0] at this
    simpa [orient, det2] using this
  have W1 := W 1
  have W4 := W 4
  have Wm := W m
  rw [Y1] at W1
  simp only [det2, mul_zero, sub_zero] at W1 W4 Wm hd
  have k1 := mul_nonneg hd.le W1
  have k2 := mul_nonneg (mul_nonneg hL.le (neg_nonneg.2 y4)) Wm
  have k3 := mul_nonneg (mul_nonneg hL.le hM.le) W4
  have z1 : (Y j).1 = 0 := by
    have : ((Y 4).1 * (Y m).2 - (Y 4).2 * (Y m).1) * ((Y j).1 * L) = 0 := by linarith
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hd.ne')).resolve_right hL.ne'
  rcases y4.lt_or_eq with g | g
  · refine hT j j0 jm (Prod.ext z1 ?_)
    have : (L * (Y m).1) * ((Y j).1 * (Y 4).2 - (Y j).2 * (Y 4).1) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left (mul_pos hL hM).ne'
    rw [z1] at this
    exact (mul_eq_zero.1 (by linarith : (Y j).2 * (Y 4).1 = 0)).resolve_right g.ne
  · obtain ⟨e1, e2⟩ := edge g
    by_cases j1 : j = 1
    · rw [j1, Y1] at Wm
      have := mul_pos hL hM
      simp only [zero_mul, zero_sub] at Wm; linarith
    by_cases j4 : j = 4
    · subst j4
      have := H 1
      rw [Y0, Y1, P0, P1, h0, h1] at this
      simp only [orient, det2, g, Prod.fst_sub, Prod.snd_sub, sub_zero, zero_mul, mul_zero, zero_sub, lt_irrefl, true_and, false_or] at this
      have := mul_pos e2 (mul_pos hL hM)
      linarith
    · exact (e1 j j0 j1 j4 jm).ne' z1

/-! ## The view along the edge from `(b, B)` to `(a, A)` -/

def imBA' (L k p q y z u w : ℝ) : Fin 7 → ℝ × ℝ :=
  ![(0, 0), (0, L), (u, w), (p + k * (y - p), q + k * (z - q)), (p - k * (y - p), q - k * (z - q)), (p + k * (y - p), q + k * (z - q)),
    (p + (2 - k) * (y - p), q + (2 - k) * (z - q))]

/-- **The view along the edge from `(b, B)` to `(a, A)`.** First `(b, B)` is seen, then `(a, A)`. In the second case, the tip has to be inside before the tilt. -/
theorem viewBA (h : Acute L (l * b) b p q y z u w) (hW : (2 - l) * p ≤ y) (hN : Shut L (l * b) b (p, q) (y, z) (u, w)) :
    b ^ 2 * (1 - l) ≤ (u - p) * (y - p) + (w - q) * (z - q) ∧ ((2 - l) * p < y → (y - u) * (y - p) + (z - w) * (z - q) ≤ l * (1 - l) * b ^ 2) := by
  obtain ⟨b0, l0, l1⟩ := h.l0
  have hS := h.section
  obtain ⟨D, ρ, σ, N, Q, K, P, F, G, zL, qz⟩ := h.areas
  obtain ⟨hL, ha, hab, p0, q0, py, yu, qw, wz, HB, HA, se, hp⟩ := h
  have l1' := sub_pos.2 l1
  obtain ⟨k, hk⟩ : ∃ k, (1 - l) * k = 1 := ⟨1 / (1 - l), by field_simp⟩
  obtain ⟨c, hc⟩ : ∃ c, b * c = k := ⟨k / b, by field_simp⟩
  have k0 : 0 < k := pos_of_mul_pos_right (by linarith : 0 < (1 - l) * k) l1'.le
  have k1 : 0 < k - 1 := by have := mul_pos l0 k0; linarith
  have e1 := sub_pos.2 py
  have e2 := sub_pos.2 qz
  have M1 : 0 < p + k * (y - p) := by have := mul_pos k0 e1; linarith
  have B1 : p - k * (y - p) ≤ 0 := by
    have := mul_nonneg k0.le (sub_nonneg.2 hW)
    have e : k * (y - (2 - l) * p) = k * (y - p) - (1 - l) * k * p := by ring
    rw [e, hk] at this; linarith
  have kD := mul_pos k0 D
  have kN := mul_pos k0 N
  have kP := mul_pos k0 P
  have kP' := mul_pos k1 P
  have kN' := mul_pos k1 N
  have uL := mul_pos (p0.trans (py.trans yu)) hL
  have ML := mul_pos M1 hL
  have b2 : 0 < b ^ 2 := by positivity
  have bl := mul_pos b2 l1'
  have lbl := mul_pos l0 bl
  have re : 0 < (u - p) * (y - p) + (w - q) * (z - q) := add_pos (mul_pos (by linarith) e1) (mul_pos (by linarith) e2)
  have T0 : ∀ j, j ≠ 0 → imBA' L k p q y z u w j ≠ (0, 0) := by
    intro j j0 e
    have f1 := congrArg Prod.fst e
    have f2 := congrArg Prod.snd e
    fin_cases j <;> simp only [imBA', Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at f1 f2 j0
    · exact j0 rfl
    · linarith
    · linarith
    · linarith only [p0, B1, f1]
    · have : p * z - q * y = 0 := by linear_combination (z - q) * f1 - (y - p) * f2
      linarith only [ρ, G, this]
    · linarith only [p0, B1, f1]
    · have : p * z - q * y = 0 := by linear_combination (z - q) * f1 - (y - p) * f2
      linarith only [ρ, G, this]
  let De : Fin 7 → ℝ := fun i => b * (1 - l) * hts (l * b) b i - ((y - p) * (pts L (p, q) (y, z) (u, w) i).1 + (z - q) * (pts L (p, q) (y, z) (u, w) i).2)
  have main : ∀ m m' : Fin 7, (m = 3 ∧ m' = 5 ∨ m = 5 ∧ m' = 3 ∧ (2 - l) * p < y) →
      Alternate (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imBA' L k p q y z u w) De m m' 2 m 1 4 := by
    intro m m' hm
    have Ym : imBA' L k p q y z u w m = (p + k * (y - p), q + k * (z - q)) := by rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    have Ym' : imBA' L k p q y z u w m' = (p + k * (y - p), q + k * (z - q)) := by rcases hm with ⟨-, rfl⟩ | ⟨-, rfl, -⟩ <;> rfl
    have nm : m ≠ m' ∧ (2 : Fin 7) ≠ m' ∧ m' ≠ 4 ∧ m' ≠ 6 := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> decide
    refine chain3 (S := Seen (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imBA' L k p q y z u w) m m') (m' := m') (Y := imBA' L k p q y z u w) (t := 2) m 1 4
      ?_ ?_ ?_ ?_ (fan_tip (n := 7) (by norm_num) (g := (-(c * (y - p)), -(c * (z - q)))) (d := (y - p, z - q)) (κ := b * (1 - l)) (mul_pos b0 l1') ?_ ?_
        (not_on_line hS) (pts_injective hS) 0 2 1 4 nm.1 (by rw [Ym, Ym']) nm.2.1 rfl ?_ ?_ ?_ hN)
    · -- the tip and `(-a, A)` are inside
      have s0 : ¬ Seen (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imBA' L k p q y z u w) m m' 0 := by
        refine tip_hidden hL rfl rfl rfl rfl rfl rfl (by rw [Ym]; exact M1) B1 ?_ (fun j j0 _ => T0 j j0) ?_
        · rw [Ym]; simp only [imBA']; ev; linarith only [kD]
        · intro g
          have g' : p - k * (y - p) = 0 := g
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hW'⟩
          · refine ⟨fun j j0 j1 j4 j5 => ?_, by ev; linarith only [bl]⟩
            fin_cases j <;> simp only [imBA', Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at j0 j1 j4 j5 ⊢
            · exact absurd rfl j0
            · exact absurd rfl j1
            · linarith only [p0, py, yu]
            · exact M1
            · exact absurd rfl j4
            · exact absurd rfl j5
            · linarith only [py, g']
          · exfalso
            have := mul_pos k0 (sub_pos.2 hW')
            have e : k * (y - (2 - l) * p) = k * (y - p) - (1 - l) * k * p := by ring
            rw [e, hk] at this; linarith only [g', this]
      have s6 : ¬ Seen (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imBA' L k p q y z u w) m m' 6 := by
        intro hs
        obtain ⟨j, j6, jm, hj⟩ := hs.weak
        have e := not_weak_of_between (x := imBA' L k p q y z u w m) (z := imBA' L k p q y z u w 4) (y := imBA' L k p q y z u w 2) (v := imBA' L k p q y z u w 1) l0 l1
          (by rw [Ym]; ext <;> simp only [imBA', Matrix.cons_val, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              · linear_combination (-2 * (y - p)) * hk
              · linear_combination (-2 * (z - q)) * hk)
          (by rw [Ym]; simp only [imBA']; ev; linarith) (by rw [Ym]; simp only [imBA']; ev; linarith) (hj m) (hj 4) (hj 2) (hj 1)
        have f1 := congrArg Prod.fst e
        have f2 := congrArg Prod.snd e
        have big : p + (2 - k) * (y - p) = p + k * (y - p) → False := fun f => by
          have := mul_pos k1 e1; linarith only [f, this]
        fin_cases j <;> simp only [imBA', Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at f1 f2 j6
        · exact T0 6 (by decide) e
        · have : (y - p) * (L - q) + (z - q) * p = 0 := by linear_combination (z - q) * f1 - (y - p) * f2
          linarith only [Q, F, this]
        · have : (u - p) * (z - q) - (w - q) * (y - p) = 0 := by linear_combination -(z - q) * f1 + (y - p) * f2
          linarith
        · exact big f1
        · linarith
        · exact big f1
        · exact j6 rfl
      intro i i2 im hi
      fin_cases i
      · exact absurd hi s0
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl i2
      · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩
        · exact Or.inl rfl
        · exact absurd rfl im
      · exact Or.inr (Or.inr rfl)
      · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩
        · exact absurd rfl im
        · exact Or.inl rfl
      · exact absurd hi s6
    · rw [Ym]; simp only [imBA']; ev; linarith
    · rw [Ym]; simp only [imBA']; ev; linarith only [N, kN']
    · simp only [imBA']; ev; linarith only [N, Q, F, kP', kN']
    · intro i
      fin_cases i <;> ext <;> simp only [imBA', Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] <;> ev
      · linear_combination (-(y - p)) * hc
      · linear_combination (-(z - q)) * hc
      · linear_combination (y - p) * hc
      · linear_combination (z - q) * hc
      · linear_combination (-l * (y - p)) * hc + (y - p) * hk
      · linear_combination (-l * (z - q)) * hc + (z - q) * hk
      · linear_combination (l * (y - p)) * hc - (y - p) * hk
      · linear_combination (l * (z - q)) * hc - (z - q) * hk
    · intro i
      simp only [De]
      linear_combination ((y - p) * (pts L (p, q) (y, z) (u, w) i).1 + (z - q) * (pts L (p, q) (y, z) (u, w) i).2) * ((1 - l) * hc + hk)
    · rw [Ym]; simp only [imBA']; ev; linarith
    · rw [Ym]; simp only [imBA']; ev; linarith only [kD]
    · intro i i2
      left
      fin_cases i <;> simp only [imBA', Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at i2 ⊢ <;> ev
      · linarith only [ρ, N, G]
      · linarith only [N, Q, F]
      · exact absurd rfl i2
      · linarith
      · linarith
      · linarith
      · linarith
  have d1 : De 1 = -((z - q) * L) := by simp only [De]; ev
  have d2 : De 2 = -((y - p) * u + (z - q) * w) := by simp only [De]; ev
  have d3 : De 3 = b * (1 - l) * b - ((y - p) * p + (z - q) * q) := by simp only [De]; ev
  have d4 : De 4 = b * (1 - l) * -b - ((y - p) * p + (z - q) * q) := by simp only [De]; ev
  have d5 : De 5 = b * (1 - l) * (l * b) - ((y - p) * y + (z - q) * z) := by simp only [De]; ev
  constructor
  · rcases main 3 5 (Or.inl ⟨rfl, rfl⟩) with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
    · have := g2.le; rw [d2, d3] at this; linarith only [bl, re, this]
    · have := g4.le; rw [d2, d4] at this; linarith only [this]
  · intro hW'
    rcases main 5 3 (Or.inr ⟨rfl, rfl, hW'⟩) with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
    · have := g1.le; rw [d1, d5] at this; linarith only [se, lbl, this]
    · have := g2.le; rw [d2, d5] at this; linarith only [this]

end MinimalityExtra.MirrorSection
