module

public import MinimalityExtra.AcuteViews

/-!
# An acute angle at the tip: the views along the edges at `R`

See `AcuteViews`.
-/

@[expose] public section

namespace MinimalityExtra.MirrorSection

open Minimality hiding pt
open MinimalityExtra.SliceMirror MinimalityExtra.EdgeViewPlane MinimalityExtra.TiltedView
open MinimalityExtra.ChordWalls (dot)

variable {L b l p q y z u w : ℝ}

/-! ## The view along the edge from `R` to `(b, B)` -/

def imRB (L l p q y z u w : ℝ) : Fin 7 → ℝ × ℝ :=
  ![(0, 0), (0, L), (u, w), (u, w), (2 * p - u, 2 * q - w), (y + l * (u - p), z + l * (w - q)), (y - l * (u - p), z - l * (w - q))]

def htRB (L l b p q y z u w : ℝ) : Fin 7 → ℝ := fun i =>
  b * hts (l * b) b i - ((u - p) * (pts L (p, q) (y, z) (u, w) i).1 + (w - q) * (pts L (p, q) (y, z) (u, w) i).2)

theorem htRB_values : htRB L l b p q y z u w 1 = -((w - q) * L) ∧ htRB L l b p q y z u w 2 = -((u - p) * u + (w - q) * w) ∧
    htRB L l b p q y z u w 3 = b * b - ((u - p) * p + (w - q) * q) ∧ htRB L l b p q y z u w 4 = -(b * b) - ((u - p) * p + (w - q) * q) ∧
    htRB L l b p q y z u w 5 = b * (l * b) - ((u - p) * y + (w - q) * z) ∧ htRB L l b p q y z u w 6 = -(b * (l * b)) - ((u - p) * y + (w - q) * z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [htRB] <;> ev <;> ring

/-- The setting of this view: `m` is seen, and `m'` is not. The outline is `R`, `(a, A)`, `S`, `(-a, A)`, `(-b, B)`, and one or two of these may be inside. -/
theorem fanRB (h : Acute L (l * b) b p q y z u w) (hN : Shut L (l * b) b (p, q) (y, z) (u, w)) (m m' : Fin 7) (hm : m = 3 ∧ m' = 2 ∨ m = 2 ∧ m' = 3) :
    ∃ x y' z', x ≠ m ∧ y' ≠ m ∧ z' ≠ m ∧ x ≠ m' ∧ y' ≠ m' ∧ z' ≠ m' ∧ x ≠ y' ∧ y' ≠ z' ∧ x ≠ z' ∧
      Seen (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imRB L l p q y z u w) m m' x ∧
      Seen (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imRB L l p q y z u w) m m' y' ∧
      Seen (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imRB L l p q y z u w) m m' z' ∧
      0 ≤ orient (imRB L l p q y z u w m) (imRB L l p q y z u w x) (imRB L l p q y z u w y') ∧
      0 ≤ orient (imRB L l p q y z u w m) (imRB L l p q y z u w y') (imRB L l p q y z u w z') ∧
      0 ≤ orient (imRB L l p q y z u w m) (imRB L l p q y z u w x) (imRB L l p q y z u w z') ∧
      Alternate (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imRB L l p q y z u w) (htRB L l b p q y z u w) m m' m x y' z' := by
  obtain ⟨b0, l0, l1⟩ := h.l0
  have hS := h.section
  obtain ⟨D, ρ, σ, N, Q, K, P, F, G, zL, qz⟩ := h.areas
  obtain ⟨hL, ha, hab, p0, q0, py, yu, qw, wz, HB, HA, se, hp⟩ := h
  obtain ⟨c, hc⟩ : ∃ c, b * c = 1 := ⟨1 / b, by field_simp⟩
  have uL := mul_pos (p0.trans (py.trans yu)) hL
  have lN := mul_pos l0 N
  have lN' := mul_pos (sub_pos.2 l1) N
  have Ym : imRB L l p q y z u w m = (u, w) := by rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have Ym' : imRB L l p q y z u w m' = (u, w) := by rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have nm : m ≠ m' := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine fan_tip (n := 7) (by norm_num) (g := (-(c * (u - p)), -(c * (w - q)))) (d := (y - p, z - q)) (κ := b) b0 ?_ ?_
        (not_on_line hS) (pts_injective hS) 0 m 1 4 nm (by rw [Ym, Ym']) nm rfl ?_ ?_ ?_ hN
  · intro i
    fin_cases i <;> ext <;> simp only [imRB, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] <;> ev
    · linear_combination (-(u - p)) * hc
    · linear_combination (-(w - q)) * hc
    · linear_combination (u - p) * hc
    · linear_combination (w - q) * hc
    · linear_combination (-l * (u - p)) * hc
    · linear_combination (-l * (w - q)) * hc
    · linear_combination (l * (u - p)) * hc
    · linear_combination (l * (w - q)) * hc
  · intro i
    simp only [htRB]
    linear_combination ((u - p) * (pts L (p, q) (y, z) (u, w) i).1 + (w - q) * (pts L (p, q) (y, z) (u, w) i).2) * hc
  · rw [Ym]; simp only [imRB]; ev; linarith
  · rw [Ym]; simp only [imRB]; ev; linarith
  · intro i im
    by_cases im' : i = m'
    · exact Or.inr ⟨rfl, im'⟩
    left
    rw [Ym]
    fin_cases i <;> simp only [imRB, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at im im' ⊢ <;> ev
    · linarith
    · linarith
    · exfalso; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact im' rfl
      · exact im rfl
    · exfalso; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact im rfl
      · exact im' rfl
    · linarith
    · linarith
    · linarith

theorem zeroRB (h : Acute L (l * b) b p q y z u w) (j : Fin 7) (j0 : j ≠ 0) : imRB L l p q y z u w j ≠ (0, 0) := by
  obtain ⟨b0, l0, l1⟩ := h.l0
  obtain ⟨D, ρ, σ, N, Q, K, P, F, G, zL, qz⟩ := h.areas
  obtain ⟨hL, ha, hab, p0, q0, py, yu, qw, wz, HB, HA, se, hp⟩ := h
  intro e
  have f1 := congrArg Prod.fst e
  have f2 := congrArg Prod.snd e
  fin_cases j <;> simp only [imRB, Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at f1 f2 j0
  · exact j0 rfl
  · linarith
  · linarith
  · linarith
  · have : p * w - q * u = 0 := by linear_combination q * f1 - p * f2
    linarith
  · have := mul_pos l0 (sub_pos.2 (py.trans yu)); linarith
  · have := mul_pos (sub_pos.2 l1) (sub_pos.2 qw); linarith

/-- `(-a, A)` is not seen at the place of another vertex. -/
theorem sixRB (h : Acute L (l * b) b p q y z u w) (j : Fin 7) (j6 : j ≠ 6) : imRB L l p q y z u w 6 ≠ imRB L l p q y z u w j := by
  obtain ⟨b0, l0, l1⟩ := h.l0
  have z6 := zeroRB h 6 (by decide)
  obtain ⟨D, ρ, σ, N, Q, K, P, F, G, zL, qz⟩ := h.areas
  obtain ⟨hL, ha, hab, p0, q0, py, yu, qw, wz, HB, HA, se, hp⟩ := h
  intro e
  have f1 := congrArg Prod.fst e
  have f2 := congrArg Prod.snd e
  have n1 : y - l * (u - p) = u → z - l * (w - q) = w → False := fun f1 f2 => by
    have : (u - p) * (z - q) - (w - q) * (y - p) = 0 := by linear_combination (u - p) * f2 - (w - q) * f1
    linarith
  fin_cases j <;> simp only [imRB, Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at f1 f2 j6
  · exact z6 e
  · have : (u - p) * (L - z) + (w - q) * y = 0 := by linear_combination (w - q) * f1 - (u - p) * f2
    linarith
  · exact n1 f1 f2
  · exact n1 f1 f2
  · have : (u - p) * (z - q) - (w - q) * (y - p) = 0 := by linear_combination (u - p) * f2 - (w - q) * f1
    linarith
  · have := mul_pos l0 (sub_pos.2 (py.trans yu)); linarith
  · exact j6 rfl

/-- **The view along the edge from `R` to `(b, B)`, if `(b, B)` is seen.** -/
theorem viewRB (h : Acute L (l * b) b p q y z u w) (hW : (2 - l) * p ≤ y) (hu : 2 * p ≤ u) (I1 : b ^ 2 * (1 - l) ≤ (u - p) * (y - p) + (w - q) * (z - q))
    (hN : Shut L (l * b) b (p, q) (y, z) (u, w)) : l * b ^ 2 ≤ y * (u - p) + (z - L) * (w - q) := by
  have T0 := zeroRB h
  have six := sixRB h
  have fan := fanRB h hN 3 2 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨b0, l0, l1⟩ := h.l0
  obtain ⟨D, ρ, σ, N, Q, K, P, F, G, zL, qz⟩ := h.areas
  obtain ⟨hL, ha, hab, p0, q0, py, yu, qw, wz, HB, HA, se, hp⟩ := h
  have b2 : 0 < b * b := mul_pos b0 b0
  have lb : l * (b * b) < b * b := by nlinarith only [b0, hab]
  have lN := mul_pos l0 N
  have lF := mul_pos l0 F
  have lK := mul_pos l0 K
  by_contra hs
  push Not at hs
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := htRB_values (L := L) (l := l) (b := b) (p := p) (q := q) (y := y) (z := z) (u := u) (w := w)
  have s0 : ¬ Seen (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imRB L l p q y z u w) 3 2 0 := by
    refine tip_hidden hL rfl rfl rfl rfl rfl rfl (p0.trans (py.trans yu)) (by simp only [imRB, Matrix.cons_val]; linarith) (by simp only [imRB]; ev; linarith)
      (fun j j0 _ => T0 j j0) fun g => ?_
    simp only [imRB, Matrix.cons_val] at g
    refine ⟨fun j j0 j1 j4 j5 => ?_, by ev; linarith⟩
    have := mul_pos (sub_pos.2 l1) p0
    have := mul_pos l0 p0
    have e : u = 2 * p := by linarith only [hu, g]
    fin_cases j <;> simp only [imRB, Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at j0 j1 j4 j5 ⊢
    · exact absurd rfl j0
    · exact absurd rfl j1
    · exact absurd rfl j5
    · linarith only [py, yu, g]
    · exact absurd rfl j4
    · rw [e]; linarith only [hW, py, yu, g]
    · rw [e]; linarith
  have r51 : ¬ htRB L l b p q y z u w 5 ≤ htRB L l b p q y z u w 1 := by rw [v1, v5]; linarith only [hs]
  have r34 : ¬ htRB L l b p q y z u w 3 ≤ htRB L l b p q y z u w 4 := by rw [v3, v4]; linarith
  have r36 : ¬ htRB L l b p q y z u w 3 ≤ htRB L l b p q y z u w 6 := by rw [v3, v6]; linarith only [I1, b2]
  have r56 : ¬ htRB L l b p q y z u w 5 ≤ htRB L l b p q y z u w 6 := by rw [v5, v6]; have := mul_pos l0 b2; linarith only [this]
  have r46 : ¬ Below (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imRB L l p q y z u w) (htRB L l b p q y z u w) 3 2 4 6 := by
    rintro (g | ⟨-, g⟩)
    · rw [v4, v6] at g; linarith
    · simp only [imRB] at g
      revert g
      ev
      intro g
      have k1 := mul_pos (sub_pos.2 py) (p0.trans (py.trans yu))
      have k2 := mul_pos (sub_pos.2 qz) (q0.trans qw)
      have := mul_pos b0 (add_pos k1 k2)
      linarith only [g, this]
  rcases chain4 (Y := imRB L l p q y z u w) (m' := 2) (t := 3) 5 1 6 4 (fun i i0 i3 hi => by
      fin_cases i
      · exact absurd hi s0
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl i3
      · exact absurd rfl i0
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl)))
    (by simp only [imRB]; ev; linarith only [Q, lN, lF]) (by simp only [imRB]; ev; linarith only [lN]) (by simp only [imRB]; ev; linarith)
    (fun hi => by
      by_contra ho
      obtain ⟨j, j6, -, hj⟩ := hi.weak
      refine six j j6 (not_weak_of_side (x := imRB L l p q y z u w 3) (y := imRB L l p q y z u w 5) (z := imRB L l p q y z u w 1) (v := imRB L l p q y z u w 4)
        ?_ ?_ ?_ ?_ (hj 3) (hj 5) (hj 1) (hj 4))
      · simp only [imRB]; ev; linarith only [lN]
      · simp only [imRB]; ev; linarith only [lF]
      · revert ho; simp only [imRB]; ev; intro ho; linarith only [ho]
      · simp only [imRB]; ev; linarith only [N, F])
    (by simp only [imRB]; ev; linarith only [N, F]) (by simp only [imRB]; ev; linarith only [N]) fan
    with (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) | (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) | (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) |
      (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩)
  · exact r51 g1.le
  · exact r36 g4.le
  · exact r51 g1.le
  · exact r34 g4.le
  · exact r56 g1.le
  · exact r34 g4.le
  · exact r46 g3
  · exact r34 g4.le

/-- **The view along the edge from `R` to `(b, B)`, for both choices of the vertex that is seen.** The point `(-a, A)` is not inside. -/
theorem viewRB' (h : Acute L (l * b) b p q y z u w) (hu : 2 * p < u) (I2 : (y - u) * (y - p) + (z - w) * (z - q) ≤ l * (1 - l) * b ^ 2)
    (SB : y * p + (z - L) * q ≤ l * b ^ 2) (sr : l * b ^ 2 ≤ y * (u - p) + (z - L) * (w - q)) (hN : Shut L (l * b) b (p, q) (y, z) (u, w)) :
    (2 - l) * ((y - p) * (L - q) + (z - q) * p) ≤ l * ((u - p) * (z - q) - (w - q) * (y - p)) + (1 - l) * ((z - w) * y - (L - z) * (u - y)) := by
  have T0 := zeroRB h
  have six := sixRB h
  have fan := fanRB h hN
  obtain ⟨b0, l0, l1⟩ := h.l0
  obtain ⟨D, ρ, σ, N, Q, K, P, F, G, zL, qz⟩ := h.areas
  obtain ⟨hL, ha, hab, p0, q0, py, yu, qw, wz, HB, HA, se, hp⟩ := h
  have b2 : 0 < b * b := mul_pos b0 b0
  have lb : l * (b * b) < b * b := by nlinarith only [b0, hab]
  have lN := mul_pos l0 N
  have lF := mul_pos l0 F
  have lK := mul_pos l0 K
  have l1' := sub_pos.2 l1
  -- `(a, A)` is higher than `R`
  have AR : (y - u) * (u - p) + (z - w) * (w - q) < l * b ^ 2 := by
    obtain ⟨x1, hx1⟩ : ∃ x1, x1 = (y - p) - (1 - l) * (u - p) := ⟨_, rfl⟩
    obtain ⟨x2, hx2⟩ : ∃ x2, x2 = (z - q) - (1 - l) * (w - q) := ⟨_, rfl⟩
    have lb0 : 0 < l * b ^ 2 := by positivity
    have x20 : 0 < x2 := by have := mul_pos l0 (sub_pos.2 qw); linarith
    have k1 : 0 < (L - z) * x2 - y * x1 := by
      have := mul_pos l1' (lb0.trans_le sr)
      rw [hx1, hx2]; linarith
    have k2 := mul_pos (sub_pos.2 yu) k1
    have k3 := mul_pos x20 Q
    have k4 : 0 < y * ((z - w) * x2 - (u - y) * x1) := by linarith
    have k5 := pos_of_mul_pos_right k4 (p0.trans py).le
    have : (1 - l) * ((y - u) * (u - p) + (z - w) * (w - q)) < (1 - l) * (l * b ^ 2) := by rw [hx1, hx2] at k5; linarith
    exact lt_of_mul_lt_mul_left this l1'.le
  by_contra hV
  push Not at hV
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := htRB_values (L := L) (l := l) (b := b) (p := p) (q := q) (y := y) (z := z) (u := u) (w := w)
  have key : ∀ m m' : Fin 7, (m = 3 ∧ m' = 2 ∨ m = 2 ∧ m' = 3) →
      Alternate (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imRB L l p q y z u w) (htRB L l b p q y z u w) m m' m 5 1 4 := by
    intro m m' hm
    have Ym : imRB L l p q y z u w m = (u, w) := by rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    have s0 : ¬ Seen (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imRB L l p q y z u w) m m' 0 := by
      refine tip_hidden hL rfl rfl rfl rfl rfl rfl (by rw [Ym]; exact p0.trans (py.trans yu))
        (by simp only [imRB, Matrix.cons_val]; linarith only [hu])
        (by rw [Ym]; simp only [imRB]; ev; linarith only [ρ]) (fun j j0 _ => T0 j j0) fun g => ?_
      simp only [imRB, Matrix.cons_val] at g
      exfalso; linarith
    have s6 : ¬ Seen (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imRB L l p q y z u w) m m' 6 := by
      intro hi
      obtain ⟨j, j6, -, hj⟩ := hi.weak
      refine six j j6 (not_weak_of_quad (a := imRB L l p q y z u w 3) (b := imRB L l p q y z u w 5) (c := imRB L l p q y z u w 1) (e := imRB L l p q y z u w 4)
        ?_ ?_ ?_ ?_ ?_ ?_ (hj 3) (hj 5) (hj 1) (hj 4)) <;> (simp only [imRB]; ev; linarith)
    refine chain3 (Y := imRB L l p q y z u w) (m' := m') (t := m) 5 1 4 (fun i i0 i3 hi => ?_) ?_ ?_ ?_ (fan m m' hm)
    · fin_cases i
      · exact absurd hi s0
      · exact Or.inr (Or.inl rfl)
      · exfalso; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact i3 rfl
        · exact i0 rfl
      · exfalso; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact i0 rfl
        · exact i3 rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact absurd hi s6
    all_goals rw [Ym]; simp only [imRB]; ev; linarith
  rcases key 2 3 (Or.inr ⟨rfl, rfl⟩) with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
  · have := g2.le; rw [v5, v2] at this; linarith only [AR, this]
  · have c1 := g1.le
    have c2 := g3.le
    rw [v1, v5] at c1
    rw [v1, v4] at c2
    rcases key 3 2 (Or.inl ⟨rfl, rfl⟩) with ⟨f1, f2, f3, f4⟩ | ⟨f1, f2, f3, f4⟩
    · rcases f3 with g | ⟨g, g'⟩
      · rw [v4, v1] at g; linarith only [c2, g]
      · rw [v4, v1] at g
        simp only [imRB] at g'
        revert g'
        ev
        intro g'
        -- `⟪S - B, r⟫ = b²`, so `⟪S - B, R⟫ > 0`
        have k1 := mul_lt_mul_of_pos_right py p0
        have k2 := mul_lt_mul_of_pos_right qz q0
        have k3 : 0 < L * w - (p * u + q * w) := by linarith only [SB, lb, c2, k1, k2]
        have := mul_pos b0 k3
        linarith only [g', this]
    · have := f4.le; rw [v3, v4] at this; linarith only [b2, this]

/-! ## The view along the edge from `R` to `(a, A)` -/

def imRA (L j p q y z u w : ℝ) : Fin 7 → ℝ × ℝ :=
  ![(0, 0), (0, L), (u, w), (p + j * (u - y), q + j * (w - z)), (p - j * (u - y), q - j * (w - z)), (u, w), (2 * y - u, 2 * z - w)]

/-- **The view along the edge from `R` to `(a, A)`.** The vertex `(a, A)` is seen. The outline is `R`, `(-a, A)`, `(-b, B)`, `T`, `(b, B)`. -/
theorem viewRA (h : Acute L (l * b) b p q y z u w) (hu : 2 * p < u) (I2 : (y - u) * (y - p) + (z - w) * (z - q) ≤ l * (1 - l) * b ^ 2)
    (hV : (y - (2 - l) * p) * (w - 2 * q) - (z - (2 - l) * q) * (u - 2 * p) ≤ 0) (TB : (y - u) * p + (z - w) * q ≤ l * b ^ 2)
    (VA : (2 - l) * ((y - p) * (L - q) + (z - q) * p) ≤ l * ((u - p) * (z - q) - (w - q) * (y - p)) + (1 - l) * ((z - w) * y - (L - z) * (u - y))) :
    ¬ Shut L (l * b) b (p, q) (y, z) (u, w) := by
  intro hN
  obtain ⟨b0, l0, l1⟩ := h.l0
  have hS := h.section
  obtain ⟨D, ρ, σ, N, Q, K, P, F, G, zL, qz⟩ := h.areas
  obtain ⟨hL, ha, hab, p0, q0, py, yu, qw, wz, HB, HA, se, hp⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, l * j = 1 := ⟨1 / l, by field_simp⟩
  obtain ⟨c, hc⟩ : ∃ c, b * c = j := ⟨j / b, by field_simp⟩
  have j0 : 0 < j := pos_of_mul_pos_right (by linarith : 0 < l * j) l0.le
  have l1' := sub_pos.2 l1
  have uL := mul_pos (p0.trans (py.trans yu)) hL
  have jN := mul_pos j0 N
  have jQ := mul_pos j0 Q
  have jσ := mul_pos j0 σ
  have b2 : 0 < b ^ 2 := by positivity
  have lbb : 0 < l * b * (l * b) := mul_pos ha ha
  have lbb' : 0 < l * b ^ 2 := by positivity
  -- `(-b, B)` is seen on the left of the axis
  have y4 : p < j * (u - y) := by
    have y6 : y < l * (u - p) := by
      by_contra hc'
      push Not at hc'
      have a1 := mul_pos (sub_pos.2 hu) (by have := mul_pos l0 (sub_pos.2 qw); linarith : 0 < L - (z - l * (w - q)))
      have a2 := mul_nonneg (by linarith : 0 ≤ w + L - 2 * q) (sub_nonneg.2 hc')
      linarith
    have : p * l < u - y := by have := mul_pos l1' (p0.trans (py.trans yu)); linarith
    have := mul_lt_mul_of_pos_left this j0
    have e : j * (p * l) = p := by linear_combination p * hj
    linarith
  have y4L := mul_pos (sub_pos.2 y4) hL
  -- the tip is on the left of the line from `R` to `(-b, B)`
  have tip : p * w - q * u < j * (u * z - w * y) := by
    have a1 : l * (p * w - q * u) < u * z - w * y := by
      have := mul_nonneg l0.le ρ.le
      linarith
    have := mul_lt_mul_of_pos_left a1 j0
    have e : j * (l * (p * w - q * u)) = p * w - q * u := by linear_combination (p * w - q * u) * hj
    linarith
  -- `S` is on the inner side of the line through `(-a, A)` and `(-b, B)`
  have inn : 0 < ((u - p) * (z - q) - (w - q) * (y - p)) + (j - 1) * ((z - w) * y - (L - z) * (u - y)) - ((y - p) * (L - q) + (z - q) * p) := by
    have a1 := mul_pos l1' P
    refine pos_of_mul_pos_right (a := l) ?_ l0.le
    have e : l * (((u - p) * (z - q) - (w - q) * (y - p)) + (j - 1) * ((z - w) * y - (L - z) * (u - y)) - ((y - p) * (L - q) + (z - q) * p)) =
        l * ((u - p) * (z - q) - (w - q) * (y - p)) + (1 - l) * ((z - w) * y - (L - z) * (u - y)) - l * ((y - p) * (L - q) + (z - q) * p) := by
      linear_combination ((z - w) * y - (L - z) * (u - y)) * hj
    rw [e]; linarith
  let De : Fin 7 → ℝ := fun i => l * b * hts (l * b) b i - ((u - y) * (pts L (p, q) (y, z) (u, w) i).1 + (w - z) * (pts L (p, q) (y, z) (u, w) i).2)
  have fan := fan_tip (n := 7) (by norm_num) (h := hts (l * b) b) (P := pts L (p, q) (y, z) (u, w)) (Y := imRA L j p q y z u w) (D := De) (m := 5) (m' := 2)
    (g := (-(c * (u - y)), -(c * (w - z)))) (d := ((u - p) - (j + 1) * (u - y), (w - q) - (j + 1) * (w - z))) (κ := l * b) ha
    (by
      intro i
      fin_cases i <;> ext <;> simp only [imRA, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] <;> ev
      · linear_combination (-(u - y)) * hc
      · linear_combination (-(w - z)) * hc
      · linear_combination (u - y) * hc
      · linear_combination (w - z) * hc
      · linear_combination (-(u - y)) * (l * hc + hj)
      · linear_combination (-(w - z)) * (l * hc + hj)
      · linear_combination (u - y) * (l * hc + hj)
      · linear_combination (w - z) * (l * hc + hj))
    (by
      intro i
      simp only [De]
      linear_combination ((u - y) * (pts L (p, q) (y, z) (u, w) i).1 + (w - z) * (pts L (p, q) (y, z) (u, w) i).2) * (l * hc + hj))
    (not_on_line hS) (pts_injective hS) 0 5 1 3 (by decide) rfl (by decide) rfl
    (by simp only [imRA]; ev; linarith) (by simp only [imRA]; ev; linarith only [ρ, tip])
    (by
      intro i i5
      fin_cases i <;> simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at i5 ⊢
      · left; simp only [imRA]; ev; linarith only [ρ, σ, tip]
      · left; simp only [imRA]; ev; linarith
      · right; exact ⟨trivial, trivial⟩
      · left; simp only [imRA]; ev; linarith
      · left; simp only [imRA]; ev; linarith
      · exact absurd rfl i5
      · left; simp only [imRA]; ev; linarith only [N]) hN
  have s1 : ¬ Seen (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imRA L j p q y z u w) 5 2 1 := by
    intro hi
    obtain ⟨i, i1, i2, hi⟩ := hi.weak
    have e := not_weak_of_quad (a := imRA L j p q y z u w 5) (b := imRA L j p q y z u w 6) (c := imRA L j p q y z u w 4) (e := imRA L j p q y z u w 0)
      (by simp only [imRA]; ev; linarith) (by simp only [imRA]; ev; linarith) (by simp only [imRA]; ev; linarith)
      (by simp only [imRA]; ev; linarith) (by simp only [imRA]; ev; linarith only [y4L]) (by simp only [imRA]; ev; linarith only [uL])
        (hi 5) (hi 6) (hi 4) (hi 0)
    have f1 := congrArg Prod.fst e
    have f2 := congrArg Prod.snd e
    fin_cases i <;> simp only [imRA, Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at f1 f2 i1 i2
    · linarith only [zL, qz, q0, f2]
    · exact i1 rfl
    · exact i2 rfl
    · linarith only [p0, y4, f1]
    · linarith only [y4, f1]
    · linarith
    · have : (z - w) * y - (L - z) * (u - y) = 0 := by linear_combination (-(L - z)) * f1 - y * f2
      linarith only [Q, this]
  have d0 : De 0 = 0 := by simp only [De]; ev
  have d3 : De 3 = l * b * b - ((u - y) * p + (w - z) * q) := by simp only [De]; ev
  have d4 : De 4 = l * b * -b - ((u - y) * p + (w - z) * q) := by simp only [De]; ev
  have d5 : De 5 = l * b * (l * b) - ((u - y) * y + (w - z) * z) := by simp only [De]; ev
  have d6 : De 6 = l * b * -(l * b) - ((u - y) * y + (w - z) * z) := by simp only [De]; ev
  have r56 : ¬ De 5 ≤ De 6 := by rw [d5, d6]; linarith only [lbb]
  have r04 : ¬ Below (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imRA L j p q y z u w) De 5 2 0 4 := by
    rintro (g | ⟨-, g⟩)
    · rw [d0, d4] at g; linarith only [TB, g]
    · simp only [imRA] at g
      revert g
      ev
      intro g
      have := mul_pos ha (add_pos (mul_pos p0 (p0.trans (py.trans yu))) (mul_pos q0 (q0.trans qw)))
      linarith only [g, this]
  have r35 : ¬ Below (hts (l * b) b) (pts L (p, q) (y, z) (u, w)) (imRA L j p q y z u w) De 5 2 3 5 := by
    rintro (g | ⟨-, g⟩)
    · rw [d3, d5] at g; linarith only [I2, g]
    · simp only [imRA] at g
      revert g
      ev
      intro g
      have := mul_pos ha (add_pos (mul_pos (sub_pos.2 py) (p0.trans (py.trans yu))) (mul_pos (sub_pos.2 qz) (q0.trans qw)))
      linarith only [g, this]
  rcases chain4 (Y := imRA L j p q y z u w) (m' := 2) (t := 5) 6 4 0 3 (fun i i0 i3 hi => by
      fin_cases i
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hi s1
      · exact absurd rfl i3
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl i0
      · exact Or.inl rfl)
    (by simp only [imRA]; ev; linarith only [N]) (by simp only [imRA]; ev; linarith only [σ])
      (by simp only [imRA]; ev; linarith only [N])
    (fun _ => by simp only [imRA]; ev; linarith only [tip]) (by simp only [imRA]; ev; linarith)
      (by simp only [imRA]; ev; linarith only [ρ, tip]) fan
    with (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) | (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) | (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) |
      (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩)
  · exact r04 g3
  · exact r56 g2.le
  · exact r35 g4
  · exact r56 g2.le
  · exact r35 g4
  · exact r56 g2.le
  · exact r35 g4
  · exact r04 g1

/-! ## The theorem in coordinates -/

/-- **An acute angle at the tip.** `HB` says that `(a, A)` is on the inner side of the plane through `T`, `S` and `(b, B)`. The angle at the tip between `S` and `(b, B)` is acute, since `q > 0`. -/
theorem isLocallyRupert_of_acute {a : ℝ} (h : Section L a b (p, q) (y, z) (u, w)) (HB : a * p < b * y) (q0 : 0 < q) :
    IsLocallyRupert (mirrorSolid (0, 0) (0, L) (u, w) (p, q) (y, z) b a) := by
  rcases le_or_gt b a with hab | hab
  · exact isLocallyRupert_of_le h HB hab
  by_contra hN
  have hA := acute_of_not_locallyRupert h hab HB q0 hN
  have hM : Shut L a b (p, q) (y, z) (u, w) := fun hM => hN (by rw [← image_pts]; exact hM.isLocallyRupert)
  obtain ⟨l, rfl⟩ : ∃ l, a = l * b := ⟨a / b, by have := h.hb; field_simp⟩
  obtain ⟨V, TB, SB⟩ := viewTB hA hM
  obtain ⟨W, hu, hu'⟩ := wide hA V
  obtain ⟨I1, I2⟩ := viewBA hA W hM
  have sr := viewRB hA W hu I1 hM
  rcases hu.lt_or_eq with g | g
  · rcases W.lt_or_eq with g' | g'
    · exact viewRA hA g (I2 g') V TB (viewRB' hA g (I2 g') SB sr hM) hM
    · -- the inequality `HA` gives `u ≤ 2 p`
      obtain ⟨b0, l0, l1⟩ := hA.l0
      have HA := hA.HA
      have : b * ((1 - l) * u) ≤ b * ((1 - l) * (2 * p)) := by rw [← g'] at HA; linarith
      have := le_of_mul_le_mul_left this b0
      linarith [le_of_mul_le_mul_left this (sub_pos.2 l1)]
  · -- `R` is over the image of `B` under the dilation by `2`
    have ar := hA.areas
    have p0 := hA.p0
    have w2 : 2 * q < w := by
      have := ar.ρ
      rw [← g] at this
      have : 0 < p * (w - 2 * q) := by linarith
      linarith [pos_of_mul_pos_right this p0.le]
    have := mul_pos (sub_pos.2 ar.zL) (sub_pos.2 w2)
    rw [← g] at sr
    linarith

end MinimalityExtra.MirrorSection
