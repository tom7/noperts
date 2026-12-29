module

public import MinimalityExtra.HubRim

/-!
# Tilting the view perpendicular to a plane

The planar part of the proof of `RightHubEdgeIsLocallyRupert`. The vertices have coordinates `t` (along the
edge `01`), `f` (perpendicular to it in the plane `E` of `0`, `1`, `5`) and `h` (the depth, perpendicular to
`E`). The view along `h` can have ties. `View` lists what is used of a generic view next to a given one.

* `sides`: Tilt about `01`, both ways, and then a little toward `0` or `1`. One of the four views is unimodal,
  except if `2` and `3` have shadows on one ray from `1` and the angle there is at least 90 degrees.
* `ray`: In this case other tilts (`tilt`) work, except if `2` and `3` have the same shadow.
* `along`: If they do, so that the edge `23` is perpendicular to `E`, there are solids for which no small tilt
  works. Then a view along a direction in `E` is unimodal. There `0` is the lowest corner of the rim and
  `23` is a side of it.
-/

@[expose] public section

open Finset

namespace MinimalityExtra

namespace HubTilt

open MinimalityExtra.LexView HubRim

/-- A direction, by its parts along the edge, along the plane, and along the depth. -/
structure Dir where
  p : ℝ
  q : ℝ
  r : ℝ

section Defs

variable (t f h : Fin 7 → ℝ)

def J (a b v : Fin 7) : ℝ := (t b - t a) * (f v - f a) - (f b - f a) * (t v - t a)

def K₁ (a b v : Fin 7) : ℝ := (f b - f a) * (h v - h a) - (h b - h a) * (f v - f a)

def K₂ (a b v : Fin 7) : ℝ := (h b - h a) * (t v - t a) - (t b - t a) * (h v - h a)

/-- The triple product of the triangle `a b v` with a direction. -/
def E (g : Dir) (a b v : Fin 7) : ℝ := g.p * K₁ f h a b v + g.q * K₂ t h a b v + g.r * J t f a b v

/-- The depth along a direction. -/
def dep (C T : ℝ) (g : Dir) (v : Fin 7) : ℝ := g.p * C * t v + g.q * f v + g.r * T * h v

/-- `s` are the vertices of a face. -/
def Face (s : Finset (Fin 7)) : Prop :=
  ∃ A B G κ : ℝ, ∀ v, (v ∈ s → A * t v + B * f v + G * h v = κ) ∧ (v ∉ s → A * t v + B * f v + G * h v < κ)

/-- The coordinates of the vertices. -/
structure Data (C T : ℝ) : Prop where
  hT : 0 < T
  hC : 0 < C
  t0 : t 0 = 0
  f0 : f 0 = 0
  h0 : h 0 = 0
  t1 : t 1 = T
  f1 : f 1 = 0
  h1 : h 1 = 0
  h5 : h 5 = 0
  fpos : ∀ v, v ≠ 0 → v ≠ 1 → 0 < f v
  h46 : h 4 * h 6 < 0
  h42 : 0 < h 4 * h 2
  h63 : 0 < h 6 * h 3
  face : ∀ s ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 4, 2}, {0, 2, 5}, {0, 5, 3}, {0, 3, 6}, {1, 2, 4}, {1, 3, 6}} :
    Finset (Finset (Fin 7))), Face t f h s
  ncol : ∀ a b v, a ≠ b → a ≠ v → b ≠ v → J t f a b v = 0 → K₂ t h a b v = 0 → K₁ f h a b v = 0 → False

/-- A generic view next to `g₀`, where ties are broken by `g₁` and `g₂`. `S` are the sides of the shadow,
`e` the orientations of triangles, and `d` the depths. -/
structure View (Q : Prop) (C T : ℝ) (g₀ g₁ g₂ : Dir) (S : Fin 7 → Fin 7 → Prop)
    (e : Fin 7 → Fin 7 → Fin 7 → ℝ) (d : Fin 7 → ℝ) : Prop where
  pos : ∀ a b v, LexPos3 (E t f h g₀ a b v) (E t f h g₁ a b v) (E t f h g₂ a b v) → 0 < e a b v
  dpos : ∀ i j, LexPos3 (dep t f h C T g₀ j - dep t f h C T g₀ i) (dep t f h C T g₁ j - dep t f h C T g₁ i)
    (dep t f h C T g₂ j - dep t f h C T g₂ i) → d i < d j
  dinj : ∀ i j, i ≠ j → d i ≠ d j
  gen : ∀ a b v, a ≠ b → a ≠ v → b ≠ v → e a b v ≠ 0
  side : ∀ a b, S a b ↔ a ≠ b ∧ ∀ v, v ≠ a → v ≠ b → 0 < e a b v
  flip : ∀ a b v, e b a v = -e a b v
  inside : ∀ a b c v s, 0 < e a b v → 0 < e b c v → 0 < e c a v → ¬ S v s
  win : ∀ a b, S a b → ∃ R, Rim S R ∧ a ∈ R ∧ b ∈ R ∧ (UnimodalHeights S R d → Q) ∧ (UnimodalHeights S R (fun v => -d v) → Q)
  adj24 : S 0 1 → Adj S 2 4
  adj36 : S 0 1 → Adj S 3 6

end Defs

variable {t f h : Fin 7 → ℝ} {C T : ℝ} {Q : Prop}

theorem E_flip (g : Dir) (a b v : Fin 7) : E t f h g b a v = -E t f h g a b v := by
  simp only [E, J, K₁, K₂]; ring

section ViewLemmas

variable {g₀ g₁ g₂ : Dir} {S : Fin 7 → Fin 7 → Prop} {e : Fin 7 → Fin 7 → Fin 7 → ℝ} {d : Fin 7 → ℝ}

theorem View.weak (V : View t f h Q C T g₀ g₁ g₂ S e d) {a b v : Fin 7} (he : 0 < e a b v) :
    0 ≤ E t f h g₀ a b v ∧ (E t f h g₀ a b v = 0 → 0 ≤ E t f h g₁ a b v) ∧
      (E t f h g₀ a b v = 0 → E t f h g₁ a b v = 0 → 0 ≤ E t f h g₂ a b v) := by
  have h1 : ¬ LexPos3 (E t f h g₀ b a v) (E t f h g₁ b a v) (E t f h g₂ b a v) := fun hl => by
    have := V.pos _ _ _ hl
    rw [V.flip] at this; linarith
  simp only [E_flip _ a b, LexPos3, neg_eq_zero, neg_pos, not_or, not_and, not_lt] at h1
  exact ⟨h1.1, fun h => (h1.2 h).1, fun h h' => (h1.2 h).2 h'⟩

theorem View.side_weak (V : View t f h Q C T g₀ g₁ g₂ S e d) {a b : Fin 7} (hs : S a b) (v : Fin 7) :
    0 ≤ E t f h g₀ a b v ∧ (E t f h g₀ a b v = 0 → 0 ≤ E t f h g₁ a b v) ∧
      (E t f h g₀ a b v = 0 → E t f h g₁ a b v = 0 → 0 ≤ E t f h g₂ a b v) := by
  have z : ∀ g : Dir, v = a ∨ v = b → E t f h g a b v = 0 := by
    rintro g (rfl | rfl) <;> simp only [E, J, K₁, K₂] <;> ring
  by_cases hv : v = a ∨ v = b
  · simp [z _ hv]
  · push Not at hv
    exact V.weak (((V.side _ _).1 hs).2 v hv.1 hv.2)

theorem View.not_side (V : View t f h Q C T g₀ g₁ g₂ S e d) {a b v : Fin 7}
    (hE : E t f h g₀ a b v < 0) : ¬ S a b := fun hs =>
  absurd (V.side_weak hs v).1 (not_le.2 hE)

theorem not_mem {R : Finset (Fin 7)} (H : Rim S R) {v : Fin 7} (hv : ∀ s, ¬ S v s) : v ∉ R := fun h => by
  obtain ⟨c, -, hc⟩ := H.next v h
  exact hv c hc

theorem View.win_s (V : View t f h Q C T g₀ g₁ g₂ S e d) {a b : Fin 7} (hs : S a b) {s : ℝ}
    (h1 : s = 1 ∨ s = -1) : ∃ R, Rim S R ∧ a ∈ R ∧ b ∈ R ∧ (UnimodalHeights S R (fun v => s * d v) → Q) := by
  obtain ⟨R, H, ha, hb, w, w'⟩ := V.win a b hs
  refine ⟨R, H, ha, hb, ?_⟩
  rcases h1 with rfl | rfl
  · simpa using w
  · simpa using w'

theorem View.dpos_s (V : View t f h Q C T g₀ g₁ g₂ S e d) {s : ℝ} (h1 : s = 1 ∨ s = -1) {i j : Fin 7}
    (hl : LexPos3 (s * (dep t f h C T g₀ j - dep t f h C T g₀ i))
      (s * (dep t f h C T g₁ j - dep t f h C T g₁ i)) (s * (dep t f h C T g₂ j - dep t f h C T g₂ i))) :
    s * d i < s * d j := by
  rcases h1 with rfl | rfl
  · simpa using V.dpos i j (by simpa using hl)
  · have := V.dpos j i (by simpa using hl)
    linarith

theorem View.dinj_s (V : View t f h Q C T g₀ g₁ g₂ S e d) {s : ℝ} (h1 : s = 1 ∨ s = -1) {i j : Fin 7}
    (hij : i ≠ j) : s * d i ≠ s * d j := by
  have := V.dinj i j hij
  rcases h1 with rfl | rfl <;> simpa

end ViewLemmas

/-! ### Two vertices of degree 3 -/

theorem deg3_real {A₁ B₁ G₁ A₂ B₂ G₂ A₃ B₃ G₃ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ x y z s₁ s₂ s₃ p q l₁ l₂ l₃ : ℝ}
    (h11 : A₁ * a₁ + B₁ * b₁ + G₁ * c₁ = -s₁) (h12 : A₁ * a₂ + B₁ * b₂ + G₁ * c₂ = 0)
    (h13 : A₁ * a₃ + B₁ * b₃ + G₁ * c₃ = 0) (h21 : A₂ * a₁ + B₂ * b₁ + G₂ * c₁ = 0)
    (h22 : A₂ * a₂ + B₂ * b₂ + G₂ * c₂ = -s₂) (h23 : A₂ * a₃ + B₂ * b₃ + G₂ * c₃ = 0)
    (h31 : A₃ * a₁ + B₃ * b₁ + G₃ * c₁ = 0) (h32 : A₃ * a₂ + B₃ * b₂ + G₃ * c₂ = 0)
    (h33 : A₃ * a₃ + B₃ * b₃ + G₃ * c₃ = -s₃) (p1 : 0 < s₁) (p2 : 0 < s₂) (p3 : 0 < s₃)
    (w1 : A₁ * x + B₁ * y + G₁ * z < 0) (w2 : A₂ * x + B₂ * y + G₂ * z < 0)
    (w3 : A₃ * x + B₃ * y + G₃ * z < 0) (e1 : p * a₁ + q * b₁ = l₁) (e2 : p * a₂ + q * b₂ = l₂)
    (e3 : p * a₃ + q * b₃ = l₃) (n1 : 0 ≤ l₁) (n2 : 0 ≤ l₂) (n3 : 0 ≤ l₃) (hw : p * x + q * y = 0) :
    l₁ = 0 ∧ l₂ = 0 := by
  obtain ⟨D, hD⟩ : ∃ D, D = a₁ * (b₂ * c₃ - c₂ * b₃) - b₁ * (a₂ * c₃ - c₂ * a₃) + c₁ * (a₂ * b₃ - b₂ * a₃) :=
    ⟨_, rfl⟩
  have hdet : (A₁ * (B₂ * G₃ - G₂ * B₃) - B₁ * (A₂ * G₃ - G₂ * A₃) + G₁ * (A₂ * B₃ - B₂ * A₃)) * D =
      -(s₁ * s₂ * s₃) := by
    have : (A₁ * (B₂ * G₃ - G₂ * B₃) - B₁ * (A₂ * G₃ - G₂ * A₃) + G₁ * (A₂ * B₃ - B₂ * A₃)) * D =
        (A₁ * a₁ + B₁ * b₁ + G₁ * c₁) * ((A₂ * a₂ + B₂ * b₂ + G₂ * c₂) * (A₃ * a₃ + B₃ * b₃ + G₃ * c₃) -
          (A₂ * a₃ + B₂ * b₃ + G₂ * c₃) * (A₃ * a₂ + B₃ * b₂ + G₃ * c₂)) -
        (A₁ * a₂ + B₁ * b₂ + G₁ * c₂) * ((A₂ * a₁ + B₂ * b₁ + G₂ * c₁) * (A₃ * a₃ + B₃ * b₃ + G₃ * c₃) -
          (A₂ * a₃ + B₂ * b₃ + G₂ * c₃) * (A₃ * a₁ + B₃ * b₁ + G₃ * c₁)) +
        (A₁ * a₃ + B₁ * b₃ + G₁ * c₃) * ((A₂ * a₁ + B₂ * b₁ + G₂ * c₁) * (A₃ * a₂ + B₃ * b₂ + G₃ * c₂) -
          (A₂ * a₂ + B₂ * b₂ + G₂ * c₂) * (A₃ * a₁ + B₃ * b₁ + G₃ * c₁)) := by
      rw [hD]; ring
    rw [this, h11, h12, h13, h21, h22, h23, h31, h32, h33]; ring
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet
    have := mul_pos (mul_pos p1 p2) p3
    linarith only [hdet, this]
  obtain ⟨P, hP⟩ : ∃ P, P = s₁ * s₂ * s₃ * p + l₁ * s₂ * s₃ * A₁ + l₂ * s₁ * s₃ * A₂ + l₃ * s₁ * s₂ * A₃ :=
    ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P, P = s₁ * s₂ * s₃ * q + l₁ * s₂ * s₃ * B₁ + l₂ * s₁ * s₃ * B₂ + l₃ * s₁ * s₂ * B₃ :=
    ⟨_, rfl⟩
  obtain ⟨P'', hP''⟩ : ∃ P, P = l₁ * s₂ * s₃ * G₁ + l₂ * s₁ * s₃ * G₂ + l₃ * s₁ * s₂ * G₃ := ⟨_, rfl⟩
  have k1 : P * a₁ + P' * b₁ + P'' * c₁ = 0 := by
    rw [hP, hP', hP'']
    linear_combination s₁ * s₂ * s₃ * e1 + l₁ * s₂ * s₃ * h11 + l₂ * s₁ * s₃ * h21 + l₃ * s₁ * s₂ * h31
  have k2 : P * a₂ + P' * b₂ + P'' * c₂ = 0 := by
    rw [hP, hP', hP'']
    linear_combination s₁ * s₂ * s₃ * e2 + l₁ * s₂ * s₃ * h12 + l₂ * s₁ * s₃ * h22 + l₃ * s₁ * s₂ * h32
  have k3 : P * a₃ + P' * b₃ + P'' * c₃ = 0 := by
    rw [hP, hP', hP'']
    linear_combination s₁ * s₂ * s₃ * e3 + l₁ * s₂ * s₃ * h13 + l₂ * s₁ * s₃ * h23 + l₃ * s₁ * s₂ * h33
  have z1 : P = 0 := (mul_eq_zero.1 (show D * P = 0 by
    rw [hD]; linear_combination (b₂ * c₃ - c₂ * b₃) * k1 - (b₁ * c₃ - c₁ * b₃) * k2 +
      (b₁ * c₂ - c₁ * b₂) * k3)).resolve_left hD0
  have z2 : P' = 0 := (mul_eq_zero.1 (show D * P' = 0 by
    rw [hD]; linear_combination -(a₂ * c₃ - c₂ * a₃) * k1 + (a₁ * c₃ - c₁ * a₃) * k2 -
      (a₁ * c₂ - c₁ * a₂) * k3)).resolve_left hD0
  have z3 : P'' = 0 := (mul_eq_zero.1 (show D * P'' = 0 by
    rw [hD]; linear_combination (a₂ * b₃ - b₂ * a₃) * k1 - (a₁ * b₃ - b₁ * a₃) * k2 +
      (a₁ * b₂ - b₁ * a₂) * k3)).resolve_left hD0
  have sum : l₁ * (s₂ * s₃ * -(A₁ * x + B₁ * y + G₁ * z)) + l₂ * (s₁ * s₃ * -(A₂ * x + B₂ * y + G₂ * z)) +
      l₃ * (s₁ * s₂ * -(A₃ * x + B₃ * y + G₃ * z)) = 0 := by
    rw [hP] at z1; rw [hP'] at z2; rw [hP''] at z3
    linear_combination -x * z1 - y * z2 - z * z3 + s₁ * s₂ * s₃ * hw
  have q1 := mul_pos (mul_pos p2 p3) (neg_pos.2 w1)
  have q2 := mul_pos (mul_pos p1 p3) (neg_pos.2 w2)
  have q3 := mul_pos (mul_pos p1 p2) (neg_pos.2 w3)
  have m1 := mul_nonneg n1 q1.le
  have m2 := mul_nonneg n2 q2.le
  have m3 := mul_nonneg n3 q3.le
  exact ⟨(mul_eq_zero.1 (by linarith only [sum, m1, m2, m3] : l₁ * _ = 0)).resolve_right q1.ne',
    (mul_eq_zero.1 (by linarith only [sum, m1, m2, m3] : l₂ * _ = 0)).resolve_right q2.ne'⟩

/-- Let `c` be a vertex of degree 3 with neighbors `i`, `j`, `k`. A plane perpendicular to `E` that touches the
solid at `c`, and does not contain both `i` and `j`, contains no other vertex. -/
theorem deg3 {c i j k v : Fin 7} (Fi : Face t f h {c, j, k}) (Fj : Face t f h {c, i, k})
    (Fk : Face t f h {c, i, j}) (hi : i ∉ ({c, j, k} : Finset (Fin 7)))
    (hj : j ∉ ({c, i, k} : Finset (Fin 7))) (hk : k ∉ ({c, i, j} : Finset (Fin 7)))
    (hv : v ∉ ({c, i, j, k} : Finset (Fin 7))) {a b : Fin 7} (h0 : J t f a b c = 0)
    (ni : 0 ≤ J t f a b i) (nj : 0 ≤ J t f a b j) (nk : 0 ≤ J t f a b k)
    (hij : 0 < J t f a b i ∨ 0 < J t f a b j) : J t f a b v ≠ 0 := by
  intro hv0
  obtain ⟨A₁, B₁, G₁, κ₁, F₁⟩ := Fi
  obtain ⟨A₂, B₂, G₂, κ₂, F₂⟩ := Fj
  obtain ⟨A₃, B₃, G₃, κ₃, F₃⟩ := Fk
  simp only [mem_insert, mem_singleton, not_or] at hv
  have hv1 := (F₁ v).2 (by simp [hv])
  have hv2 := (F₂ v).2 (by simp [hv])
  have hv3 := (F₃ v).2 (by simp [hv])
  have c1 := (F₁ c).1 (by simp)
  have c2 := (F₂ c).1 (by simp)
  have c3 := (F₃ c).1 (by simp)
  have i1 := (F₁ i).2 hi
  have i2 := (F₂ i).1 (by simp)
  have i3 := (F₃ i).1 (by simp)
  have j1 := (F₁ j).1 (by simp)
  have j2 := (F₂ j).2 hj
  have j3 := (F₃ j).1 (by simp)
  have k1 := (F₁ k).1 (by simp)
  have k2 := (F₂ k).1 (by simp)
  have k3 := (F₃ k).2 hk
  have key := deg3_real (A₁ := A₁) (B₁ := B₁) (G₁ := G₁) (A₂ := A₂) (B₂ := B₂) (G₂ := G₂) (A₃ := A₃) (B₃ := B₃)
    (G₃ := G₃) (a₁ := t i - t c) (b₁ := f i - f c) (c₁ := h i - h c) (a₂ := t j - t c) (b₂ := f j - f c)
    (c₂ := h j - h c) (a₃ := t k - t c) (b₃ := f k - f c) (c₃ := h k - h c) (x := t v - t c)
    (y := f v - f c) (z := h v - h c) (p := -(f b - f a)) (q := t b - t a)
    (s₁ := κ₁ - (A₁ * t i + B₁ * f i + G₁ * h i)) (s₂ := κ₂ - (A₂ * t j + B₂ * f j + G₂ * h j))
    (s₃ := κ₃ - (A₃ * t k + B₃ * f k + G₃ * h k))
    (l₁ := J t f a b i) (l₂ := J t f a b j) (l₃ := J t f a b k)
    (by linear_combination -c1) (by linear_combination j1 - c1) (by linear_combination k1 - c1)
    (by linear_combination i2 - c2) (by linear_combination -c2) (by linear_combination k2 - c2)
    (by linear_combination i3 - c3) (by linear_combination j3 - c3) (by linear_combination -c3)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by simp only [J] at h0 ⊢; linear_combination -h0) (by simp only [J] at h0 ⊢; linear_combination -h0)
    (by simp only [J] at h0 ⊢; linear_combination -h0) ni nj nk
    (by simp only [J] at h0 hv0; linear_combination hv0 - h0)
  rcases hij with h | h
  · exact h.ne' key.1
  · exact h.ne' key.2

theorem Data.deg4 (D : Data t f h C T) {a b v : Fin 7} (hv : v = 3 ∨ v = 5 ∨ v = 6) (h0 : J t f a b 4 = 0)
    (nn : ∀ v, 0 ≤ J t f a b v) (hij : 0 < J t f a b 0 ∨ 0 < J t f a b 1) : 0 < J t f a b v :=
  lt_of_le_of_ne (nn v) (deg3 (c := 4) (i := 0) (j := 1) (k := 2) (D.face _ (by decide)) (D.face _ (by decide))
    (D.face _ (by decide)) (by decide) (by decide) (by decide)
    (by rcases hv with rfl | rfl | rfl <;> decide) h0 (nn _) (nn _) (nn _) hij).symm

theorem Data.deg6 (D : Data t f h C T) {a b v : Fin 7} (hv : v = 2 ∨ v = 5 ∨ v = 4) (h0 : J t f a b 6 = 0)
    (nn : ∀ v, 0 ≤ J t f a b v) (hij : 0 < J t f a b 0 ∨ 0 < J t f a b 1) : 0 < J t f a b v :=
  lt_of_le_of_ne (nn v) (deg3 (c := 6) (i := 0) (j := 1) (k := 3) (D.face _ (by decide)) (D.face _ (by decide))
    (D.face _ (by decide)) (by decide) (by decide) (by decide)
    (by rcases hv with rfl | rfl | rfl <;> decide) h0 (nn _) (nn _) (nn _) hij).symm

/-! ### The four tilts about the edge `01` -/

theorem all7 : ∀ v : Fin 7, v = 0 ∨ v = 1 ∨ v = 5 ∨ (v = 3 ∨ v = 6) ∨ (v = 2 ∨ v = 4) := by decide

/-- All views next to the one along the depth, with ties broken by `g₁` and `g₂`. -/
def Views (Q : Prop) (t f h : Fin 7 → ℝ) (C T : ℝ) : Prop :=
  ∀ g₀ g₁ g₂ : Dir, ∃ S e d, View t f h Q C T g₀ g₁ g₂ S e d

section Sides

variable {σ τ : ℝ} {S : Fin 7 → Fin 7 → Prop} {e : Fin 7 → Fin 7 → Fin 7 → ℝ} {d : Fin 7 → ℝ}

theorem View.side01 (D : Data t f h C T) {g₁ g₂ : Dir} (V : View t f h Q C T ⟨0, 0, 1⟩ g₁ g₂ S e d) :
    S 0 1 := by
  refine (V.side _ _).2 ⟨by decide, fun v h0 h1 => V.pos _ _ _ (Or.inl ?_)⟩
  have := mul_pos D.hT (D.fpos v h0 h1)
  simpa [E, J, D.t0, D.t1, D.f0, D.f1] using this

theorem View.ordh (D : Data t f h C T) {g₁ g₂ : Dir} (V : View t f h Q C T ⟨0, 0, 1⟩ g₁ g₂ S e d) {i j : Fin 7}
    (hij : h i < h j) : d i < d j :=
  V.dpos _ _ (Or.inl (by simp only [dep]; linarith only [mul_pos D.hT (sub_pos.2 hij)]))

theorem View.ordf {g₂ : Dir} (V : View t f h Q C T ⟨0, 0, 1⟩ ⟨0, σ, 0⟩ g₂ S e d) {i j : Fin 7}
    (hij : h i = h j) (hf : 0 < σ * (f j - f i)) : d i < d j :=
  V.dpos _ _ (Or.inr ⟨by simp [dep, hij], Or.inl (by simp only [dep]; linarith)⟩)

theorem View.ordt (V : View t f h Q C T ⟨0, 0, 1⟩ ⟨0, σ, 0⟩ ⟨τ, 0, 0⟩ S e d) {i j : Fin 7}
    (hij : h i = h j) (hf : f i = f j) (ht : 0 < τ * C * (t j - t i)) : d i < d j :=
  V.dpos _ _ (Or.inr ⟨by simp [dep, hij], Or.inr ⟨by simp [dep, hf], by simp only [dep]; linarith⟩⟩)

theorem Data.f5 (D : Data t f h C T) : 0 < f 5 := D.fpos 5 (by decide) (by decide)

theorem step_low (D : Data t f h C T) (h2 : 0 < h 2) (h4 : 0 < h 4) (h3 : h 3 < 0) (h6 : h 6 < 0)
    (V : View t f h Q C T ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ ⟨-1, 0, 0⟩ S e d) : Q ∨ ∃ z, (z = 2 ∨ z = 4 ∨ z = 5) ∧ S 1 z := by
  have s01 := V.side01 D
  have hTC := mul_pos D.hC D.hT
  obtain ⟨R, H, r0, r1, w, -⟩ := V.win _ _ s01
  have o1 : d 1 < d 0 := V.ordt (by rw [D.h0, D.h1]) (by rw [D.f0, D.f1]) (by rw [D.t0, D.t1]; linarith)
  have o2 : d 0 < d 5 := V.ordf (by rw [D.h0, D.h5]) (by rw [D.f0]; linarith [D.f5])
  have o3 : ∀ v, h v < 0 → d v < d 1 := fun v hv => V.ordh D (by rwa [D.h1])
  have o4 : ∀ v, 0 < h v → d 5 < d v := fun v hv => V.ordh D (by rwa [D.h5])
  obtain ⟨z, hz, h1z⟩ := H.next 1 r1
  rcases all7 z with rfl | rfl | rfl | (rfl | rfl) | hz
  · exact absurd s01 (H.no2 _ _ h1z)
  · exact absurd h1z (H.no2 _ _ h1z)
  · exact Or.inr ⟨5, by simp, h1z⟩
  · exact Or.inl (w (H.unimodal_low (o := 0) (i := 1) (c := 5) (l₁ := 3) (l₂ := 6) (u₁ := 2) (u₂ := 4) (by decide) r0
      s01 h1z ((V.adj36 s01).on H) ((V.adj24 s01).on H) (o3 _ h3) (o3 _ h6) o1 o2 (o4 _ h2) (o4 _ h4)
      (V.dinj _ _ (by decide))))
  · exact Or.inl (w (H.unimodal_low (o := 0) (i := 1) (c := 5) (l₁ := 6) (l₂ := 3) (u₁ := 2) (u₂ := 4) (by decide) r0
      s01 h1z (fun a b => ((V.adj36 s01).on H b a).symm) ((V.adj24 s01).on H) (o3 _ h6) (o3 _ h3) o1 o2
      (o4 _ h2) (o4 _ h4) (V.dinj _ _ (by decide))))
  · exact Or.inr ⟨z, by tauto, h1z⟩

theorem step_high (D : Data t f h C T) (h2 : 0 < h 2) (h4 : 0 < h 4) (h3 : h 3 < 0) (h6 : h 6 < 0)
    (V : View t f h Q C T ⟨0, 0, 1⟩ ⟨0, -1, 0⟩ ⟨1, 0, 0⟩ S e d) : Q ∨ ∃ z, (z = 3 ∨ z = 6 ∨ z = 5) ∧ S 1 z := by
  have s01 := V.side01 D
  have hTC := mul_pos D.hC D.hT
  obtain ⟨R, H, r0, r1, -, w⟩ := V.win _ _ s01
  have o1 : -d 1 < -d 0 := neg_lt_neg
    (V.ordt (by rw [D.h0, D.h1]) (by rw [D.f0, D.f1]) (by rw [D.t0, D.t1]; linarith))
  have o2 : -d 0 < -d 5 := neg_lt_neg (V.ordf (by rw [D.h0, D.h5]) (by rw [D.f0]; linarith [D.f5]))
  have o3 : ∀ v, 0 < h v → -d v < -d 1 := fun v hv => neg_lt_neg (V.ordh D (by rwa [D.h1]))
  have o4 : ∀ v, h v < 0 → -d 5 < -d v := fun v hv => neg_lt_neg (V.ordh D (by rwa [D.h5]))
  have ne : -d 3 ≠ -d 6 := neg_injective.ne (V.dinj _ _ (by decide))
  obtain ⟨z, hz, h1z⟩ := H.next 1 r1
  rcases all7 z with rfl | rfl | rfl | hz | (rfl | rfl)
  · exact absurd s01 (H.no2 _ _ h1z)
  · exact absurd h1z (H.no2 _ _ h1z)
  · exact Or.inr ⟨5, by simp, h1z⟩
  · exact Or.inr ⟨z, by tauto, h1z⟩
  · exact Or.inl (w (H.unimodal_low (o := 0) (i := 1) (c := 5) (l₁ := 2) (l₂ := 4) (u₁ := 3) (u₂ := 6) (by decide) r0
      s01 h1z ((V.adj24 s01).on H) ((V.adj36 s01).on H) (o3 _ h2) (o3 _ h4) o1 o2 (o4 _ h3) (o4 _ h6) ne))
  · exact Or.inl (w (H.unimodal_low (o := 0) (i := 1) (c := 5) (l₁ := 4) (l₂ := 2) (u₁ := 3) (u₂ := 6) (by decide) r0
      s01 h1z (fun a b => ((V.adj24 s01).on H b a).symm) ((V.adj36 s01).on H) (o3 _ h4) (o3 _ h2) o1 o2
      (o4 _ h3) (o4 _ h6) ne))

theorem step_low' (D : Data t f h C T) (h2 : 0 < h 2) (h4 : 0 < h 4) (h3 : h 3 < 0) (h6 : h 6 < 0)
    (V : View t f h Q C T ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ S e d) : Q ∨ ∃ z, (z = 2 ∨ z = 4 ∨ z = 5) ∧ S z 0 := by
  have s01 := V.side01 D
  have hTC := mul_pos D.hC D.hT
  obtain ⟨R, H, r0, r1, w, -⟩ := V.win _ _ s01
  have o1 : d 0 < d 1 := V.ordt (by rw [D.h0, D.h1]) (by rw [D.f0, D.f1]) (by rw [D.t0, D.t1]; linarith)
  have o2 : d 1 < d 5 := V.ordf (by rw [D.h1, D.h5]) (by rw [D.f1]; linarith [D.f5])
  have o3 : ∀ v, h v < 0 → d v < d 0 := fun v hv => V.ordh D (by rwa [D.h0])
  have o4 : ∀ v, 0 < h v → d 5 < d v := fun v hv => V.ordh D (by rwa [D.h5])
  obtain ⟨z, hz, h1z⟩ := H.prev 0 r0
  rcases all7 z with rfl | rfl | rfl | (rfl | rfl) | hz
  · exact absurd h1z (H.no2 _ _ h1z)
  · exact absurd s01 (H.no2 _ _ h1z)
  · exact Or.inr ⟨5, by simp, h1z⟩
  · exact Or.inl (w (H.op.unimodal_low (o := 1) (i := 0) (c := 5) (l₁ := 3) (l₂ := 6) (u₁ := 2) (u₂ := 4) (by decide)
      r1 s01 h1z (fun a b => ((V.adj36 s01).on H a b).symm) (fun a b => ((V.adj24 s01).on H a b).symm)
      (o3 _ h3) (o3 _ h6) o1 o2 (o4 _ h2) (o4 _ h4) (V.dinj _ _ (by decide))).op)
  · exact Or.inl (w (H.op.unimodal_low (o := 1) (i := 0) (c := 5) (l₁ := 6) (l₂ := 3) (u₁ := 2) (u₂ := 4) (by decide)
      r1 s01 h1z (fun a b => (V.adj36 s01).on H b a) (fun a b => ((V.adj24 s01).on H a b).symm)
      (o3 _ h6) (o3 _ h3) o1 o2 (o4 _ h2) (o4 _ h4) (V.dinj _ _ (by decide))).op)
  · exact Or.inr ⟨z, by tauto, h1z⟩

theorem step_high' (D : Data t f h C T) (h2 : 0 < h 2) (h4 : 0 < h 4) (h3 : h 3 < 0) (h6 : h 6 < 0)
    (V : View t f h Q C T ⟨0, 0, 1⟩ ⟨0, -1, 0⟩ ⟨-1, 0, 0⟩ S e d) : Q ∨ ∃ z, (z = 3 ∨ z = 6 ∨ z = 5) ∧ S z 0 := by
  have s01 := V.side01 D
  have hTC := mul_pos D.hC D.hT
  obtain ⟨R, H, r0, r1, -, w⟩ := V.win _ _ s01
  have o1 : -d 0 < -d 1 := neg_lt_neg
    (V.ordt (by rw [D.h0, D.h1]) (by rw [D.f0, D.f1]) (by rw [D.t0, D.t1]; linarith))
  have o2 : -d 1 < -d 5 := neg_lt_neg (V.ordf (by rw [D.h1, D.h5]) (by rw [D.f1]; linarith [D.f5]))
  have o3 : ∀ v, 0 < h v → -d v < -d 0 := fun v hv => neg_lt_neg (V.ordh D (by rwa [D.h0]))
  have o4 : ∀ v, h v < 0 → -d 5 < -d v := fun v hv => neg_lt_neg (V.ordh D (by rwa [D.h5]))
  have ne : -d 3 ≠ -d 6 := neg_injective.ne (V.dinj _ _ (by decide))
  obtain ⟨z, hz, h1z⟩ := H.prev 0 r0
  rcases all7 z with rfl | rfl | rfl | hz | (rfl | rfl)
  · exact absurd h1z (H.no2 _ _ h1z)
  · exact absurd s01 (H.no2 _ _ h1z)
  · exact Or.inr ⟨5, by simp, h1z⟩
  · exact Or.inr ⟨z, by tauto, h1z⟩
  · exact Or.inl (w (H.op.unimodal_low (o := 1) (i := 0) (c := 5) (l₁ := 2) (l₂ := 4) (u₁ := 3) (u₂ := 6) (by decide)
      r1 s01 h1z (fun a b => ((V.adj24 s01).on H a b).symm) (fun a b => ((V.adj36 s01).on H a b).symm)
      (o3 _ h2) (o3 _ h4) o1 o2 (o4 _ h3) (o4 _ h6) ne).op)
  · exact Or.inl (w (H.op.unimodal_low (o := 1) (i := 0) (c := 5) (l₁ := 4) (l₂ := 2) (u₁ := 3) (u₂ := 6) (by decide)
      r1 s01 h1z (fun a b => (V.adj24 s01).on H b a) (fun a b => ((V.adj36 s01).on H a b).symm)
      (o3 _ h4) (o3 _ h2) o1 o2 (o4 _ h3) (o4 _ h6) ne).op)

theorem inside015 (D : Data t f h C T) {g₁ g₂ : Dir} (V : View t f h Q C T ⟨0, 0, 1⟩ g₁ g₂ S e d) {v : Fin 7}
    (h0 : v ≠ 0) (h1 : v ≠ 1) (h2 : 0 < J t f 1 5 v) (h3 : 0 < J t f 5 0 v) : ∀ s, ¬ S v s := fun s =>
  V.inside 0 1 5 v s (((V.side _ _).1 (V.side01 D)).2 v h0 h1) (V.pos _ _ _ (Or.inl (by simpa [E] using h2)))
    (V.pos _ _ _ (Or.inl (by simpa [E] using h3)))

theorem no_low (D : Data t f h C T) (hV : Views Q t f h C T) (h2 : 0 < h 2) (h4 : 0 < h 4)
    (a : ∀ v, v = 3 ∨ v = 6 → 0 < J t f 1 5 v) (b : ∀ v, v = 3 ∨ v = 6 → 0 < J t f 5 0 v) : Q := by
  obtain ⟨S, e, d, V⟩ := hV ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ ⟨0, 0, 0⟩
  have s01 := V.side01 D
  obtain ⟨R, H, r0, r1, w, -⟩ := V.win _ _ s01
  exact w (H.unimodal_no_low (o := 0) (i := 1) (c := 5) (l₁ := 3) (l₂ := 6) (u₁ := 2) (u₂ := 4) (by decide) r0 s01
    (not_mem H (inside015 D V (by decide) (by decide) (a 3 (by simp)) (b 3 (by simp))))
    (not_mem H (inside015 D V (by decide) (by decide) (a 6 (by simp)) (b 6 (by simp))))
    ((V.adj24 s01).on H) (V.ordf (by rw [D.h1, D.h5]) (by rw [D.f1]; linarith [D.f5]))
    (V.ordf (by rw [D.h0, D.h5]) (by rw [D.f0]; linarith [D.f5])) (V.ordh D (by rwa [D.h5]))
    (V.ordh D (by rwa [D.h5])) (V.dinj _ _ (by decide)))

theorem no_high (D : Data t f h C T) (hV : Views Q t f h C T) (h3 : h 3 < 0) (h6 : h 6 < 0)
    (a : ∀ v, v = 2 ∨ v = 4 → 0 < J t f 1 5 v) (b : ∀ v, v = 2 ∨ v = 4 → 0 < J t f 5 0 v) : Q := by
  obtain ⟨S, e, d, V⟩ := hV ⟨0, 0, 1⟩ ⟨0, -1, 0⟩ ⟨0, 0, 0⟩
  have s01 := V.side01 D
  obtain ⟨R, H, r0, r1, -, w⟩ := V.win _ _ s01
  exact w (H.unimodal_no_low (o := 0) (i := 1) (c := 5) (l₁ := 2) (l₂ := 4) (u₁ := 3) (u₂ := 6) (by decide) r0 s01
    (not_mem H (inside015 D V (by decide) (by decide) (a 2 (by simp)) (b 2 (by simp))))
    (not_mem H (inside015 D V (by decide) (by decide) (a 4 (by simp)) (b 4 (by simp))))
    ((V.adj36 s01).on H) (neg_lt_neg (V.ordf (by rw [D.h1, D.h5]) (by rw [D.f1]; linarith [D.f5])))
    (neg_lt_neg (V.ordf (by rw [D.h0, D.h5]) (by rw [D.f0]; linarith [D.f5])))
    (neg_lt_neg (V.ordh D (by rwa [D.h5])))
    (neg_lt_neg (V.ordh D (by rwa [D.h5]))) (neg_injective.ne (V.dinj _ _ (by decide))))

/-- `2` and `3` have shadows on one ray from `1`, a side of the shadow, and the angle there is at least 90
degrees. The next corner to the other side of `0` is `5`. -/
structure Ray (t f : Fin 7 → ℝ) (T : ℝ) : Prop where
  h123 : J t f 1 2 3 = 0
  nn : ∀ v, 0 ≤ J t f 1 2 v
  t2 : T ≤ t 2
  t3 : T ≤ t 3
  h50 : ∀ v, v ≠ 0 → v ≠ 5 → 0 < J t f 5 0 v

theorem J1 (D : Data t f h C T) (b v : Fin 7) : J t f 1 b v = (t b - T) * f v - f b * (t v - T) := by
  simp only [J, D.t1, D.f1]; ring

theorem J0 (D : Data t f h C T) (b v : Fin 7) : J t f b 0 v = f b * t v - t b * f v := by
  simp only [J, D.t0, D.f0]; ring

/-- The corner of the shadow at `1`. -/
theorem corner1 (D : Data t f h C T) (hV : Views Q t f h C T) (h2 : 0 < h 2) (h4 : 0 < h 4) (h3 : h 3 < 0)
    (h6 : h 6 < 0) : Q ∨ (∀ v, v ≠ 1 → v ≠ 5 → 0 < J t f 1 5 v) ∨
      (T ≤ t 5 ∧ ∀ v, v = 3 ∨ v = 6 → 0 < J t f 1 5 v) ∨ (T ≤ t 5 ∧ ∀ v, v = 2 ∨ v = 4 → 0 < J t f 1 5 v) ∨
      (J t f 1 2 3 = 0 ∧ (∀ v, 0 ≤ J t f 1 2 v) ∧ T ≤ t 2 ∧ T ≤ t 3) := by
  obtain ⟨S, e, d, V⟩ := hV ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ ⟨-1, 0, 0⟩
  obtain ⟨S', e', d', V'⟩ := hV ⟨0, 0, 1⟩ ⟨0, -1, 0⟩ ⟨1, 0, 0⟩
  rcases step_low D h2 h4 h3 h6 V with h | ⟨z, hz, hs⟩
  · exact Or.inl h
  rcases step_high D h2 h4 h3 h6 V' with h | ⟨z', hz', hs'⟩
  · exact Or.inl h
  right
  have w := fun v => V.side_weak hs v
  have w' := fun v => V'.side_weak hs' v
  simp only [E, zero_mul, one_mul, zero_add, add_zero, neg_mul] at w w'
  have fz : 0 < f z := by rcases hz with rfl | rfl | rfl <;> exact D.fpos _ (by decide) (by decide)
  have fz' : 0 < f z' := by rcases hz' with rfl | rfl | rfl <;> exact D.fpos _ (by decide) (by decide)
  have n := fun v => (w v).1
  have n' := fun v => (w' v).1
  have p0 : 0 < J t f 1 z 0 := by rw [J1 D, D.f0, D.t0]; linarith only [mul_pos fz D.hT]
  have p0' : 0 < J t f 1 z' 0 := by rw [J1 D, D.f0, D.t0]; linarith only [mul_pos fz' D.hT]
  have e0 : J t f 1 z z' = 0 := by
    have := n' z
    have := n z'
    rw [J1 D] at *
    linarith
  have e0' : J t f 1 z' z = 0 := by rw [J1 D] at *; linarith
  have self : ∀ b, J t f 1 b b = 0 := fun b => by simp only [J]; ring
  have k2 := (w z').2.1 e0
  have slope : 0 ≤ h z → h z' ≤ 0 → 0 < h z - h z' → T ≤ t z ∧ T ≤ t z' := by
    intro a b c
    rw [J1 D] at e0
    simp only [K₂, D.t1, D.h1, sub_zero] at k2
    have pp : 0 < h z * f z' - f z * h z' := by
      rcases a.lt_or_eq with a | a
      · linarith only [mul_pos a fz', mul_nonneg fz.le (neg_nonneg.2 b)]
      · rw [← a] at c ⊢; linarith only [mul_pos fz (by linarith : 0 < -h z')]
    have q1 : (t z - T) * (h z * f z' - f z * h z') = f z * (h z * (t z' - T) - (t z - T) * h z') := by
      linear_combination h z * e0
    have q2 : 0 ≤ t z - T := nonneg_of_mul_nonneg_left (q1 ▸ mul_nonneg fz.le k2) pp
    have q3 : 0 ≤ f z * (t z' - T) := by linarith only [e0, mul_nonneg q2 fz'.le]
    exact ⟨by linarith, by linarith [nonneg_of_mul_nonneg_right q3 fz]⟩
  rcases hz with rfl | rfl | rfl
  · rcases hz' with rfl | rfl | rfl
    · obtain ⟨a, b⟩ := slope h2.le h3.le (by linarith)
      exact Or.inr (Or.inr (Or.inr ⟨e0, n, a, b⟩))
    · exact absurd e0' (D.deg6 (by simp) (self 6) n' (Or.inl p0')).ne'
    · obtain ⟨a, b⟩ := slope h2.le D.h5.le (by rw [D.h5]; linarith)
      by_cases h7 : J t f 1 5 3 = 0
      · have q : f 5 * J t f 1 2 3 = 0 := by
          rw [J1 D] at *; linear_combination f 3 * e0 + f 2 * h7
        have q' := (mul_eq_zero.1 q).resolve_left D.f5.ne'
        refine Or.inr (Or.inr (Or.inr ⟨q', n, a, ?_⟩))
        rw [J1 D] at q'
        have : 0 ≤ f 2 * (t 3 - T) := by linarith only [q', mul_nonneg (sub_nonneg.2 a) (D.fpos 3 (by decide) (by decide)).le]
        linarith [nonneg_of_mul_nonneg_right this fz]
      · refine Or.inr (Or.inl ⟨b, ?_⟩)
        rintro v (rfl | rfl)
        · exact lt_of_le_of_ne (n' 3) (Ne.symm h7)
        · refine lt_of_le_of_ne (n' 6) fun h8 => ?_
          exact absurd (self 5) (D.deg6 (by simp) h8.symm n' (Or.inl p0')).ne'
  · exact absurd e0 (D.deg4 (by clear * - hz' slope; tauto) (self 4) n (Or.inl p0)).ne'
  · rcases hz' with rfl | rfl | rfl
    · obtain ⟨a, b⟩ := slope D.h5.ge h3.le (by rw [D.h5]; linarith)
      by_cases h7 : J t f 1 5 2 = 0
      · have f2 := D.fpos 2 (by decide) (by decide)
        have q : ∀ v, f 5 * J t f 1 2 v = f 2 * J t f 1 5 v := by
          intro v; rw [J1 D] at *; rw [J1 D]; linear_combination -f v * h7
        have q' : J t f 1 2 3 = 0 := (mul_eq_zero.1 (by rw [q, e0, mul_zero])).resolve_left D.f5.ne'
        refine Or.inr (Or.inr (Or.inr ⟨q', fun v => ?_, ?_, b⟩))
        · exact nonneg_of_mul_nonneg_right (by rw [q]; exact mul_nonneg f2.le (n v)) D.f5
        · rw [J1 D] at h7
          have : 0 ≤ f 5 * (t 2 - T) := by linarith only [h7, mul_nonneg (sub_nonneg.2 a) f2.le]
          linarith [nonneg_of_mul_nonneg_right this D.f5]
      · refine Or.inr (Or.inr (Or.inl ⟨a, ?_⟩))
        rintro v (rfl | rfl)
        · exact lt_of_le_of_ne (n 2) (Ne.symm h7)
        · refine lt_of_le_of_ne (n 4) fun h8 => ?_
          exact absurd (self 5) (D.deg4 (by simp) h8.symm n (Or.inl p0)).ne'
    · exact absurd e0' (D.deg6 (by simp) (self 6) n' (Or.inl p0')).ne'
    · refine Or.inl fun v h1 h5 => lt_of_le_of_ne (n v) fun h8 => ?_
      have a1 := (w v).2.1 h8.symm
      have a2 := (w' v).2.1 h8.symm
      have a3 : K₂ t h 1 5 v = 0 := by linarith
      have a4 := (w v).2.2 h8.symm a3
      have a5 := (w' v).2.2 h8.symm (by rw [a3, neg_zero])
      exact D.ncol 1 5 v (by decide) h1.symm h5.symm h8.symm a3 (by linarith)

/-- The shadow of the edge `23` meets `E` on the inner side of the edge `05`. -/
theorem not23 (D : Data t f h C T) (h2 : 0 < h 2) (h3 : h 3 < 0) (h23 : J t f 2 0 3 = 0)
    (h25 : 0 ≤ J t f 2 0 5) : False := by
  obtain ⟨A, B, G, κ, F⟩ := D.face {0, 2, 5} (by decide)
  have k0 := (F 0).1 (by decide)
  have k1 := (F 1).2 (by decide)
  have k2 := (F 2).1 (by decide)
  have k3 := (F 3).2 (by decide)
  have k5 := (F 5).1 (by decide)
  rw [D.t0, D.f0, D.h0] at k0
  rw [D.t1, D.f1, D.h1] at k1
  rw [D.h5] at k5
  have k : κ = 0 := by linarith
  subst k
  have f2 := D.fpos 2 (by decide) (by decide)
  have f3 := D.fpos 3 (by decide) (by decide)
  have f5 := D.f5
  rw [J0 D] at h23 h25
  have hA : A < 0 := by
    by_contra hA
    push Not at hA
    linarith only [k1, mul_nonneg hA D.hT.le]
  have pp : 0 < h 2 * f 3 - h 3 * f 2 := by linarith only [mul_pos h2 f3, mul_pos (neg_pos.2 h3) f2]
  have a1 : (A * t 2 + B * f 2) * (h 2 * f 3 - h 3 * f 2) < 0 := by
    have : (A * t 2 + B * f 2) * (h 2 * f 3 - h 3 * f 2) =
        f 2 * (h 2 * (A * t 3 + B * f 3 + G * h 3)) := by
      linear_combination -A * h 2 * h23 - f 2 * h 3 * k2
    rw [this]; exact mul_neg_of_pos_of_neg f2 (mul_neg_of_pos_of_neg h2 k3)
  have a2 : A * t 2 + B * f 2 < 0 := by
    by_contra h
    push Not at h
    linarith [mul_nonneg h pp.le]
  have a3 : -A * (f 2 * t 5 - t 2 * f 5) = f 5 * (A * t 2 + B * f 2) := by linear_combination -f 2 * k5
  have := mul_nonneg (neg_pos.2 hA).le h25
  linarith [mul_neg_of_pos_of_neg f5 a2]

/-- The corner of the shadow at `0`. -/
theorem corner0 (D : Data t f h C T) (hV : Views Q t f h C T) (h2 : 0 < h 2) (h4 : 0 < h 4) (h3 : h 3 < 0)
    (h6 : h 6 < 0) : Q ∨ (∀ v, v ≠ 0 → v ≠ 5 → 0 < J t f 5 0 v) ∨
      (t 5 ≤ 0 ∧ t 2 ≤ 0 ∧ ∀ v, v = 3 ∨ v = 6 → 0 < J t f 5 0 v) ∨
      (t 5 ≤ 0 ∧ t 3 ≤ 0 ∧ ∀ v, v = 2 ∨ v = 4 → 0 < J t f 5 0 v) := by
  obtain ⟨S, e, d, V⟩ := hV ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ ⟨1, 0, 0⟩
  obtain ⟨S', e', d', V'⟩ := hV ⟨0, 0, 1⟩ ⟨0, -1, 0⟩ ⟨-1, 0, 0⟩
  rcases step_low' D h2 h4 h3 h6 V with h | ⟨z, hz, hs⟩
  · exact Or.inl h
  rcases step_high' D h2 h4 h3 h6 V' with h | ⟨z', hz', hs'⟩
  · exact Or.inl h
  right
  have w := fun v => V.side_weak hs v
  have w' := fun v => V'.side_weak hs' v
  simp only [E, zero_mul, one_mul, zero_add, add_zero, neg_mul] at w w'
  have fz : 0 < f z := by rcases hz with rfl | rfl | rfl <;> exact D.fpos _ (by decide) (by decide)
  have fz' : 0 < f z' := by rcases hz' with rfl | rfl | rfl <;> exact D.fpos _ (by decide) (by decide)
  have n := fun v => (w v).1
  have n' := fun v => (w' v).1
  have p1 : 0 < J t f z 0 1 := by rw [J0 D, D.f1, D.t1]; linarith only [mul_pos fz D.hT]
  have p1' : 0 < J t f z' 0 1 := by rw [J0 D, D.f1, D.t1]; linarith only [mul_pos fz' D.hT]
  have e0 : J t f z 0 z' = 0 := by
    have := n' z
    have := n z'
    rw [J0 D] at *
    linarith
  have e0' : J t f z' 0 z = 0 := by rw [J0 D] at *; linarith
  have self : ∀ b, J t f b 0 b = 0 := fun b => by simp only [J]; ring
  have k2 := (w z').2.1 e0
  have slope : 0 ≤ h z → h z' ≤ 0 → 0 < h z - h z' → t z ≤ 0 ∧ t z' ≤ 0 := by
    intro a b c
    rw [J0 D] at e0
    simp only [K₂, D.t0, D.h0] at k2
    have pp : 0 < h z * f z' - f z * h z' := by
      rcases a.lt_or_eq with a | a
      · linarith only [mul_pos a fz', mul_nonneg fz.le (neg_nonneg.2 b)]
      · rw [← a] at c ⊢; linarith only [mul_pos fz (by linarith : 0 < -h z')]
    have q1 : (-t z) * (h z * f z' - f z * h z') = f z * (t z * h z' - h z * t z') := by
      linear_combination h z * e0
    have q2 : 0 ≤ -t z := nonneg_of_mul_nonneg_left (q1 ▸ mul_nonneg fz.le (by linarith)) pp
    have q3 : 0 ≤ f z * (-t z') := by linarith only [e0, mul_nonneg q2 fz'.le]
    exact ⟨by linarith, by linarith [nonneg_of_mul_nonneg_right q3 fz]⟩
  rcases hz with rfl | rfl | rfl
  · rcases hz' with rfl | rfl | rfl
    · exact (not23 D h2 h3 e0 (n 5)).elim
    · exact absurd e0' (D.deg6 (by simp) (self 6) n' (Or.inr p1')).ne'
    · obtain ⟨a, b⟩ := slope h2.le D.h5.le (by rw [D.h5]; linarith)
      refine Or.inr (Or.inl ⟨b, a, ?_⟩)
      rintro v (rfl | rfl)
      · refine lt_of_le_of_ne (n' 3) fun h7 => not23 D h2 h3 ?_ (n 5)
        have q : f 5 * J t f 2 0 3 = 0 := by
          rw [J0 D] at *; linear_combination f 3 * e0 - f 2 * h7
        exact (mul_eq_zero.1 q).resolve_left D.f5.ne'
      · refine lt_of_le_of_ne (n' 6) fun h8 => ?_
        exact absurd (self 5) (D.deg6 (by simp) h8.symm n' (Or.inr p1')).ne'
  · exact absurd e0 (D.deg4 (by tauto) (self 4) n (Or.inr p1)).ne'
  · rcases hz' with rfl | rfl | rfl
    · obtain ⟨a, b⟩ := slope D.h5.ge h3.le (by rw [D.h5]; linarith)
      refine Or.inr (Or.inr ⟨a, b, ?_⟩)
      rintro v (rfl | rfl)
      · refine lt_of_le_of_ne (n 2) fun h7 => ?_
        have q : f 5 * J t f 2 0 3 = 0 := by
          rw [J0 D] at *; linear_combination f 2 * e0 + f 3 * h7
        refine not23 D h2 h3 ((mul_eq_zero.1 q).resolve_left D.f5.ne') ?_
        rw [J0 D] at *; linarith
      · refine lt_of_le_of_ne (n 4) fun h8 => ?_
        exact absurd (self 5) (D.deg4 (by simp) h8.symm n (Or.inr p1)).ne'
    · exact absurd e0' (D.deg6 (by simp) (self 6) n' (Or.inr p1')).ne'
    · refine Or.inl fun v h1 h5 => lt_of_le_of_ne (n v) fun h8 => ?_
      have a1 := (w v).2.1 h8.symm
      have a2 := (w' v).2.1 h8.symm
      have a3 : K₂ t h 5 0 v = 0 := by linarith
      have a4 := (w v).2.2 h8.symm a3
      have a5 := (w' v).2.2 h8.symm (by rw [a3, neg_zero])
      exact D.ncol 5 0 v (by decide) h5.symm h1.symm h8.symm a3 (by linarith)

theorem sides (D : Data t f h C T) (hV : Views Q t f h C T) (h4 : 0 < h 4) : Q ∨ Ray t f T := by
  have h2 : 0 < h 2 := pos_of_mul_pos_right D.h42 h4.le
  have h6 : h 6 < 0 := by
    by_contra h
    push Not at h
    linarith [mul_nonneg h4.le h, D.h46]
  have h3 : h 3 < 0 := neg_of_mul_pos_right D.h63 h6.le
  have hT := D.hT
  rcases corner1 D hV h2 h4 h3 h6 with h | h | ⟨a, h⟩ | ⟨a, h⟩ | ⟨h, n, a, b⟩
  · exact Or.inl h
  · rcases corner0 D hV h2 h4 h3 h6 with h' | h' | ⟨-, -, h'⟩ | ⟨-, -, h'⟩
    · exact Or.inl h'
    · refine Or.inl (no_low D hV h2 h4 ?_ ?_) <;> rintro v (rfl | rfl)
      exacts [h _ (by decide) (by decide), h _ (by decide) (by decide), h' _ (by decide) (by decide),
        h' _ (by decide) (by decide)]
    · refine Or.inl (no_low D hV h2 h4 ?_ h')
      rintro v (rfl | rfl) <;> exact h _ (by decide) (by decide)
    · refine Or.inl (no_high D hV h3 h6 ?_ h')
      rintro v (rfl | rfl) <;> exact h _ (by decide) (by decide)
  · rcases corner0 D hV h2 h4 h3 h6 with h' | h' | ⟨b, -⟩ | ⟨b, -⟩
    · exact Or.inl h'
    · refine Or.inl (no_low D hV h2 h4 h ?_)
      rintro v (rfl | rfl) <;> exact h' _ (by decide) (by decide)
    · linarith
    · linarith
  · rcases corner0 D hV h2 h4 h3 h6 with h' | h' | ⟨b, -⟩ | ⟨b, -⟩
    · exact Or.inl h'
    · refine Or.inl (no_high D hV h3 h6 h ?_)
      rintro v (rfl | rfl) <;> exact h' _ (by decide) (by decide)
    · linarith
    · linarith
  · rcases corner0 D hV h2 h4 h3 h6 with h' | h' | ⟨-, c, -⟩ | ⟨-, c, -⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h, n, a, b, h'⟩
    · linarith
    · linarith

end Sides

/-! ### `2` and `3` on a ray from `1` -/

/-- Let `j` be on the segment from `1` to `l` in the shadow, on a side of it. Then the neighbor `k` of `0`, `1`,
`j` is strictly inside the triangle of `0`, `1`, `j`. -/
theorem cap_inside (D : Data t f h C T) {j k l : Fin 7} (Fm : Face t f h {0, 1, k}) (FN : Face t f h {0, k, j})
    (FN' : Face t f h {1, j, k}) (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hjk : j ≠ k)
    (hl : l ≠ 0 ∧ l ≠ 1 ∧ l ≠ j ∧ l ≠ k) (h0 : J t f 1 j l = 0) (nn : ∀ v, 0 ≤ J t f 1 j v) (hf : f j ≤ f l) :
    0 < J t f 1 j k ∧ 0 < J t f j 0 k := by
  obtain ⟨m₁, m₂, m₃, κ, M⟩ := Fm
  obtain ⟨A, B, G, κ₁, N⟩ := FN
  obtain ⟨A', B', G', κ₂, N'⟩ := FN'
  have m0 := (M 0).1 (by simp)
  have m1 := (M 1).1 (by simp)
  have mk := (M k).1 (by simp)
  have mj := (M j).2 (by simp [hj0, hj1, hjk])
  have n0 := (N 0).1 (by simp)
  have n1 := (N 1).2 (by simp [hk1.symm, hj1.symm])
  have nj := (N j).1 (by simp)
  have nk := (N k).1 (by simp)
  have nl := (N l).2 (by simp [hl])
  have n0' := (N' 0).2 (by simp [hk0.symm, hj0.symm])
  have n1' := (N' 1).1 (by simp)
  have nj' := (N' j).1 (by simp)
  have nk' := (N' k).1 (by simp)
  have nl' := (N' l).2 (by simp [hl])
  simp only [D.t0, D.f0, D.h0, D.t1, D.f1, D.h1, mul_zero, add_zero] at m0 m1 n0 n1 n0' n1'
  subst m0 n0
  have hT := D.hT
  have hm₁ : m₁ = 0 := (mul_eq_zero.1 m1).resolve_right hT.ne'
  subst hm₁
  have fj := D.fpos j hj0 hj1
  have fk := D.fpos k hk0 hk1
  have hA : A < 0 := by
    by_contra h
    push Not at h
    linarith [mul_nonneg h hT.le]
  have hA' : 0 < A' := by
    by_contra h
    push Not at h
    linarith [mul_nonneg (neg_nonneg.2 h) hT.le]
  have hH : h j * f k - h k * f j ≠ 0 := by
    intro hH
    have : f k * (0 * t j + m₂ * f j + m₃ * h j) = 0 := by linear_combination f j * mk + m₃ * hH
    linarith [mul_neg_of_pos_of_neg fk mj]
  rw [J1 D] at h0
  -- the two faces at the edge `jk` are both visible or both hidden
  have hG : 0 < G * G' := by
    by_contra hG
    push Not at hG
    -- otherwise a plane through this edge, perpendicular to `E`, touches the solid
    obtain ⟨a, b, ha, hb, hab, hz⟩ : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧ a * G + b * G' = 0 := by
      by_cases h1 : G = 0
      · exact ⟨1, 0, by simp, le_rfl, by simp, by rw [h1]; ring⟩
      · rcases lt_or_gt_of_ne h1 with h2 | h2
        · have h3 : 0 ≤ G' := by
            by_contra h
            push Not at h
            linarith [mul_pos_of_neg_of_neg h2 h]
          exact ⟨G', -G, h3, by linarith, by linarith, by ring⟩
        · have h3 : G' ≤ 0 := by
            by_contra h
            push Not at h
            linarith [mul_pos h2 h]
          exact ⟨-G', G, by linarith, h2.le, by linarith, by ring⟩
    have l1 : (a * A + b * A') * (T - t j) - (a * B + b * B') * f j ≤ 0 := by
      have : (a * A + b * A') * (T - t j) - (a * B + b * B') * f j = a * (A * T) := by
        linear_combination -a * nj + b * n1' - b * nj' + h j * hz
      rw [this]; exact mul_nonpos_of_nonneg_of_nonpos ha n1.le
    have l2 : (a * A + b * A') * (t l - t j) + (a * B + b * B') * (f l - f j) < 0 := by
      have : (a * A + b * A') * (t l - t j) + (a * B + b * B') * (f l - f j) =
          a * (A * t l + B * f l + G * h l) + b * (A' * t l + B' * f l + G' * h l - κ₂) := by
        linear_combination -a * nj - b * nj' + (h j - h l) * hz
      rw [this]
      rcases ha.lt_or_eq with h | h
      · linarith [mul_neg_of_pos_of_neg h nl, mul_nonpos_of_nonneg_of_nonpos hb (sub_neg.2 nl').le]
      · have : 0 < b := by linarith
        linarith [mul_neg_of_pos_of_neg this (sub_neg.2 nl'), mul_nonpos_of_nonneg_of_nonpos ha nl.le]
    have l3 : f j * ((a * A + b * A') * (t l - t j) + (a * B + b * B') * (f l - f j)) =
        -(f l - f j) * ((a * A + b * A') * (T - t j) - (a * B + b * B') * f j) := by
      linear_combination -(a * A + b * A') * h0
    have l4 := mul_neg_of_pos_of_neg fj l2
    rw [l3] at l4
    linarith [mul_nonneg (sub_nonneg.2 hf) (neg_nonneg.2 l1)]
  have u1 : A * J t f j 0 k = G * (h j * f k - h k * f j) := by
    rw [J0 D]; linear_combination f j * nk - f k * nj
  have u2 : A' * J t f 1 j k = -(G' * (h j * f k - h k * f j)) := by
    rw [J1 D]; linear_combination f k * nj' - f j * nk' + (f j - f k) * n1'
  have p := nn k
  have h1 : G' * (h j * f k - h k * f j) < 0 := by
    have h1 : G' * (h j * f k - h k * f j) ≤ 0 := by linarith [mul_nonneg hA'.le p]
    exact lt_of_le_of_ne h1 (mul_ne_zero (right_ne_zero_of_mul hG.ne') hH)
  have h2 : 0 < A' * J t f 1 j k := by linarith
  refine ⟨pos_of_mul_pos_right h2 hA'.le, ?_⟩
  have h3 : G * (h j * f k - h k * f j) < 0 := by
    by_contra h'
    push Not at h'
    have a1 := mul_nonpos_of_nonneg_of_nonpos h' h1.le
    have a2 : G * (h j * f k - h k * f j) * (G' * (h j * f k - h k * f j)) =
        G * G' * (h j * f k - h k * f j) ^ 2 := by ring
    linarith [mul_pos hG (by positivity : 0 < (h j * f k - h k * f j) ^ 2)]
  rw [← u1] at h3
  by_contra h
  push Not at h
  linarith [mul_nonneg_of_nonpos_of_nonpos hA.le h]

/-- What we know about the signs of the depths. -/
structure Sign (h : Fin 7 → ℝ) (s : ℝ) : Prop where
  hs : s = 1 ∨ s = -1
  h2 : 0 < s * h 2
  h4 : 0 < s * h 4
  h3 : s * h 3 < 0
  h6 : s * h 6 < 0

theorem Data.sign (D : Data t f h C T) : ∃ s, Sign h s := by
  rcases mul_neg_iff.1 D.h46 with ⟨h4, h6⟩ | ⟨h4, h6⟩
  · have h2 := pos_of_mul_pos_right D.h42 h4.le
    have h3 := neg_of_mul_pos_right D.h63 h6.le
    exact ⟨1, Or.inl rfl, by linarith, by linarith, by linarith, by linarith⟩
  · have h2 := neg_of_mul_pos_right D.h42 h4.le
    have h3 := pos_of_mul_pos_right D.h63 h6.le
    exact ⟨-1, Or.inr rfl, by linarith, by linarith, by linarith, by linarith⟩

/-- A tilt that moves `3` out of the shadow and `2` into it. -/
theorem tilt (D : Data t f h C T) (hV : Views Q t f h C T) (Z : Ray t f T) (hf : f 2 ≤ f 3) {ρ α β : ℝ}
    (e2 : t 2 = T + ρ * f 2) (e3 : t 3 = T + ρ * f 3) (c1 : 0 < α - ρ * β)
    (c2 : f 2 = f 3 → 0 < α * (f 5 - f 3) - β * (t 5 - t 3)) (c3 : α < 0 ∨ C * α * t 5 + β * f 5 < 0) : Q := by
  obtain ⟨s, hs, h2, h4, h3, h6⟩ := D.sign
  obtain ⟨S, e, d, V⟩ := hV ⟨0, 0, 1⟩ ⟨s * α, s * β, 0⟩ ⟨0, 0, 0⟩
  have hT := D.hT
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have f2 := D.fpos 2 (by decide) (by decide)
  have f3 := D.fpos 3 (by decide) (by decide)
  have s01 := V.side01 D
  have s50 : S 5 0 := (V.side _ _).2 ⟨by decide, fun v h5 h0 =>
    V.pos _ _ _ (Or.inl (by simpa [E] using Z.h50 v h0 h5))⟩
  obtain ⟨i1, i2⟩ := cap_inside D (j := 2) (k := 4) (l := 3) (D.face _ (by decide)) (D.face _ (by decide))
    (D.face _ (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) Z.h123 Z.nn hf
  have p01 := ((V.side _ _).1 s01).2
  have n4 : ∀ r, ¬ S 4 r := fun r => V.inside 0 1 2 4 r (p01 4 (by decide) (by decide))
    (V.pos _ _ _ (Or.inl (by simpa [E] using i1))) (V.pos _ _ _ (Or.inl (by simpa [E] using i2)))
  have p132 : 0 < e 1 3 2 := by
    refine V.pos _ _ _ (Or.inr ⟨?_, Or.inl ?_⟩)
    · simp only [E, zero_mul, zero_add, one_mul]
      rw [J1 D, e2, e3]; ring
    · have : E t f h ⟨s * α, s * β, 0⟩ 1 3 2 = (α - ρ * β) * (f 3 * (s * h 2) + f 2 * -(s * h 3)) := by
        simp only [E, K₁, K₂, D.t1, D.f1, D.h1, e2, e3]; ring
      rw [this]
      exact mul_pos c1 (add_pos (mul_pos f3 h2) (mul_pos f2 (neg_pos.2 h3)))
  have n2 : ∀ r, ¬ S 2 r := by
    intro r
    have g := V.gen 3 0 2 (by decide) (by decide) (by decide)
    rcases g.lt_or_gt with g | g
    · have e23 : f 2 = f 3 := by
        by_contra hne
        have hlt := lt_of_le_of_ne hf hne
        have : 0 < e 3 0 2 := by
          refine V.pos _ _ _ (Or.inl ?_)
          have : E t f h ⟨0, 0, 1⟩ 3 0 2 = T * (f 3 - f 2) := by
            simp only [E, zero_mul, zero_add, one_mul]
            rw [J0 D, e2, e3]; ring
          rw [this]; exact mul_pos hT (sub_pos.2 hlt)
        linarith
      refine V.inside 0 3 5 2 r (by rw [V.flip]; linarith) (V.pos _ _ _ (Or.inr ⟨?_, Or.inl ?_⟩))
        (((V.side _ _).1 s50).2 2 (by decide) (by decide))
      · simp only [E, zero_mul, zero_add, one_mul, J]
        rw [e2, e3, e23]; ring
      · have : E t f h ⟨s * α, s * β, 0⟩ 3 5 2 =
            (α * (f 5 - f 3) - β * (t 5 - t 3)) * (s * h 2 + -(s * h 3)) := by
          simp only [E, K₁, K₂]
          rw [e2, e23, ← e3]; ring
        rw [this]; exact mul_pos (c2 e23) (add_pos h2 (neg_pos.2 h3))
    · exact V.inside 0 1 3 2 r (p01 2 (by decide) (by decide)) p132 g
  obtain ⟨R, H, r0, r1, w⟩ := V.win_s s01 hs
  have low : ∀ l, s * h l < 0 → ∀ v, v = 0 ∨ v = 1 ∨ v = 5 → s * d l < s * d v := by
    intro l hl v hv
    refine V.dpos_s hs (Or.inl ?_)
    have : h v = 0 := by rcases hv with rfl | rfl | rfl; exacts [D.h0, D.h1, D.h5]
    simp only [dep, this]
    linarith only [mul_pos hT (neg_pos.2 hl)]
  refine w (H.unimodal_no_high (o := 0) (i := 1) (c := 5) (l₁ := 3) (l₂ := 6) (u₁ := 2) (u₂ := 4) (by decide) s01 s50
    (not_mem H n2) (not_mem H n4) (V.dinj_s hs (by decide)) (fun v hv => ⟨low 3 h3 v hv, low 6 h6 v hv⟩)
    (V.dinj_s hs (by decide)) (V.dinj_s hs (by decide)) (c3.imp (fun hα => ?_) (fun hα => ?_)))
  · refine V.dpos_s hs (Or.inr ⟨by simp [dep, D.t0, D.f0, D.h0, D.f1, D.h1], Or.inl ?_⟩)
    have : s * (dep t f h C T ⟨s * α, s * β, 0⟩ 0 - dep t f h C T ⟨s * α, s * β, 0⟩ 1) =
        s * s * (-α * (C * T)) := by
      simp only [dep, D.t0, D.f0, D.t1, D.f1]; ring
    rw [this, hss, one_mul]; exact mul_pos (neg_pos.2 hα) (mul_pos D.hC hT)
  · refine V.dpos_s hs (Or.inr ⟨by simp [dep, D.t0, D.f0, D.h0, D.h5], Or.inl ?_⟩)
    have : s * (dep t f h C T ⟨s * α, s * β, 0⟩ 0 - dep t f h C T ⟨s * α, s * β, 0⟩ 5) =
        s * s * -(C * α * t 5 + β * f 5) := by
      simp only [dep, D.t0, D.f0]; ring
    rw [this, hss, one_mul]; linarith

theorem small {A : ℝ} (hA : 0 < A) (B : ℝ) : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ → 0 < A + η * B := by
  refine ⟨A / (2 * (|B| + 1)), by positivity, fun η h0 h1 => ?_⟩
  have hB : 0 < |B| + 1 := by positivity
  rw [le_div_iff₀ (by positivity)] at h1
  nlinarith [neg_abs_le B, mul_nonneg h0.le (by linarith [neg_abs_le B] : 0 ≤ B + |B|)]

theorem small3 {A₁ A₂ A₃ : ℝ} (h1 : 0 < A₁) (h2 : 0 < A₂) (h3 : 0 < A₃) (B₁ B₂ B₃ : ℝ) :
    ∃ η : ℝ, 0 < η ∧ 0 < A₁ + η * B₁ ∧ 0 < A₂ + η * B₂ ∧ 0 < A₃ + η * B₃ := by
  obtain ⟨a, ha, ha'⟩ := small h1 B₁
  obtain ⟨b, hb, hb'⟩ := small h2 B₂
  obtain ⟨c, hc, hc'⟩ := small h3 B₃
  have h := lt_min ha (lt_min hb hc)
  exact ⟨_, h, ha' _ h (min_le_left _ _), hb' _ h ((min_le_right _ _).trans (min_le_left _ _)),
    hc' _ h ((min_le_right _ _).trans (min_le_right _ _))⟩

/-! ### `2` and `3` with the same shadow -/

/-- A view along the direction `(p, q)` in `E`. Seen from there, `2` and `3` are above each other at one end and
`0` is at the other end. -/
theorem along (D : Data t f h C T) (hV : Views Q t f h C T) {p q κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (e2 : t 2 = t 3) (e2' : f 2 = f 3) (hσ : ∀ v, v = 1 ∨ v = 5 ∨ v = 4 ∨ v = 6 →
      0 < κ * (p * f v - q * t v) ∧ κ * (p * f v - q * t v) < κ * (p * f 3 - q * t 3))
    (d4 : 0 < p * C * t 4 + q * f 4) (d4' : p * C * t 4 + q * f 4 < p * C * t 3 + q * f 3) : Q := by
  obtain ⟨s, hs, h2, h4, h3, h6⟩ := D.sign
  have hT := D.hT
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hκκ : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hks : κ * s = 1 ∨ κ * s = -1 := by
    rcases hs with rfl | rfl <;> rcases hκ with rfl | rfl <;> norm_num
  obtain ⟨S, e, d, V⟩ := hV ⟨κ * s * p, κ * s * q, 0⟩ ⟨0, 0, -κ⟩ ⟨0, 0, 0⟩
  -- the coordinates in the shadow
  obtain ⟨σ, hσd⟩ : ∃ σ : Fin 7 → ℝ, ∀ v, σ v = κ * (p * f v - q * t v) := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin 7 → ℝ, ∀ v, y v = s * h v := ⟨_, fun _ => rfl⟩
  have hE : ∀ a b v, E t f h ⟨κ * s * p, κ * s * q, 0⟩ a b v =
      (σ b - σ a) * (y v - y a) - (y b - y a) * (σ v - σ a) := by
    intro a b v
    simp only [E, K₁, K₂, hσd, hy]; ring
  simp only [← hσd] at hσ
  rw [← hy] at h2 h3 h4 h6
  have σ0 : σ 0 = 0 := by rw [hσd, D.t0, D.f0]; ring
  have σ2 : σ 2 = σ 3 := by rw [hσd, hσd, e2, e2']
  have y0 : y 0 = 0 := by rw [hy, D.h0, mul_zero]
  have y1 : y 1 = 0 := by rw [hy, D.h1, mul_zero]
  have y5 : y 5 = 0 := by rw [hy, D.h5, mul_zero]
  obtain ⟨a1, b1⟩ := hσ 1 (by simp)
  obtain ⟨a5, b5⟩ := hσ 5 (by simp)
  obtain ⟨a4, b4⟩ := hσ 4 (by simp)
  obtain ⟨a6, b6⟩ := hσ 6 (by simp)
  have hσ3 : 0 < σ 3 := a1.trans b1
  have h23 : 0 < y 2 - y 3 := by linarith
  have lt3 : ∀ v, v ≠ 3 → v ≠ 2 → σ v < σ 3 := by
    intro v hv3 hv2
    rcases all7 v with rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl)
    exacts [σ0 ▸ hσ3, b1, b5, absurd rfl hv3, b6, absurd rfl hv2, b4]
  have s32 : S 3 2 := (V.side _ _).2 ⟨by decide, fun v hv3 hv2 => V.pos _ _ _ (Or.inl (by
    rw [hE, σ2]; linarith only [mul_pos h23 (sub_pos.2 (lt3 v hv3 hv2))]))⟩
  obtain ⟨R, H, r3, r2, w⟩ := V.win_s s32 hks
  have mid : ∀ v, v = 1 ∨ v = 5 → v ∉ R := by
    intro v hv
    have yv : y v = 0 := by rcases hv with rfl | rfl <;> assumption
    obtain ⟨av, bv⟩ := hσ v (by clear * - hκ hs hks w hv; tauto)
    refine not_mem H fun r => V.inside 0 3 2 v r (V.pos _ _ _ (Or.inl ?_))
      (((V.side _ _).1 s32).2 v (by rcases hv with rfl | rfl <;> decide)
        (by rcases hv with rfl | rfl <;> decide)) (V.pos _ _ _ (Or.inl ?_))
    · rw [hE, σ0, y0, yv]; linarith only [mul_pos (neg_pos.2 h3) av]
    · rw [hE, σ0, y0, yv]; linarith only [mul_pos h2 av]
  have all : ∀ v ∈ R, v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 6 := by
    intro v hv
    have m1 := mid 1 (by simp)
    have m5 := mid 5 (by simp)
    rcases all7 v with rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl) <;> first | exact absurd hv ‹_› | simp
  have n64 : ¬ S 6 4 := by
    intro hs
    have k2 := (V.side_weak hs 2).1
    have k3 := (V.side_weak hs 3).1
    rw [hE] at k2 k3
    rw [σ2] at k2
    have l1 := add_nonneg (mul_nonneg h2.le k3) (mul_nonneg (neg_pos.2 h3).le k2)
    have l2 : y 2 * ((σ 4 - σ 6) * (y 3 - y 6) - (y 4 - y 6) * (σ 3 - σ 6)) +
        -y 3 * ((σ 4 - σ 6) * (y 2 - y 6) - (y 4 - y 6) * (σ 3 - σ 6)) =
        (y 2 - y 3) * (-y 6 * (σ 4 - σ 3) - y 4 * (σ 3 - σ 6)) := by ring
    rw [l2] at l1
    have l3 := nonneg_of_mul_nonneg_right l1 h23
    linarith only [l3, mul_pos (neg_pos.2 h6) (sub_pos.2 b4), mul_pos h4 (sub_pos.2 b6)]
  have D0 : ∀ v, κ * s * dep t f h C T ⟨κ * s * p, κ * s * q, 0⟩ v = p * C * t v + q * f v := by
    intro v
    have : κ * s * dep t f h C T ⟨κ * s * p, κ * s * q, 0⟩ v = κ * κ * (s * s) * (p * C * t v + q * f v) := by
      simp only [dep]; ring
    rw [this, hκκ, hss]; ring
  refine w (H.unimodal_edge (o := 0) (j := 2) (k := 3) (a := 4) (b := 6) all s32 ?_ ?_ ?_ ?_ ?_
    (V.dinj_s hks (by decide)))
  · intro v hv hs
    rcases all v hv with rfl | rfl | rfl | rfl | rfl
    · refine absurd hs (V.not_side (v := 3) ?_)
      rw [hE, σ0, y0]; linarith only [mul_pos a4 (neg_pos.2 h3), mul_pos h4 hσ3]
    · rfl
    · refine absurd hs (V.not_side (v := 2) ?_)
      rw [hE, σ2]; linarith only [mul_pos (sub_pos.2 b4) h23]
    · exact absurd hs (H.no2 _ _ hs)
    · exact absurd hs n64
  · intro v hv hs
    rcases all v hv with rfl | rfl | rfl | rfl | rfl
    · refine absurd hs (V.not_side (v := 2) ?_)
      rw [hE, σ0, y0, σ2]; linarith only [mul_pos a6 h2, mul_pos (neg_pos.2 h6) hσ3]
    · refine absurd hs (V.not_side (v := 3) ?_)
      rw [hE, σ2]; linarith only [mul_pos (sub_pos.2 b6) h23]
    · rfl
    · exact absurd hs n64
    · exact absurd hs (H.no2 _ _ hs)
  · refine V.dpos_s hks (Or.inl ?_)
    rw [mul_sub, D0, D0, D.t0, D.f0]; linarith
  · refine V.dpos_s hks (Or.inl ?_)
    rw [mul_sub, D0, D0, e2, e2']; linarith
  · refine V.dpos_s hks (Or.inr ⟨by rw [mul_sub, D0, D0, e2, e2']; ring, Or.inl ?_⟩)
    have : κ * s * (dep t f h C T ⟨0, 0, -κ⟩ 3 - dep t f h C T ⟨0, 0, -κ⟩ 2) = κ * κ * (T * (y 2 - y 3)) := by
      simp only [dep, hy]; ring
    rw [this, hκκ, one_mul]; exact mul_pos hT h23

theorem ray (D : Data t f h C T) (hV : Views Q t f h C T) (Z : Ray t f T) (hf : f 2 ≤ f 3) : Q := by
  have hT := D.hT
  have hC := D.hC
  have f2 := D.fpos 2 (by decide) (by decide)
  have f3 := D.fpos 3 (by decide) (by decide)
  have f5 := D.f5
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (t 2 - T) / f 2 := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρ ▸ div_nonneg (sub_nonneg.2 Z.t2) f2.le
  have e2 : t 2 = T + ρ * f 2 := by rw [hρ]; field_simp; ring
  have h123 := Z.h123
  rw [J1 D] at h123
  have e3 : t 3 = T + ρ * f 3 := by
    refine mul_left_cancel₀ f2.ne' ?_
    linear_combination -h123 + f 3 * e2
  rcases hf.lt_or_eq with hlt | heq
  · rcases hρ0.lt_or_eq with h | h
    · refine tilt D hV Z hf (α := -1) (β := -2 / ρ) e2 e3 ?_ (fun h => absurd h hlt.ne) (Or.inl (by norm_num))
      have : ρ * (-2 / ρ) = -2 := by field_simp
      rw [this]; norm_num
    · refine tilt D hV Z hf (α := 1) (β := -(|C * t 5| + 1) / f 5) e2 e3 (by rw [← h]; norm_num)
        (fun h => absurd h hlt.ne) (Or.inr ?_)
      have : -(|C * t 5| + 1) / f 5 * f 5 = -(|C * t 5| + 1) := by field_simp
      rw [this]; linarith [le_abs_self (C * t 5)]
  have e23 : t 2 = t 3 := by rw [e2, e3, heq]
  have j5 := Z.nn 5
  rw [J1 D] at j5
  have j5' : 0 ≤ T + ρ * f 5 - t 5 := by
    refine nonneg_of_mul_nonneg_right ?_ f2
    have : f 2 * (T + ρ * f 5 - t 5) = (t 2 - T) * f 5 - f 2 * (t 5 - T) := by
      linear_combination -f 5 * e2
    rwa [this]
  have j53 := Z.h50 3 (by decide) (by decide)
  rw [J0 D] at j53
  by_cases hX : t 3 < t 5 ∨ C * t 5 * (t 3 - t 5) + f 5 * (f 3 - f 5) < 0
  · -- a tilt works
    have go : ∀ μ : ℝ, 0 < μ → ((t 3 - t 5) + μ * t 3 < 0 ∨
        C * ((t 3 - t 5) + μ * t 3) * t 5 + ((f 3 - f 5) + μ * f 3) * f 5 < 0) → Q := by
      intro μ hμ hc
      refine tilt D hV Z hf (α := (t 3 - t 5) + μ * t 3) (β := (f 3 - f 5) + μ * f 3) e2 e3 ?_ (fun _ => ?_) hc
      · have : (t 3 - t 5) + μ * t 3 - ρ * ((f 3 - f 5) + μ * f 3) = (T + ρ * f 5 - t 5) + μ * T := by
          rw [e3]; ring
        rw [this]; linarith [mul_pos hμ hT]
      · have : ((t 3 - t 5) + μ * t 3) * (f 5 - f 3) - ((f 3 - f 5) + μ * f 3) * (t 5 - t 3) =
            μ * (f 5 * t 3 - t 5 * f 3) := by ring
        rw [this]; exact mul_pos hμ j53
    rcases hX with h | h
    · obtain ⟨μ, h0, h1⟩ := small (sub_pos.2 h) (-t 3)
      exact go μ h0 (Or.inl (by linarith [h1 μ h0 le_rfl]))
    · obtain ⟨μ, h0, h1⟩ := small (neg_pos.2 h) (-(C * t 3 * t 5 + f 3 * f 5))
      exact go μ h0 (Or.inr (by linarith [h1 μ h0 le_rfl]))
  · push Not at hX
    obtain ⟨x1, x2⟩ := hX
    have Z' : ∀ v, J t f 1 3 v = J t f 1 2 v := fun v => by rw [J1 D, J1 D, e23, heq]
    have caps : ∀ v, v = 4 ∨ v = 6 → (0 < t v ∧ t v < t 3) ∧ 0 < f v ∧ f v < f 3 := by
      intro v hv
      have key : 0 < J t f 1 3 v ∧ 0 < J t f 3 0 v := by
        rcases hv with rfl | rfl
        · obtain ⟨a, b⟩ := cap_inside D (j := 2) (k := 4) (l := 3) (D.face _ (by decide))
            (D.face _ (by decide)) (D.face _ (by decide)) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) Z.h123 Z.nn hf
          refine ⟨by rwa [Z'], ?_⟩
          rw [J0 D] at b ⊢; rwa [← e23, ← heq]
        · exact cap_inside D (j := 3) (k := 6) (l := 2) (D.face _ (by decide))
            (D.face _ (by decide)) (D.face _ (by decide)) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by rw [Z']; simp only [J]; ring) (fun v => by rw [Z']; exact Z.nn v) heq.ge
      have fv : 0 < f v := by rcases hv with rfl | rfl <;> exact D.fpos _ (by decide) (by decide)
      obtain ⟨a, b⟩ := key
      rw [J1 D] at a
      rw [J0 D] at b
      have t3 : 0 < t 3 := hT.trans_le Z.t3
      have tv : 0 < t v := pos_of_mul_pos_right (a := f 3) (by linarith [mul_pos t3 fv]) f3.le
      have a' : t v < T + ρ * f v := by
        have : 0 < f 3 * (T + ρ * f v - t v) := by
          have : f 3 * (T + ρ * f v - t v) = (t 3 - T) * f v - f 3 * (t v - T) := by rw [e3]; ring
          rwa [this]
        linarith [pos_of_mul_pos_right this f3.le]
      have lf : f v < f 3 := by
        have : 0 < T * (f 3 - f v) := by
          have h1 := mul_lt_mul_of_pos_left a' f3
          rw [e3] at b
          linarith
        linarith [pos_of_mul_pos_right this hT.le]
      exact ⟨⟨tv, by rw [e3]; linarith [mul_le_mul_of_nonneg_left lf.le hρ0]⟩, fv, lf⟩
    obtain ⟨⟨t4, t4'⟩, f4, f4'⟩ := caps 4 (by simp)
    obtain ⟨⟨t6, t6'⟩, f6, f6'⟩ := caps 6 (by simp)
    have t3 : 0 < t 3 := t4.trans t4'
    rcases le_or_gt (f 5) (f 3) with h | h
    · -- look along the edge `01`
      have h' : 0 < (f 3 - f 5) + (t 3 - t 5) := by
        by_contra hc
        have a1 : f 3 = f 5 := by linarith only [x1, h, hc]
        have a2 : t 3 = t 5 := by linarith
        rw [a1, a2] at j53; linarith
      obtain ⟨η, h0, h1, h2, h3⟩ := small3 f5 (mul_pos hC t4) (mul_pos hC (sub_pos.2 t4')) (t 5) (-f 4)
        (-(f 3 - f 4))
      refine along D hV (p := 1) (q := -η) (κ := 1) (Or.inl rfl) e23 heq ?_ (by linarith) (by linarith)
      rintro v (rfl | rfl | rfl | rfl)
      · rw [D.t1, D.f1]
        exact ⟨by linarith [mul_pos h0 hT], by linarith [mul_nonneg h0.le (sub_nonneg.2 Z.t3)]⟩
      · refine ⟨by linarith, ?_⟩
        rcases h.lt_or_eq with h5 | h5
        · linarith [mul_nonneg h0.le (sub_nonneg.2 x1)]
        · linarith [mul_pos h0 (by linarith only [h', h5] : 0 < t 3 - t 5)]
      · exact ⟨by linarith [mul_pos h0 t4], by linarith [mul_pos h0 (sub_pos.2 t4')]⟩
      · exact ⟨by linarith [mul_pos h0 t6], by linarith [mul_pos h0 (sub_pos.2 t6')]⟩
    · -- look perpendicular to it
      have h5 : 0 < C * t 5 * (t 3 - t 5) := by linarith [mul_pos f5 (sub_pos.2 h)]
      have h6 : 0 < t 3 - t 5 := lt_of_le_of_ne (sub_nonneg.2 x1) fun h => by rw [← h] at h5; simp at h5
      have t5 : 0 < t 5 := pos_of_mul_pos_right (pos_of_mul_pos_left h5 h6.le) hC.le
      obtain ⟨η, h0, h1, h2, h3⟩ := small3 h6 f4 (sub_pos.2 f4') (f 3 - f 5) (-(C * t 4)) (-(C * (t 3 - t 4)))
      refine along D hV (p := -η) (q := 1) (κ := -1) (Or.inr rfl) e23 heq ?_ (by linarith) (by linarith)
      rintro v (rfl | rfl | rfl | rfl)
      · rw [D.t1, D.f1]
        exact ⟨by linarith, by linarith [mul_pos h0 f3, Z.t3]⟩
      · exact ⟨by linarith [mul_pos h0 f5], by linarith⟩
      · exact ⟨by linarith [mul_pos h0 f4], by linarith [mul_pos h0 (sub_pos.2 f4')]⟩
      · exact ⟨by linarith [mul_pos h0 f6], by linarith [mul_pos h0 (sub_pos.2 f6')]⟩

/-- Exchanging `2` with `3` and `4` with `6`. -/
def swap : Fin 7 → Fin 7 := ![0, 1, 3, 2, 6, 5, 4]

theorem Ray.swap (D : Data t f h C T) (Z : Ray t f T) : Ray (t ∘ swap) (f ∘ swap) T := by
  have f2 := D.fpos 2 (by decide) (by decide)
  have f3 := D.fpos 3 (by decide) (by decide)
  have h123 := Z.h123
  rw [J1 D] at h123
  have key : ∀ v, 0 ≤ J t f 1 3 v := by
    intro v
    refine nonneg_of_mul_nonneg_right ?_ f2
    have : f 2 * J t f 1 3 v = f 3 * J t f 1 2 v := by rw [J1 D, J1 D]; linear_combination -f v * h123
    rw [this]; exact mul_nonneg f3.le (Z.nn v)
  refine ⟨?_, fun v => key (HubTilt.swap v), Z.t3, Z.t2, fun v h0 h5 => Z.h50 (HubTilt.swap v) ?_ ?_⟩
  · show J t f 1 3 2 = 0
    rw [J1 D]; linarith
  · revert v; decide
  · revert v; decide

end HubTilt

end MinimalityExtra
