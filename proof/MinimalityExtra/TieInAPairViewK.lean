module

public import MinimalityExtra.TieInAPair
public import MinimalityExtra.SlidingSides
public import MinimalityExtra.FreeCorners
public import MinimalityExtra.TouchingChords
public import MinimalityExtra.ParallelFaces
public import MinimalityExtra.TwoShears

/-!
# A tie in a pair: the case `¬ Far`

The notation is that of `MinimalityExtra/TieInAPair.lean`. `I, J, K = P 0, P 1, P 2`, `X = J + u K`, `Y = b I + v K`, `Z = p I + q J`, `T` is the tip.

`tie_view_K`: if `a = 1 ≤ b`, `u ≤ 1`, `q ≤ 1`, `0 < A` and `v (p - 1) ≤ q (1 - u) (b - 1)`, the solid is locally Rupert. The view is `K`, and the
corners of the outline are `K`, `Y`, `Z` and a point of the edge from `J` to `X`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TiePair

open MinimalityExtra.SlidingSides (freeAt_of_outline)
open MinimalityExtra.TwoShears (eq_zero_of_inner)
open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry MinimalityExtra.SixVertices MinimalityExtra.ThreeLargeEntries

variable {N : Nums} {P : Fin 3 → ℝ³}

/-- The edge from `K` to `X` has no positive product with `K`. -/
theorem row_edge (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (G : N.Good) (ha : N.a = 1) (b1 : 1 ≤ N.b) (u1 : N.u ≤ 1) (near : ¬ Far N)
    (hL : ¬ IsLocallyRupert (univ.image (pt N P))) : ⟪P 2, vec P (edge N)⟫ ≤ 0 := by
  by_contra! h
  exact near (edge_heights (t := 1) hD G ha.ge b1 u1 hL one_pos (by linarith [G.v]) (.inl h))

/-- `Z` is lower than `X`, if `Y` is not higher than `Z` and than `K`. -/
theorem below_edge {b u v p q i j k : ℝ} (hb : 0 < b) (hq : 0 < q) (q1 : q ≤ 1) (hk : 0 < k) (hZ : b * (1 - q) < p)
    (low : p * (1 - v) + q * (1 - u) * b < b) (yk : b * i + v * k ≤ k) (yz : b * i + v * k ≤ p * i + q * j) : p * i + q * j < j + u * k := by
  by_contra! h
  have s : 0 < p - b * (1 - q) := by linarith
  have h1 := mul_le_mul_of_nonneg_left yz (sub_nonneg.2 q1)
  have h2 := mul_le_mul_of_nonneg_left h hq.le
  have h3 : (1 - q) * v * k + q * u * k ≤ (p - b * (1 - q)) * i := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hb.le
  have h5 := mul_le_mul_of_nonneg_left (show b * i ≤ (1 - v) * k by linarith) s.le
  have h6 := mul_lt_mul_of_pos_right low hk
  nlinarith

/-! ## Determinants in the coordinates -/

theorem inner_three (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem det_screen (a c : Fin 3 → ℝ) (l : ℝ) :
    det3 (vec P a) (vec P c) (l • P 2) = l * det3 (P 0) (P 1) (P 2) * (a 0 * c 1 - a 1 * c 0) := by
  simp [det3, vec]; ring

theorem det_turn (s x : Fin 3 → ℝ) (l : ℝ) :
    det3 (vec P s) (MinimalityExtra.cross (P 2) (vec P x)) (l • P 2) =
      l * (s 0 * ((⟪P 0, P 0⟫ * ⟪P 2, P 2⟫ - ⟪P 2, P 0⟫ ^ 2) * x 0 + (⟪P 0, P 1⟫ * ⟪P 2, P 2⟫ - ⟪P 2, P 0⟫ * ⟪P 2, P 1⟫) * x 1) +
        s 1 * ((⟪P 0, P 1⟫ * ⟪P 2, P 2⟫ - ⟪P 2, P 0⟫ * ⟪P 2, P 1⟫) * x 0 + (⟪P 1, P 1⟫ * ⟪P 2, P 2⟫ - ⟪P 2, P 1⟫ ^ 2) * x 1)) := by
  simp only [inner_three]
  simp [det3, vec, MinimalityExtra.cross]; ring

theorem turn_turn (k w x : ℝ³) : MinimalityExtra.cross (MinimalityExtra.cross k w) x = ⟪k, x⟫ • w - ⟪w, x⟫ • k := by
  ext i
  fin_cases i <;> simp [MinimalityExtra.cross, inner_three] <;> ring

theorem screen_pos (hD : det3 (P 0) (P 1) (P 2) ≠ 0) : 0 < ⟪P 0, P 0⟫ * ⟪P 2, P 2⟫ - ⟪P 2, P 0⟫ ^ 2 := by
  have K := self_pos hD
  have h := real_inner_self_pos.2 (vec_ne hD (r := ![⟪P 2, P 2⟫, 0, -⟪P 2, P 0⟫]) ⟨0, by simpa using K.ne'⟩)
  have e : ⟪vec P ![⟪P 2, P 2⟫, 0, -⟪P 2, P 0⟫], vec P ![⟪P 2, P 2⟫, 0, -⟪P 2, P 0⟫]⟫ =
      ⟪P 2, P 2⟫ * (⟪P 0, P 0⟫ * ⟪P 2, P 2⟫ - ⟪P 2, P 0⟫ ^ 2) := by
    rw [inner_vec, inner_vec', inner_vec', inner_vec']
    simp [real_inner_comm (P 2) (P 0)]; ring
  rw [e] at h
  exact pos_of_mul_pos_right h K.le

/-! ## The motion at the view `K`, if `q < 1` -/

theorem eventually_neg {s t : ℝ} (hs : 0 < s) : ∀ᶠ x : ℝ in atBot, s * x + t < 0 := by
  filter_upwards [eventually_lt_atBot (-t / s)] with x h
  rw [lt_div_iff₀ hs] at h
  linarith

/-- The velocities `(x', y')` at `K`, `Y`, `Z` and `P`. The screen metric is `E`, `F`, `H`, and `c`, `-d`, `e` are the heights of `K`, `Y`, `P`
above `Z`. -/
theorem numbers {b p q c d e E F : ℝ} (H : ℝ) (p0 : 0 < p) (q0 : 0 < q) (q1 : q < 1) (e0 : 0 < e) (ec : e < c) (d0 : 0 ≤ d)
    (ne : E * b * (c - e) - F * (c + d) ≠ 0) : ∃ w M ty tx ax : ℝ,
    (0 < tx + c * ax ∧ 0 < ty + c * M) ∧
    (0 < ty - d * M + w * (E * b) ∧ q * (tx - d * ax - w * (F * b)) + (b - p) * (ty - d * M + w * (E * b)) < 0) ∧
    (q * (tx - w * (F * p + H * q)) + (b - p) * (ty + w * (E * p + F * q)) < 0 ∧
      (1 - q) * (tx - w * (F * p + H * q)) + p * (ty + w * (E * p + F * q)) < 0) ∧
    (0 < tx + e * ax - w * H ∧ p * (ty + e * M + w * F) + (1 - q) * (tx + e * ax - w * H) < 0) := by
  obtain ⟨w, hw⟩ : ∃ w, w = E * b * (c - e) - F * (c + d) := ⟨_, rfl⟩
  have ce := sub_pos.2 ec
  have de : 0 < d + e := by linarith
  obtain ⟨M, m1, m2⟩ : ∃ M, w * F < M * (c - e) ∧ M * (d + e) < w * (E * b - F) := by
    have h : w * F / (c - e) < w * (E * b - F) / (d + e) := by
      rw [div_lt_div_iff₀ ce de]
      have e' : w * (E * b - F) * (c - e) - w * F * (d + e) = w ^ 2 := by rw [hw]; ring
      have : 0 < w ^ 2 := pow_two_pos_of_ne_zero (hw ▸ ne)
      linarith
    obtain ⟨M, h1, h2⟩ := exists_between h
    exact ⟨M, (div_lt_iff₀ ce).1 h1, (lt_div_iff₀ de).1 h2⟩
  obtain ⟨ty, t1, t2⟩ : ∃ ty, max (-c * M) (d * M - w * (E * b)) < ty ∧ ty < -e * M - w * F :=
    exists_between (max_lt (by linarith) (by linarith))
  obtain ⟨t1, t3⟩ := max_lt_iff.1 t1
  have yP : ty + e * M + w * F < 0 := by linarith
  obtain ⟨η, hη⟩ : ∃ η, η = -(p * (ty + e * M + w * F)) / 2 := ⟨_, rfl⟩
  have ce' : 0 < c / e - 1 := sub_pos.2 ((one_lt_div e0).2 ec)
  have ev1 := eventually_neg (t := -(c * (η + w * H) / e)) ce'
  have ev2 := eventually_neg (t := -(q * (d * (η + w * H) / e + w * (F * b))) + (b - p) * (ty - d * M + w * (E * b)))
    (show 0 < q * (1 + d / e) by positivity)
  have ev3 := eventually_neg (t := -(q * (w * (F * p + H * q))) + (b - p) * (ty + w * (E * p + F * q))) q0
  have ev4 := eventually_neg (t := -((1 - q) * (w * (F * p + H * q))) + p * (ty + w * (E * p + F * q))) (sub_pos.2 q1)
  obtain ⟨tx, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((ev1.and ev2).and ev3).and ev4).exists
  obtain ⟨ax, hax⟩ : ∃ ax, ax = (η + w * H - tx) / e := ⟨_, rfl⟩
  have eP : tx + e * ax - w * H = η := by rw [hax]; field_simp; ring
  have eK : tx + c * ax = -((c / e - 1) * tx + -(c * (η + w * H) / e)) := by rw [hax]; field_simp; ring
  have eY : q * (tx - d * ax - w * (F * b)) = q * (1 + d / e) * tx - q * (d * (η + w * H) / e + w * (F * b)) := by
    rw [hax]; field_simp; ring
  have η0 : 0 < η := by rw [hη]; have := mul_neg_of_pos_of_neg p0 yP; linarith
  refine ⟨w, M, ty, tx, ax, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
  rw [eP]
  have := mul_neg_of_pos_of_neg (mul_pos p0 (show 0 < 1 + q by linarith)) yP
  rw [hη]; linarith

/-- The quadrilateral `(0, 0)`, `(b, 0)`, `(p, q)`, `(0, 1)` is convex. -/
theorem strict {b p q : ℝ} (v t : ℝ) (b0 : 0 < b) (p0 : 0 < p) (q0 : 0 < q) (hZ : b * (1 - q) < p) (m l : Fin 4) (n1 : l ≠ m) (n2 : l ≠ m + 1) :
    let x : Fin 4 → Fin 3 → ℝ := ![![0, 0, 1], ![b, 0, v], ![p, q, 0], ![0, 1, t]]
    0 < (x (m + 1) 0 - x m 0) * (x l 1 - x m 1) - (x (m + 1) 1 - x m 1) * (x l 0 - x m 0) := by
  intro x
  have pq := mul_pos p0 q0
  have bq := mul_pos b0 q0
  fin_cases m <;> fin_cases l <;> first
    | exact absurd rfl n1
    | exact absurd rfl n2
    | (simp [x]; nlinarith)

/-- The velocities of `numbers` move both ends of every side of this quadrilateral inward. -/
theorem velocities {b p q c d e E F H M ax tx ty w z : ℝ} {h : Fin 4 → ℝ} {x : Fin 4 → Fin 3 → ℝ} (v t : ℝ)
    (h0 : h 0 = z + c) (h1 : h 1 = z - d) (h2 : h 2 = z) (h3 : h 3 = z + e) (hx : x = ![![0, 0, 1], ![b, 0, v], ![p, q, 0], ![0, 1, t]])
    (b0 : 0 < b) (k1 : 0 < tx + c * ax) (k2 : 0 < ty + c * M) (y1 : 0 < ty - d * M + w * (E * b))
    (y2 : q * (tx - d * ax - w * (F * b)) + (b - p) * (ty - d * M + w * (E * b)) < 0)
    (z1 : q * (tx - w * (F * p + H * q)) + (b - p) * (ty + w * (E * p + F * q)) < 0)
    (z2 : (1 - q) * (tx - w * (F * p + H * q)) + p * (ty + w * (E * p + F * q)) < 0)
    (p1 : 0 < tx + e * ax - w * H) (p2 : p * (ty + e * M + w * F) + (1 - q) * (tx + e * ax - w * H) < 0) (m : Fin 4) :
    let f : Fin 4 → Fin 4 → ℝ := fun n l => (x (n + 1) 0 - x n 0) * (ty + (h l - z) * M + w * (E * x l 0 + F * x l 1)) -
      (x (n + 1) 1 - x n 1) * (tx + (h l - z) * ax - w * (F * x l 0 + H * x l 1))
    0 < f m m ∧ 0 < f m (m + 1) := by
  intro f
  subst hx
  have e1 : z - d - z = -d := by ring
  fin_cases m <;> constructor <;> simp [f, h0, h1, h2, h3, e1] <;> nlinarith [mul_pos b0 k2, mul_pos b0 y1]

/-- **The view `K`, if `q < 1`.** -/
theorem view_motion (hD : det3 (P 0) (P 1) (P 2) ≠ 0) {b p q t c d e : ℝ} (b0 : 0 < b) (p0 : 0 < p) (q0 : 0 < q) (q1 : q < 1)
    (hZ : b * (1 - q) < p) {v z : ℝ} (e0 : 0 < e) (ec : e < c) (d0 : 0 ≤ d)
    (ne : (⟪P 0, P 0⟫ * ⟪P 2, P 2⟫ - ⟪P 2, P 0⟫ ^ 2) * b * (c - e) - (⟪P 0, P 1⟫ * ⟪P 2, P 2⟫ - ⟪P 2, P 0⟫ * ⟪P 2, P 1⟫) * (c + d) ≠ 0)
    (hK : ⟪P 2, P 2⟫ = z + c) (hY : ⟪P 2, vec P ![b, 0, v]⟫ = z - d) (hz : ⟪P 2, vec P ![p, q, 0]⟫ = z) (hP : ⟪P 2, vec P ![0, 1, t]⟫ = z + e) :
    FreeAt (univ.image ![vec P ![0, 0, 1], vec P ![b, 0, v], vec P ![p, q, 0], vec P ![0, 1, t]]) (det3 (P 0) (P 1) (P 2) • P 2) := by
  obtain ⟨E, hE⟩ : ∃ E, E = ⟪P 0, P 0⟫ * ⟪P 2, P 2⟫ - ⟪P 2, P 0⟫ ^ 2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = ⟪P 0, P 1⟫ * ⟪P 2, P 2⟫ - ⟪P 2, P 0⟫ * ⟪P 2, P 1⟫ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ⟪P 1, P 1⟫ * ⟪P 2, P 2⟫ - ⟪P 2, P 1⟫ ^ 2 := ⟨_, rfl⟩
  rw [← hE, ← hF] at ne
  obtain ⟨w, M, ty, tx, ax, ⟨k1, k2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩, p1, p2⟩ := numbers H p0 q0 q1 e0 ec d0 ne
  obtain ⟨D, hD'⟩ : ∃ D, D = det3 (P 0) (P 1) (P 2) := ⟨_, rfl⟩
  have D0 : D ≠ 0 := hD' ▸ hD
  have DD : 0 < D * D := mul_self_pos.2 D0
  rw [← hD']
  obtain ⟨V, hV⟩ : ∃ V, V = vec P ![ax, M, 0] := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → Fin 3 → ℝ, x = ![![0, 0, 1], ![b, 0, v], ![p, q, 0], ![0, 1, t]] := ⟨_, rfl⟩
  have hr : ![vec P ![0, 0, 1], vec P ![b, 0, v], vec P ![p, q, 0], vec P ![0, 1, t]] = fun m => vec P (x m) := by
    funext m; subst hx; fin_cases m <;> rfl
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = MinimalityExtra.cross (P 2) V + (D * w) • P 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = vec P ![tx, ty, 0] - z • V := ⟨_, rfl⟩
  have side : ∀ a c l : Fin 4, det3 (vec P (x c) - vec P (x a)) (MinimalityExtra.cross Ω (vec P (x l)) + T) (D • P 2) =
      D * D * ((x c 0 - x a 0) * (ty + (⟪P 2, vec P (x l)⟫ - z) * M + w * (E * x l 0 + F * x l 1)) -
        (x c 1 - x a 1) * (tx + (⟪P 2, vec P (x l)⟫ - z) * ax - w * (F * x l 0 + H * x l 1))) := by
    intro a c l
    have s : vec P (x c) - vec P (x a) = vec P (x c - x a) := by simp only [vec, Pi.sub_apply]; module
    have t' : MinimalityExtra.cross Ω (vec P (x l)) + T =
        vec P ![tx + (⟪P 2, vec P (x l)⟫ - z) * ax, ty + (⟪P 2, vec P (x l)⟫ - z) * M, -⟪V, vec P (x l)⟫] + (D * w) • MinimalityExtra.cross (P 2) (vec P (x l)) := by
      have k : MinimalityExtra.cross (MinimalityExtra.cross (P 2) V + (D * w) • P 2) (vec P (x l)) =
          MinimalityExtra.cross (MinimalityExtra.cross (P 2) V) (vec P (x l)) + (D * w) • MinimalityExtra.cross (P 2) (vec P (x l)) := by
        ext i; fin_cases i <;> simp [MinimalityExtra.cross] <;> ring
      rw [hΩ, hT, k, turn_turn]
      generalize ⟪P 2, vec P (x l)⟫ = h
      generalize ⟪V, vec P (x l)⟫ = g
      subst hV
      simp [vec]; module
    have add : ∀ f g h k : ℝ³, ∀ r : ℝ, det3 f (g + r • h) k = det3 f g k + r * det3 f h k := fun f g h k r => by
      simp [det3]; ring
    rw [s, t', add, det_screen, det_turn, ← hD', ← hE, ← hF, ← hH]
    simp; ring
  rw [hr]
  have hk : ⟪P 2, vec P (x 0)⟫ = z + c := by rw [← hK, hx]; simp [vec]
  have hy : ⟪P 2, vec P (x 1)⟫ = z - d := by rw [hx]; exact hY
  have hz' : ⟪P 2, vec P (x 2)⟫ = z := by rw [hx]; exact hz
  have hp : ⟪P 2, vec P (x 3)⟫ = z + e := by rw [hx]; exact hP
  refine freeAt_of_outline (k := 4) (r := fun m => vec P (x m)) (ω := Ω) (τ := T)
    (fun m => mem_image_of_mem _ (mem_univ (α := Fin 4) m)) (fun m y hy1 n1 n2 => ?_) (i := (0 : Fin 4)) (j := (3 : Fin 4)) ?_ (fun m => ?_)
  · obtain ⟨l, -, rfl⟩ := mem_image.1 hy1
    have e : ∀ a c d : Fin 3 → ℝ, det3 (vec P c - vec P a) (vec P d - vec P a) (D • P 2) =
        D * D * ((c 0 - a 0) * (d 1 - a 1) - (c 1 - a 1) * (d 0 - a 0)) := fun a c d => by
      have s : ∀ f g : Fin 3 → ℝ, vec P f - vec P g = vec P (f - g) := fun f g => by simp only [vec, Pi.sub_apply]; module
      rw [s, s, det_screen, ← hD']; simp
    change Fin 4 at m l
    change 0 < det3 (vec P (x (m + 1)) - vec P (x m)) (vec P (x l) - vec P (x m)) (D • P 2)
    rw [e]
    exact mul_pos DD (by subst hx; exact strict v t b0 p0 q0 hZ m l (fun h => n1 (h ▸ rfl)) (fun h => n2 (h ▸ rfl)))
  · have s : ∀ f g : Fin 3 → ℝ, vec P f - vec P g = vec P (f - g) := fun f g => by simp only [vec, Pi.sub_apply]; module
    change det3 (vec P (x 1) - vec P (x 0)) (vec P (x 0) - vec P (x 3)) (D • P 2) ≠ 0
    rw [s, s, det_screen, ← hD']
    subst hx
    simp [D0, b0.ne']
  · change Fin 4 at m
    change 0 < det3 (vec P (x (m + 1)) - vec P (x m)) (MinimalityExtra.cross Ω (vec P (x m)) + T) (D • P 2) ∧
      0 < det3 (vec P (x (m + 1)) - vec P (x m)) (MinimalityExtra.cross Ω (vec P (x (m + 1))) + T) (D • P 2)
    rw [side, side]
    have key := velocities (h := fun l => ⟪P 2, vec P (x l)⟫) v t hk hy hz' hp hx b0 k1 k2 y1 y2 z1 z2 p1 p2 m
    exact ⟨mul_pos DD key.1, mul_pos DD key.2⟩

/-- A point inside a triangle is not farthest in any direction. -/
theorem inside {c d α β : ℝ} (c0 : 0 < c) (d0 : 0 < d) (s : c + d < 1) (a : α ≤ c * α + d * β) (b : β ≤ c * α + d * β) (z : 0 ≤ c * α + d * β) :
    α = 0 ∧ β = 0 := by
  have x1 := mul_le_mul_of_nonneg_left a c0.le
  have x2 := mul_le_mul_of_nonneg_left b d0.le
  have t0 : c * α + d * β = 0 := le_antisymm (by
    by_contra! h
    nlinarith [mul_pos (sub_pos.2 s) h]) z
  rw [t0] at a b
  have a' : α = 0 := by
    refine a.antisymm ?_
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg c0 h, mul_nonpos_of_nonneg_of_nonpos d0.le b]
  rw [a', mul_zero, zero_add] at t0
  exact ⟨a', (mul_eq_zero.1 t0).resolve_left d0.ne'⟩

/-! ## The theorem on touching chords, if `q = 1` -/

theorem view_chords (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (G : N.Good) (ha : N.a = 1) (b1 : 1 ≤ N.b) (q1 : N.q = 1) (A0 : 0 < N.A)
    (yk : ⟪pt N P 4, P 2⟫ < ⟪P 2, P 2⟫) (yz : ⟪pt N P 4, P 2⟫ ≤ ⟪pt N P 5, P 2⟫) (zk : ⟪pt N P 5, P 2⟫ < ⟪P 2, P 2⟫) :
    IsLocallyRupert (univ.image (pt N P)) := by
  have low := G.low
  rw [ha] at low
  rw [q1] at low
  rw [Nums.A, q1, sub_self, mul_zero, sub_zero] at A0
  obtain ⟨k, hk⟩ : ∃ k, k = ⟪P 2, P 2⟫ := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = ⟪P 2, P 0⟫ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = ⟪P 2, P 1⟫ := ⟨_, rfl⟩
  have K0 : 0 < k := hk ▸ self_pos hD
  have c0 : ∀ x y : ℝ³, ⟪x, y⟫ = ⟪y, x⟫ := fun x y => real_inner_comm y x
  have y4 : ⟪P 2, pt N P 4⟫ = N.b * i + N.v * k := by rw [c0, pt4, c0 (P 0), ← hi, ← hk]
  have y5 : ⟪P 2, pt N P 5⟫ = N.p * i + j := by rw [c0, pt5, q1, one_mul, c0 (P 0), c0 (P 1), ← hi, ← hj]
  rw [c0, y4, ← hk] at yk
  rw [c0, y4, c0 (pt N P 5), y5] at yz
  rw [c0, y5, ← hk] at zk
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = N.p * (1 - N.v) / N.b := ⟨_, rfl⟩
  have τb : τ * N.b = N.p * (1 - N.v) := by rw [hτ, div_mul_cancel₀ _ G.b.ne']
  have τ0 : 0 < τ := hτ ▸ div_pos A0 G.b
  have τu : τ < N.u := by
    rw [hτ, div_lt_iff₀ G.b]; nlinarith
  have zP : N.p * i + j < j + τ * k := by
    refine lt_of_mul_lt_mul_left (a := N.b) ?_ G.b.le
    have e : N.b * (j + τ * k) - N.b * (N.p * i + j) = N.p * (k - (N.b * i + N.v * k)) := by linear_combination k * τb
    have := mul_pos G.p (sub_pos.2 yk)
    linarith
  obtain ⟨t, t1, t2⟩ := exists_between (show N.p * i + j < min (j + τ * k) k from lt_min zP zk)
  obtain ⟨n, hn⟩ : ∃ n, n = MinimalityExtra.cross (P 2) (P 0) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = MinimalityExtra.cross (P 2) n := ⟨_, rfl⟩
  have nK : ⟪n, P 2⟫ = 0 := by rw [hn]; simp [MinimalityExtra.cross, inner_three]; ring
  have nI : ⟪n, P 0⟫ = 0 := by rw [hn]; simp [MinimalityExtra.cross, inner_three]; ring
  have nJ : ⟪n, P 1⟫ = det3 (P 0) (P 1) (P 2) := by
    rw [hn]; simp [det3, MinimalityExtra.cross, inner_three]; ring
  have N0 : 0 < ⟪n, n⟫ := real_inner_self_pos.2 fun h => hD (by rw [← nJ, h, inner_zero_left])
  have dK : MinimalityExtra.cross n l = ⟪n, n⟫ • P 2 := by
    have e : MinimalityExtra.cross n l = ⟪n, n⟫ • P 2 - ⟪n, P 2⟫ • n := by
      rw [hl]; ext m; fin_cases m <;> simp only [inner_three] <;> simp [MinimalityExtra.cross] <;> ring
    rw [e, nK, zero_smul, sub_zero]
  have depth : ∀ x : ℝ³, ⟪MinimalityExtra.cross n l, x⟫ = ⟪n, n⟫ * ⟪P 2, x⟫ := fun x => by rw [dK, real_inner_smul_left]
  have side : ∀ x : ℝ³, ⟪l, x⟫ = i * ⟪P 2, x⟫ - k * ⟪P 0, x⟫ := fun x => by
    have e : l = i • P 2 - k • P 0 := by
      rw [hl, hn, hi, hk]; ext m; fin_cases m <;> simp only [inner_three] <;> simp [MinimalityExtra.cross] <;> ring
    rw [e, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  obtain ⟨E, hE⟩ : ∃ E, E = ⟪P 0, P 0⟫ * k - i ^ 2 := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE, hi, hk]; exact screen_pos hD
  obtain ⟨f, hf⟩ : ∃ f, f = ⟪P 0, P 1⟫ * k - i * j := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = vec P ![0, 1, τ] := ⟨_, rfl⟩
  have e0 : pt N P 0 = P 0 := by simp [pt, vec, Nums.e]
  have e1 : pt N P 1 = P 1 := by simp [pt, vec, Nums.e]
  have e2 : pt N P 2 = P 2 := by simp [pt, vec, Nums.e]
  have e3 : pt N P 3 = P 1 + N.u • P 2 := by simp [pt, vec, Nums.e, ha]
  have e4 : pt N P 4 = N.b • P 0 + N.v • P 2 := by simp [pt, vec, Nums.e]
  have e5 : pt N P 5 = N.p • P 0 + P 1 := by simp [pt, vec, Nums.e, q1]
  have eX : X = P 1 + τ • P 2 := by simp [hX, vec]
  have l0 : ⟪l, P 0⟫ = -E := by rw [side, ← hi, hE]; ring
  have l1 : ⟪l, P 1⟫ = -f := by rw [side, ← hj, hf]; ring
  have l2 : ⟪l, P 2⟫ = 0 := by rw [side, ← hk, c0 (P 0) (P 2), ← hi]; ring
  have l3 : ⟪l, pt N P 3⟫ = -f := by rw [e3, inner_add_right, real_inner_smul_right, l1, l2]; ring
  have l4 : ⟪l, pt N P 4⟫ = -(N.b * E) := by rw [e4, inner_add_right, real_inner_smul_right, real_inner_smul_right, l0, l2]; ring
  have l5 : ⟪l, pt N P 5⟫ = -(N.p * E) - f := by rw [e5, inner_add_right, real_inner_smul_right, l0, l1]; ring
  have lX : ⟪l, X⟫ = -f := by rw [eX, inner_add_right, real_inner_smul_right, l1, l2]; ring
  obtain ⟨m, hm⟩ : ∃ m, m = (N.b * ⟪P 0, P 0⟫ + (N.v - 1) * i) • P 2 - (N.b * i + (N.v - 1) * k) • P 0 := ⟨_, rfl⟩
  have mx : ∀ x : ℝ³, ⟪m, x⟫ = (N.b * ⟪P 0, P 0⟫ + (N.v - 1) * i) * ⟪P 2, x⟫ - (N.b * i + (N.v - 1) * k) * ⟪P 0, x⟫ := fun x => by
    rw [hm, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have mK : ⟪m, P 2⟫ = N.b * E := by rw [mx, ← hk, c0 (P 0) (P 2), ← hi, hE]; ring
  have mI : ⟪m, P 0⟫ = (1 - N.v) * E := by rw [mx, ← hi, hE]; ring
  have mn : ⟪m, n⟫ = 0 := by rw [c0, hm, inner_sub_right, real_inner_smul_right, real_inner_smul_right, nK, nI]; ring
  have mY : ⟪m, pt N P 4⟫ = N.b * E := by
    rw [e4, inner_add_right, real_inner_smul_right, real_inner_smul_right, mI, mK]; ring
  have mZ : ⟪m, pt N P 5⟫ = ⟪m, X⟫ := by
    rw [e5, eX, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, mI, mK]; linear_combination -E * τb
  have mne : ⟪m, pt N P 0⟫ ≠ N.b * E := by
    rw [e0, mI]; exact fun h => by have := mul_right_cancel₀ E0.ne' h; linarith [G.v]
  obtain ⟨F', hF⟩ : ∃ F : Finset ℝ³, F = {pt N P 1, pt N P 3, pt N P 5} := ⟨_, rfl⟩
  obtain ⟨G', hG⟩ : ∃ G : Finset ℝ³, G = {pt N P 0, pt N P 2, pt N P 4} := ⟨_, rfl⟩
  have V : univ.image (pt N P) = F' ∪ G' ∪ {pt N P 6} := by
    have u : (univ : Finset (Fin 7)) = {1, 3, 5, 0, 2, 4, 6} := by decide
    rw [u, hF, hG]
    simp only [image_insert, image_singleton, insert_union, singleton_union]
  rw [V]
  have Fn : ∀ x ∈ F', ⟪n, x⟫ = det3 (P 0) (P 1) (P 2) := fun x hx => by
    rw [hF] at hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [e1, nJ]
    · rw [e3, inner_add_right, real_inner_smul_right, nJ, nK, mul_zero, add_zero]
    · rw [e5, inner_add_right, real_inner_smul_right, nJ, nI, mul_zero, zero_add]
  have Gn : ∀ x ∈ G', ⟪n, x⟫ = 0 := fun x hx => by
    rw [hG] at hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [e0, nI]
    · rw [e2, nK]
    · rw [e4, inner_add_right, real_inner_smul_right, real_inner_smul_right, nI, nK]; ring
  have Xh : X ∈ convexHull ℝ (F' : Set ℝ³) := by
    have r : 0 ≤ τ / N.u ∧ τ / N.u ≤ 1 := ⟨(div_pos τ0 G.u).le, (div_le_one G.u).2 τu.le⟩
    have h1 : pt N P 1 ∈ convexHull ℝ (F' : Set ℝ³) := subset_convexHull ℝ _ (by simp [hF])
    have h3 : pt N P 3 ∈ convexHull ℝ (F' : Set ℝ³) := subset_convexHull ℝ _ (by simp [hF])
    have s := (convex_convexHull ℝ (F' : Set ℝ³)) h1 h3 (sub_nonneg.2 r.2) r.1 (sub_add_cancel 1 _)
    have e : (1 - τ / N.u) • pt N P 1 + (τ / N.u) • pt N P 3 = X := by
      rw [e1, e3, eX, smul_add, smul_smul, div_mul_cancel₀ _ G.u.ne']; module
    rwa [e] at s
  have h5 : pt N P 5 ∈ convexHull ℝ (F' : Set ℝ³) := subset_convexHull ℝ _ (by simp [hF])
  have h2 : pt N P 2 ∈ convexHull ℝ (G' : Set ℝ³) := subset_convexHull ℝ _ (by simp [hG])
  have h4 : pt N P 4 ∈ convexHull ℝ (G' : Set ℝ³) := subset_convexHull ℝ _ (by simp [hG])
  have pE := mul_pos G.p E0
  have bE := mul_pos G.b E0
  have bE' := le_mul_of_one_le_left E0.le b1
  have dX : ⟪P 2, X⟫ = j + τ * k := by rw [eX, inner_add_right, real_inner_smul_right, ← hj, ← hk]
  have t3 := lt_of_lt_of_le t2 (min_le_left _ _)
  have t4 := lt_of_lt_of_le t2 (min_le_right _ _)
  have chords : ∀ (m' : ℝ³) (c : ℝ), ⟪m', n⟫ = 0 → c ≤ ⟪m', X⟫ → c ≤ ⟪m', pt N P 5⟫ → ⟪m', pt N P 2⟫ ≤ c → ⟪m', pt N P 4⟫ ≤ c →
      ⟪m', pt N P 0⟫ ≠ c → IsLocallyRupert (F' ∪ G' ∪ {pt N P 6}) := by
    intro m' c a1 a2 a3 a4 a5 a6
    refine touchingChordsWithHiddenVerticesIsLocallyRupert F' G' {pt N P 6} n l m' X (pt N P 5) (pt N P 2) (pt N P 4)
      (det3 (P 0) (P 1) (P 2)) 0 c (⟪n, n⟫ * t) hD Fn Gn ?_ ?_ ?_ Xh h5 h2 h4 (fun x hx => ?_) (fun x hx => ?_) ?_ ?_ ?_ ?_ a1 a2 a3 a4 a5
      ⟨pt N P 0, by simp [hG], a6⟩ fun v hv m'' m0 md => ?_
    · rw [hl]; simp [MinimalityExtra.cross, inner_three]; ring
    · rw [l5, lX]; linarith
    · rw [l4, e2, l2]; linarith
    · rw [hF] at hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [l5, e1, l1, lX]; exact ⟨by linarith, le_rfl⟩
      · rw [l5, l3, lX]; exact ⟨by linarith, le_rfl⟩
      · rw [l5, lX]; exact ⟨le_rfl, by linarith⟩
    · rw [hG] at hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [l4, e0, l0, e2, l2]; exact ⟨by linarith, by linarith⟩
      · rw [l4, e2, l2]; exact ⟨by linarith, le_rfl⟩
      · rw [l4, e2, l2]; exact ⟨le_rfl, by linarith⟩
    · rw [depth, dX]; exact mul_lt_mul_of_pos_left t3 N0
    · rw [depth, e2, ← hk]; exact mul_lt_mul_of_pos_left t4 N0
    · rw [depth, y5]; exact mul_lt_mul_of_pos_left t1 N0
    · rw [depth, y4]; exact mul_lt_mul_of_pos_left (yz.trans_lt t1) N0
    · rw [mem_singleton] at hv
      subst hv
      have m2 : ⟪m'', P 2⟫ = 0 := by
        rw [dK, real_inner_smul_right] at md
        exact (mul_eq_zero.1 md).resolve_left N0.ne'
      have T : ⟪m'', pt N P 6⟫ = N.c₁ * ⟪m'', P 0⟫ + N.c₂ * ⟪m'', P 1⟫ := by
        rw [c0, pt6, c0 (P 0), c0 (P 1), c0 (P 2), m2, mul_zero, add_zero]
      by_contra! h
      have a := h (pt N P 0) (by simp [hG])
      have b := h (pt N P 1) (by simp [hF])
      have z := h (pt N P 2) (by simp [hG])
      rw [e0] at a
      rw [e1] at b
      rw [e2, m2] at z
      rw [T] at a b z
      obtain ⟨a', b'⟩ := inside G.c₁ G.c₂ (by linarith [G.sum, G.c₃]) a b z
      exact m0 (eq_zero_of_inner hD a' b' m2)
  rcases le_total (N.b * E) ⟪m, X⟫ with h | h
  · exact chords m (N.b * E) mn h (mZ ▸ h) (e2 ▸ mK.le) mY.le mne
  · refine chords (-m) (-(N.b * E)) (by rw [inner_neg_left, mn, neg_zero]) ?_ ?_ ?_ ?_ ?_ <;> simp only [inner_neg_left]
    · exact neg_le_neg h
    · exact neg_le_neg (mZ ▸ h)
    · rw [e2, mK]
    · rw [mY]
    · exact fun h => mne (neg_inj.1 h)

/-- **A tie in a pair, the case `¬ Far`.** -/
theorem tie_view_K (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (G : N.Good) (ha : N.a = 1) (b1 : 1 ≤ N.b) (u1 : N.u ≤ 1) (q1 : N.q ≤ 1)
    (hZ : N.b * (1 - N.q) < N.p) (A0 : 0 < N.A) (near : ¬ Far N) : IsLocallyRupert (univ.image (pt N P)) := by
  by_contra hL
  obtain ⟨-, d⟩ | ⟨A1, -⟩ := front hD G ha b1 hZ hL
  swap
  · exact lt_asymm A0 A1
  obtain ⟨yk, jk, yz, jz⟩ := d
  have row := row_edge hD G ha b1 u1 near hL
  obtain ⟨k, hk⟩ : ∃ k, k = ⟪P 2, P 2⟫ := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = ⟪P 2, P 0⟫ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = ⟪P 2, P 1⟫ := ⟨_, rfl⟩
  have K0 : 0 < k := hk ▸ self_pos hD
  have c0 : ∀ x y : ℝ³, ⟪x, y⟫ = ⟪y, x⟫ := fun x y => real_inner_comm y x
  have y4 : ⟪pt N P 4, P 2⟫ = N.b * i + N.v * k := by rw [pt4, c0 (P 0), ← hi, ← hk]
  have y5 : ⟪pt N P 5, P 2⟫ = N.p * i + N.q * j := by rw [pt5, c0 (P 0), c0 (P 1), ← hi, ← hj]
  have y1 : ⟪pt N P 1, P 2⟫ = j := by rw [pt1, c0 (P 1), ← hj]
  have y2 : ⟪pt N P 2, P 2⟫ = k := by rw [pt2, ← hk]
  have k2 : ‖P 2‖ ^ 2 = k := by rw [hk, real_inner_self_eq_norm_sq]
  have s1 : j + N.u * k ≤ k := by
    rw [inner_vec'] at row
    simp [edge, ha, ← hj, k2] at row
    linarith
  have zs : N.p * i + N.q * j < j + N.u * k := by
    have low := G.low
    rw [ha] at low
    refine below_edge (v := N.v) G.b G.q q1 K0 hZ (by linarith) ?_ ?_
    · rw [← y4, ← y2]; exact yk
    · rw [← y4, ← y5]; exact yz
  have zk := zs.trans_le s1
  rcases q1.lt_or_eq with q1 | q1
  swap
  · refine hL (view_chords hD G ha b1 q1 A0 (lt_of_le_of_lt yz ?_) yz ?_) <;> rwa [y5, ← hk]
  obtain ⟨y, hy⟩ : ∃ y, y = N.b * i + N.v * k := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = N.p * i + N.q * j := ⟨_, rfl⟩
  rw [y4, y2, ← hy] at yk
  rw [y4, y5, ← hy, ← hz] at yz
  rw [y1, y5, ← hz] at jz
  rw [← hz] at zk zs
  obtain ⟨E, hE⟩ : ∃ E, E = ⟪P 0, P 0⟫ * ⟪P 2, P 2⟫ - ⟪P 2, P 0⟫ ^ 2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = ⟪P 0, P 1⟫ * ⟪P 2, P 2⟫ - ⟪P 2, P 0⟫ * ⟪P 2, P 1⟫ := ⟨_, rfl⟩
  have E0 : 0 < E := hE ▸ screen_pos hD
  have m0 : 0 < min (j + N.u * k - z) (k - z) := lt_min (sub_pos.2 zs) (sub_pos.2 zk)
  obtain ⟨e, e0, e1, e2⟩ := exists_ne (lo := 0) (hi := min (j + N.u * k - z) (k - z) / 2) (m := E * N.b)
    (n := E * N.b * (k - z) - F * (k - z + (z - y))) (half_pos m0) (mul_pos E0 G.b)
  have es : e < j + N.u * k - z := lt_of_le_of_lt e1 (lt_of_lt_of_le (half_lt_self m0) (min_le_left _ _))
  have ec : e < k - z := lt_of_le_of_lt e1 (lt_of_lt_of_le (half_lt_self m0) (min_le_right _ _))
  obtain ⟨t, ht⟩ : ∃ t, t = (z + e - j) / k := ⟨_, rfl⟩
  have tk : t * k = z + e - j := by rw [ht, div_mul_cancel₀ _ K0.ne']
  have t0 : 0 ≤ t := ht ▸ div_nonneg (by linarith) K0.le
  have tu : t ≤ N.u := by
    rw [ht, div_le_iff₀ K0]; linarith
  have free := view_motion hD (b := N.b) (p := N.p) (q := N.q) (t := t) (c := k - z) (d := z - y) (e := e) (v := N.v) (z := z)
    G.b G.p G.q q1 hZ e0 ec (sub_nonneg.2 yz) (by
      rw [← hE, ← hF]
      exact fun h => e2 (by linear_combination -h))
    (by rw [← hk]; ring)
    (by rw [inner_vec']; simp [← hi, k2, hy])
    (by rw [inner_vec']; simp [← hi, ← hj, hz])
    (by rw [inner_vec']; simp [← hj, k2]; linarith)
  obtain ⟨X, hX⟩ : ∃ X : Fin 4 → ℝ³, X = ![vec P ![0, 0, 1], vec P ![N.b, 0, N.v], vec P ![N.p, N.q, 0], vec P ![0, 1, t]] := ⟨_, rfl⟩
  rw [← hX] at free
  have D0 : det3 (P 0) (P 1) (P 2) ≠ 0 := hD
  have hull : ∀ (v : ℝ³) (s α β γ δ : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ γ → 0 ≤ δ → α + β + γ + δ = 1 →
      v + s • P 2 = α • X 0 + β • X 1 + γ • X 2 + δ • X 3 →
      ∃ r : ℝ, v + r • (det3 (P 0) (P 1) (P 2) • P 2) ∈ convexHull ℝ ((univ.image X : Finset ℝ³) : Set ℝ³) := by
    intro v s α β γ δ a b c d sum eq
    refine ⟨s / det3 (P 0) (P 1) (P 2), ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ D0, eq]
    have w := (convex_convexHull ℝ ((univ.image X : Finset ℝ³) : Set ℝ³)).sum_mem (t := univ) (w := ![α, β, γ, δ]) (z := X)
      (fun m _ => by fin_cases m <;> assumption) (by simpa [Fin.sum_univ_four] using sum)
      (fun m _ => subset_convexHull ℝ _ (mem_image_of_mem X (mem_univ m)))
    simpa [Fin.sum_univ_four] using w
  have pK : pt N P 2 = X 0 := by rw [hX]; rfl
  have pY : pt N P 4 = X 1 := by rw [hX]; rfl
  have pZ : pt N P 5 = X 2 := by rw [hX]; rfl
  have LR : IsLocallyRupert (insert (X 3) (univ.image (pt N P))) := by
    refine freeViewOfSomeVerticesIsEnough _ (univ.image X) _ (fun x hx => ?_) (univ_nonempty.image X) (fun v hv => ?_) free
    · obtain ⟨m, -, rfl⟩ := mem_image.1 hx
      fin_cases m
      · exact mem_insert_of_mem (mem_image.2 ⟨2, mem_univ _, pK⟩)
      · exact mem_insert_of_mem (mem_image.2 ⟨4, mem_univ _, pY⟩)
      · exact mem_insert_of_mem (mem_image.2 ⟨5, mem_univ _, pZ⟩)
      · exact mem_insert_self _ _
    have corner : ∀ m : Fin 4, ∃ r : ℝ, X m + r • (det3 (P 0) (P 1) (P 2) • P 2) ∈ convexHull ℝ ((univ.image X : Finset ℝ³) : Set ℝ³) :=
      fun m => ⟨0, by rw [zero_smul, add_zero]; exact subset_convexHull ℝ _ (mem_image_of_mem X (mem_univ m))⟩
    rcases mem_insert.1 hv with rfl | hv
    · exact corner 3
    obtain ⟨m, -, rfl⟩ := mem_image.1 hv
    have binv : 0 ≤ 1 / N.b ∧ 1 / N.b ≤ 1 := ⟨(div_pos one_pos G.b).le, (div_le_one G.b).2 b1⟩
    have c1b : N.c₁ / N.b ≤ N.c₁ := div_le_self G.c₁.le b1
    have c1b0 := (div_pos G.c₁ G.b).le
    have bne := G.b.ne'
    fin_cases m
    · refine hull _ (1 - 1 / N.b + N.v / N.b) (1 - 1 / N.b) (1 / N.b) 0 0 (sub_nonneg.2 binv.2) binv.1 le_rfl le_rfl (by ring) ?_
      rw [hX]; simp [pt, vec, Nums.e]; match_scalars <;> field_simp
    · refine hull _ t 0 0 0 1 le_rfl le_rfl le_rfl zero_le_one (by ring) ?_
      rw [hX]; simp [pt, vec, Nums.e]
    · exact pK ▸ corner 0
    · refine hull _ (t - N.u) 0 0 0 1 le_rfl le_rfl le_rfl zero_le_one (by ring) ?_
      rw [hX]; simp [pt, vec, Nums.e, ha]; module
    · exact pY ▸ corner 1
    · exact pZ ▸ corner 2
    · refine hull _ (N.c₁ * N.v / N.b + N.c₂ * t + (1 - N.c₁ / N.b - N.c₂) - N.c₃) (1 - N.c₁ / N.b - N.c₂) (N.c₁ / N.b) 0 N.c₂
        (by linarith [G.sum, G.c₃]) c1b0 le_rfl G.c₂.le (by ring) ?_
      rw [hX]; simp [pt, vec, Nums.e]; match_scalars <;> field_simp; ring
  have mem : X 3 ∈ convexHull ℝ ((univ.image (pt N P) : Finset ℝ³) : Set ℝ³) := by
    have r : 0 ≤ t / N.u ∧ t / N.u ≤ 1 := ⟨div_nonneg t0 G.u.le, (div_le_one G.u).2 tu⟩
    have h : ∀ m, pt N P m ∈ convexHull ℝ ((univ.image (pt N P) : Finset ℝ³) : Set ℝ³) := fun m =>
      subset_convexHull ℝ _ (mem_image_of_mem _ (mem_univ m))
    have s := (convex_convexHull ℝ ((univ.image (pt N P) : Finset ℝ³) : Set ℝ³)) (h 1) (h 3) (sub_nonneg.2 r.2) r.1 (sub_add_cancel 1 _)
    have e : (1 - t / N.u) • pt N P 1 + (t / N.u) • pt N P 3 = X 3 := by
      have une := G.u.ne'
      rw [hX]; simp [pt, vec, Nums.e, ha]; match_scalars <;> field_simp; ring
    rwa [e] at s
  refine hL (isLocallyRupert_of_convexHull_eq (subset_antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)) LR)
  · rw [coe_insert]; exact Set.insert_subset mem (subset_convexHull ℝ _)
  · rw [coe_insert]; exact Set.subset_insert _ _

end MinimalityExtra.TiePair
