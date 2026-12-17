module

public import Minimality.Type24SplitFamily
public import Minimality.Type24W2OC
public import Minimality.Type24OffOB1E26L
public import Minimality.Type24SAT.K24.CornerOB1
public import Minimality.Type24HoleReduce

@[expose] public section

/-!
# Astra A5 section 1: the W view on the 025 circle (V <= 0)

Frame `x1 = 0`, basis `e0 = x0 - x1, e2 = x2 - x1, e6 = x6 - x1`; shape coordinates
`x3 = (p,q,r), x4 = (a,b,c), x5 = (d,e,f)`, `x3 - x0 = s M + t N`; metric
`g = |e0|^2, X = |e2|^2, Y = |e6|^2, <e0,e2> = -i, <e0,e6> = -j, <e2,e6> = -k`.
View `w = (-u, v, 1)`; the 025 circle is `v = n + u` (`n = omega5`).

* Pure algebra: heights `(2)` (`heights_iff`, `U3_ge_U5_id`, `U5_ge_Dc`, `heights_cons`), the
  facet-346 numerator `Qnum_pos`, the depth formula `(6)` (`ip_025`), the `z3` redundancy (`z34_id`), the
  dominance theorem `(3)` (`dominance`).
* Wired: `splitAny_of_W025` (shape guards + interval `(2),(4),(6)` => `Gen.SplitAny`, via
  `SF.splitFam_S4p`), `holeLeaf_not_W025`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.A5Dom

/-! ## Pure algebra -/

/-- Inner product of `A e0 + B e2 + C e6` with `α e0 + β e2 + γ e6` for the Gram matrix
`(g, -i, -j; -i, X, -k; -j, -k, Y)`. -/
def ip (A B C g X Y i j k α β γ : ℝ) : ℝ :=
  A * (g * α - i * β - j * γ) + B * (-i * α + X * β - k * γ) + C * (-j * α - k * β + Y * γ)

/-- Constant term `I` of (6). -/
def gI (A B C X Y i j k n : ℝ) : ℝ := -A * (n * i + j) + B * (n * X - k) + C * (Y - n * k)

/-- Slope `S` of (6). -/
def gS (A B C g X i j k : ℝ) : ℝ := -A * (g + i) + B * (X + i) + C * (j - k)

/-- **(6)**: a depth gap at the 025 view `(-u, n + u, 1)` is `I + u S`. -/
theorem ip_025 (A B C g X Y i j k n u : ℝ) :
    ip A B C g X Y i j k (-u) (n + u) 1 = gI A B C X Y i j k n + u * gS A B C g X i j k := by
  unfold ip gI gS; ring

theorem ip_sub (A B C A' B' C' g X Y i j k α β γ : ℝ) :
    ip A B C g X Y i j k α β γ - ip A' B' C' g X Y i j k α β γ =
      ip (A - A') (B - B') (C - C') g X Y i j k α β γ := by
  unfold ip; ring

/-- Moving along `v` (fixed `u`): the derivative is `-A i + B X - C k`. -/
theorem ip_v (A B C g X Y i j k u v v' : ℝ) :
    ip A B C g X Y i j k (-u) v' 1 - ip A B C g X Y i j k (-u) v 1 =
      (v' - v) * (-A * i + B * X - C * k) := by
  unfold ip; ring

/-- **`z3` redundancy**: `z3 - z4 = t (z5 - z4) + (s + t - 1) (z4 - z0)`. -/
theorem z34_id {p q r a b c d e f s t g X Y i j k α β γ : ℝ}
    (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f) :
    ip p q r g X Y i j k α β γ - ip a b c g X Y i j k α β γ =
      t * (ip d e f g X Y i j k α β γ - ip a b c g X Y i j k α β γ) +
        (s + t - 1) * (ip a b c g X Y i j k α β γ - ip 1 0 0 g X Y i j k α β γ) := by
  have hp' : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
  subst hp' hq hr; unfold ip; ring

/-- Height identity `(c-f) h3 = (s+t-1) V + (c-r) h5` (A5 1a), `h3 = (c-r)u-(p-a)`, `h5 = (c-f)u-(d-a)`,
`V = (1-d)c - (1-a)f`. -/
theorem h3_h5_id (p r a c d f s t u : ℝ) (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f) :
    (c - f) * ((c - r) * u - (p - a)) =
      (s + t - 1) * ((1 - d) * c - (1 - a) * f) + (c - r) * ((c - f) * u - (d - a)) := by
  have hp' : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
  subst hp' hr; ring

/-- `U3 >= U5` in product form: `(c-r)(d-a) - (c-f)(p-a) = (s+t-1) V`. -/
theorem U3_ge_U5_id (p r a c d f s t : ℝ) (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f) :
    (c - r) * (d - a) - (c - f) * (p - a) = (s + t - 1) * ((1 - d) * c - (1 - a) * f) := by
  have hp' : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
  subst hp' hr; ring

/-- `U5 >= D/c` in product form. -/
theorem U5_ge_Dc {a c d f : ℝ} (hV : (1 - d) * c - (1 - a) * f ≤ 0) : (1 - a) * (c - f) ≤ c * (d - a) := by
  nlinarith

/-- **(2)**: on `V <= 0`, `H4 > H5 ∧ H4 > H3 ⟺ c > r ∧ H4 > H3`. -/
theorem heights_iff {p r a c d f s t u : ℝ} (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f)
    (hst : 1 < s + t) (hfc : f < c) (hV : (1 - d) * c - (1 - a) * f ≤ 0) :
    (d - a < (c - f) * u ∧ p - a < (c - r) * u) ↔ (r < c ∧ p - a < (c - r) * u) := by
  have key := h3_h5_id p r a c d f s t u hp hr
  have hV' : (s + t - 1) * ((1 - d) * c - (1 - a) * f) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hV
  constructor
  · rintro ⟨h5, h3⟩
    refine ⟨?_, h3⟩
    by_contra hcr
    push Not at hcr
    have h1 : 0 < (c - f) * ((c - r) * u - (p - a)) := mul_pos (by linarith) (by linarith)
    have h2 : (c - r) * ((c - f) * u - (d - a)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  · rintro ⟨hrc, h3⟩
    refine ⟨?_, h3⟩
    by_contra h5
    push Not at h5
    have h1 : 0 < (c - f) * ((c - r) * u - (p - a)) := mul_pos (by linarith) (by linarith)
    have h2 : (c - r) * ((c - f) * u - (d - a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith

/-- Consequences of `H4 > H5` on `V <= 0`: `H4 > H0` (`c u > 1 - a`) and `f u > 1 - d` (so the
coefficient in (3) is positive). -/
theorem heights_cons {a c d f u : ℝ} (hf : 0 < f) (hfc : f < c) (hV : (1 - d) * c - (1 - a) * f ≤ 0)
    (h5 : d - a < (c - f) * u) : 1 - a < c * u ∧ 1 - d < f * u := by
  have e1 : (c - f) * (c * u - (1 - a)) = c * ((c - f) * u - (d - a)) - ((1 - d) * c - (1 - a) * f) := by ring
  have h0 : 0 < c * u - (1 - a) := by
    have : 0 < (c - f) * (c * u - (1 - a)) := by
      rw [e1]; nlinarith [mul_pos (show 0 < c by linarith) (show 0 < (c - f) * u - (d - a) by linarith)]
    exact pos_of_mul_pos_right this (by linarith)
  refine ⟨by linarith, ?_⟩
  have e2 : c * (f * u - (1 - d)) = f * (c * u - (1 - a)) - ((1 - d) * c - (1 - a) * f) := by ring
  have : 0 < c * (f * u - (1 - d)) := by rw [e2]; nlinarith [mul_pos hf h0]
  have := pos_of_mul_pos_right this (by linarith)
  linarith

/-- **`Q > 0`** (numerator `a(1-r) - p(1-c)` of `Q`) whenever the height interval is nonempty. -/
theorem Qnum_pos {p r a c u : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hrc : r < c) (hr1 : r ≤ 1)
    (h3 : p - a < (c - r) * u) (h6 : 0 < a + (c - 1) * u) : 0 < a * (1 - r) - p * (1 - c) := by
  rcases le_or_gt c 1 with hc | hc
  · have e : a * (1 - r) - p * (1 - c) = (c - r) * (a + (c - 1) * u) + (1 - c) * (a + (c - r) * u - p) := by
      ring
    rw [e]
    nlinarith [mul_pos (show 0 < c - r by linarith) h6,
      mul_nonneg (show 0 ≤ 1 - c by linarith) (show 0 ≤ a + (c - r) * u - p by linarith)]
  · nlinarith [mul_nonneg ha (show 0 ≤ 1 - r by linarith), mul_pos hp (show 0 < c - 1 by linarith)]

/-- **(4) automatic when `P <= Q`** (`Pnum = q(1-c) - b(1-r)`). -/
theorem f346_of_PleQ {p q r a b c n u : ℝ} (hdet : 0 < a * q - b * p) (hn : 0 < n) (hu : 0 < u)
    (hQ : 0 < a * (1 - r) - p * (1 - c)) (hPQ : q * (1 - c) - b * (1 - r) ≤ a * (1 - r) - p * (1 - c)) :
    0 < (a * q - b * p) + n * (a * (1 - r) - p * (1 - c)) +
      u * ((a * (1 - r) - p * (1 - c)) - (q * (1 - c) - b * (1 - r))) := by
  nlinarith [mul_pos hn hQ, mul_nonneg hu.le (show 0 ≤ (a * (1 - r) - p * (1 - c)) - (q * (1 - c) - b * (1 - r))
    by linarith)]

/-- **Facet 346 under the dominance move**: `Q > 0`, so a view `(-u, v, 1)` with `346` front and `v <= n + u`
gives (4) on the 025 view (numerators times `aq - bp`). -/
theorem f346_mono {p q r a b c n u v : ℝ} (hQ : 0 < a * (1 - r) - p * (1 - c)) (hv : v ≤ n + u)
    (h : 0 < (a * q - b * p) + v * (a * (1 - r) - p * (1 - c)) - u * (q * (1 - c) - b * (1 - r))) :
    0 < (a * q - b * p) + n * (a * (1 - r) - p * (1 - c)) +
      u * ((a * (1 - r) - p * (1 - c)) - (q * (1 - c) - b * (1 - r))) := by
  nlinarith [mul_nonneg (show 0 ≤ n + u - v by linarith) hQ.le]

/-! ### Dominance (A5 1b) -/

theorem dom46 {a b c i k X R : ℝ} (ha : 0 ≤ a) (hk0 : 0 ≤ k) (hki : k ≤ i) (hiR : i ≤ R * X)
    (hX : 0 ≤ X) (hb0 : a * R ≤ b) (hb1 : (a + c - 1) * R ≤ b) :
    0 ≤ -a * i + b * X - (c - 1) * k := by
  rcases le_or_gt c 1 with hc | hc
  · nlinarith [mul_nonneg ha (sub_nonneg.2 hiR), mul_nonneg (sub_nonneg.2 hb0) hX,
      mul_nonneg (show 0 ≤ 1 - c by linarith) hk0]
  · nlinarith [mul_nonneg (show 0 ≤ c - 1 by linarith) (sub_nonneg.2 hki),
      mul_nonneg (show 0 ≤ a + c - 1 by linarith) (sub_nonneg.2 hiR), mul_nonneg (sub_nonneg.2 hb1) hX]

theorem dom24 {a b c i k X : ℝ} (ha : 0 ≤ a) (hi : 0 ≤ i) (hb : b ≤ 1) (hX : 0 ≤ X) (hc : 0 ≤ c)
    (hk0 : 0 ≤ k) : 0 ≤ -(-a) * i + (1 - b) * X - (-c) * k := by
  nlinarith [mul_nonneg ha hi, mul_nonneg (show 0 ≤ 1 - b by linarith) hX, mul_nonneg hc hk0]

theorem dom54 {a b c d e f i k X R : ℝ} (hi : 0 ≤ i) (hiR : i ≤ R * X) (hX : 0 ≤ X) (he0 : 0 ≤ e - b)
    (he1 : (d - a) * R ≤ e - b) (hfc : f ≤ c) (hk0 : 0 ≤ k) :
    0 ≤ -(d - a) * i + (e - b) * X - (f - c) * k := by
  rcases le_or_gt d a with hd | hd
  · nlinarith [mul_nonneg (show 0 ≤ a - d by linarith) hi, mul_nonneg he0 hX,
      mul_nonneg (show 0 ≤ c - f by linarith) hk0]
  · nlinarith [mul_nonneg (show 0 ≤ d - a by linarith) (sub_nonneg.2 hiR),
      mul_nonneg (show 0 ≤ (e - b) - (d - a) * R by linarith) hX, mul_nonneg (show 0 ≤ c - f by linarith) hk0]

/-- `z6 >= 0` on the 025 view under M1, `j <= R Y` and `n R <= 1`. -/
theorem z6_nonneg {g X Y i j k n R u : ℝ} (hn : 0 ≤ n) (hkj : k ≤ j) (hjR : j ≤ R * Y) (hY : 0 ≤ Y)
    (hnR : n * R ≤ 1) (hu : 0 ≤ u) : 0 ≤ ip 0 0 1 g X Y i j k (-u) (n + u) 1 := by
  unfold ip
  nlinarith [mul_nonneg hn (sub_nonneg.2 hkj), mul_nonneg hn (sub_nonneg.2 hjR),
    mul_nonneg (show 0 ≤ 1 - n * R by linarith) hY, mul_nonneg (sub_nonneg.2 hkj) hu]

/-- **Dominance theorem (A5 1b, depth part)**: under M1, the lin8 cuts `i <= R X`, `j <= R Y`, the
guards (5) and `b <= 1`, `f <= c`, a view `(-u, v, 1)` with `v <= n + u` and the three depth gaps
`46, 24, 54` positive moves to the 025 view `(-u, n + u, 1)` keeping them, and there `41` holds too. -/
theorem dominance {a b c d e f g X Y i j k n R u v : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) (hfc : f ≤ c)
    (hi : 0 ≤ i) (hk0 : 0 ≤ k) (hki : k ≤ i) (hkj : k ≤ j) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hiR : i ≤ R * X) (hjR : j ≤ R * Y)
    (hb0 : a * R ≤ b) (hb1 : (a + c - 1) * R ≤ b) (he0 : 0 ≤ e - b) (he1 : (d - a) * R ≤ e - b)
    (hn : 0 ≤ n) (hnR : n * R ≤ 1) (hu : 0 ≤ u) (hv : v ≤ n + u)
    (h46 : 0 < ip a b (c - 1) g X Y i j k (-u) v 1) (h24 : 0 < ip (-a) (1 - b) (-c) g X Y i j k (-u) v 1)
    (h54 : 0 < ip (d - a) (e - b) (f - c) g X Y i j k (-u) v 1) :
    0 < gI a b c X Y i j k n + u * gS a b c g X i j k ∧
    0 < gI a b (c - 1) X Y i j k n + u * gS a b (c - 1) g X i j k ∧
    0 < gI (-a) (1 - b) (-c) X Y i j k n + u * gS (-a) (1 - b) (-c) g X i j k ∧
    0 < gI (d - a) (e - b) (f - c) X Y i j k n + u * gS (d - a) (e - b) (f - c) g X i j k := by
  have hvv : 0 ≤ n + u - v := by linarith
  have d46 := dom46 ha hk0 hki hiR hX hb0 hb1
  have d24 := dom24 ha hi hb hX hc hk0
  have d54 := dom54 (b := b) (c := c) hi hiR hX he0 he1 hfc hk0
  have m46 := ip_v a b (c - 1) g X Y i j k u v (n + u)
  have m24 := ip_v (-a) (1 - b) (-c) g X Y i j k u v (n + u)
  have m54 := ip_v (d - a) (e - b) (f - c) g X Y i j k u v (n + u)
  have p46 : 0 < ip a b (c - 1) g X Y i j k (-u) (n + u) 1 := by nlinarith [mul_nonneg hvv d46]
  have p24 : 0 < ip (-a) (1 - b) (-c) g X Y i j k (-u) (n + u) 1 := by nlinarith [mul_nonneg hvv d24]
  have p54 : 0 < ip (d - a) (e - b) (f - c) g X Y i j k (-u) (n + u) 1 := by nlinarith [mul_nonneg hvv d54]
  have z6 := z6_nonneg (g := g) (X := X) (i := i) hn hkj hjR hY hnR hu
  have p41 : 0 < ip a b c g X Y i j k (-u) (n + u) 1 := by
    have e := ip_sub a b c a b (c - 1) g X Y i j k (-u) (n + u) 1
    have e' : ip (a - a) (b - b) (c - (c - 1)) g X Y i j k (-u) (n + u) 1 =
        ip 0 0 1 g X Y i j k (-u) (n + u) 1 := by unfold ip; ring
    linarith
  rw [ip_025] at p41 p46 p24 p54
  exact ⟨p41, p46, p24, p54⟩

/-- The five depth comparisons of the split (apex `4`) at the 025 view from the four rows (6). -/
theorem depth_pack {p q r a b c d e f g X Y i j k n u s t : ℝ}
    (c3a : p - 1 = s * (a - 1) + t * (d - 1)) (c3b : q = s * b + t * e) (c3c : r = s * c + t * f)
    (ht : 0 < t) (hst : 1 < s + t) (hg0 : 0 < g) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hu : 0 < u) (hκ : 0 < n + u)
    (h41 : 0 < gI a b c X Y i j k n + u * gS a b c g X i j k)
    (h46 : 0 < gI a b (c - 1) X Y i j k n + u * gS a b (c - 1) g X i j k)
    (h24 : 0 < gI (-a) (1 - b) (-c) X Y i j k n + u * gS (-a) (1 - b) (-c) g X i j k)
    (h54 : 0 < gI (d - a) (e - b) (f - c) X Y i j k n + u * gS (d - a) (e - b) (f - c) g X i j k) :
    0 < ip a b c g X Y i j k (-u) (n + u) 1 ∧
    ip 0 0 1 g X Y i j k (-u) (n + u) 1 < ip a b c g X Y i j k (-u) (n + u) 1 ∧
    ip a b c g X Y i j k (-u) (n + u) 1 < ip 0 1 0 g X Y i j k (-u) (n + u) 1 ∧
    ip a b c g X Y i j k (-u) (n + u) 1 < ip d e f g X Y i j k (-u) (n + u) 1 ∧
    ip a b c g X Y i j k (-u) (n + u) 1 < ip p q r g X Y i j k (-u) (n + u) 1 := by
  rw [← ip_025] at h41 h46 h24 h54
  have e46 := ip_sub a b c 0 0 1 g X Y i j k (-u) (n + u) 1
  have e24 := ip_sub 0 1 0 a b c g X Y i j k (-u) (n + u) 1
  have e54 := ip_sub d e f a b c g X Y i j k (-u) (n + u) 1
  simp only [sub_zero, zero_sub] at e46 e24 e54
  have Z0 : ip 1 0 0 g X Y i j k (-u) (n + u) 1 = -(g * u) - i * (n + u) - j := by unfold ip; ring
  have m1 := mul_pos hg0 hu
  have m2 := mul_nonneg hi0 hκ.le
  have Z34 := z34_id (g := g) (X := X) (Y := Y) (i := i) (j := j) (k := k) (α := -u) (β := n + u) (γ := 1)
    c3a c3b c3c
  have hZ54 : 0 < ip d e f g X Y i j k (-u) (n + u) 1 - ip a b c g X Y i j k (-u) (n + u) 1 := by
    rw [e54]; exact h54
  have hZ40 : 0 < ip a b c g X Y i j k (-u) (n + u) 1 - ip 1 0 0 g X Y i j k (-u) (n + u) 1 := by
    rw [Z0]; linarith
  have h34 := add_pos (mul_pos ht hZ54) (mul_pos (show 0 < s + t - 1 by linarith) hZ40)
  refine ⟨h41, ?_, ?_, ?_, ?_⟩
  · have := e46 ▸ h46; linarith
  · have := e24 ▸ h24; linarith
  · linarith
  · linarith

/-! ## Wiring -/

open Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF
  Minimality.H24K.SAT

variable {x : Fin 7 → ℝ³}

theorem zz_capView {v : Fin 7} {A B C g X Y i j k : ℝ}
    (hv : x v - x 1 = A • (x 0 - x 1) + B • (x 2 - x 1) + C • (x 6 - x 1))
    (hg : ⟪x 0 - x 1, x 0 - x 1⟫ = g) (hX : ⟪x 2 - x 1, x 2 - x 1⟫ = X) (hY : ⟪x 6 - x 1, x 6 - x 1⟫ = Y)
    (hi : ⟪x 0 - x 1, x 2 - x 1⟫ = -i) (hj : ⟪x 0 - x 1, x 6 - x 1⟫ = -j)
    (hk : ⟪x 2 - x 1, x 6 - x 1⟫ = -k) (α β γ : ℝ) :
    zz x (capView x α β γ) v = ip A B C g X Y i j k α β γ := by
  have hi' : ⟪x 2 - x 1, x 0 - x 1⟫ = -i := by rw [real_inner_comm]; exact hi
  have hj' : ⟪x 6 - x 1, x 0 - x 1⟫ = -j := by rw [real_inner_comm]; exact hj
  have hk' : ⟪x 6 - x 1, x 2 - x 1⟫ = -k := by rw [real_inner_comm]; exact hk
  unfold zz capView
  rw [hv]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hg, hX, hY, hi, hj, hk, hi', hj', hk']
  unfold ip; ring

theorem zz_uB {v : Fin 7} {A B C g X Y i j k n u : ℝ} (hn : omega5 x = n) (hn0 : 0 < n) (hu : 0 < u)
    (hv : x v - x 1 = A • (x 0 - x 1) + B • (x 2 - x 1) + C • (x 6 - x 1))
    (hg : ⟪x 0 - x 1, x 0 - x 1⟫ = g) (hX : ⟪x 2 - x 1, x 2 - x 1⟫ = X) (hY : ⟪x 6 - x 1, x 6 - x 1⟫ = Y)
    (hi : ⟪x 0 - x 1, x 2 - x 1⟫ = -i) (hj : ⟪x 0 - x 1, x 6 - x 1⟫ = -j)
    (hk : ⟪x 2 - x 1, x 6 - x 1⟫ = -k) :
    zz x (uB x (u / (n + u))) v = (n + u)⁻¹ * ip A B C g X Y i j k (-u) (n + u) 1 := by
  unfold uB
  rw [zz_capView hv hg hX hY hi hj hk, hn]
  have h1 : n + u ≠ 0 := by positivity
  unfold ip
  field_simp
  ring

theorem inner_uB (F : S0xFac 9 s0x_S24 x) (t : Fin 9) {n u : ℝ} (hn : omega5 x = n) (hn0 : 0 < n) (hu : 0 < u) :
    ⟪F.N t, uB x (u / (n + u))⟫ = (n + u)⁻¹ * (-u * (F.f t (x 0) - F.f t (x 1)) +
      (n + u) * (F.f t (x 2) - F.f t (x 1)) + 1 * (F.f t (x 6) - F.f t (x 1))) := by
  unfold uB
  rw [inner_cap, hn]
  have h1 : n + u ≠ 0 := by positivity
  field_simp
  ring

theorem Hh_uB (v : Fin 7) {n u : ℝ} (hn : omega5 x = n) (hn0 : 0 < n) (hu : 0 < u) :
    Hh x (u / (n + u)) ((1 - u / (n + u)) / omega5 x) v * (n + u) = oblX0 x v + oblX6 x v * u := by
  unfold Hh
  rw [hn]
  have h1 : n + u ≠ 0 := by positivity
  field_simp
  ring

/-- Facet `235` is front on the 025 view once `f u > 1 - d`. -/
theorem f235_pos (F : S0xFac 9 s0x_S24 x) {n u : ℝ} (hn : omega5 x = n) (hn0 : 0 < n) (hu : 0 < u)
    (hfu : 1 - oblX0 x 5 < oblX6 x 5 * u) : 0 < ⟪F.N 6, uB x (u / (n + u))⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  rw [inner_uB F 6 hn hn0 hu]
  have e5 := Minimality.T24.M4.fac_eval F 6 5
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e5
  have q5 := Minimality.T24.M4.eq5 F
  rw [hn] at q5
  rw [F.zero 6 2 (by decide)]
  have hf := T.X6_pos (v := 5) (by decide)
  have hA0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have key : oblX6 x 5 * (-u * (F.f 6 (x 0) - F.f 6 (x 1)) + (n + u) * (0 - F.f 6 (x 1)) +
      1 * (F.f 6 (x 6) - F.f 6 (x 1))) = (oblX0 x 5 + oblX6 x 5 * u) * (-F.f 6 (x 0)) := by
    linear_combination (-1 : ℝ) * e5 + (F.f 6 (x 1)) * q5
  have hpos : 0 < (oblX0 x 5 + oblX6 x 5 * u) * (-F.f 6 (x 0)) := mul_pos (by linarith) (by linarith)
  rw [← key] at hpos
  exact mul_pos (inv_pos.2 (by linarith)) (pos_of_mul_pos_right hpos hf.le)

/-- Facet `346` on the 025 view: exactly (4) (times `(aq - bp) * (-f(x1))`). -/
theorem f346_pos (F : S0xFac 9 s0x_S24 x) {n u : ℝ} (hn : omega5 x = n) (hn0 : 0 < n) (hu : 0 < u)
    (hdet : 0 < oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3)
    (h346 : 0 < (oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3) +
      n * (oblX0 x 4 * (1 - oblX6 x 3) - oblX0 x 3 * (1 - oblX6 x 4)) +
      u * ((oblX0 x 4 * (1 - oblX6 x 3) - oblX0 x 3 * (1 - oblX6 x 4)) -
        (oblX2 x 3 * (1 - oblX6 x 4) - oblX2 x 4 * (1 - oblX6 x 3)))) :
    0 < ⟪F.N 8, uB x (u / (n + u))⟫ := by
  rw [inner_uB F 8 hn hn0 hu]
  have e3 := Minimality.T24.M4.fac_eval F 8 3
  have e4 := Minimality.T24.M4.fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  rw [F.zero 8 6 (by decide)]
  have hP : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have key : (oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3) *
      (-u * (F.f 8 (x 0) - F.f 8 (x 1)) + (n + u) * (F.f 8 (x 2) - F.f 8 (x 1)) + 1 * (0 - F.f 8 (x 1))) =
      (-F.f 8 (x 1)) * ((oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3) +
      n * (oblX0 x 4 * (1 - oblX6 x 3) - oblX0 x 3 * (1 - oblX6 x 4)) +
      u * ((oblX0 x 4 * (1 - oblX6 x 3) - oblX0 x 3 * (1 - oblX6 x 4)) -
        (oblX2 x 3 * (1 - oblX6 x 4) - oblX2 x 4 * (1 - oblX6 x 3)))) := by
    linear_combination (u * oblX2 x 3 + (n + u) * oblX0 x 3) * e4 +
      (-(u * oblX2 x 4) - (n + u) * oblX0 x 4) * e3
  have hpos := mul_pos (show 0 < -F.f 8 (x 1) by linarith) h346
  rw [← key] at hpos
  exact mul_pos (inv_pos.2 (by linarith)) (pos_of_mul_pos_right hpos hdet.le)

/-- **Wired corollary (A5 1a + (6))**: shape guards, `u` in the height interval (2), facet condition (4)
and the four depth rows (6) at one metric give `Gen.SplitAny` (base `1-2`, apex `4`, rim `1.2.5.3.4.6`). -/
theorem splitAny_of_W025 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hO : OB1 x)
    {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    {p q r a b c d e f n g X Y i j k u : ℝ}
    (hp : oblX0 x 3 = p) (hq : oblX2 x 3 = q) (hr : oblX6 x 3 = r)
    (ha : oblX0 x 4 = a) (hb : oblX2 x 4 = b) (hc : oblX6 x 4 = c)
    (hd : oblX0 x 5 = d) (he : oblX2 x 5 = e) (hf : oblX6 x 5 = f) (hn : omega5 x = n)
    (hg : ⟪x 0 - x 1, x 0 - x 1⟫ = g) (hX : ⟪x 2 - x 1, x 2 - x 1⟫ = X) (hY : ⟪x 6 - x 1, x 6 - x 1⟫ = Y)
    (hi : ⟪x 0 - x 1, x 2 - x 1⟫ = -i) (hj : ⟪x 0 - x 1, x 6 - x 1⟫ = -j)
    (hk : ⟪x 2 - x 1, x 6 - x 1⟫ = -k)
    (hfc : f < c) (hV : (1 - d) * c - (1 - a) * f ≤ 0) (hdet : 0 < a * q - b * p)
    (hu : 0 < u) (hrc : r < c) (hH3 : p - a < (c - r) * u) (hH6 : 0 < a + (c - 1) * u)
    (h346 : 0 < (a * q - b * p) + n * (a * (1 - r) - p * (1 - c)) +
      u * ((a * (1 - r) - p * (1 - c)) - (q * (1 - c) - b * (1 - r))))
    (h41 : 0 < gI a b c X Y i j k n + u * gS a b c g X i j k)
    (h46 : 0 < gI a b (c - 1) X Y i j k n + u * gS a b (c - 1) g X i j k)
    (h24 : 0 < gI (-a) (1 - b) (-c) X Y i j k n + u * gS (-a) (1 - b) (-c) g X i j k)
    (h54 : 0 < gI (d - a) (e - b) (f - c) X Y i j k n + u * gS (d - a) (e - b) (f - c) g X i j k) :
    Gen.SplitAny F := by
  have T := Minimality.T24.M4.type24OfFac F
  have hn0 : 0 < n := hn ▸ hC.2.2.1
  have hκ : 0 < n + u := by linarith
  have hf0 : 0 < f := hf ▸ T.X6_pos (v := 5) (by decide)
  obtain ⟨c3a, c3b, c3c⟩ := Minimality.T24.OSpec.e26L_coords F hdec
  rw [hp, ha, hd] at c3a; rw [hq, hb, he] at c3b; rw [hr, hc, hf] at c3c
  -- heights
  have h5 : d - a < (c - f) * u := ((heights_iff c3a c3c hst hfc hV).2 ⟨hrc, hH3⟩).1
  obtain ⟨-, hfu⟩ := heights_cons hf0 hfc hV h5
  -- InI5
  have hI : InI5 x (u / (n + u)) := by
    refine ⟨div_pos hu hκ, (div_lt_one hκ).2 (by linarith), ?_⟩
    have q5 := Minimality.T24.M4.eq5 F
    rw [hd, he, hf, hn] at q5
    rw [hd, he]
    have hx0e : u / (n + u) * (n + u) = u := div_mul_cancel₀ u hκ.ne'
    have key : (n + u) * (e * (u / (n + u)) - (1 - d)) = n * (f * u - (1 - d)) := by
      linear_combination e * hx0e + u * q5
    have : 0 < (n + u) * (e * (u / (n + u)) - (1 - d)) := by
      rw [key]; exact mul_pos hn0 (by linarith)
    have := pos_of_mul_pos_right this hκ.le
    linarith
  -- representations
  have r0 : x 0 - x 1 = (1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by simp
  have r2 : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by simp
  have r6 : x 6 - x 1 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by simp
  have r3 := Minimality.T24.Cell.w2oc_rep F 3
  have r4 := Minimality.T24.Cell.w2oc_rep F 4
  have r5 := Minimality.T24.Cell.w2oc_rep F 5
  rw [hp, hq, hr] at r3
  rw [ha, hb, hc] at r4
  rw [hd, he, hf] at r5
  have z0 := zz_uB hn hn0 hu r0 hg hX hY hi hj hk
  have z2 := zz_uB hn hn0 hu r2 hg hX hY hi hj hk
  have z6 := zz_uB hn hn0 hu r6 hg hX hY hi hj hk
  have z3 := zz_uB hn hn0 hu r3 hg hX hY hi hj hk
  have z4 := zz_uB hn hn0 hu r4 hg hX hY hi hj hk
  have z5 := zz_uB hn hn0 hu r5 hg hX hY hi hj hk
  -- metric signs
  have hg0 : 0 < g := by
    have hx := Minimality.EdgeViewLink.inj_of_fac24 F
    rw [← hg]
    exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hi0 : 0 ≤ i := by have := hO.1; rw [hi] at this; linarith
  have hj0 : 0 ≤ j := by have := hO.2.1; rw [hj] at this; linarith
  obtain ⟨Z41, Z46, Z24, Z54, Z34⟩ := depth_pack c3a c3b c3c ht hst hg0 hi0 hj0 hu hκ h41 h46 h24 h54
  have hκi : 0 < (n + u)⁻¹ := inv_pos.2 hκ
  -- heights at the scaled view
  have H3 := Hh_uB (x := x) 3 hn hn0 hu
  have H4 := Hh_uB (x := x) 4 hn hn0 hu
  have H5 := Hh_uB (x := x) 5 hn hn0 hu
  rw [hp, hr] at H3; rw [ha, hc] at H4; rw [hd, hf] at H5
  have hx0e : u / (n + u) * (n + u) = u := div_mul_cancel₀ u hκ.ne'
  refine splitFam_S4p F hC hI ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact f235_pos F hn hn0 hu (by rw [hd, hf]; exact hfu)
  · apply f346_pos F hn hn0 hu
    · rw [hp, hq, ha, hb]; linarith
    · rw [hp, hq, hr, ha, hb, hc]; linarith
  · refine lt_of_mul_lt_mul_right (?_ : _ * (n + u) < _ * (n + u)) hκ.le
    rw [H4, hx0e]; linarith
  · refine lt_of_mul_lt_mul_right (?_ : _ * (n + u) < _ * (n + u)) hκ.le
    rw [H3, H4]; linarith
  · refine lt_of_mul_lt_mul_right (?_ : _ * (n + u) < _ * (n + u)) hκ.le
    rw [H5, H4]; linarith
  · rw [z4]; exact mul_pos hκi Z41
  · rw [z6, z4]; exact mul_lt_mul_of_pos_left Z46 hκi
  · rw [z2, z4]; exact mul_lt_mul_of_pos_left Z24 hκi
  · rw [z4, z5]; exact mul_lt_mul_of_pos_left Z54 hκi
  · rw [z4, z3]; exact mul_lt_mul_of_pos_left Z34 hκi

/-! ## Satisfiability instances (exact rationals, found by a one-off random search) -/

/-- Scalar hypotheses of `splitAny_of_W025` (and of `heights_iff`, `heights_cons`, `Qnum_pos`, `depth_pack`) at one
rational point, with the chamber (`o, m, n > 0`, `Delta24 >= 0`), positive cap coordinates, a positive definite
OB1 Gram matrix.  (Not a polytope: existence of a type-24 `x` with these coordinates is not checked here.) -/
example :
    (59/80 : ℝ) - 1 = (3/20 : ℝ) * ((1/5 : ℝ) - 1) + (19/20 : ℝ) * ((17/20 : ℝ) - 1) ∧
    (573/400 : ℝ) = (3/20 : ℝ) * (1/20 : ℝ) + (19/20 : ℝ) * (3/2 : ℝ) ∧
    (51/80 : ℝ) = (3/20 : ℝ) * (7/5 : ℝ) + (19/20 : ℝ) * (9/20 : ℝ) ∧
    (3 : ℝ) * (9/20 : ℝ) = (17/20 : ℝ) + (3/2 : ℝ) - 1 ∧
    0 < ((573/400 : ℝ) + (51/80 : ℝ) - 1) / (59/80 : ℝ) ∧
    0 < ((1/5 : ℝ) + (7/5 : ℝ) - 1) / (1/20 : ℝ) ∧
    0 < (3 : ℝ) ∧
    0 ≤ ((573/400 : ℝ) + (51/80 : ℝ) - 1) / (59/80 : ℝ) * (((1/5 : ℝ) + (7/5 : ℝ) - 1) / (1/20 : ℝ)) * (3 : ℝ) - ((573/400 : ℝ) + (51/80 : ℝ) - 1) / (59/80 : ℝ) - ((1/5 : ℝ) + (7/5 : ℝ) - 1) / (1/20 : ℝ) - (3 : ℝ) - 2 ∧
    0 < (3/20 : ℝ) ∧
    0 < (19/20 : ℝ) ∧
    1 < (3/20 : ℝ) + (19/20 : ℝ) ∧
    0 < (59/80 : ℝ) ∧
    0 < (573/400 : ℝ) ∧
    0 < (51/80 : ℝ) ∧
    0 < (1/5 : ℝ) ∧
    0 < (1/20 : ℝ) ∧
    0 < (7/5 : ℝ) ∧
    0 < (17/20 : ℝ) ∧
    0 < (3/2 : ℝ) ∧
    0 < (9/20 : ℝ) ∧
    (9/20 : ℝ) < (7/5 : ℝ) ∧
    (1 - (17/20 : ℝ)) * (7/5 : ℝ) - (1 - (1/5 : ℝ)) * (9/20 : ℝ) ≤ 0 ∧
    0 < (1/5 : ℝ) * (573/400 : ℝ) - (1/20 : ℝ) * (59/80 : ℝ) ∧
    0 < (104/61 : ℝ) ∧
    (51/80 : ℝ) < (7/5 : ℝ) ∧
    (51/80 : ℝ) ≤ 1 ∧
    (59/80 : ℝ) - (1/5 : ℝ) < ((7/5 : ℝ) - (51/80 : ℝ)) * (104/61 : ℝ) ∧
    0 < (1/5 : ℝ) + ((7/5 : ℝ) - 1) * (104/61 : ℝ) ∧
    0 < ((1/5 : ℝ) * (573/400 : ℝ) - (1/20 : ℝ) * (59/80 : ℝ)) + (3 : ℝ) * ((1/5 : ℝ) * (1 - (51/80 : ℝ)) - (59/80 : ℝ) * (1 - (7/5 : ℝ))) + (104/61 : ℝ) * (((1/5 : ℝ) * (1 - (51/80 : ℝ)) - (59/80 : ℝ) * (1 - (7/5 : ℝ))) - ((573/400 : ℝ) * (1 - (7/5 : ℝ)) - (1/20 : ℝ) * (1 - (51/80 : ℝ)))) ∧
    0 < (21/20 : ℝ) ∧
    0 < (21/20 : ℝ) * (19/20 : ℝ) - (1/10 : ℝ) * (1/10 : ℝ) ∧
    0 < (21/20 : ℝ) * ((19/20 : ℝ) * (3/2 : ℝ) - (1/5 : ℝ) * (1/5 : ℝ)) - (1/10 : ℝ) * ((1/10 : ℝ) * (3/2 : ℝ) + (1/5 : ℝ) * (1/10 : ℝ)) - (1/10 : ℝ) * ((1/10 : ℝ) * (1/5 : ℝ) + (19/20 : ℝ) * (1/10 : ℝ)) ∧
    0 ≤ (1/10 : ℝ) ∧
    0 ≤ (1/10 : ℝ) ∧
    0 ≤ (1/5 : ℝ) ∧
    0 < gI (1/5 : ℝ) (1/20 : ℝ) (7/5 : ℝ) (19/20 : ℝ) (3/2 : ℝ) (1/10 : ℝ) (1/10 : ℝ) (1/5 : ℝ) (3 : ℝ) + (104/61 : ℝ) * gS (1/5 : ℝ) (1/20 : ℝ) (7/5 : ℝ) (21/20 : ℝ) (19/20 : ℝ) (1/10 : ℝ) (1/10 : ℝ) (1/5 : ℝ) ∧
    0 < gI (1/5 : ℝ) (1/20 : ℝ) ((7/5 : ℝ) - 1) (19/20 : ℝ) (3/2 : ℝ) (1/10 : ℝ) (1/10 : ℝ) (1/5 : ℝ) (3 : ℝ) + (104/61 : ℝ) * gS (1/5 : ℝ) (1/20 : ℝ) ((7/5 : ℝ) - 1) (21/20 : ℝ) (19/20 : ℝ) (1/10 : ℝ) (1/10 : ℝ) (1/5 : ℝ) ∧
    0 < gI (-(1/5 : ℝ)) (1 - (1/20 : ℝ)) (-(7/5 : ℝ)) (19/20 : ℝ) (3/2 : ℝ) (1/10 : ℝ) (1/10 : ℝ) (1/5 : ℝ) (3 : ℝ) + (104/61 : ℝ) * gS (-(1/5 : ℝ)) (1 - (1/20 : ℝ)) (-(7/5 : ℝ)) (21/20 : ℝ) (19/20 : ℝ) (1/10 : ℝ) (1/10 : ℝ) (1/5 : ℝ) ∧
    0 < gI ((17/20 : ℝ) - (1/5 : ℝ)) ((3/2 : ℝ) - (1/20 : ℝ)) ((9/20 : ℝ) - (7/5 : ℝ)) (19/20 : ℝ) (3/2 : ℝ) (1/10 : ℝ) (1/10 : ℝ) (1/5 : ℝ) (3 : ℝ) + (104/61 : ℝ) * gS ((17/20 : ℝ) - (1/5 : ℝ)) ((3/2 : ℝ) - (1/20 : ℝ)) ((9/20 : ℝ) - (7/5 : ℝ)) (21/20 : ℝ) (19/20 : ℝ) (1/10 : ℝ) (1/10 : ℝ) (1/5 : ℝ) := by
  norm_num [gI, gS]

/-- Hypotheses of `dominance` at one rational point (with `v < n + u` strictly). -/
example :
    0 ≤ (1/4 : ℝ) ∧
    (1/4 : ℝ) ≤ 1 ∧
    0 ≤ (4/5 : ℝ) ∧
    (4/5 : ℝ) ≤ (4/5 : ℝ) ∧
    0 ≤ (1/4 : ℝ) ∧
    0 ≤ (1/4 : ℝ) ∧
    (1/4 : ℝ) ≤ (1/4 : ℝ) ∧
    (1/4 : ℝ) ≤ (9/20 : ℝ) ∧
    0 ≤ (3/2 : ℝ) ∧
    0 ≤ (37/20 : ℝ) ∧
    (1/4 : ℝ) ≤ (1/4 : ℝ) * (3/2 : ℝ) ∧
    (9/20 : ℝ) ≤ (1/4 : ℝ) * (37/20 : ℝ) ∧
    (1/4 : ℝ) * (1/4 : ℝ) ≤ (1/4 : ℝ) ∧
    ((1/4 : ℝ) + (4/5 : ℝ) - 1) * (1/4 : ℝ) ≤ (1/4 : ℝ) ∧
    0 ≤ (3/5 : ℝ) - (1/4 : ℝ) ∧
    ((4/5 : ℝ) - (1/4 : ℝ)) * (1/4 : ℝ) ≤ (3/5 : ℝ) - (1/4 : ℝ) ∧
    0 ≤ (73/20 : ℝ) ∧
    (73/20 : ℝ) * (1/4 : ℝ) ≤ 1 ∧
    0 ≤ (23/20 : ℝ) ∧
    (41/10 : ℝ) < (73/20 : ℝ) + (23/20 : ℝ) ∧
    0 < ip (1/4 : ℝ) (1/4 : ℝ) ((4/5 : ℝ) - 1) (8/5 : ℝ) (3/2 : ℝ) (37/20 : ℝ) (1/4 : ℝ) (9/20 : ℝ) (1/4 : ℝ) (-(23/20 : ℝ)) (41/10 : ℝ) 1 ∧
    0 < ip (-(1/4 : ℝ)) (1 - (1/4 : ℝ)) (-(4/5 : ℝ)) (8/5 : ℝ) (3/2 : ℝ) (37/20 : ℝ) (1/4 : ℝ) (9/20 : ℝ) (1/4 : ℝ) (-(23/20 : ℝ)) (41/10 : ℝ) 1 ∧
    0 < ip ((4/5 : ℝ) - (1/4 : ℝ)) ((3/5 : ℝ) - (1/4 : ℝ)) ((4/5 : ℝ) - (4/5 : ℝ)) (8/5 : ℝ) (3/2 : ℝ) (37/20 : ℝ) (1/4 : ℝ) (9/20 : ℝ) (1/4 : ℝ) (-(23/20 : ℝ)) (41/10 : ℝ) 1 := by
  norm_num [ip]

end Minimality.A5Dom
