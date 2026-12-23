module

public import MathlibSubset

/-!
# Type 29: the theta tails (Astra A203 section 1), scalar interface

A203 section 1a "reduced inputs", transcribed literally.  Free scalars: k, θ, z (the window coordinates of A204),
h, T, v, y, ζ, r (metric ratios).  The tails: θ ≤ 2/5 and 13/20 ≤ θ (with 1/10 ≤ z) contradict `TailInputs`.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.ThetaTails

noncomputable section

def n (k : ℝ) : ℝ := 1 - k
def U (θ : ℝ) : ℝ := 1 - θ
def m (k θ : ℝ) : ℝ := k * θ
def l (k θ z : ℝ) : ℝ := k * θ * z
def d (k θ : ℝ) : ℝ := k * U θ
def P (θ z : ℝ) : ℝ := U θ + θ * z
def D (k θ z : ℝ) : ℝ := k * P θ z
def S (k θ z : ℝ) : ℝ := 1 + l k θ z
def t1 (k : ℝ) : ℝ := n k / k
def A0 (k θ y : ℝ) : ℝ := y * (1 - d k θ) / (m k θ + n k * y)
def H (k θ z h : ℝ) : ℝ := h + l k θ z
def G (k θ z h : ℝ) : ℝ := m k θ * S k θ z - (1 - d k θ) * H k θ z h
def K (k θ z h y : ℝ) : ℝ := S k θ z + H k θ z h * (1 / y - 1)

/-- A203 section 1a: the domain and the reduced comparisons (1)-(5), with `p = T v`, `η = ζ - 1`. -/
structure TailInputs (k θ z h T v y ζ r : ℝ) : Prop where
  hh : 0 < h
  hhk : h < k
  hk1 : k < 1
  hθ0 : 0 < θ
  hθ1 : θ < 1
  hz0 : 0 < z
  hz1 : z < 1
  hT : 0 < T
  hDv : D k θ z ≤ v
  hdy : d k θ < y
  hy1 : y < 1
  hζ1 : 1 ≤ ζ
  hζθ : ζ < 1 / θ
  hr0 : 0 < r
  hry : r ≤ y
  hrz : r < 1 - z
  /-- `G > 0` -/
  c0 : 0 < G k θ z h
  /-- (1) -/
  c1 : (k + l k θ z) * A0 k θ y * (v / D k θ z) * (m k θ * ζ + n k) / (1 - d k θ) < H k θ z h
  c1b : θ * D k θ z ≤ A0 k θ y * v
  c2a : K k θ z h y / v ≤ S k θ z / (θ * D k θ z)
  /-- (2) -/
  c2 : n k / T ≤ G k θ z h * (K k θ z h y / v - ζ) + n k * (S k θ z + H k θ z h * (ζ - 1))
  /-- (3) -/
  c3a : T ≤ z / S k θ z ^ 2
  c3b : T ≤ l k θ z * D k θ z / (k * S k θ z ^ 2 * y)
  c3c : T ≤ z * (1 - d k θ) / (S k θ z * (1 + l k θ z * ζ) * (m k θ * ζ + n k))
  cv : v ≤ l k θ z + r + (1 - r * ζ) * (T * v)
  /-- (4) -/
  c4 : θ - y ≤ t1 k * (U θ / θ) * y + n k * z * (1 - y)
  /-- (5) -/
  c5 : y - θ * (1 - z) ≤ T * v * y * (1 + (2 * z - 1) * θ * ζ) ^ 2 / (4 * θ * z)

end

end Minimality.H29.ThetaTails
