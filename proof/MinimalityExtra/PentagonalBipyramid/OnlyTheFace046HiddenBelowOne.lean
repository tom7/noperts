module

public import MinimalityExtra.PentagonalBipyramid.OnlyTheFace046HiddenAboveOne

@[expose] public section


/-!
# Only the face `046` hidden, `b J + c ≤ 1`, and the proof of the whole case

Proof of `BipyramidWithOnlyTheFace046HiddenAndTheFace125VisibleIsLocallyRupert`. The part `b J + c > 1` is `OnlyTheFace046HiddenAboveOne`.
Here `b < 1`. `J + c = 1`: views from the neighbors `0`, `4` of the apexes. `J + c > 1`, with `v` the letter of the face `126` and
`k + (J + c - 1) v ≥ 0`: a visible face at the apex vertex. Otherwise, with `R` the letter of the face `015`: for `R > a - w` a pentagon shadow
along an apex edge, and for `R ≤ a - w` a view behind a vertex.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.RingAndQuadrilateral
open MinimalityExtra.SweepThroughAFace

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k : ℝ} {N : Nums}

namespace LoneHiddenFaceBelowOne

/-- Normals of a solid whose vertices are renamed. -/
private theorem normal_comp {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ) {s t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x s n)
    (e : t.image σ = s) : IsOuterNormal (fun j => x (σ j)) t n := by
  subst e
  intro p hp q
  have H := h (σ p) (mem_image_of_mem σ hp) (σ q)
  refine ⟨fun hq => H.1 (mem_image_of_mem σ hq), fun hq => H.2 fun c => ?_⟩
  obtain ⟨l, hl, el⟩ := mem_image.1 c
  exact hq (hσ el ▸ hl)

private theorem poly {r b τ : ℝ} (r0 : 0 ≤ r) (b0 : 0 ≤ b) (b1 : b ≤ 1) (h : b + r * (1 + b - b ^ 2) ≤ τ * (1 + r * (2 - b))) :
    0 ≤ τ * (1 + r * τ + b) * (1 + r * τ + r ^ 2 * b) - (1 + r) * b * (1 + r * τ) ^ 2 := by
  have b1' : 0 ≤ 1 - b := sub_nonneg.2 b1
  have D0 : 0 < 1 + r * (2 - b) := by
    have := mul_nonneg r0 (show (0:ℝ) ≤ 2 - b by linarith)
    linarith
  obtain ⟨s, hs⟩ : ∃ s, s = τ * (1 + r * (2 - b)) - (b + r * (1 + b - b ^ 2)) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by linarith
  have h0 : (0:ℝ) ≤ (1)*b^2 := by
    have e : ((1)*b^2 : ℝ) = 1 * b^2 * (1 - b)^0 := by ring
    have p : (0:ℝ) ≤ 1 * b^2 * (1 - b)^0 := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 by norm_num) (pow_nonneg b0 2)) (pow_nonneg b1' 0))
    linarith only [e, p]
  have h1 : (0:ℝ) ≤ (1) + (-1)*b^1 + (5)*b^2 + (-2)*b^3 := by
    have e : ((1) + (-1)*b^1 + (5)*b^2 + (-2)*b^3 : ℝ) = 1 * b^0 * (1 - b)^3 + 2 * b^1 * (1 - b)^2 + 6 * b^2 * (1 - b)^1 + 3 * b^3 * (1 - b)^0 := by ring
    have p : (0:ℝ) ≤ 1 * b^0 * (1 - b)^3 + 2 * b^1 * (1 - b)^2 + 6 * b^2 * (1 - b)^1 + 3 * b^3 * (1 - b)^0 := (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 3)) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (pow_nonneg b0 1)) (pow_nonneg b1' 2))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 6 by norm_num) (pow_nonneg b0 2)) (pow_nonneg b1' 1))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (pow_nonneg b0 3)) (pow_nonneg b1' 0)))
    linarith only [e, p]
  have h2 : (0:ℝ) ≤ (4) + (-6)*b^1 + (10)*b^2 + (-5)*b^3 := by
    have e : ((4) + (-6)*b^1 + (10)*b^2 + (-5)*b^3 : ℝ) = 4 * b^0 * (1 - b)^3 + 6 * b^1 * (1 - b)^2 + 10 * b^2 * (1 - b)^1 + 3 * b^3 * (1 - b)^0 := by ring
    have p : (0:ℝ) ≤ 4 * b^0 * (1 - b)^3 + 6 * b^1 * (1 - b)^2 + 10 * b^2 * (1 - b)^1 + 3 * b^3 * (1 - b)^0 := (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 3)) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 6 by norm_num) (pow_nonneg b0 1)) (pow_nonneg b1' 2))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 10 by norm_num) (pow_nonneg b0 2)) (pow_nonneg b1' 1))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (pow_nonneg b0 3)) (pow_nonneg b1' 0)))
    linarith only [e, p]
  have h3 : (0:ℝ) ≤ (6) + (-12)*b^1 + (10)*b^2 + (1)*b^3 + (-6)*b^4 + (2)*b^5 := by
    have e : ((6) + (-12)*b^1 + (10)*b^2 + (1)*b^3 + (-6)*b^4 + (2)*b^5 : ℝ) = 6 * b^0 * (1 - b)^5 + 18 * b^1 * (1 - b)^4 + 22 * b^2 * (1 - b)^3 + 19 * b^3 * (1 - b)^2 + 8 * b^4 * (1 - b)^1 + 1 * b^5 * (1 - b)^0 := by ring
    have p : (0:ℝ) ≤ 6 * b^0 * (1 - b)^5 + 18 * b^1 * (1 - b)^4 + 22 * b^2 * (1 - b)^3 + 19 * b^3 * (1 - b)^2 + 8 * b^4 * (1 - b)^1 + 1 * b^5 * (1 - b)^0 := (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 6 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 5)) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 18 by norm_num) (pow_nonneg b0 1)) (pow_nonneg b1' 4))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 22 by norm_num) (pow_nonneg b0 2)) (pow_nonneg b1' 3))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 19 by norm_num) (pow_nonneg b0 3)) (pow_nonneg b1' 2))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 8 by norm_num) (pow_nonneg b0 4)) (pow_nonneg b1' 1))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 by norm_num) (pow_nonneg b0 5)) (pow_nonneg b1' 0)))
    linarith only [e, p]
  have h4 : (0:ℝ) ≤ (4) + (-10)*b^1 + (5)*b^2 + (10)*b^3 + (-15)*b^4 + (7)*b^5 + (-1)*b^6 := by
    have e : ((4) + (-10)*b^1 + (5)*b^2 + (10)*b^3 + (-15)*b^4 + (7)*b^5 + (-1)*b^6 : ℝ) = 4 * b^0 * (1 - b)^6 + 14 * b^1 * (1 - b)^5 + 15 * b^2 * (1 - b)^4 + 10 * b^3 * (1 - b)^3 + 5 * b^4 * (1 - b)^2 + 1 * b^5 * (1 - b)^1 := by ring
    have p : (0:ℝ) ≤ 4 * b^0 * (1 - b)^6 + 14 * b^1 * (1 - b)^5 + 15 * b^2 * (1 - b)^4 + 10 * b^3 * (1 - b)^3 + 5 * b^4 * (1 - b)^2 + 1 * b^5 * (1 - b)^1 := (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 6)) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 14 by norm_num) (pow_nonneg b0 1)) (pow_nonneg b1' 5))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 15 by norm_num) (pow_nonneg b0 2)) (pow_nonneg b1' 4))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 10 by norm_num) (pow_nonneg b0 3)) (pow_nonneg b1' 3))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 5 by norm_num) (pow_nonneg b0 4)) (pow_nonneg b1' 2))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 by norm_num) (pow_nonneg b0 5)) (pow_nonneg b1' 1)))
    linarith only [e, p]
  have h5 : (0:ℝ) ≤ (1) + (-3)*b^1 + (1)*b^2 + (6)*b^3 + (-9)*b^4 + (5)*b^5 + (-1)*b^6 := by
    have e : ((1) + (-3)*b^1 + (1)*b^2 + (6)*b^3 + (-9)*b^4 + (5)*b^5 + (-1)*b^6 : ℝ) = 1 * b^0 * (1 - b)^6 + 3 * b^1 * (1 - b)^5 + 1 * b^2 * (1 - b)^4 := by ring
    have p : (0:ℝ) ≤ 1 * b^0 * (1 - b)^6 + 3 * b^1 * (1 - b)^5 + 1 * b^2 * (1 - b)^4 := (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 6)) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (pow_nonneg b0 1)) (pow_nonneg b1' 5))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 by norm_num) (pow_nonneg b0 2)) (pow_nonneg b1' 4)))
    linarith only [e, p]
  have h6 : (0:ℝ) ≤ (1) + (1)*b^1 := by
    have e : ((1) + (1)*b^1 : ℝ) = 1 * b^0 * (1 - b)^1 + 2 * b^1 * (1 - b)^0 := by ring
    have p : (0:ℝ) ≤ 1 * b^0 * (1 - b)^1 + 2 * b^1 * (1 - b)^0 := (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 1)) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (pow_nonneg b0 1)) (pow_nonneg b1' 0)))
    linarith only [e, p]
  have h7 : (0:ℝ) ≤ (4) + (4)*b^1 := by
    have e : ((4) + (4)*b^1 : ℝ) = 4 * b^0 * (1 - b)^1 + 8 * b^1 * (1 - b)^0 := by ring
    have p : (0:ℝ) ≤ 4 * b^0 * (1 - b)^1 + 8 * b^1 * (1 - b)^0 := (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 1)) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 8 by norm_num) (pow_nonneg b0 1)) (pow_nonneg b1' 0)))
    linarith only [e, p]
  have h8 : (0:ℝ) ≤ (8) + (5)*b^1 + (1)*b^2 + (-3)*b^3 := by
    have e : ((8) + (5)*b^1 + (1)*b^2 + (-3)*b^3 : ℝ) = 8 * b^0 * (1 - b)^3 + 29 * b^1 * (1 - b)^2 + 35 * b^2 * (1 - b)^1 + 11 * b^3 * (1 - b)^0 := by ring
    have p : (0:ℝ) ≤ 8 * b^0 * (1 - b)^3 + 29 * b^1 * (1 - b)^2 + 35 * b^2 * (1 - b)^1 + 11 * b^3 * (1 - b)^0 := (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 8 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 3)) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 29 by norm_num) (pow_nonneg b0 1)) (pow_nonneg b1' 2))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 35 by norm_num) (pow_nonneg b0 2)) (pow_nonneg b1' 1))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 11 by norm_num) (pow_nonneg b0 3)) (pow_nonneg b1' 0)))
    linarith only [e, p]
  have h9 : (0:ℝ) ≤ (8) + (4)*b^2 + (-8)*b^3 + (2)*b^4 := by
    have e : ((8) + (4)*b^2 + (-8)*b^3 + (2)*b^4 : ℝ) = 8 * b^0 * (1 - b)^4 + 32 * b^1 * (1 - b)^3 + 52 * b^2 * (1 - b)^2 + 32 * b^3 * (1 - b)^1 + 6 * b^4 * (1 - b)^0 := by ring
    have p : (0:ℝ) ≤ 8 * b^0 * (1 - b)^4 + 32 * b^1 * (1 - b)^3 + 52 * b^2 * (1 - b)^2 + 32 * b^3 * (1 - b)^1 + 6 * b^4 * (1 - b)^0 := (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 8 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 4)) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 32 by norm_num) (pow_nonneg b0 1)) (pow_nonneg b1' 3))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 52 by norm_num) (pow_nonneg b0 2)) (pow_nonneg b1' 2))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 32 by norm_num) (pow_nonneg b0 3)) (pow_nonneg b1' 1))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 6 by norm_num) (pow_nonneg b0 4)) (pow_nonneg b1' 0)))
    linarith only [e, p]
  have h10 : (0:ℝ) ≤ (3) + (-2)*b^1 + (3)*b^2 + (-5)*b^3 + (2)*b^4 := by
    have e : ((3) + (-2)*b^1 + (3)*b^2 + (-5)*b^3 + (2)*b^4 : ℝ) = 3 * b^0 * (1 - b)^4 + 10 * b^1 * (1 - b)^3 + 15 * b^2 * (1 - b)^2 + 7 * b^3 * (1 - b)^1 + 1 * b^4 * (1 - b)^0 := by ring
    have p : (0:ℝ) ≤ 3 * b^0 * (1 - b)^4 + 10 * b^1 * (1 - b)^3 + 15 * b^2 * (1 - b)^2 + 7 * b^3 * (1 - b)^1 + 1 * b^4 * (1 - b)^0 := (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 4)) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 10 by norm_num) (pow_nonneg b0 1)) (pow_nonneg b1' 3))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 15 by norm_num) (pow_nonneg b0 2)) (pow_nonneg b1' 2))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 7 by norm_num) (pow_nonneg b0 3)) (pow_nonneg b1' 1))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 by norm_num) (pow_nonneg b0 4)) (pow_nonneg b1' 0)))
    linarith only [e, p]
  have h11 : (0:ℝ) ≤ (2) + (1)*b^1 := by
    have e : ((2) + (1)*b^1 : ℝ) = 2 * b^0 * (1 - b)^1 + 3 * b^1 * (1 - b)^0 := by ring
    have p : (0:ℝ) ≤ 2 * b^0 * (1 - b)^1 + 3 * b^1 * (1 - b)^0 := (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 1)) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (pow_nonneg b0 1)) (pow_nonneg b1' 0)))
    linarith only [e, p]
  have h12 : (0:ℝ) ≤ (4) + (2)*b^1 + (-1)*b^2 := by
    have e : ((4) + (2)*b^1 + (-1)*b^2 : ℝ) = 4 * b^0 * (1 - b)^2 + 10 * b^1 * (1 - b)^1 + 5 * b^2 * (1 - b)^0 := by ring
    have p : (0:ℝ) ≤ 4 * b^0 * (1 - b)^2 + 10 * b^1 * (1 - b)^1 + 5 * b^2 * (1 - b)^0 := (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 2)) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 10 by norm_num) (pow_nonneg b0 1)) (pow_nonneg b1' 1))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 5 by norm_num) (pow_nonneg b0 2)) (pow_nonneg b1' 0)))
    linarith only [e, p]
  have h13 : (0:ℝ) ≤ (3) + (1)*b^1 + (-2)*b^2 := by
    have e : ((3) + (1)*b^1 + (-2)*b^2 : ℝ) = 3 * b^0 * (1 - b)^2 + 7 * b^1 * (1 - b)^1 + 2 * b^2 * (1 - b)^0 := by ring
    have p : (0:ℝ) ≤ 3 * b^0 * (1 - b)^2 + 7 * b^1 * (1 - b)^1 + 2 * b^2 * (1 - b)^0 := (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 2)) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 7 by norm_num) (pow_nonneg b0 1)) (pow_nonneg b1' 1))) (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (pow_nonneg b0 2)) (pow_nonneg b1' 0)))
    linarith only [e, p]
  have h14 : (0:ℝ) ≤ (1) := by
    have e : ((1) : ℝ) = 1 * b^0 * (1 - b)^0 := by ring
    have p : (0:ℝ) ≤ 1 * b^0 * (1 - b)^0 := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 by norm_num) (pow_nonneg b0 0)) (pow_nonneg b1' 0))
    linarith only [e, p]
  have key : (τ * (1 + r * τ + b) * (1 + r * τ + r ^ 2 * b) - (1 + r) * b * (1 + r * τ) ^ 2) * (1 + r * (2 - b)) ^ 3 =
      ((1)*b^2) +
      ((1) + (-1)*b^1 + (5)*b^2 + (-2)*b^3) * r^1 +
      ((4) + (-6)*b^1 + (10)*b^2 + (-5)*b^3) * r^2 +
      ((6) + (-12)*b^1 + (10)*b^2 + (1)*b^3 + (-6)*b^4 + (2)*b^5) * r^3 +
      ((4) + (-10)*b^1 + (5)*b^2 + (10)*b^3 + (-15)*b^4 + (7)*b^5 + (-1)*b^6) * r^4 +
      ((1) + (-3)*b^1 + (1)*b^2 + (6)*b^3 + (-9)*b^4 + (5)*b^5 + (-1)*b^6) * r^5 +
      ((1) + (1)*b^1) * s^1 +
      ((4) + (4)*b^1) * s^1 * r^1 +
      ((8) + (5)*b^1 + (1)*b^2 + (-3)*b^3) * s^1 * r^2 +
      ((8) + (4)*b^2 + (-8)*b^3 + (2)*b^4) * s^1 * r^3 +
      ((3) + (-2)*b^1 + (3)*b^2 + (-5)*b^3 + (2)*b^4) * s^1 * r^4 +
      ((2) + (1)*b^1) * s^2 * r^1 +
      ((4) + (2)*b^1 + (-1)*b^2) * s^2 * r^2 +
      ((3) + (1)*b^1 + (-2)*b^2) * s^2 * r^3 +
      ((1)) * s^3 * r^2 := by
    rw [hs]; ring
  refine nonneg_of_mul_nonneg_left (b := (1 + r * (2 - b)) ^ 3) ?_ (pow_pos D0 3)
  rw [key]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h0 (mul_nonneg h1 (pow_nonneg r0 1))) (mul_nonneg h2 (pow_nonneg r0 2))) (mul_nonneg h3 (pow_nonneg r0 3))) (mul_nonneg h4 (pow_nonneg r0 4))) (mul_nonneg h5 (pow_nonneg r0 5))) (mul_nonneg h6 (pow_nonneg s0 1))) (mul_nonneg (mul_nonneg h7 (pow_nonneg s0 1)) (pow_nonneg r0 1))) (mul_nonneg (mul_nonneg h8 (pow_nonneg s0 1)) (pow_nonneg r0 2))) (mul_nonneg (mul_nonneg h9 (pow_nonneg s0 1)) (pow_nonneg r0 3))) (mul_nonneg (mul_nonneg h10 (pow_nonneg s0 1)) (pow_nonneg r0 4))) (mul_nonneg (mul_nonneg h11 (pow_nonneg s0 2)) (pow_nonneg r0 1))) (mul_nonneg (mul_nonneg h12 (pow_nonneg s0 2)) (pow_nonneg r0 2))) (mul_nonneg (mul_nonneg h13 (pow_nonneg s0 2)) (pow_nonneg r0 3))) (mul_nonneg (mul_nonneg h14 (pow_nonneg s0 3)) (pow_nonneg r0 2)))

/-- The lower bound for `e = i + f - 1 - d` from `H ≤ s0`. -/
private theorem e_bound {b i d f J c k H s0 : ℝ} (b1 : b < 1) (i0 : 0 < i) (d0 : 0 < d) (iJ : i < J) (c0 : 0 < c)
    (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) (Hs : H ≤ s0) (di : d < i * b) (ck : 1 ≤ c + k)
    (g : b * J + c ≤ 1) (e : 1 + d < i + f) : (i - d) * i ≤ (i + f - 1 - d) * (1 + i * (1 - b)) := by
  have J0 : 0 < J := i0.trans iJ
  have id : 0 < i - d := by
    have := mul_lt_mul_of_pos_left b1 i0
    linarith
  have h1 : (i - d) * J ≤ (i + f - 1 - d) * (J + c) := by
    have h2 : (1 - k) * (i * c + J * d) ≤ ((J + c) * s0) * (i * c + J * d) := by
      refine mul_le_mul_of_nonneg_right ?_ (add_pos (mul_pos i0 c0) (mul_pos J0 d0)).le
      have := mul_le_mul_of_nonneg_left Hs J0.le
      linarith
    have h3 : 0 ≤ (i - d) * J * (c + k - 1) := mul_nonneg (mul_nonneg id.le J0.le) (by linarith)
    have h4 : J * ((i + f - 1 - d) * (J + c)) - J * ((i - d) * J) =
        (((J + c) * s0) * (i * c + J * d) - (1 - k) * (i * c + J * d)) + (i - d) * J * (c + k - 1) := by
      linear_combination (-(i * (J + c))) * e1 + (J * (J + c)) * e2
    have h5 : J * ((i - d) * J) ≤ J * ((i + f - 1 - d) * (J + c)) := by
      have := sub_nonneg.2 h2
      linarith
    exact le_of_mul_le_mul_left h5 J0
  have e0 : 0 < i + f - 1 - d := by linarith
  have h6 : (i - d) * J ≤ (i + f - 1 - d) * (1 + J * (1 - b)) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) e0.le)
  have h7 : J * ((i - d) * i) ≤ J * ((i + f - 1 - d) * (1 + i * (1 - b))) := by
    have h8 := mul_le_mul_of_nonneg_right h6 i0.le
    have h9 := mul_nonneg e0.le (sub_nonneg.2 iJ.le)
    linarith
  exact le_of_mul_le_mul_left h7 J0

/-- `b s1 ≥ h b R` with `h = d (a - 1) / (j b²)`: the last row of the view behind a vertex. -/
private theorem last_row {a b m i d f s1 R η : ℝ} (b0 : 0 < b) (b1 : b < 1) (i0 : 0 < i) (i1 : i < 1) (d0 : 0 < d) (a1 : 1 < a)
    (mb : m ≤ b) (di : d < i * b) (hR : R * (1 - i) = f - d * s1) (u : f * (a - 1) ≤ (1 - i) * m)
    (short : R ≤ a - m + b * s1) (eb : (i - d) * i ≤ (i + f - 1 - d) * (1 + i * (1 - b))) (e : 1 + d < i + f)
    (hη : η * ((1 - i) * b) = d * (a - 1)) (η1 : η < 1) : η * R ≤ b * s1 := by
  by_contra! q
  have j0 : 0 < 1 - i := sub_pos.2 i1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * ((1 - i) * b) = d := ⟨_, div_mul_cancel₀ _ (mul_pos j0 b0).ne'⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ * (1 - i) = f := ⟨_, div_mul_cancel₀ _ j0.ne'⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ * r = φ - 1 := by
    have r0 : 0 < r := pos_of_mul_pos_left (hr ▸ d0) (mul_pos j0 b0).le
    exact ⟨_, div_mul_cancel₀ _ r0.ne'⟩
  have r0 : 0 < r := pos_of_mul_pos_left (hr ▸ d0) (mul_pos j0 b0).le
  have eR : R = φ - r * (b * s1) := by
    refine mul_right_cancel₀ j0.ne' ?_
    linear_combination hR - hφ + (s1) * hr
  have eη : η = r * (a - 1) := by
    refine mul_right_cancel₀ (mul_pos j0 b0).ne' ?_
    linear_combination hη - (a - 1) * hr
  have rB : r * (a - 1) < 1 := eη ▸ η1
  have φe : φ = 1 + r * τ := by linear_combination -hτ
  have B0 : 0 < a - 1 := sub_pos.2 a1
  have φm : φ * (a - 1) ≤ m := by
    refine le_of_mul_le_mul_left ?_ j0
    have : (1 - i) * (φ * (a - 1)) = f * (a - 1) := by rw [← hφ]; ring
    linarith
  have φ1 : 1 < φ := by
    have : (1 - i) * 1 < (1 - i) * φ := by linarith
    exact lt_of_mul_lt_mul_left this j0.le
  have τ0 : 0 < τ := pos_of_mul_pos_left (show 0 < τ * r by linarith) r0.le
  have A : (b * s1) * (1 + r ^ 2 * (a - 1)) < r * (a - 1) * φ := by
    rw [eη, eR] at q; linarith
  have Bq : (φ - 1) * a ≤ (b * s1) * (1 + r) := by rw [eR] at short; linarith
  -- `τ ≥ (b + r (1 + b - b²)) / (1 + r (2 - b))`
  have T : b + r * (1 + b - b ^ 2) ≤ τ * (1 + r * (2 - b)) := by
    have id : r * (1 - i) * (1 - b) ≤ i - d := by
      have h1 : r * (1 - i) < i := by
        refine lt_of_mul_lt_mul_right ?_ b0.le
        linarith
      have h2 : 0 ≤ (i - r * (1 - i)) * (1 - b) := mul_nonneg (by linarith) (by linarith)
      have h3 : d = r * (1 - i) * b := by linear_combination -hr
      rw [h3]; nlinarith only [h1, b0, b1]
    have ir : r * (1 - i) < i := by
      refine lt_of_mul_lt_mul_right ?_ b0.le
      linarith
    have p : r * (1 + i * (1 - b)) ≤ i * (1 + r * (2 - b)) := by
      have e3 : i * (1 + r * (2 - b)) - r * (1 + i * (1 - b)) = i - r * (1 - i) := by ring
      linarith
    have ee : i + f - 1 - d = (1 - i) * (r * (τ - b)) := by
      linear_combination (-1) * hφ + (1 - i) * φe + hr
    have e0 : 0 < i + f - 1 - d := by linarith
    have D0 : 0 < 1 + i * (1 - b) := by
      have := mul_nonneg i0.le (show 0 ≤ 1 - b by linarith)
      linarith
    have D1 : 0 < 1 + r * (2 - b) := by
      have := mul_nonneg r0.le (show 0 ≤ 2 - b by linarith)
      linarith
    have h4 : r * (1 - i) * (1 - b) * r ≤ (i + f - 1 - d) * (1 + r * (2 - b)) := by
      refine le_of_mul_le_mul_right ?_ D0
      have h5 := mul_le_mul_of_nonneg_left p (show 0 ≤ r * (1 - i) * (1 - b) from mul_nonneg (mul_nonneg r0.le j0.le) (by linarith))
      have h6 := mul_le_mul_of_nonneg_right id (mul_nonneg i0.le D1.le)
      have h7 := mul_le_mul_of_nonneg_right eb D1.le
      linarith
    have h8 : r * (1 - b) ≤ (τ - b) * (1 + r * (2 - b)) := by
      refine le_of_mul_le_mul_left ?_ (mul_pos j0 r0)
      rw [ee] at h4; linarith
    linarith
  have τb : b ≤ τ := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 + r * (2 - b) by
      have := mul_nonneg r0.le (show 0 ≤ 2 - b by linarith)
      linarith)
    have h1 : b * (1 + r * (2 - b)) ≤ b + r * (1 + b - b ^ 2) := by
      have e3 : b + r * (1 + b - b ^ 2) - b * (1 + r * (2 - b)) = r * (1 - b) := by ring
      have := mul_nonneg r0.le (show 0 ≤ 1 - b by linarith)
      linarith
    linarith
  -- the quadratic in `B = a - 1`
  have g1 : τ * a * (1 + r ^ 2 * (a - 1)) < (a - 1) * (1 + r) * (1 + r * τ) := by
    have h1 := mul_le_mul_of_nonneg_right Bq (show 0 ≤ 1 + r ^ 2 * (a - 1) by
      have := mul_nonneg (sq_nonneg r) B0.le
      linarith)
    have h2 := mul_lt_mul_of_pos_right A (show 0 < 1 + r by linarith)
    have h3 : r * (τ * a * (1 + r ^ 2 * (a - 1))) < r * ((a - 1) * (1 + r) * (1 + r * τ)) := by
      rw [← hτ] at h1
      rw [φe] at h2
      linarith
    exact lt_of_mul_lt_mul_left h3 r0.le
  have X0 : 0 < 1 + r * τ := by
    have := mul_pos r0 τ0
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M * (1 + r * τ) = b := ⟨_, div_mul_cancel₀ _ X0.ne'⟩
  have BM : a - 1 ≤ M := by
    refine le_of_mul_le_mul_right ?_ X0
    rw [hM, ← φe]; linarith
  have rM : r * M ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ X0
    have e3 : r * M * (1 + r * τ) = r * b := by linear_combination r * hM
    have := mul_le_mul_of_nonneg_left τb r0.le
    linarith
  have g2 : τ * (M + 1) * (1 + r ^ 2 * M) < M * (1 + r) * (1 + r * τ) := by
    have h1 : r ^ 2 * (a - 1) * M ≤ 1 := by
      have M0 : 0 ≤ M := B0.le.trans BM
      have := mul_le_mul rB.le rM (mul_nonneg r0.le M0) zero_le_one
      linarith
    have h2 : 0 ≤ τ * (M - (a - 1)) * (1 - r ^ 2 * (a - 1) * M) := mul_nonneg (mul_nonneg τ0.le (by linarith)) (by linarith)
    have h3 := mul_lt_mul_of_pos_right g1 (show 0 < M from B0.trans_le BM)
    refine lt_of_mul_lt_mul_left (a := a - 1) ?_ B0.le
    linarith
  have P := poly (τ := τ) r0.le b0.le b1.le T
  have h4 := mul_lt_mul_of_pos_right g2 (pow_pos X0 2)
  have e5 : τ * (M + 1) * (1 + r ^ 2 * M) * (1 + r * τ) ^ 2 = τ * (1 + r * τ + b) * (1 + r * τ + r ^ 2 * b) := by rw [← hM]; ring
  have e6 : M * (1 + r) * (1 + r * τ) * (1 + r * τ) ^ 2 = (1 + r) * b * (1 + r * τ) ^ 2 := by rw [← hM]; ring
  linarith

/-! ## The four closers -/

/-- What holds in the region. -/
private structure Below (N : Nums) : Prop extends LoneHiddenFace.Facts N where
  blt : N.b < 1
  g : N.b * N.J + N.c ≤ 1
  u : N.f * (N.a - 1) ≤ (1 - N.i) * N.m
  e : 1 + N.d < N.i + N.f
  km : N.J * N.m < N.k
  y4 : 1 - N.c - N.k + N.J * (N.m - N.b) < 0
  Hs : N.H ≤ N.s0

/-- **`J + c = 1`**: views from the neighbors of the apices. -/
private theorem noExcess (R : N.Ring x U V) (F : Below N) (K : 0 < N.K) (A : N.J + N.c = 1) : Loc x := by
  have hσ : Function.Injective (![3, 4, 0, 1, 2, 6, 5] : Fin 7 → Fin 7) := by decide
  obtain ⟨a0, b0, m0, k0, i0, di, L0, D0⟩ := R.pos
  have B0 : 0 < N.b * (1 - N.i) - N.d * (N.a - 1) := K
  obtain ⟨G, hG⟩ : ∃ G, G * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u * N.b = N.m * G + 1 - N.a := ⟨_, div_mul_cancel₀ _ b0.ne'⟩
  have G0 : 0 < G := pos_of_mul_pos_left (hG ▸ B0) L0.le
  have h54 : x 5 - x 4 = view x 1 (-1) 0 := by unfold view; module
  have h63 : x 6 - x 3 = view x 0 0 1 := by unfold view; module
  have h64 : x 6 - x 4 = view x 0 (-1) 1 := by unfold view; module
  have h34 : x 3 - x 4 = view x 0 (-1) 0 := by unfold view; module
  have h24 : x 2 - x 4 = view x (1 / N.a) (-N.b / N.a - 1) (N.m / N.a) := by
    rw [diff R 2 4]; simp [cp, ce, cg]
  have h04 : x 0 - x 4 = view x N.J (N.c - 1) N.k := by
    rw [diff R 0 4]; simp [cp, ce, cg]
  have h10 : x 1 - x 0 = view x (N.i - N.J) (-N.d - N.c) (N.f - N.k) := by
    rw [diff R 1 0]; simp [cp, ce, cg]
  refine Loc.of_comp hσ (bipyramidWithViewsFromNeighborsToTheApexesIsLocallyRupert _ ![V 3, V 4, V 0, V 1, V 2] ![U 3, U 4, U 0, U 1, U 2]
    (normal_comp hσ R.b3 (by decide)) (normal_comp hσ R.b4 (by decide)) (normal_comp hσ R.b0 (by decide)) (normal_comp hσ R.b1 (by decide))
    (normal_comp hσ R.b2 (by decide)) (normal_comp hσ R.a3 (by decide)) (normal_comp hσ R.a4 (by decide)) (normal_comp hσ R.a0 (by decide))
    (normal_comp hσ R.a1 (by decide)) (normal_comp hσ R.a2 (by decide)) ?_ ?_ ?_ ?_ ?_)
  · change 0 ≤ det3 (x 6 - x 4) (x 5 - x 4) (x 3 - x 4) * det3 (x 6 - x 4) (x 5 - x 4) (x 2 - x 4)
    rw [h64, h54, h34, h24, det_view, det_view]
    have e : (0 * ((-1) * 0 - 0 * (-1)) - (-1) * (1 * 0 - 0 * 0) + 1 * (1 * (-1) - (-1) * 0) : ℝ) = -1 := by ring
    have e' : (0 * ((-1) * (N.m / N.a) - 0 * (-N.b / N.a - 1)) - (-1) * (1 * (N.m / N.a) - 0 * (1 / N.a)) + 1 * (1 * (-N.b / N.a - 1) - (-1) * (1 / N.a)) : ℝ) =
        -((N.a - 1 + N.b - N.m) / N.a) := by field_simp; ring
    rw [e, e']
    have w : 0 ≤ (N.a - 1 + N.b - N.m) / N.a := div_nonneg (by linarith [F.a1, F.mb]) a0.le
    have := mul_nonneg (mul_self_nonneg (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3))) w
    linarith
  · change 0 ≤ ⟪U 4, x 6 - x 3⟫
    obtain ⟨F4, hF⟩ : ∃ F4, F4 * N.k = 1 - N.J - N.c := ⟨_, div_mul_cancel₀ _ k0.ne'⟩
    have : F4 = 0 := (mul_eq_zero.1 (show F4 * N.k = 0 by linarith)).resolve_right k0.ne'
    obtain ⟨t, t0, h⟩ := f4 R hF
    rw [h63, h, this]; linarith
  · change 0 ≤ ⟪U 1, x 6 - x 3⟫
    rw [h63]
    obtain ⟨t, t0, h⟩ := f1 R hG hu
    rw [h]; exact mul_nonneg t0.le (by linarith)
  · change 0 < ⟪V 2, x 5 - x 4⟫
    rw [h54]
    refine form_pos (g2 R) ?_
    have : 1 < 1 / N.b := by rw [lt_div_iff₀ b0]; linarith [F.blt]
    linarith
  · refine Or.inr (Or.inr ?_)
    change det3 (x 0 - x 4) (x 1 - x 0) (x 5 - x 4) * det3 (x 0 - x 4) (x 1 - x 0) (x 6 - x 3) ≤ 0
    rw [h04, h10, h54, h63, det_view, det_view]
    have c1 : N.c = 1 - N.J := by linarith
    have e : (N.J * ((-N.d - N.c) * 0 - (N.f - N.k) * (-1)) - (N.c - 1) * ((N.i - N.J) * 0 - (N.f - N.k) * 1) + N.k * ((N.i - N.J) * (-1) - (-N.d - N.c) * 1) : ℝ) =
        N.k * (1 + N.d - N.i) := by rw [c1]; ring
    have e' : (N.J * ((-N.d - N.c) * 1 - (N.f - N.k) * 0) - (N.c - 1) * ((N.i - N.J) * 1 - (N.f - N.k) * 0) + N.k * ((N.i - N.J) * 0 - (-N.d - N.c) * 0) : ℝ) =
        -(N.J * (1 - N.i + N.d)) := by rw [c1]; ring
    rw [e, e']
    have J0 : 0 < N.J := i0.trans R.iJ
    have j : 0 < 1 - N.i + N.d := by linarith [R.iJ, R.J1, R.d0]
    have p : 0 ≤ N.k * (1 + N.d - N.i) * (N.J * (1 - N.i + N.d)) :=
      mul_nonneg (mul_nonneg k0.le (by linarith)) (mul_nonneg J0.le j.le)
    have := mul_nonneg (mul_self_nonneg (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3))) p
    linarith

/-- **`J + c > 1`, `k + (J + c - 1) v ≥ 0`**: a visible face at the apex vertex, in the numbering `2 1 0 4 3`. -/
private theorem visible (R : N.Ring x U V) (L : N.Label) (F : Below N) {v : ℝ}
    (hv : v * (N.i * N.b - N.d) = 1 - N.f - N.i * (N.a - N.m)) (A : 1 < N.J + N.c) (q : 0 ≤ N.k + (N.J + N.c - 1) * v) : Loc x := by
  have hσ : Function.Injective (![2, 1, 0, 4, 3, 5, 6] : Fin 7 → Fin 7) := by decide
  obtain ⟨a0, b0, m0, k0, i0, di, L0, D0⟩ := R.pos
  have J0 : 0 < N.J := i0.trans R.iJ
  have j0 : 0 < 1 - N.i := by linarith [R.iJ, R.J1]
  have mb := F.mb
  have b1 := F.blt
  have a1 := F.a1
  have e0 : 0 < N.i + N.f - 1 - N.d := by linarith [F.e]
  have ia : N.i * N.a < 1 := by
    by_contra! h
    have h1 : 1 - N.i ≤ N.i * (N.a - 1) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 L.f0.le
    have h3 := mul_le_mul_of_nonneg_left F.u i0.le
    have h4 : (1 - N.i) * N.f ≤ (1 - N.i) * (N.i * N.m) := by linarith
    have h5 := le_of_mul_le_mul_left h4 j0
    have h6 := mul_lt_mul_of_pos_right R.iJ m0
    linarith [F.km, F.fk]
  have A0 : N.a ≠ 0 := a0.ne'
  have J' : N.J ≠ 0 := J0.ne'
  set a' := 1 / N.J with ha'
  set b' := (N.J + N.c - 1 + N.k) / N.J with hb'
  set m' := N.k / N.J with hm'
  set d' := N.i + N.f - 1 - N.d with hd'
  set J₁ := 1 / N.a with hJ'
  set c' := (N.a - 1 + N.b - N.m) / N.a with hc'
  set k' := N.m / N.a with hk'
  have c'0 : 0 < c' := div_pos (by linarith) a0
  have J'0 : 0 < J₁ := div_pos one_pos a0
  have k'0 : 0 < k' := div_pos m0 a0
  have m'0 : 0 < m' := div_pos k0 J0
  have b'0 : 0 < b' := div_pos (by linarith) J0
  have iJ' : N.i < J₁ := by rw [hJ', lt_div_iff₀ a0]; exact ia
  have J'1 : J₁ < 1 := by rw [hJ', div_lt_one a0]; exact a1
  have C : x 2 - x 3 = (1 / N.a) • (x 5 - x 3) + (-(N.b / N.a)) • (x 4 - x 3) + (N.m / N.a) • (x 6 - x 3) := by
    have h : N.a • (x 2 - x 3) = (x 5 - x 3) - N.b • (x 4 - x 3) + N.m • (x 6 - x 3) := by rw [R.hm]; module
    have := congrArg (fun v => (1 / N.a) • v) h
    simp only [smul_smul, one_div, inv_mul_cancel₀ A0, one_smul] at this
    rw [this]
    module
  have s4 : ∀ j, x j - x 4 = (x j - x 3) - (x 4 - x 3) := fun j => (sub_sub_sub_cancel_right _ _ _).symm
  have s34 : x 3 - x 4 = -(x 4 - x 3) := (neg_sub _ _).symm
  have W : StoppedWall.Ring (fun j => x (![2, 1, 0, 4, 3, 5, 6] j)) ![U 1, U 0, U 4, U 3, U 2] ![V 1, V 0, V 4, V 3, V 2]
      a' b' m' N.i d' N.f J₁ c' k' := by
    refine ⟨normal_comp hσ R.a1 (by decide), normal_comp hσ R.a0 (by decide), normal_comp hσ R.a4 (by decide), normal_comp hσ R.a3 (by decide),
      normal_comp hσ R.a2 (by decide), normal_comp hσ R.b1 (by decide), normal_comp hσ R.b0 (by decide), normal_comp hσ R.b4 (by decide),
      normal_comp hσ R.b3 (by decide), normal_comp hσ R.b2 (by decide), ?_, ?_, ?_, c'0, e0, iJ', J'1⟩
    · change x 5 - x 4 = a' • (x 0 - x 4) + b' • (x 3 - x 4) - m' • (x 6 - x 4)
      rw [s34, s4 5, s4 0, s4 6, R.hA, ha', hb', hm']
      match_scalars <;> field_simp
      all_goals ring
    · change x 2 - x 4 = J₁ • (x 5 - x 4) + c' • (x 3 - x 4) + k' • (x 6 - x 4)
      rw [s34, s4 2, s4 5, s4 6, C, hJ', hc', hk']
      match_scalars <;> field_simp
      all_goals ring
    · change x 1 - x 4 = N.i • (x 5 - x 4) - d' • (x 3 - x 4) + N.f • (x 6 - x 4)
      rw [s34, s4 1, s4 5, s4 6, R.hB, hd']
      match_scalars <;> ring
  obtain ⟨Rv, H, s0, s1, G, Nv, u, v', Fv, I, Lt⟩ := exists_faceLetters W
  have jJ : 0 < 1 - J₁ := sub_pos.2 J'1
  have I' : I = 1 - N.b := by
    refine mul_right_cancel₀ J'0.ne' ?_
    rw [Lt.e046, hc', hk', hJ']; field_simp; ring
  have Fk : Fv * N.m = N.m - N.b := by
    have h := Lt.e045
    rw [hk', hJ', hc'] at h
    field_simp at h
    linarith
  have F0 : Fv ≤ 0 := by
    by_contra! h
    linarith [mul_pos h m0]
  have s1n : s1 ≤ 0 := by
    have D : 0 < c' * (1 - N.i) + d' * (1 - J₁) := add_pos (mul_pos c'0 j0) (mul_pos e0 jJ)
    have r : (1 - J₁) * N.f - (1 - N.i) * k' ≤ 0 := by
      have e : (1 - J₁) * N.f - (1 - N.i) * k' = (N.f * (N.a - 1) - (1 - N.i) * N.m) / N.a := by
        rw [hJ', hk']; field_simp
      rw [e]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [F.u]) a0.le
    have h := Lt.e015s
    by_contra! p
    linarith [mul_pos p D]
  -- `s0 (1 - v) = -v`
  have Dn : 0 < J₁ * d' + N.i * c' := add_pos (mul_pos J'0 e0) (mul_pos i0 c'0)
  have E : s0 * (J₁ * d' + N.i * c') = N.i * (1 - k') - J₁ * (1 - N.f) := by
    linear_combination N.i * Lt.e016A - J₁ * Lt.e016B
  have eD : (J₁ * d' + N.i * c') * N.a = (N.i * N.b - N.d) * (1 - v) := by
    rw [hJ', hd', hc']; field_simp; linear_combination hv
  have eN : (N.i * (1 - k') - J₁ * (1 - N.f)) * N.a = -v * (N.i * N.b - N.d) := by
    rw [hJ', hk']; field_simp; linear_combination hv
  have di' : 0 < N.i * N.b - N.d := sub_pos.2 di
  have v1 : 0 < 1 - v := pos_of_mul_pos_right (eD ▸ mul_pos Dn a0) di'.le
  have sv : s0 * (1 - v) = -v := by
    refine mul_right_cancel₀ di'.ne' ?_
    linear_combination (-s0) * eD + N.a * E + eN
  have s01 : s0 < 1 := by
    refine lt_of_mul_lt_mul_right ?_ v1.le
    linarith
  have z : b' * s0 ≤ m' := by
    have h : (N.J + N.c - 1 + N.k) * s0 ≤ N.k := by
      refine le_of_mul_le_mul_right ?_ v1
      have e : (N.J + N.c - 1 + N.k) * s0 * (1 - v) = (N.J + N.c - 1 + N.k) * -v := by rw [mul_assoc, sv]
      linarith
    rw [hb', hm', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h J0.le
  have H0 : 0 < H := by
    have e : J₁ * H = 1 - k' - c' * s0 := by linear_combination Lt.e016A
    have h1 : c' * s0 ≤ c' := by simpa using mul_le_mul_of_nonneg_left s01.le c'0.le
    have h2 : 0 < 1 - k' - c' := by
      have e2 : 1 - k' - c' = (1 - N.b) / N.a := by rw [hk', hc']; field_simp; ring
      rw [e2]; exact div_pos (by linarith) a0
    exact pos_of_mul_pos_right (e ▸ show 0 < 1 - k' - c' * s0 by linarith) J'0.le
  refine Loc.of_comp hσ (bipyramidWithAVisibleFaceAtTheApexVertexIsLocallyRupert _ a' b' m' N.i d' N.f J₁ c' k' Rv H s0 s1 G Nv u v' Fv I Lt
    (by rw [I']; linarith) ?_ ?_ ?_ z (.inl H0))
  · rw [hm', hb']; exact div_lt_div_of_pos_right (by linarith) J0
  · exact (mul_nonpos_of_nonneg_of_nonpos m'0.le F0).trans_lt b'0
  · exact (mul_nonpos_of_nonneg_of_nonpos b'0.le s1n).trans_lt m'0

/-- **`k + (J + c - 1) v < 0` and `R > a - w`**: a pentagon shadow along an apex edge, in the numbering `1 2 3 4 0` with the apices exchanged. -/
private theorem pentagon (R : N.Ring x U V) (L : N.Label) (F : Below N) (K : 0 < N.K) {v Rv : ℝ}
    (hv : v * (N.i * N.b - N.d) = 1 - N.f - N.i * (N.a - N.m)) (hR : Rv * (1 - N.J) = N.c * N.s1 + N.k)
    (A : 1 < N.J + N.c) (q : N.k + (N.J + N.c - 1) * v < 0) (long : N.a - N.m + N.b * N.s1 < Rv) : Loc x := by
  have hσ : Function.Injective (![1, 2, 3, 4, 0, 6, 5] : Fin 7 → Fin 7) := by decide
  obtain ⟨a0, b0, m0, k0, i0, di, L0, D0⟩ := R.pos
  have J0 : 0 < N.J := i0.trans R.iJ
  have j0 : 0 < 1 - N.i := by linarith [R.iJ, R.J1]
  have mb := F.mb
  have b1 := F.blt
  have a1 := F.a1
  have ck := F.ck
  have g := F.g
  have fk := F.fk
  have e0 : 0 < N.i + N.f - 1 - N.d := by linarith [F.e]
  have A0 : N.a ≠ 0 := a0.ne'
  have k' : N.k ≠ 0 := k0.ne'
  have T0 : 0 < N.J + N.c - 1 + N.k := by linarith
  have T' : N.J + N.c - 1 + N.k ≠ 0 := T0.ne'
  have W0 : 0 < N.a + N.b - N.m - 1 := by linarith
  -- `E1 < 0`
  have E1 : (N.f - 1) * (N.J + N.c - 1 + N.k) < (N.i + N.f - 1 - N.d) * N.k := by
    have id : N.i * (1 - N.b) < N.i - N.d := by linarith
    have h1 : (N.J + N.c - 1) * (N.f - 1) < N.k * (N.i - N.d) := by
      have kid : 0 < N.k * (N.i - N.d) := mul_pos k0 (by linarith [mul_pos i0 (sub_pos.2 b1)])
      rcases le_or_gt N.f 1 with f1 | f1
      · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ N.J + N.c - 1 by linarith) (show N.f - 1 ≤ 0 by linarith)
        linarith
      have h2 : N.J * (N.f - 1) - N.k * N.i ≤ 0 := by
        have e2 : J0 = J0 := rfl
        have e3 : N.J * (N.f - 1) - N.k * N.i = N.s0 * (N.d * N.J + N.i * N.c) - N.i := by
          linear_combination N.J * L.e2 - N.i * L.e1
        have h3 : N.s0 * (N.d * N.J + N.i * N.c) ≤ N.d * N.J + N.i * N.c := by
          have := mul_le_mul_of_nonneg_right F.s01.le (add_pos (mul_pos L.d0 J0) (mul_pos i0 L.c0)).le
          linarith
        have h4 := mul_le_mul_of_nonneg_left (show N.c ≤ 1 - N.b * N.J by linarith) i0.le
        have h5 := mul_lt_mul_of_pos_left di J0
        linarith
      have h6 := mul_le_mul_of_nonneg_right (show N.J + N.c - 1 ≤ N.J * (1 - N.b) by linarith) (show 0 ≤ N.f - 1 by linarith)
      have h7 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - N.b by linarith)
      have h8 := mul_lt_mul_of_pos_left id k0
      linarith
    linarith
  set a' := 1 + (N.J + N.c - 1) / N.k with ha'
  set b' := 1 / N.k with hb'
  set m' := N.J / N.k with hm'
  set c' := (N.i + N.f - 1 - N.d) / (N.J + N.c - 1 + N.k) with hc'
  set d' := (N.a + N.b - N.m - 1) / (N.a * (N.J + N.c - 1 + N.k)) with hd'
  set i' := N.m / N.a + d' * N.k with hi'
  set f' := 1 / N.a + d' * N.J with hf'
  set J₁ := N.f - c' * N.k with hJ'
  set k₁ := N.i - c' * N.J with hk'
  have c'0 : 0 < c' := div_pos e0 T0
  have d'0 : 0 < d' := div_pos W0 (mul_pos a0 T0)
  have C : x 2 - x 3 = (1 / N.a) • (x 5 - x 3) + (-(N.b / N.a)) • (x 4 - x 3) + (N.m / N.a) • (x 6 - x 3) := by
    have h : N.a • (x 2 - x 3) = (x 5 - x 3) - N.b • (x 4 - x 3) + N.m • (x 6 - x 3) := by rw [R.hm]; module
    have := congrArg (fun v => (1 / N.a) • v) h
    simp only [smul_smul, one_div, inv_mul_cancel₀ A0, one_smul] at this
    rw [this]
    module
  have s4 : ∀ j, x j - x 4 = (x j - x 3) - (x 4 - x 3) := fun j => (sub_sub_sub_cancel_right _ _ _).symm
  have s34 : x 3 - x 4 = -(x 4 - x 3) := (neg_sub _ _).symm
  -- `i' ≤ J'`
  have iJ' : i' ≤ J₁ := by
    have P : 0 ≤ (N.J + N.c - 1 + N.k) * (N.a * N.f - N.m) - N.k * ((N.a + N.b - N.m - 1) + N.a * (N.i + N.f - 1 - N.d)) := by
      have ia : N.i * N.a ≤ 1 := by
        by_contra! h
        have h1 : 1 - N.i ≤ N.i * (N.a - 1) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 L.f0.le
        have h3 := mul_le_mul_of_nonneg_left F.u i0.le
        have h4 : (1 - N.i) * N.f ≤ (1 - N.i) * (N.i * N.m) := by linarith
        have h5 := le_of_mul_le_mul_left h4 j0
        have h6 := mul_lt_mul_of_pos_right R.iJ m0
        linarith [F.km]
      have X4 : 0 ≤ N.k * (1 - N.b) + (N.a - N.m) * (N.J + N.c - 1) :=
        add_nonneg (mul_nonneg k0.le (by linarith)) (mul_nonneg (by linarith) (by linarith))
      have h1 := mul_nonneg X4 (sub_nonneg.2 ia)
      have h2 := mul_nonneg (mul_nonneg a0.le (show 0 ≤ -(N.k + (N.J + N.c - 1) * v) by linarith)) (sub_pos.2 di).le
      have e : (N.J + N.c - 1 + N.k) * (N.a * N.f - N.m) - N.k * ((N.a + N.b - N.m - 1) + N.a * (N.i + N.f - 1 - N.d)) =
          (N.k * (1 - N.b) + (N.a - N.m) * (N.J + N.c - 1)) * (1 - N.i * N.a) +
          N.a * (-(N.k + (N.J + N.c - 1) * v)) * (N.i * N.b - N.d) := by
        linear_combination N.a * (N.J + N.c - 1) * hv
      rw [e]; linarith
    have e : J₁ - i' = ((N.J + N.c - 1 + N.k) * (N.a * N.f - N.m) - N.k * ((N.a + N.b - N.m - 1) + N.a * (N.i + N.f - 1 - N.d))) /
        (N.a * (N.J + N.c - 1 + N.k)) := by
      rw [hJ', hi', hd', hc']; field_simp; ring
    have := div_nonneg P (mul_pos a0 T0).le
    linarith
  have J'1 : J₁ < 1 := by
    have e : 1 - J₁ = ((N.i + N.f - 1 - N.d) * N.k - (N.f - 1) * (N.J + N.c - 1 + N.k)) / (N.J + N.c - 1 + N.k) := by
      rw [hJ', hc']; field_simp; ring
    have := div_pos (sub_pos.2 E1) T0
    linarith
  have km' : k₁ ≤ J₁ * m' := by
    have e : J₁ * m' - k₁ = (N.J * N.f - N.i * N.k) / N.k := by
      rw [hJ', hm', hk']; field_simp; ring
    have h : 0 ≤ N.J * N.f - N.i * N.k := by
      have := mul_le_mul R.iJ.le fk.le k0.le J0.le
      linarith
    have := div_nonneg h k0.le
    linarith
  obtain ⟨F4, hF⟩ : ∃ F4, F4 * N.k = 1 - N.J - N.c := ⟨_, div_mul_cancel₀ _ k0.ne'⟩
  obtain ⟨I4, hI⟩ : ∃ I4, I4 * N.J = 1 - N.c - N.k := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
  obtain ⟨G, hG⟩ : ∃ G, G * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u * N.b = N.m * G + 1 - N.a := ⟨_, div_mul_cancel₀ _ b0.ne'⟩
  obtain ⟨Nv, hN⟩ : ∃ Nv, Nv * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 di).ne'⟩
  have hv' : v * N.b = Nv + N.m - N.a := by
    refine mul_right_cancel₀ (sub_pos.2 di).ne' ?_
    linear_combination N.b * hv - hN
  have G0 : 0 < G := pos_of_mul_pos_left (hG ▸ (show 0 < N.b * (1 - N.i) - N.d * (N.a - 1) from K)) L0.le
  -- the view `A - h Q - (1 - h) E`, `h` above `t = 1 - b J - c`
  set t := 1 - N.b * N.J - N.c with ht
  have t0 : 0 ≤ t := by linarith
  have y4 := F.y4
  have tk : 0 < N.k - t := by linarith [F.km, mul_pos J0 m0]
  have c1 : N.c - 1 = -(N.b * N.J) - t := by rw [ht]; ring
  have V1 : 0 < N.J * Nv + v * (N.c - 1 + t) + (N.k - t) := by
    have e : N.J * Nv + v * (N.c - 1 + t) + (N.k - t) = N.J * (N.a - N.m) + (N.k - t) := by
      rw [c1]; linear_combination (-N.J) * hv'
    rw [e]; exact add_pos (mul_pos J0 (by linarith)) tk
  have U1 : 0 < N.J + u * (N.c - 1 + t) + G * (N.k - t) := by
    have e : N.J + u * (N.c - 1 + t) + G * (N.k - t) = N.J * N.a + G * (N.k - t - N.J * N.m) := by
      rw [c1]; linear_combination (-N.J) * hu
    rw [e]
    exact add_pos (mul_pos J0 a0) (mul_pos G0 (by rw [ht]; linarith))
  have U2 : 0 < N.m / N.b * (N.c - 1 + t) + (N.k - t) := by
    have e : N.m / N.b * (N.c - 1 + t) = -(N.J * N.m) := by rw [c1]; field_simp; ring
    rw [e, ht]; linarith
  obtain ⟨η, η0, E1', E2', E3', E4'⟩ : ∃ η : ℝ, 0 < η ∧ 0 < N.k - t - η ∧ 0 < N.J * Nv + v * (N.c - 1 + (t + η)) + (N.k - (t + η)) ∧
      0 < N.J + u * (N.c - 1 + (t + η)) + G * (N.k - (t + η)) ∧ 0 < N.m / N.b * (N.c - 1 + (t + η)) + (N.k - (t + η)) := by
    have h : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ 0 < (N.k - t) + (-1) * η ∧
        0 < (N.J * Nv + v * (N.c - 1 + t) + (N.k - t)) + (v - 1) * η ∧
        0 < (N.J + u * (N.c - 1 + t) + G * (N.k - t)) + (u - G) * η ∧
        0 < (N.m / N.b * (N.c - 1 + t) + (N.k - t)) + (N.m / N.b - 1) * η :=
      (eventually_mem_nhdsWithin.mono fun _ h => h).and ((small _ _ tk).and ((small _ _ V1).and ((small _ _ U1).and (small _ _ U2))))
    obtain ⟨η, h0, h1, h2, h3, h4⟩ := h.exists
    exact ⟨η, h0, by linarith, by linarith, by linarith, by linarith⟩
  set h' := (t + η) / N.k with hh'
  have h'0 : 0 < h' := div_pos (by linarith) k0
  have h'1 : h' ≤ 1 := by rw [hh', div_le_one k0]; linarith
  refine Loc.of_comp hσ (bipyramidWithAPentagonShadowAlongAnApexEdgeIsLocallyRupert _ ![V 1, V 2, V 3, V 4, V 0] ![U 1, U 2, U 3, U 4, U 0]
    a' b' m' i' d' f' J₁ c' k₁ h'
    (normal_comp hσ R.b1 (by decide)) (normal_comp hσ R.b2 (by decide)) (normal_comp hσ R.b3 (by decide)) (normal_comp hσ R.b4 (by decide))
    (normal_comp hσ R.b0 (by decide)) (normal_comp hσ R.a1 (by decide)) (normal_comp hσ R.a2 (by decide)) (normal_comp hσ R.a3 (by decide))
    (normal_comp hσ R.a4 (by decide)) (normal_comp hσ R.a0 (by decide)) ?_ ?_ ?_ c'0 d'0 iJ' J'1 km' ?_ ?_ (.inr ?_) h'0 h'1 ?_)
  · change x 6 - x 4 = a' • (x 3 - x 4) + b' • (x 0 - x 4) - m' • (x 5 - x 4)
    rw [s34, s4 6, s4 0, s4 5, R.hA, ha', hb', hm']
    match_scalars <;> field_simp
    all_goals ring
  · change x 1 - x 4 = J₁ • (x 6 - x 4) + c' • (x 0 - x 4) + k₁ • (x 5 - x 4)
    rw [s4 1, s4 6, s4 0, s4 5, R.hA, R.hB, hJ', hk', hc']
    match_scalars <;> field_simp
    all_goals ring
  · change x 2 - x 4 = i' • (x 6 - x 4) - d' • (x 0 - x 4) + f' • (x 5 - x 4)
    rw [s4 2, s4 6, s4 0, s4 5, R.hA, C, hi', hf', hd']
    match_scalars <;> field_simp
    all_goals ring
  · change ⟪V 0, x 3 - x 4⟫ < 0
    rw [show x 3 - x 4 = view x 0 (-1) 0 by unfold view; module]
    refine form_neg (g0 R L.e1 L.e2) ?_
    linarith [L.s10, L.s01]
  · change 0 < ⟪U 0, x 2 - x 6⟫
    have e : x 2 - x 6 = view x (1 / N.a) (-(N.b / N.a)) (N.m / N.a - 1) := by
      rw [show x 2 - x 6 = (x 2 - x 3) - (x 6 - x 3) by module, C]; unfold view; module
    rw [e]
    refine form_pos (f0 R L.es hR) ?_
    have e2 : Rv * (1 / N.a) + N.s1 * -(N.b / N.a) + 1 * (N.m / N.a - 1) = (Rv - (N.a - N.m + N.b * N.s1)) / N.a := by
      field_simp; ring
    rw [e2]; exact div_pos (sub_pos.2 long) a0
  · change ⟪V 1, b' • (x 0 - x 4) - m' • (x 5 - x 4)⟫ ≤ 0
    have e : b' • (x 0 - x 4) - m' • (x 5 - x 4) = view x 0 ((N.J + N.c - 1) / N.k) 1 := by
      rw [s4 0, s4 5, R.hA, hb', hm']; unfold view
      match_scalars <;> field_simp
      all_goals ring
    rw [e]
    refine form_nonpos (g1 R hN hv') ?_
    have e2 : Nv * 0 + v * ((N.J + N.c - 1) / N.k) + 1 * 1 = (N.k + (N.J + N.c - 1) * v) / N.k := by field_simp; ring
    rw [e2]; exact div_nonpos_of_nonpos_of_nonneg q.le k0.le
  · change b' • (x 0 - x 4) - h' • (x 6 - x 4) ∈ closure {w | 0 < ⟪V 1, w⟫ ∧ ⟪V 2, w⟫ < 0 ∧ 0 < ⟪V 4, w⟫ ∧ 0 < ⟪U 1, w⟫ ∧
      ⟪U 2, w⟫ < 0 ∧ ⟪U 3, w⟫ < 0}
    have e : b' • (x 0 - x 4) - h' • (x 6 - x 4) = view x (N.J / N.k) ((N.c - 1 + (t + η)) / N.k) ((N.k - (t + η)) / N.k) := by
      rw [s4 0, s4 6, R.hA, hb', hh']; unfold view
      match_scalars <;> field_simp
      all_goals ring
    rw [e]
    have hc : Tendsto (fun ε : ℝ => view x (N.J / N.k) ((N.c - 1 + (t + η) + ε) / N.k) ((N.k - (t + η)) / N.k)) (𝓝[>] 0)
        (𝓝 (view x (N.J / N.k) ((N.c - 1 + (t + η)) / N.k) ((N.k - (t + η)) / N.k))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous fun ε : ℝ => view x (N.J / N.k) ((N.c - 1 + (t + η) + ε) / N.k) ((N.k - (t + η)) / N.k) := by
        unfold view; fun_prop
      simpa using this.tendsto 0
    refine mem_closure_of_tendsto hc ?_
    have neg2 : -(N.b * N.J + N.c - 1 + (t + η)) < 0 := by rw [ht]; linarith
    have small2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 0 < η + (-1) * ε ∧
        0 < (N.J * Nv + v * (N.c - 1 + (t + η)) + (N.k - (t + η))) + v * ε ∧
        0 < (N.J + u * (N.c - 1 + (t + η)) + G * (N.k - (t + η))) + u * ε ∧
        0 < (N.m / N.b * (N.c - 1 + (t + η)) + (N.k - (t + η))) + (N.m / N.b) * ε :=
      (eventually_mem_nhdsWithin.mono fun _ h => h).and ((small _ _ η0).and ((small _ _ E2').and ((small _ _ E3').and (small _ _ E4'))))
    refine small2.mono fun ε ⟨ε0, _, p1, p2, p3⟩ => ?_
    have pos : ∀ {z : ℝ}, 0 < z → 0 < z / N.k := fun h => div_pos h k0
    have neg : ∀ {z : ℝ}, 0 < z → -(z / N.k) < 0 := fun h => neg_neg_of_pos (pos h)
    refine ⟨form_pos (g1 R hN hv') ?_, form_neg (g2 R) ?_, form_pos (g4 R hI) ?_, form_pos (f1 R hG hu) ?_, form_neg (f2 R) ?_,
      form_neg (f3 R) ?_⟩
    · have e2 : Nv * (N.J / N.k) + v * ((N.c - 1 + (t + η) + ε) / N.k) + 1 * ((N.k - (t + η)) / N.k) =
          ((N.J * Nv + v * (N.c - 1 + (t + η)) + (N.k - (t + η))) + v * ε) / N.k := by field_simp; ring
      rw [e2]; exact pos p1
    · have e2 : (-1) * (N.J / N.k) + -(1 / N.b) * ((N.c - 1 + (t + η) + ε) / N.k) + 0 * ((N.k - (t + η)) / N.k) =
          -(((η + ε) / N.b) / N.k) := by rw [c1]; field_simp; ring
      rw [e2]; exact neg (div_pos (by linarith) b0)
    · have e2 : I4 * (N.J / N.k) + 1 * ((N.c - 1 + (t + η) + ε) / N.k) + 1 * ((N.k - (t + η)) / N.k) = ε / N.k := by
        field_simp; linear_combination hI
      rw [e2]; exact pos ε0
    · have e2 : 1 * (N.J / N.k) + u * ((N.c - 1 + (t + η) + ε) / N.k) + G * ((N.k - (t + η)) / N.k) =
          ((N.J + u * (N.c - 1 + (t + η)) + G * (N.k - (t + η))) + u * ε) / N.k := by field_simp; ring
      rw [e2]; exact pos p2
    · have e2 : 0 * (N.J / N.k) + -(N.m / N.b) * ((N.c - 1 + (t + η) + ε) / N.k) + (-1) * ((N.k - (t + η)) / N.k) =
          -(((N.m / N.b * (N.c - 1 + (t + η)) + (N.k - (t + η))) + (N.m / N.b) * ε) / N.k) := by field_simp; ring
      rw [e2]; exact neg p3
    · have e2 : 0 * (N.J / N.k) + 0 * ((N.c - 1 + (t + η) + ε) / N.k) + (-1) * ((N.k - (t + η)) / N.k) =
          -((N.k - t - η) / N.k) := by field_simp; ring
      rw [e2]; exact neg E1'

/-- **`R ≤ a - w`**: a view behind a vertex, in the numbering `2 3 4 0 1` with the apices exchanged. -/
private theorem behind (R : N.Ring x U V) (L : N.Label) (F : Below N) (K : 0 < N.K) {v Rv : ℝ}
    (hv : v * (N.i * N.b - N.d) = 1 - N.f - N.i * (N.a - N.m)) (hR : Rv * (1 - N.J) = N.c * N.s1 + N.k)
    (A : 1 ≤ N.J + N.c) (short : Rv ≤ N.a - N.m + N.b * N.s1) : Loc x := by
  have hσ : Function.Injective (![2, 3, 4, 0, 1, 6, 5] : Fin 7 → Fin 7) := by decide
  obtain ⟨a0, b0, m0, k0, i0, di, L0, D0⟩ := R.pos
  have J0 : 0 < N.J := i0.trans R.iJ
  have j0 : 0 < 1 - N.i := by linarith [R.iJ, R.J1]
  have J1 : 0 < 1 - N.J := sub_pos.2 R.J1
  have i1 : N.i < 1 := by linarith
  have mb := F.mb
  have b1 := F.blt
  have a1 := F.a1
  have g := F.g
  have A0 : N.a ≠ 0 := a0.ne'
  have B0 : N.b ≠ 0 := b0.ne'
  have s10 := L.s10
  have R1 : 1 < Rv := by
    have : (1 - N.J) * 1 < (1 - N.J) * Rv := by linarith [L.R1]
    exact lt_of_mul_lt_mul_left this J1.le
  have Rj : Rv * (1 - N.i) = N.f - N.d * N.s1 := by
    have h : (1 - N.J) * (Rv * (1 - N.i) - (N.f - N.d * N.s1)) = 0 := by linear_combination (1 - N.i) * hR + L.es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left J1.ne')
  have KK : 0 < N.b * (1 - N.i) - N.d * (N.a - 1) := K
  obtain ⟨G, hG⟩ : ∃ G, G * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u * N.b = N.m * G + 1 - N.a := ⟨_, div_mul_cancel₀ _ b0.ne'⟩
  obtain ⟨Nv, hN⟩ : ∃ Nv, Nv * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 di).ne'⟩
  have hv' : v * N.b = Nv + N.m - N.a := by
    refine mul_right_cancel₀ (sub_pos.2 di).ne' ?_
    linear_combination N.b * hv - hN
  obtain ⟨F4, hF⟩ : ∃ F4, F4 * N.k = 1 - N.J - N.c := ⟨_, div_mul_cancel₀ _ k0.ne'⟩
  obtain ⟨I4, hI⟩ : ∃ I4, I4 * N.J = 1 - N.c - N.k := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
  have G0 : 0 < G := pos_of_mul_pos_left (hG ▸ KK) L0.le
  have vs : v < N.s1 := by
    have h := L.v1
    refine lt_of_mul_lt_mul_right ?_ (sub_pos.2 di).le
    linarith
  -- `h = d (a - 1) / (j b²)`
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η * ((1 - N.i) * N.b) = N.d * (N.a - 1) := ⟨_, div_mul_cancel₀ _ (mul_pos j0 b0).ne'⟩
  have η0 : 0 ≤ η := by
    have : 0 ≤ η * ((1 - N.i) * N.b) := hη ▸ mul_nonneg L.d0.le (by linarith)
    exact nonneg_of_mul_nonneg_left this (mul_pos j0 b0)
  have η1 : η < 1 := by
    have : η * ((1 - N.i) * N.b) < 1 * ((1 - N.i) * N.b) := by linarith
    exact lt_of_mul_lt_mul_right this (mul_pos j0 b0).le
  have last : η * Rv ≤ N.b * N.s1 :=
    last_row b0 b1 i0 i1 L.d0 a1 mb di Rj F.u short
      (e_bound b1 i0 L.d0 R.iJ L.c0 L.e1 L.e2 F.Hs di F.ck g F.e) F.e hη η1
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h * N.b = η := ⟨_, div_mul_cancel₀ _ B0⟩
  have h0 : 0 ≤ h := nonneg_of_mul_nonneg_left (hh ▸ η0) b0
  have r1 : h * Rv ≤ N.s1 := by
    refine le_of_mul_le_mul_left ?_ b0
    have e : N.b * (h * Rv) = η * Rv := by rw [← hh]; ring
    linarith
  have hb : h < 1 / N.b := by
    rw [lt_div_iff₀ b0, hh]; exact η1
  have r2 : v - h * Nv ≤ N.s1 - h * Rv := by
    have Nlt : Nv < N.a - N.m + N.b * N.s1 := by
      have := mul_lt_mul_of_pos_left vs b0
      linarith
    have h1 := mul_le_mul_of_nonneg_left Nlt.le (show 0 ≤ 1 - η by linarith)
    have h2 := mul_le_mul_of_nonneg_left short η0
    have h3 : N.b * (v - h * Nv) = Nv + N.m - N.a - η * Nv := by rw [← hh]; linear_combination hv'
    have h4 : N.b * (N.s1 - h * Rv) = N.b * N.s1 - η * Rv := by rw [← hh]; ring
    refine le_of_mul_le_mul_left ?_ b0
    linarith
  have r3 : u - h ≤ G * (N.s1 - h * Rv) := by
    have w : N.m - N.b * N.s1 ≤ (N.a - 1) * Rv := by
      have h1 := mul_le_mul_of_nonneg_left R1.le (show 0 ≤ N.a - 1 by linarith)
      linarith
    have GR : G * Rv ≤ 1 := by
      have h1 : (N.b * (1 - N.i) - N.d * (N.a - 1)) * Rv ≤ N.b * N.f - N.d * N.m := by
        have h2 := mul_le_mul_of_nonneg_left w L.d0.le
        have e : (N.b * (1 - N.i) - N.d * (N.a - 1)) * Rv = N.b * (N.f - N.d * N.s1) - N.d * (N.a - 1) * Rv := by
          linear_combination N.b * Rj
        linarith
      refine le_of_mul_le_mul_right ?_ L0
      have e : G * Rv * (N.b * N.f - N.d * N.m) = (N.b * (1 - N.i) - N.d * (N.a - 1)) * Rv := by rw [← hG]; ring
      linarith
    have key : G * (N.m - N.b * N.s1 + η * Rv) ≤ N.a - 1 + η := by
      have e : N.m - N.b * N.s1 + η * Rv ≤ (N.a - 1 + η) * Rv := by linarith
      have h1 := mul_le_mul_of_nonneg_left e G0.le
      have h2 := mul_le_mul_of_nonneg_left GR (show 0 ≤ N.a - 1 + η by linarith)
      linarith
    have e : N.b * (G * (N.s1 - h * Rv) - (u - h)) = N.a - 1 + η - G * (N.m - N.b * N.s1 + η * Rv) := by
      rw [← hh]; linear_combination (-1) * hu
    have : 0 ≤ N.b * (G * (N.s1 - h * Rv) - (u - h)) := by linarith
    have := nonneg_of_mul_nonneg_right this b0
    linarith
  obtain ⟨κ, κ0, κ1, κ2, κ3⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ v - h * Nv ≤ κ ∧ u - h ≤ G * κ ∧ κ ≤ N.s1 - h * Rv := by
    refine ⟨max 0 (max (v - h * Nv) ((u - h) / G)), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _), ?_, ?_⟩
    · have : (u - h) / G ≤ max 0 (max (v - h * Nv) ((u - h) / G)) := le_trans (le_max_right _ _) (le_max_right _ _)
      rwa [div_le_iff₀' G0] at this
    · refine max_le (by linarith) (max_le r2 ?_)
      rwa [div_le_iff₀' G0]
  -- `ρ = -Y4 / a`
  set ρ := -(I4 - N.b + N.m) / N.a with hρ
  have IY : I4 - N.b + N.m < 0 := by
    have h1 : N.J * (I4 - N.b + N.m) < N.J * 0 := by
      have y4 := F.y4
      linarith
    exact lt_of_mul_lt_mul_left h1 J0.le
  have ρ0 : 0 ≤ ρ := div_nonneg (by linarith) a0.le
  have XY : 0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c) + (N.J + N.c - 1) * (1 - N.c - N.k + N.J * (N.m - N.b)) * (1 / N.J) := by
    have e : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) + (N.J + N.c - 1) * (1 - N.c - N.k + N.J * (N.m - N.b)) * (1 / N.J) =
        (1 - N.b * N.J - N.c) * (N.k + (N.J + N.c - 1)) / N.J := by
      field_simp; ring
    rw [e]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) J0.le
  have C : x 2 - x 3 = view x (1 / N.a) (-(N.b / N.a)) (N.m / N.a) := by
    have h : N.a • (x 2 - x 3) = (x 5 - x 3) - N.b • (x 4 - x 3) + N.m • (x 6 - x 3) := by rw [R.hm]; module
    have := congrArg (fun v => (1 / N.a) • v) h
    simp only [smul_smul, one_div, inv_mul_cancel₀ A0, one_smul] at this
    rw [this]; unfold view
    module
  have d32 : x 3 - x 2 = view x (-(1 / N.a)) (N.b / N.a) (-(N.m / N.a)) := by
    rw [show x 3 - x 2 = -(x 2 - x 3) by module, C]; unfold view; module
  have dq : ∀ (q : Fin 7) (p r s : ℝ), x q - x 3 = view x p r s → x q - x 2 = view x (p - 1 / N.a) (r + N.b / N.a) (s - N.m / N.a) := by
    intro q p r s e
    rw [show x q - x 2 = (x q - x 3) - (x 2 - x 3) by module, e, C]; unfold view; module
  have d62 := dq 6 0 0 1 (by unfold view; module)
  have d52 := dq 5 1 0 0 (by unfold view; module)
  have d42 := dq 4 0 1 0 (by unfold view; module)
  refine Loc.of_comp hσ (bipyramidWithAViewBehindAVertexIsLocallyRupert _ ![V 2, V 3, V 4, V 0, V 1] ![U 2, U 3, U 4, U 0, U 1]
    N.s1 N.a N.b N.m N.i N.d N.f h κ ρ
    (normal_comp hσ R.b2 (by decide)) (normal_comp hσ R.b3 (by decide)) (normal_comp hσ R.b4 (by decide)) (normal_comp hσ R.b0 (by decide))
    (normal_comp hσ R.b1 (by decide)) (normal_comp hσ R.a2 (by decide)) (normal_comp hσ R.a3 (by decide)) (normal_comp hσ R.a4 (by decide))
    (normal_comp hσ R.a0 (by decide)) (normal_comp hσ R.a1 (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ R.hm R.hB ρ0 (.inr ⟨?_, ?_, ?_⟩) h0 κ0 ?_ ?_ ?_ ?_ ?_)
  · change 0 < det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) * det3 (x 0 - x 3) (x 6 - x 3) (x 5 - x 3)
    have h4 : x 4 - x 3 = view x 0 1 0 := by unfold view; module
    have h5 : x 5 - x 3 = view x 1 0 0 := by unfold view; module
    have h6 : x 6 - x 3 = view x 0 0 1 := by unfold view; module
    have h0' : x 0 - x 3 = view x N.J N.c N.k := by rw [R.hA]; rfl
    rw [h4, h6, h0', h5]
    simp only [det_view]
    have := mul_pos (mul_self_pos.2 D0) L.c0
    ring_nf at this ⊢; linarith
  · change det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) * det3 (x 1 - x 3) (x 6 - x 3) (x 5 - x 3) < 0
    have h4 : x 4 - x 3 = view x 0 1 0 := by unfold view; module
    have h5 : x 5 - x 3 = view x 1 0 0 := by unfold view; module
    have h6 : x 6 - x 3 = view x 0 0 1 := by unfold view; module
    have h1' : x 1 - x 3 = view x N.i (-N.d) N.f := by rw [R.hB]; unfold view; module
    rw [h4, h6, h1', h5]
    simp only [det_view]
    have := mul_pos (mul_self_pos.2 D0) L.d0
    ring_nf at this ⊢; linarith
  · change ⟪U 0, N.s1 • (x 6 - x 3) - (x 4 - x 3)⟫ = 0
    rw [show N.s1 • (x 6 - x 3) - (x 4 - x 3) = view x 0 (-1) N.s1 by unfold view; module]
    obtain ⟨t, t0, h⟩ := f0 R L.es hR
    rw [h]; ring
  · change ⟪V 0, N.s1 • (x 6 - x 3) - (x 4 - x 3)⟫ < 0
    rw [show N.s1 • (x 6 - x 3) - (x 4 - x 3) = view x 0 (-1) N.s1 by unfold view; module]
    exact form_neg (g0 R L.e1 L.e2) (by linarith [L.s01])
  · change 0 < ⟪U 2, N.s1 • (x 6 - x 3) - (x 4 - x 3)⟫
    rw [show N.s1 • (x 6 - x 3) - (x 4 - x 3) = view x 0 (-1) N.s1 by unfold view; module]
    refine form_pos (f2 R) ?_
    have : N.s1 < N.m / N.b := by rw [lt_div_iff₀ b0]; linarith [L.mb]
    linarith
  · change ⟪U 0, x 3 - x 6⟫ < 0
    rw [show x 3 - x 6 = view x 0 0 (-1) by unfold view; module]
    exact form_neg (f0 R L.es hR) (by linarith)
  · change 0 ≤ ⟪V 4, (x 2 - x 3) + ρ • (x 6 - x 3)⟫
    rw [show (x 2 - x 3) + ρ • (x 6 - x 3) = view x (1 / N.a) (-(N.b / N.a)) (N.m / N.a + ρ) by rw [C]; unfold view; module]
    obtain ⟨t, t0, h⟩ := g4 R hI
    have e : I4 * (1 / N.a) + 1 * -(N.b / N.a) + 1 * (N.m / N.a + ρ) = 0 := by rw [hρ]; field_simp; ring
    rw [h]; beta_reduce; rw [e, mul_zero]
  · change 0 ≤ ⟪U 4, (x 2 - x 3) + ρ • (x 6 - x 3)⟫
    rw [show (x 2 - x 3) + ρ • (x 6 - x 3) = view x (1 / N.a) (-(N.b / N.a)) (N.m / N.a + ρ) by rw [C]; unfold view; module]
    obtain ⟨t, t0, h⟩ := f4 R hF
    rw [h]; refine mul_nonneg t0.le ?_
    have F4e : F4 = -(N.J + N.c - 1) / N.k := by rw [eq_div_iff k0.ne']; linarith
    have Ie : I4 = (1 - N.c - N.k) / N.J := by rw [eq_div_iff J0.ne']; linarith
    have e : 1 * (1 / N.a) + 1 * -(N.b / N.a) + F4 * (N.m / N.a + ρ) =
        ((1 - N.b) * N.k + N.m * (1 - N.J - N.c) + (N.J + N.c - 1) * (1 - N.c - N.k + N.J * (N.m - N.b)) * (1 / N.J)) / (N.a * N.k) := by
      rw [hρ, F4e, Ie]; field_simp; ring
    beta_reduce; rw [e]; exact div_nonneg XY (mul_pos a0 k0).le
  · change 0 < det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2) * det3 (x 4 - x 2) (x 6 - x 2) (x 5 - x 2)
    rw [d32, d62, d52, d42]
    simp only [det_view]
    have W0 : 0 < N.a + N.b - N.m - 1 := by linarith
    have := mul_pos (mul_self_pos.2 D0) (div_pos (mul_pos b0 W0) (mul_pos a0 a0))
    refine this.trans_le (le_of_eq ?_)
    field_simp
    ring
  · change ⟪V 2, (x 4 - x 3) - h • (x 5 - x 3) - κ • (x 6 - x 3)⟫ < 0
    rw [show (x 4 - x 3) - h • (x 5 - x 3) - κ • (x 6 - x 3) = view x (-h) 1 (-κ) by unfold view; module]
    exact form_neg (g2 R) (by linarith)
  · change ⟪V 1, (x 4 - x 3) - h • (x 5 - x 3) - κ • (x 6 - x 3)⟫ ≤ 0
    rw [show (x 4 - x 3) - h • (x 5 - x 3) - κ • (x 6 - x 3) = view x (-h) 1 (-κ) by unfold view; module]
    exact form_nonpos (g1 R hN hv') (by linarith)
  · change ⟪U 1, (x 4 - x 3) - h • (x 5 - x 3) - κ • (x 6 - x 3)⟫ ≤ 0
    rw [show (x 4 - x 3) - h • (x 5 - x 3) - κ • (x 6 - x 3) = view x (-h) 1 (-κ) by unfold view; module]
    exact form_nonpos (f1 R hG hu) (by linarith)
  · change 0 ≤ ⟪U 0, (x 4 - x 3) - h • (x 5 - x 3) - κ • (x 6 - x 3)⟫
    rw [show (x 4 - x 3) - h • (x 5 - x 3) - κ • (x 6 - x 3) = view x (-h) 1 (-κ) by unfold view; module]
    obtain ⟨t, t0, e⟩ := f0 R L.es hR
    rw [e]; exact mul_nonneg t0.le (by linarith)
  · have e : (1 - N.i) * h * N.b ^ 2 = (N.a - 1) * N.d := by
      rw [show (1 - N.i) * h * N.b ^ 2 = (h * N.b) * ((1 - N.i) * N.b) by ring, hh, hη]; ring
    exact e.ge

/-- The hypotheses of `e_bound` and `last_row` can hold together. -/
example : ((1 / 4 : ℝ) - 1 / 10) * (1 / 4) ≤ (1 / 4 + 1 - 1 - 1 / 10) * (1 + 1 / 4 * (1 - 1 / 2)) :=
  e_bound (b := 1 / 2) (J := 1 / 2) (c := 1 / 2) (k := 13 / 20) (H := 1 / 5) (s0 := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

example : (2 / 25 : ℝ) * (6 / 5) ≤ 1 / 2 * 1 :=
  last_row (a := 13 / 10) (m := 9 / 20) (i := 1 / 4) (d := 1 / 10) (f := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end LoneHiddenFaceBelowOne

open LoneHiddenFaceBelowOne LoneHiddenFace in
/-- **`Y4 < 0 ≤ X4`, `K > 0`, `b J + c ≤ 1`, `b < 1`.** -/
private theorem J_belowOne (R : N.Ring x U V) (L : N.Label) (K : 0 < N.K) (X : 0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c))
    (Y : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (b1 : N.b < 1) (g : N.b * N.J + N.c ≤ 1) : Loc x := by
  by_contra h
  have F := facts R L h K X
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have km : N.J * N.m < N.k := by linarith
  have e := e_pos R L h F b1
  have u := u_nonneg R L h F e km
  have G : Below N := { toFacts := F, blt := b1, g := g, u := u, e := e, km := km, y4 := Y, Hs := (noTwo R L h).edge45 b1 }
  have di : 0 < N.i * N.b - N.d := sub_pos.2 L.di
  obtain ⟨v, hv⟩ : ∃ v, v * (N.i * N.b - N.d) = 1 - N.f - N.i * (N.a - N.m) := ⟨_, div_mul_cancel₀ _ di.ne'⟩
  obtain ⟨Rv, hR⟩ : ∃ Rv, Rv * (1 - N.J) = N.c * N.s1 + N.k := ⟨_, div_mul_cancel₀ _ (sub_pos.2 L.J1).ne'⟩
  rcases F.Jc.lt_or_eq with A | A
  swap
  · exact h (noExcess R G K A.symm)
  rcases le_or_gt 0 (N.k + (N.J + N.c - 1) * v) with q | q
  · exact h (visible R L G hv A q)
  rcases lt_or_ge (N.a - N.m + N.b * N.s1) Rv with p | p
  · exact h (pentagon R L G K hv hR A q p)
  · exact h (behind R L G K hv hR F.Jc p)

/-- Only `046` hidden and `K > 0`, except `b = 1`, `J + c = 1`: without a passage near the trivial position. -/
private theorem bipyramid_locallyRupert_of_only_the_face_046_hidden {a b m i d f J c k H s0 s1 : ℝ}
    (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1) (K : 0 < b * (1 - i) - d * (a - 1))
    (X : 0 ≤ (1 - b) * k + m * (1 - J - c)) (Y : 1 - c - k + J * (m - b) < 0) (tie : ¬ (b = 1 ∧ J + c = 1)) : Loc x := by
  obtain ⟨U, V, R, L⟩ := exists_ring h
  rcases lt_or_ge 1 (b * J + c) with g | g
  · exact LoneHiddenFace.J_beyondOne R L K X Y g
  by_contra hx
  have F := LoneHiddenFace.facts R L hx K X
  rcases F.b1.lt_or_eq with b1 | b1
  · exact hx (J_belowOne R L K X Y b1 g)
  · have b1' : b = 1 := b1
    have Jc : J + c ≤ 1 := by rw [b1', one_mul] at g; exact g
    exact tie ⟨b1', le_antisymm Jc F.Jc⟩

end MinimalityExtra.PentagonalBipyramid

namespace MinimalityExtra

open PentagonalBipyramid

theorem bipyramidWithOnlyTheFace046HiddenAndTheFace125VisibleIsLocallyRupert :
    BipyramidWithOnlyTheFace046HiddenAndTheFace125VisibleIsLocallyRupert := by
  intro x a b m i d f J c k H s0 s1 h K X Y tie
  exact bipyramid_locallyRupert_of_only_the_face_046_hidden h (sub_pos.2 K) X Y tie

end MinimalityExtra
