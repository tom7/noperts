module

public import Minimality.Type08S.C2K25Tie
public import Minimality.Type08S.C2K19B
public import Minimality.Type08S.P2LXcore

@[expose] public section

set_option maxHeartbeats 1000000
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000
set_option maxRecDepth 100000
open scoped RealInnerProductSpace
open Finset Filter
namespace Minimality
namespace Type08Sp
namespace C2

def k28b2rY (a e b6 g6 up uq ur : ℝ) : ZMod 5 → ℝ × ℝ × ℝ :=
  ![(0, 0, 0), (ur, 0, 0), ((1 + a) * ur - (1 + e) * up, -((1 + e) * uq), 1 + e),
    (-(g6 * up), b6 * ur - g6 * uq, g6), (0, ur, 0)]
def k28b2rYc' (a e up uq ur : ℝ) : ℝ × ℝ × ℝ := ((1 + a) * ur, (1 + e) * ur, 0)
def k28b2rYc (up uq : ℝ) : ℝ × ℝ × ℝ := (-up, -uq, 1)
theorem k28b2rY_0 : k28b2rY a e b6 g6 up uq ur 0 = (0, 0, 0) := rfl
theorem k28b2rY_1 : k28b2rY a e b6 g6 up uq ur 1 = (ur, 0, 0) := rfl
theorem k28b2rY_2 : k28b2rY a e b6 g6 up uq ur 2 = ((1 + a) * ur - (1 + e) * up, -((1 + e) * uq), 1 + e) := rfl
theorem k28b2rY_3 : k28b2rY a e b6 g6 up uq ur 3 = (-(g6 * up), b6 * ur - g6 * uq, g6) := rfl
theorem k28b2rY_4 : k28b2rY a e b6 g6 up uq ur 4 = (0, ur, 0) := rfl

theorem k28b2r_F_a_b1_d (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < 0 * up + (-1 + (-1)*e) * uq + 0 * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*e + 4*a*e^2 + 6*a*e^3 + 4*a*e^4 + a*e^5 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * rho + (a*e + 4*a*e^2 + 6*a*e^3 + 4*a*e^4 + a*e^5 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * M := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * (0 * up + (-1 + (-1)*e) * uq + 0 * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination (0) * hrel
  have h4 : 0 < e * (0 * up + (-1 + (-1)*e) * uq + 0 * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a_a1_d (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < 0 * up + ((-1)*g6) * uq + (b6) * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = ((-1)*a*b6*e + (-3)*a*b6*e^2 + (-3)*a*b6*e^3 + (-1)*a*b6*e^4 + a*e + 4*a*e^2 + 6*a*e^3 + 4*a*e^4 + a*e^5 + (-1)*b6*e + (-3)*b6*e^2 + (-3)*b6*e^3 + (-1)*b6*e^4 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * rho + (a*e + 4*a*e^2 + 6*a*e^3 + 4*a*e^4 + a*e^5 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * M := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * (0 * up + ((-1)*g6) * uq + (b6) * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination (0) * hrel
  have h4 : 0 < e * (0 * up + ((-1)*g6) * uq + (b6) * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a_b_d (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < 0 * up + 0 * uq + (1) * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*e + 3*a*e^2 + 3*a*e^3 + a*e^4 + e + 3*e^2 + 3*e^3 + e^4) * M := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * (0 * up + 0 * uq + (1) * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination (0) * hrel
  have h4 : 0 < e * (0 * up + 0 * uq + (1) * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a_c1_d (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < 0 * up + 0 * uq + (1 + e) * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*e + 4*a*e^2 + 6*a*e^3 + 4*a*e^4 + a*e^5 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * M := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * (0 * up + 0 * uq + (1 + e) * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination (0) * hrel
  have h4 : 0 < e * (0 * up + 0 * uq + (1 + e) * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a_c_d (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < 0 * up + (-1) * uq + 0 * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*e + 3*a*e^2 + 3*a*e^3 + a*e^4 + e + 3*e^2 + 3*e^3 + e^4) * rho + (a*e + 3*a*e^2 + 3*a*e^3 + a*e^4 + e + 3*e^2 + 3*e^3 + e^4) * M := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * (0 * up + (-1) * uq + 0 * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination (0) * hrel
  have h4 : 0 < e * (0 * up + (-1) * uq + 0 * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a_b1_a1 (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < ((-1)*b6 + (-1)*b6*e) * up + (-1 + (-1)*a*g6 + (-1)*e) * uq + (a*b6) * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*b6^2 + 3*a*b6^2*e + 3*a*b6^2*e^2 + a*b6^2*e^3 + a^2*b6^2 + 2*a^2*b6^2*e + a^2*b6^2*e^2) * kap + (a*b6^2 + 3*a*b6^2*e + 3*a*b6^2*e^2 + a*b6^2*e^3 + 2*a*e + 8*a*e^2 + 12*a*e^3 + 8*a*e^4 + 2*a*e^5 + a^2*b6^2 + 2*a^2*b6^2*e + a^2*b6^2*e^2 + a^2*e + 4*a^2*e^2 + 6*a^2*e^3 + 4*a^2*e^4 + a^2*e^5 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * rho + (2*a*e + 8*a*e^2 + 12*a*e^3 + 8*a*e^4 + 2*a*e^5 + a^2*e + 4*a^2*e^2 + 6*a^2*e^3 + 4*a^2*e^4 + a^2*e^5 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * M := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * (((-1)*b6 + (-1)*b6*e) * up + (-1 + (-1)*a*g6 + (-1)*e) * uq + (a*b6) * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination ((b6^2 + 2*b6^2*e + b6^2*e^2)) * hrel
  have h4 : 0 < e * (((-1)*b6 + (-1)*b6*e) * up + (-1 + (-1)*a*g6 + (-1)*e) * uq + (a*b6) * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a_b1_b (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < (-1 + (-1)*e) * up + (-1 + (-1)*e) * uq + (a) * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*b6 + 3*a*b6*e + 3*a*b6*e^2 + a*b6*e^3 + a^2*b6 + 2*a^2*b6*e + a^2*b6*e^2) * kap + (a*b6 + 3*a*b6*e + 3*a*b6*e^2 + a*b6*e^3 + 2*a*e + 7*a*e^2 + 9*a*e^3 + 5*a*e^4 + a*e^5 + a^2*b6 + 2*a^2*b6*e + a^2*b6*e^2 + a^2*e + 3*a^2*e^2 + 3*a^2*e^3 + a^2*e^4 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * rho + (2*a*e + 7*a*e^2 + 9*a*e^3 + 5*a*e^4 + a*e^5 + a^2*e + 3*a^2*e^2 + 3*a^2*e^3 + a^2*e^4 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * M := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * ((-1 + (-1)*e) * up + (-1 + (-1)*e) * uq + (a) * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination ((b6 + 2*b6*e + b6*e^2)) * hrel
  have h4 : 0 < e * ((-1 + (-1)*e) * up + (-1 + (-1)*e) * uq + (a) * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a_b1_c1 (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < (-1 + (-2)*e + (-1)*e^2) * up + (a + a*e) * uq + (a + a*e) * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*b6 + 4*a*b6*e + 6*a*b6*e^2 + 4*a*b6*e^3 + a*b6*e^4 + a^2*b6 + 3*a^2*b6*e + 3*a^2*b6*e^2 + a^2*b6*e^3) * kap + (a*b6 + 4*a*b6*e + 6*a*b6*e^2 + 4*a*b6*e^3 + a*b6*e^4 + a^2*b6 + 3*a^2*b6*e + 3*a^2*b6*e^2 + a^2*b6*e^3) * rho := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * ((-1 + (-2)*e + (-1)*e^2) * up + (a + a*e) * uq + (a + a*e) * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination ((b6 + 3*b6*e + 3*b6*e^2 + b6*e^3)) * hrel
  have h4 : 0 < e * ((-1 + (-2)*e + (-1)*e^2) * up + (a + a*e) * uq + (a + a*e) * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a_b1_c (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < 0 * up + (-1 + (-1)*a + (-1)*e) * uq + 0 * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (2*a*e + 7*a*e^2 + 9*a*e^3 + 5*a*e^4 + a*e^5 + a^2*e + 3*a^2*e^2 + 3*a^2*e^3 + a^2*e^4 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * rho + (2*a*e + 7*a*e^2 + 9*a*e^3 + 5*a*e^4 + a*e^5 + a^2*e + 3*a^2*e^2 + 3*a^2*e^3 + a^2*e^4 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * M := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * (0 * up + (-1 + (-1)*a + (-1)*e) * uq + 0 * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination (0) * hrel
  have h4 : 0 < e * (0 * up + (-1 + (-1)*a + (-1)*e) * uq + 0 * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a1_d_b1 (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < ((-1)*b6 + (-1)*b6*e) * up + ((-1)*a*g6 + (-1)*g6) * uq + (a*b6 + b6) * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*b6^2 + 3*a*b6^2*e + 3*a*b6^2*e^2 + a*b6^2*e^3 + a^2*b6^2 + 2*a^2*b6^2*e + a^2*b6^2*e^2) * kap + ((-1)*a*b6*e + (-3)*a*b6*e^2 + (-3)*a*b6*e^3 + (-1)*a*b6*e^4 + a*b6^2 + 3*a*b6^2*e + 3*a*b6^2*e^2 + a*b6^2*e^3 + 2*a*e + 8*a*e^2 + 12*a*e^3 + 8*a*e^4 + 2*a*e^5 + a^2*b6^2 + 2*a^2*b6^2*e + a^2*b6^2*e^2 + a^2*e + 4*a^2*e^2 + 6*a^2*e^3 + 4*a^2*e^4 + a^2*e^5 + (-1)*b6*e + (-3)*b6*e^2 + (-3)*b6*e^3 + (-1)*b6*e^4 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * rho + (2*a*e + 8*a*e^2 + 12*a*e^3 + 8*a*e^4 + 2*a*e^5 + a^2*e + 4*a^2*e^2 + 6*a^2*e^3 + 4*a^2*e^4 + a^2*e^5 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * M := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = (a*b6^2 + 5*a*b6^2*e + 10*a*b6^2*e^2 + 10*a*b6^2*e^3 + 5*a*b6^2*e^4 + a*b6^2*e^5 + a^2*b6^2 + 4*a^2*b6^2*e + 6*a^2*b6^2*e^2 + 4*a^2*b6^2*e^3 + a^2*b6^2*e^4) * kap + (3*a*b6*e*g6 + 12*a*b6*e^2*g6 + 18*a*b6*e^3*g6 + 12*a*b6*e^4*g6 + 3*a*b6*e^5*g6 + a*b6^2 + 6*a*b6^2*e + 14*a*b6^2*e^2 + 16*a*b6^2*e^3 + 9*a*b6^2*e^4 + 2*a*b6^2*e^5 + 2*a*e*g6^2 + 8*a*e^2*g6^2 + 12*a*e^3*g6^2 + 8*a*e^4*g6^2 + 2*a*e^5*g6^2 + 2*a^2*b6*e*g6 + 8*a^2*b6*e^2*g6 + 12*a^2*b6*e^3*g6 + 8*a^2*b6*e^4*g6 + 2*a^2*b6*e^5*g6 + a^2*b6^2 + 5*a^2*b6^2*e + 10*a^2*b6^2*e^2 + 10*a^2*b6^2*e^3 + 5*a^2*b6^2*e^4 + a^2*b6^2*e^5 + a^2*e*g6^2 + 4*a^2*e^2*g6^2 + 6*a^2*e^3*g6^2 + 4*a^2*e^4*g6^2 + a^2*e^5*g6^2 + b6*e*g6 + 4*b6*e^2*g6 + 6*b6*e^3*g6 + 4*b6*e^4*g6 + b6*e^5*g6 + e*g6^2 + 4*e^2*g6^2 + 6*e^3*g6^2 + 4*e^4*g6^2 + e^5*g6^2) * rho + (4*a*b6*e*g6 + 16*a*b6*e^2*g6 + 24*a*b6*e^3*g6 + 16*a*b6*e^4*g6 + 4*a*b6*e^5*g6 + 2*a*b6^2*e + 8*a*b6^2*e^2 + 12*a*b6^2*e^3 + 8*a*b6^2*e^4 + 2*a*b6^2*e^5 + 2*a*e*g6^2 + 8*a*e^2*g6^2 + 12*a*e^3*g6^2 + 8*a*e^4*g6^2 + 2*a*e^5*g6^2 + 2*a^2*b6*e*g6 + 8*a^2*b6*e^2*g6 + 12*a^2*b6*e^3*g6 + 8*a^2*b6*e^4*g6 + 2*a^2*b6*e^5*g6 + a^2*b6^2*e + 4*a^2*b6^2*e^2 + 6*a^2*b6^2*e^3 + 4*a^2*b6^2*e^4 + a^2*b6^2*e^5 + a^2*e*g6^2 + 4*a^2*e^2*g6^2 + 6*a^2*e^3*g6^2 + 4*a^2*e^4*g6^2 + a^2*e^5*g6^2 + 2*b6*e*g6 + 8*b6*e^2*g6 + 12*b6*e^3*g6 + 8*b6*e^4*g6 + 2*b6*e^5*g6 + b6^2*e + 4*b6^2*e^2 + 6*b6^2*e^3 + 4*b6^2*e^4 + b6^2*e^5 + e*g6^2 + 4*e^2*g6^2 + 6*e^3*g6^2 + 4*e^4*g6^2 + e^5*g6^2) * M := ⟨_, rfl⟩
  have h2 : 0 < R := by rw [hRd]; positivity
  have h1 : (1 + e) ^ 2 * L = R := by rw [hLd, hRd]; subst hg; ring
  have hL : 0 < L := pos_of_mul_pos_right (h1 ▸ h2) (sq_nonneg _)
  have h3 : e * (((-1)*b6 + (-1)*b6*e) * up + ((-1)*a*g6 + (-1)*g6) * uq + (a*b6 + b6) * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination ((b6^2 + 2*b6^2*e + b6^2*e^2)) * hrel
  have h4 : 0 < e * (((-1)*b6 + (-1)*b6*e) * up + ((-1)*a*g6 + (-1)*g6) * uq + (a*b6 + b6) * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a1_b_b1 (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < (1 + (-1)*b6 + (-1)*b6*e + e + (-1)*g6) * up + ((-1)*a*g6 + (-1)*g6) * uq + (-1 + (-1)*a + a*b6 + b6) * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + a^2*b6^2*e + a^2*b6^2*e^2) * kap + ((-2)*a*b6*e + (-5)*a*b6*e^2 + (-4)*a*b6*e^3 + (-1)*a*b6*e^4 + a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + 2*a*e + 8*a*e^2 + 12*a*e^3 + 8*a*e^4 + 2*a*e^5 + (-1)*a^2*b6*e + (-2)*a^2*b6*e^2 + (-1)*a^2*b6*e^3 + a^2*b6^2*e + a^2*b6^2*e^2 + a^2*e + 4*a^2*e^2 + 6*a^2*e^3 + 4*a^2*e^4 + a^2*e^5 + (-1)*b6*e + (-3)*b6*e^2 + (-3)*b6*e^3 + (-1)*b6*e^4 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * rho + (2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + e^2 + 3*e^3 + 3*e^4 + e^5) * M := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = (a*b6^2*e + 4*a*b6^2*e^2 + 6*a*b6^2*e^3 + 4*a*b6^2*e^4 + a*b6^2*e^5 + a^2*b6^2*e + 3*a^2*b6^2*e^2 + 3*a^2*b6^2*e^3 + a^2*b6^2*e^4) * kap + (2*a*b6*e*g6 + 9*a*b6*e^2*g6 + 15*a*b6*e^3*g6 + 11*a*b6*e^4*g6 + 3*a*b6*e^5*g6 + a*b6^2*e + 5*a*b6^2*e^2 + 9*a*b6^2*e^3 + 7*a*b6^2*e^4 + 2*a*b6^2*e^5 + 2*a*e*g6^2 + 8*a*e^2*g6^2 + 12*a*e^3*g6^2 + 8*a*e^4*g6^2 + 2*a*e^5*g6^2 + a^2*b6*e*g6 + 5*a^2*b6*e^2*g6 + 9*a^2*b6*e^3*g6 + 7*a^2*b6*e^4*g6 + 2*a^2*b6*e^5*g6 + a^2*b6^2*e + 4*a^2*b6^2*e^2 + 6*a^2*b6^2*e^3 + 4*a^2*b6^2*e^4 + a^2*b6^2*e^5 + a^2*e*g6^2 + 4*a^2*e^2*g6^2 + 6*a^2*e^3*g6^2 + 4*a^2*e^4*g6^2 + a^2*e^5*g6^2 + b6*e*g6 + 4*b6*e^2*g6 + 6*b6*e^3*g6 + 4*b6*e^4*g6 + b6*e^5*g6 + e*g6^2 + 4*e^2*g6^2 + 6*e^3*g6^2 + 4*e^4*g6^2 + e^5*g6^2) * rho + (4*a*b6*e^2*g6 + 12*a*b6*e^3*g6 + 12*a*b6*e^4*g6 + 4*a*b6*e^5*g6 + 2*a*b6^2*e^2 + 6*a*b6^2*e^3 + 6*a*b6^2*e^4 + 2*a*b6^2*e^5 + 2*a*e^2*g6^2 + 6*a*e^3*g6^2 + 6*a*e^4*g6^2 + 2*a*e^5*g6^2 + 2*a^2*b6*e^2*g6 + 6*a^2*b6*e^3*g6 + 6*a^2*b6*e^4*g6 + 2*a^2*b6*e^5*g6 + a^2*b6^2*e^2 + 3*a^2*b6^2*e^3 + 3*a^2*b6^2*e^4 + a^2*b6^2*e^5 + a^2*e^2*g6^2 + 3*a^2*e^3*g6^2 + 3*a^2*e^4*g6^2 + a^2*e^5*g6^2 + 2*b6*e^2*g6 + 6*b6*e^3*g6 + 6*b6*e^4*g6 + 2*b6*e^5*g6 + b6^2*e^2 + 3*b6^2*e^3 + 3*b6^2*e^4 + b6^2*e^5 + e^2*g6^2 + 3*e^3*g6^2 + 3*e^4*g6^2 + e^5*g6^2) * M := ⟨_, rfl⟩
  have h2 : 0 < R := by rw [hRd]; positivity
  have h1 : (1 + e) ^ 2 * L = R := by rw [hLd, hRd]; subst hg; ring
  have hL : 0 < L := pos_of_mul_pos_right (h1 ▸ h2) (sq_nonneg _)
  have h3 : e * ((1 + (-1)*b6 + (-1)*b6*e + e + (-1)*g6) * up + ((-1)*a*g6 + (-1)*g6) * uq + (-1 + (-1)*a + a*b6 + b6) * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination ((b6^2*e + b6^2*e^2)) * hrel
  have h4 : 0 < e * ((1 + (-1)*b6 + (-1)*b6*e + e + (-1)*g6) * up + ((-1)*a*g6 + (-1)*g6) * uq + (-1 + (-1)*a + a*b6 + b6) * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a1_c1_b1 (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < (1 + (-1)*b6 + (-1)*b6*e + 2*e + (-1)*e*g6 + e^2 + (-1)*g6) * up + (-1 + (-1)*a + (-1)*a*e + (-1)*e) * uq + (-1 + (-1)*a + (-1)*a*e + (-1)*e) * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (2*a*e + 8*a*e^2 + 12*a*e^3 + 8*a*e^4 + 2*a*e^5 + a^2*e + 4*a^2*e^2 + 6*a^2*e^3 + 4*a^2*e^4 + a^2*e^5 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * rho := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * ((1 + (-1)*b6 + (-1)*b6*e + 2*e + (-1)*e*g6 + e^2 + (-1)*g6) * up + (-1 + (-1)*a + (-1)*a*e + (-1)*e) * uq + (-1 + (-1)*a + (-1)*a*e + (-1)*e) * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination (0) * hrel
  have h4 : 0 < e * ((1 + (-1)*b6 + (-1)*b6*e + 2*e + (-1)*e*g6 + e^2 + (-1)*g6) * up + (-1 + (-1)*a + (-1)*a*e + (-1)*e) * uq + (-1 + (-1)*a + (-1)*a*e + (-1)*e) * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a1_b_d (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < ((-1)*g6) * up + 0 * uq + 0 * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*b6 + 3*a*b6*e + 3*a*b6*e^2 + a*b6*e^3 + (-1)*a*b6^2 + (-2)*a*b6^2*e + (-1)*a*b6^2*e^2 + a^2*b6 + 2*a^2*b6*e + a^2*b6*e^2 + (-1)*a^2*b6^2 + (-1)*a^2*b6^2*e) * kap + (a*b6 + 2*a*b6*e + a*b6*e^2 + (-1)*a*b6^2 + (-2)*a*b6^2*e + (-1)*a*b6^2*e^2 + a*e + 3*a*e^2 + 3*a*e^3 + a*e^4 + a^2*b6 + a^2*b6*e + (-1)*a^2*b6*e^2 + (-1)*a^2*b6*e^3 + (-1)*a^2*b6^2 + (-1)*a^2*b6^2*e + a^2*e + 3*a^2*e^2 + 3*a^2*e^3 + a^2*e^4) * rho := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = (4*a*b6*e*g6 + 6*a*b6*e^2*g6 + 4*a*b6*e^3*g6 + a*b6*e^4*g6 + a*b6*g6 + 3*a^2*b6*e*g6 + 3*a^2*b6*e^2*g6 + a^2*b6*e^3*g6 + a^2*b6*g6) * kap + (5*a*b6*e*g6 + 9*a*b6*e^2*g6 + 7*a*b6*e^3*g6 + 2*a*b6*e^4*g6 + a*b6*g6 + a*e*g6^2 + 3*a*e^2*g6^2 + 3*a*e^3*g6^2 + a*e^4*g6^2 + 4*a^2*b6*e*g6 + 6*a^2*b6*e^2*g6 + 4*a^2*b6*e^3*g6 + a^2*b6*e^4*g6 + a^2*b6*g6 + a^2*e*g6^2 + 3*a^2*e^2*g6^2 + 3*a^2*e^3*g6^2 + a^2*e^4*g6^2) * rho := ⟨_, rfl⟩
  have h2 : 0 < R := by rw [hRd]; positivity
  have h1 : (1 + e) ^ 2 * L = R := by rw [hLd, hRd]; subst hg; ring
  have hL : 0 < L := pos_of_mul_pos_right (h1 ▸ h2) (sq_nonneg _)
  have h3 : e * (((-1)*g6) * up + 0 * uq + 0 * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination ((b6 + 2*b6*e + b6*e^2 + (-1)*b6^2 + (-1)*b6^2*e)) * hrel
  have h4 : 0 < e * (((-1)*g6) * up + 0 * uq + 0 * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a_a1_b (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < ((-1)*g6) * up + ((-1)*g6) * uq + (-1 + b6) * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*b6 + 3*a*b6*e + 3*a*b6*e^2 + a*b6*e^3 + (-1)*a*b6^2 + (-2)*a*b6^2*e + (-1)*a*b6^2*e^2 + a^2*b6 + 2*a^2*b6*e + a^2*b6*e^2 + (-1)*a^2*b6^2 + (-1)*a^2*b6^2*e) * kap + (a*b6 + a*b6*e + (-2)*a*b6*e^2 + (-3)*a*b6*e^3 + (-1)*a*b6*e^4 + (-1)*a*b6^2 + (-2)*a*b6^2*e + (-1)*a*b6^2*e^2 + 2*a*e + 7*a*e^2 + 9*a*e^3 + 5*a*e^4 + a*e^5 + a^2*b6 + a^2*b6*e + (-1)*a^2*b6*e^2 + (-1)*a^2*b6*e^3 + (-1)*a^2*b6^2 + (-1)*a^2*b6^2*e + a^2*e + 3*a^2*e^2 + 3*a^2*e^3 + a^2*e^4 + (-1)*b6*e + (-3)*b6*e^2 + (-3)*b6*e^3 + (-1)*b6*e^4 + e + 4*e^2 + 6*e^3 + 4*e^4 + e^5) * rho + (a*e^2 + 3*a*e^3 + 3*a*e^4 + a*e^5 + e^2 + 3*e^3 + 3*e^4 + e^5) * M := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = (4*a*b6*e*g6 + 6*a*b6*e^2*g6 + 4*a*b6*e^3*g6 + a*b6*e^4*g6 + a*b6*g6 + 3*a^2*b6*e*g6 + 3*a^2*b6*e^2*g6 + a^2*b6*e^3*g6 + a^2*b6*g6) * kap + (6*a*b6*e*g6 + 13*a*b6*e^2*g6 + 13*a*b6*e^3*g6 + 6*a*b6*e^4*g6 + a*b6*e^5*g6 + a*b6*g6 + 2*a*e*g6^2 + 7*a*e^2*g6^2 + 9*a*e^3*g6^2 + 5*a*e^4*g6^2 + a*e^5*g6^2 + 4*a^2*b6*e*g6 + 6*a^2*b6*e^2*g6 + 4*a^2*b6*e^3*g6 + a^2*b6*e^4*g6 + a^2*b6*g6 + a^2*e*g6^2 + 3*a^2*e^2*g6^2 + 3*a^2*e^3*g6^2 + a^2*e^4*g6^2 + b6*e*g6 + 4*b6*e^2*g6 + 6*b6*e^3*g6 + 4*b6*e^4*g6 + b6*e^5*g6 + e*g6^2 + 4*e^2*g6^2 + 6*e^3*g6^2 + 4*e^4*g6^2 + e^5*g6^2) * rho + (2*a*b6*e^2*g6 + 6*a*b6*e^3*g6 + 6*a*b6*e^4*g6 + 2*a*b6*e^5*g6 + a*b6^2*e^2 + 3*a*b6^2*e^3 + 3*a*b6^2*e^4 + a*b6^2*e^5 + a*e^2*g6^2 + 3*a*e^3*g6^2 + 3*a*e^4*g6^2 + a*e^5*g6^2 + 2*b6*e^2*g6 + 6*b6*e^3*g6 + 6*b6*e^4*g6 + 2*b6*e^5*g6 + b6^2*e^2 + 3*b6^2*e^3 + 3*b6^2*e^4 + b6^2*e^5 + e^2*g6^2 + 3*e^3*g6^2 + 3*e^4*g6^2 + e^5*g6^2) * M := ⟨_, rfl⟩
  have h2 : 0 < R := by rw [hRd]; positivity
  have h1 : (1 + e) ^ 2 * L = R := by rw [hLd, hRd]; subst hg; ring
  have hL : 0 < L := pos_of_mul_pos_right (h1 ▸ h2) (sq_nonneg _)
  have h3 : e * (((-1)*g6) * up + ((-1)*g6) * uq + (-1 + b6) * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination ((b6 + 2*b6*e + b6*e^2 + (-1)*b6^2 + (-1)*b6^2*e)) * hrel
  have h4 : 0 < e * (((-1)*g6) * up + ((-1)*g6) * uq + (-1 + b6) * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a1_b_c (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < (1 + (-1)*b6 + (-1)*g6) * up + 0 * uq + 0 * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*b6*e + 2*a*b6*e^2 + a*b6*e^3 + a^2*b6*e + a^2*b6*e^2) * kap + (a*b6*e + 2*a*b6*e^2 + a*b6*e^3 + a*e^2 + 2*a*e^3 + a*e^4 + a^2*b6*e + a^2*b6*e^2 + a^2*e^2 + 2*a^2*e^3 + a^2*e^4) * rho := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * ((1 + (-1)*b6 + (-1)*g6) * up + 0 * uq + 0 * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination ((b6*e + b6*e^2)) * hrel
  have h4 : 0 < e * ((1 + (-1)*b6 + (-1)*g6) * up + 0 * uq + 0 * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_b_d_b1 (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < (-1 + (-1)*e) * up + 0 * uq + (1 + a) * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*b6 + 3*a*b6*e + 3*a*b6*e^2 + a*b6*e^3 + a^2*b6 + 2*a^2*b6*e + a^2*b6*e^2) * kap + (a*b6 + 3*a*b6*e + 3*a*b6*e^2 + a*b6*e^3 + a*e + 3*a*e^2 + 3*a*e^3 + a*e^4 + a^2*b6 + 2*a^2*b6*e + a^2*b6*e^2 + a^2*e + 3*a^2*e^2 + 3*a^2*e^3 + a^2*e^4) * rho + (2*a*e + 6*a*e^2 + 6*a*e^3 + 2*a*e^4 + a^2*e + 3*a^2*e^2 + 3*a^2*e^3 + a^2*e^4 + e + 3*e^2 + 3*e^3 + e^4) * M := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * ((-1 + (-1)*e) * up + 0 * uq + (1 + a) * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination ((b6 + 2*b6*e + b6*e^2)) * hrel
  have h4 : 0 < e * ((-1 + (-1)*e) * up + 0 * uq + (1 + a) * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_b_d_c1 (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < 0 * up + 0 * uq + (1 + a) * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (2*a*e + 6*a*e^2 + 6*a*e^3 + 2*a*e^4 + a^2*e + 3*a^2*e^2 + 3*a^2*e^3 + a^2*e^4 + e + 3*e^2 + 3*e^3 + e^4) * M := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * (0 * up + 0 * uq + (1 + a) * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination (0) * hrel
  have h4 : 0 < e * (0 * up + 0 * uq + (1 + a) * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_b_d_c (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) :
    0 < (-1) * up + 0 * uq + 0 * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (a*b6 + 2*a*b6*e + a*b6*e^2 + a^2*b6 + a^2*b6*e) * kap + (a*b6 + 2*a*b6*e + a*b6*e^2 + a*e + 2*a*e^2 + a*e^3 + a^2*b6 + a^2*b6*e + a^2*e + 2*a^2*e^2 + a^2*e^3) * rho := ⟨_, rfl⟩
  have hL : 0 < L := by
    have hb : b6 = 1 + e - g6 := by linarith
    rw [hLd]; first | positivity | (rw [hb]; ring_nf; positivity)
  have h3 : e * ((-1) * up + 0 * uq + 0 * ur) = w * L := by
    rw [hLd]; subst hg; subst hup huq hur; linear_combination ((b6 + b6*e)) * hrel
  have h4 : 0 < e * ((-1) * up + 0 * uq + 0 * ur) := by rw [h3]; positivity
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a1_c_b1 (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) (hL0 : 0 ≤ e * M + (g6 - 1) * rho) :
    0 < ((-1)*b6*e) * up + (1 + a + (-1)*a*g6 + (-1)*g6) * uq + (a*b6 + b6) * ur := by
  have hg : g6 = 1 + e - b6 := by linarith
  have h3 : e * (((-1)*b6*e) * up + (1 + a + (-1)*a*g6 + (-1)*g6) * uq + (a*b6 + b6) * ur) = w * ((a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + a^2*b6^2*e + a^2*b6^2*e^2) * kap + ((-2)*a*b6*e + (-5)*a*b6*e^2 + (-4)*a*b6*e^3 + (-1)*a*b6*e^4 + a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + 2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + (-1)*a^2*b6*e + (-2)*a^2*b6*e^2 + (-1)*a^2*b6*e^3 + a^2*b6^2*e + a^2*b6^2*e^2 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + (-1)*b6*e + (-3)*b6*e^2 + (-3)*b6*e^3 + (-1)*b6*e^4 + e^2 + 3*e^3 + 3*e^4 + e^5) * rho + (2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + e^2 + 3*e^3 + 3*e^4 + e^5) * M) := by
    subst hg; subst hup huq hur; linear_combination ((b6^2*e + b6^2*e^2)) * hrel
  have h5 : e * ((a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + a^2*b6^2*e + a^2*b6^2*e^2) * kap + ((-2)*a*b6*e + (-5)*a*b6*e^2 + (-4)*a*b6*e^3 + (-1)*a*b6*e^4 + a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + 2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + (-1)*a^2*b6*e + (-2)*a^2*b6*e^2 + (-1)*a^2*b6*e^3 + a^2*b6^2*e + a^2*b6^2*e^2 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + (-1)*b6*e + (-3)*b6*e^2 + (-3)*b6*e^3 + (-1)*b6*e^4 + e^2 + 3*e^3 + 3*e^4 + e^5) * rho + (2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + e^2 + 3*e^3 + 3*e^4 + e^5) * M) = e * (a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + a^2*b6^2*e + a^2*b6^2*e^2) * kap + (a*b6*e^3 + 2*a*b6*e^4 + a*b6*e^5 + a*b6^2*e^2 + 2*a*b6^2*e^3 + a*b6^2*e^4 + a^2*b6*e^3 + 2*a^2*b6*e^4 + a^2*b6*e^5 + a^2*b6^2*e^2 + a^2*b6^2*e^3) * rho + (2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + e^2 + 3*e^3 + 3*e^4 + e^5) * (e * M + (g6 - 1) * rho) := by
    subst hg; ring
  have h6 : 0 < e * ((a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + a^2*b6^2*e + a^2*b6^2*e^2) * kap + ((-2)*a*b6*e + (-5)*a*b6*e^2 + (-4)*a*b6*e^3 + (-1)*a*b6*e^4 + a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + 2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + (-1)*a^2*b6*e + (-2)*a^2*b6*e^2 + (-1)*a^2*b6*e^3 + a^2*b6^2*e + a^2*b6^2*e^2 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + (-1)*b6*e + (-3)*b6*e^2 + (-3)*b6*e^3 + (-1)*b6*e^4 + e^2 + 3*e^3 + 3*e^4 + e^5) * rho + (2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + e^2 + 3*e^3 + 3*e^4 + e^5) * M) := by
    rw [h5]
    have h7 : 0 < e * (a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + a^2*b6^2*e + a^2*b6^2*e^2) * kap := by positivity
    have h8 : 0 < (a*b6*e^3 + 2*a*b6*e^4 + a*b6*e^5 + a*b6^2*e^2 + 2*a*b6^2*e^3 + a*b6^2*e^4 + a^2*b6*e^3 + 2*a^2*b6*e^4 + a^2*b6*e^5 + a^2*b6^2*e^2 + a^2*b6^2*e^3) * rho := by positivity
    have h9 : 0 ≤ (2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + e^2 + 3*e^3 + 3*e^4 + e^5) * (e * M + (g6 - 1) * rho) := mul_nonneg (by positivity) hL0
    linarith
  have h10 : 0 < w * ((a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + a^2*b6^2*e + a^2*b6^2*e^2) * kap + ((-2)*a*b6*e + (-5)*a*b6*e^2 + (-4)*a*b6*e^3 + (-1)*a*b6*e^4 + a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + 2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + (-1)*a^2*b6*e + (-2)*a^2*b6*e^2 + (-1)*a^2*b6*e^3 + a^2*b6^2*e + a^2*b6^2*e^2 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + (-1)*b6*e + (-3)*b6*e^2 + (-3)*b6*e^3 + (-1)*b6*e^4 + e^2 + 3*e^3 + 3*e^4 + e^5) * rho + (2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + e^2 + 3*e^3 + 3*e^4 + e^5) * M) := by
    have : 0 < e * ((a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + a^2*b6^2*e + a^2*b6^2*e^2) * kap + ((-2)*a*b6*e + (-5)*a*b6*e^2 + (-4)*a*b6*e^3 + (-1)*a*b6*e^4 + a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + 2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + (-1)*a^2*b6*e + (-2)*a^2*b6*e^2 + (-1)*a^2*b6*e^3 + a^2*b6^2*e + a^2*b6^2*e^2 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + (-1)*b6*e + (-3)*b6*e^2 + (-3)*b6*e^3 + (-1)*b6*e^4 + e^2 + 3*e^3 + 3*e^4 + e^5) * rho + (2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + e^2 + 3*e^3 + 3*e^4 + e^5) * M) := h6
    by_contra hh; push Not at hh
    have hLin : ((a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + a^2*b6^2*e + a^2*b6^2*e^2) * kap + ((-2)*a*b6*e + (-5)*a*b6*e^2 + (-4)*a*b6*e^3 + (-1)*a*b6*e^4 + a*b6^2*e + 2*a*b6^2*e^2 + a*b6^2*e^3 + 2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + (-1)*a^2*b6*e + (-2)*a^2*b6*e^2 + (-1)*a^2*b6*e^3 + a^2*b6^2*e + a^2*b6^2*e^2 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + (-1)*b6*e + (-3)*b6*e^2 + (-3)*b6*e^3 + (-1)*b6*e^4 + e^2 + 3*e^3 + 3*e^4 + e^5) * rho + (2*a*e^2 + 6*a*e^3 + 6*a*e^4 + 2*a*e^5 + a^2*e^2 + 3*a^2*e^3 + 3*a^2*e^4 + a^2*e^5 + e^2 + 3*e^3 + 3*e^4 + e^5) * M) ≤ 0 := by
      by_contra h11; push Not at h11; linarith [mul_pos hw h11]
    linarith [mul_nonneg he.le (neg_nonneg.2 hLin)]
  have h4 : 0 < e * (((-1)*b6*e) * up + (1 + a + (-1)*a*g6 + (-1)*g6) * uq + (a*b6 + b6) * ur) := by rw [h3]; exact h10
  exact pos_of_mul_pos_right h4 he.le

theorem k28b2r_F_a1_b_c1 (a e b6 g6 up uq ur : ℝ)
    (hori : (1 - (1 + e)) * g6 * up + (1 + a) * g6 * uq + (1 + a) * (1 - b6) * ur < 0) :
    0 < (e*g6) * up + ((-1)*a*g6 + (-1)*g6) * uq + (-1 + (-1)*a + a*b6 + b6) * ur := by
  linarith

theorem k28b2r_min (a e b6 g6 w M rho kap up uq ur : ℝ) (ha : 0 < a) (he : 0 < e) (hb6 : 0 < b6) (hg6 : 0 < g6) (hs : b6 + g6 = 1 + e) (hw : 0 < w) (hM : 0 < M) (hr : 0 < rho) (hk : 0 < kap) (hrel : e * ((M + kap) * (M + rho) - M ^ 2) = a * (a + 1 + e) * w * (kap + rho)) (hup : up = ((-1)*M*b6*e*kap + (-1)*M*b6*e*rho + (-1)*M*b6*kap + (-1)*M*b6*rho + (-2)*a*e*rho*w + (-1)*a*e^2*rho*w + (-1)*a*rho*w + (-2)*a^2*e*rho*w + (-1)*a^2*e^2*rho*w + (-1)*a^2*rho*w + (-1)*b6*e*kap*rho + (-1)*b6*kap*rho)) (huq : uq = ((-3)*M*a*e*w + (-3)*M*a*e^2*w + (-1)*M*a*e^3*w + (-1)*M*a*w + (-3)*M*e*w + (-3)*M*e^2*w + (-1)*M*e^3*w + (-1)*M*w + (-3)*a*e*rho*w + (-3)*a*e^2*rho*w + (-1)*a*e^3*rho*w + (-1)*a*rho*w + (-3)*e*rho*w + (-3)*e^2*rho*w + (-1)*e^3*rho*w + (-1)*rho*w)) (hur : ur = (3*M*a*e*w + 3*M*a*e^2*w + M*a*e^3*w + M*a*w + 3*M*e*w + 3*M*e^2*w + M*e^3*w + M*w)) (hL0 : 0 ≤ e * M + (g6 - 1) * rho)
    (hori : (1 - (1 + e)) * g6 * up + (1 + a) * g6 * uq + (1 + a) * (1 - b6) * ur < 0) :
    (∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 →
      0 < (k28b2rY a e b6 g6 up uq ur (i + 1) - k28b2rY a e b6 g6 up uq ur i).1 *
          (k28b2rY a e b6 g6 up uq ur j - k28b2rY a e b6 g6 up uq ur i).2.1 -
        (k28b2rY a e b6 g6 up uq ur (i + 1) - k28b2rY a e b6 g6 up uq ur i).2.1 *
          (k28b2rY a e b6 g6 up uq ur j - k28b2rY a e b6 g6 up uq ur i).1) ∧
    (∀ t ∈ [k28b2rYc' a e up uq ur, k28b2rYc up uq], ∀ i : ZMod 5,
      0 < (k28b2rY a e b6 g6 up uq ur (i + 1) - k28b2rY a e b6 g6 up uq ur i).1 *
          (t - k28b2rY a e b6 g6 up uq ur i).2.1 -
        (k28b2rY a e b6 g6 up uq ur (i + 1) - k28b2rY a e b6 g6 up uq ur i).2.1 *
          (t - k28b2rY a e b6 g6 up uq ur i).1) := by
  have hur0 : 0 < ur := by rw [hur]; positivity
  have k28b2r_F_a_b1_d' := mul_pos hur0 (k28b2r_F_a_b1_d a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a_a1_d' := mul_pos hur0 (k28b2r_F_a_a1_d a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a_b_d' := mul_pos hur0 (k28b2r_F_a_b_d a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a_c1_d' := mul_pos hur0 (k28b2r_F_a_c1_d a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a_c_d' := mul_pos hur0 (k28b2r_F_a_c_d a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a_b1_a1' := mul_pos hur0 (k28b2r_F_a_b1_a1 a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a_b1_b' := mul_pos hur0 (k28b2r_F_a_b1_b a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a_b1_c1' := mul_pos hur0 (k28b2r_F_a_b1_c1 a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a_b1_c' := mul_pos hur0 (k28b2r_F_a_b1_c a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a1_d_b1' := mul_pos hur0 (k28b2r_F_a1_d_b1 a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a1_b_b1' := mul_pos hur0 (k28b2r_F_a1_b_b1 a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a1_c1_b1' := mul_pos hur0 (k28b2r_F_a1_c1_b1 a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a1_b_d' := mul_pos hur0 (k28b2r_F_a1_b_d a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a_a1_b' := mul_pos hur0 (k28b2r_F_a_a1_b a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a1_b_c' := mul_pos hur0 (k28b2r_F_a1_b_c a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_b_d_b1' := mul_pos hur0 (k28b2r_F_b_d_b1 a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_b_d_c1' := mul_pos hur0 (k28b2r_F_b_d_c1 a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_b_d_c' := mul_pos hur0 (k28b2r_F_b_d_c a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur)
  have k28b2r_F_a1_c_b1' := mul_pos hur0 (k28b2r_F_a1_c_b1 a e b6 g6 w M rho kap up uq ur ha he hb6 hg6 hs hw hM hr hk hrel hup huq hur hL0)
  have k28b2r_F_a1_b_c1' := mul_pos hur0 (k28b2r_F_a1_b_c1 a e b6 g6 up uq ur hori)
  obtain ⟨m0, m1, m2, m3, m4, p0, p1, p2, p3, p4⟩ := k19_z5
  constructor
  · intro i j h1 h2
    rcases z5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases z5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1
      | exact (h2 (by decide)).elim
      | (simp only [k28b2rY_0, k28b2rY_1, k28b2rY_2, k28b2rY_3, k28b2rY_4, p0, p1, p2, p3, p4,
          Prod.mk_sub_mk]
         linarith [k28b2r_F_a_b1_d', k28b2r_F_a_a1_d', k28b2r_F_a_b_d', k28b2r_F_a_c1_d', k28b2r_F_a_c_d', k28b2r_F_a_b1_a1', k28b2r_F_a_b1_b', k28b2r_F_a_b1_c1', k28b2r_F_a_b1_c', k28b2r_F_a1_d_b1', k28b2r_F_a1_b_b1', k28b2r_F_a1_c1_b1', k28b2r_F_a1_b_d', k28b2r_F_a_a1_b', k28b2r_F_a1_b_c', k28b2r_F_b_d_b1', k28b2r_F_b_d_c1', k28b2r_F_b_d_c', k28b2r_F_a1_c_b1', k28b2r_F_a1_b_c1'])
  · intro t ht i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      rcases z5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [k28b2rYc', k28b2rYc, k28b2rY_0, k28b2rY_1, k28b2rY_2, k28b2rY_3, k28b2rY_4, p0, p1, p2, p3, p4,
          Prod.mk_sub_mk]
       linarith [k28b2r_F_a_b1_d', k28b2r_F_a_a1_d', k28b2r_F_a_b_d', k28b2r_F_a_c1_d', k28b2r_F_a_c_d', k28b2r_F_a_b1_a1', k28b2r_F_a_b1_b', k28b2r_F_a_b1_c1', k28b2r_F_a_b1_c', k28b2r_F_a1_d_b1', k28b2r_F_a1_b_b1', k28b2r_F_a1_c1_b1', k28b2r_F_a1_b_d', k28b2r_F_a_a1_b', k28b2r_F_a1_b_c', k28b2r_F_b_d_b1', k28b2r_F_b_d_c1', k28b2r_F_b_d_c', k28b2r_F_a1_c_b1', k28b2r_F_a1_b_c1'])

end C2
end Type08Sp
end Minimality
