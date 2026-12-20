module

import Mathlib

namespace Minimality.Cell1Rims

/-- R9p1 and R9p2 say x5 lies inside the quadrilateral 0-2-6-4 seen along b' = (1, o3, 0), so E9'
has the 4-rim 0-2-6-4 on Cell 1 (q, r < 1). -/
theorem R9p1 {a b c d e f s t o3 o4 : ℝ}
    (ht : 0 < t) (hb : 0 < b) (hc : 0 < c) (hr : s * c + t * f < 1)
    (ho3def : (1 - s * (1 - a) - t * (1 - d)) * o3 = (s * b + t * e) + (s * c + t * f) - 1)
    (ho4def : b * o4 = a + c - 1) (h34 : 1 < o3 * o4) (ho3 : 0 < o3)
    (hs : 0 < s) (hf : 0 < f) :
    0 < (c*e - b*f) + o3*(c*(1-d) - f*(1-a)) := by
  have hr0 : 0 < s * c + t * f := by positivity
  have key : t * ((c*e - b*f) + o3*(c*(1-d) - f*(1-a))) =
      (1 - (s*c+t*f)) * c * (1 + o3) + (s*c+t*f) * b * (o3*o4 - 1) := by
    linear_combination (-c) * ho3def + (-(s*c+t*f)*o3) * ho4def
  have : 0 < t * ((c*e - b*f) + o3*(c*(1-d) - f*(1-a))) := by
    rw [key]
    have h1 : 0 < 1 - (s*c+t*f) := by linarith
    have h2 : 0 < o3*o4 - 1 := by linarith
    positivity
  exact pos_of_mul_pos_right this ht.le

theorem R9p2 {a b c d e f s t o3 o4 : ℝ}
    (ht : 0 < t) (hb : 0 < b) (hst : 1 < s + t) (hr : s * c + t * f < 1)
    (ho3def : (1 - s * (1 - a) - t * (1 - d)) * o3 = (s * b + t * e) + (s * c + t * f) - 1)
    (ho4def : b * o4 = a + c - 1) (h34 : 1 < o3 * o4)
    (h236 : b + c - 1 < a * o3) :
    0 < (e - b) - (c*e - b*f) + o3*(a*(1-f) - d*(1-c)) := by
  have key : t * ((e - b) - (c*e - b*f) + o3*(a*(1-f) - d*(1-c))) =
      (1 - (s*c+t*f)) * (a*o3 - (b+c-1)) + (s+t-1) * b * (o3*o4 - 1) := by
    linear_combination (-(1-c)) * ho3def + (-(s+t-1)*o3) * ho4def
  have : 0 < t * ((e - b) - (c*e - b*f) + o3*(a*(1-f) - d*(1-c))) := by
    rw [key]
    have h1 : 0 < 1 - (s*c+t*f) := by linarith
    have h2 : 0 < o3*o4 - 1 := by linarith
    have h3 : 0 < a*o3 - (b+c-1) := by linarith
    have h4 : 0 < s+t-1 := by linarith
    positivity
  exact pos_of_mul_pos_right this ht.le

/-- R91 and R92 are the mirror for E9 at b = (1, 0, o3). -/
theorem R91 {a b c d e f s t o3 o5 : ℝ}
    (hs : 0 < s) (he : 0 < e) (hf : 0 < f) (ht : 0 < t) (hb : 0 < b) (hq : s * b + t * e < 1)
    (ho3def : (1 - s * (1 - a) - t * (1 - d)) * o3 = (s * b + t * e) + (s * c + t * f) - 1)
    (ho5def : f * o5 = d + e - 1) (h35 : 1 < o3 * o5) (ho3 : 0 < o3) :
    0 < (c*e - b*f) + o3*(e*(1-a) - b*(1-d)) := by
  have key : s * ((c*e - b*f) + o3*(e*(1-a) - b*(1-d))) =
      (1 - (s*b+t*e)) * e * (1 + o3) + (s*b+t*e) * f * (o3*o5 - 1) := by
    linear_combination (-e) * ho3def + (-(s*b+t*e)*o3) * ho5def
  have : 0 < s * ((c*e - b*f) + o3*(e*(1-a) - b*(1-d))) := by
    rw [key]
    have h1 : 0 < 1 - (s*b+t*e) := by linarith
    have h2 : 0 < o3*o5 - 1 := by linarith
    positivity
  exact pos_of_mul_pos_right this hs.le

theorem R92 {a b c d e f s t o3 o5 : ℝ}
    (hs : 0 < s) (hf : 0 < f) (hst : 1 < s + t) (hq : s * b + t * e < 1)
    (ho3def : (1 - s * (1 - a) - t * (1 - d)) * o3 = (s * b + t * e) + (s * c + t * f) - 1)
    (ho5def : f * o5 = d + e - 1) (h35 : 1 < o3 * o5)
    (h236' : e + f - 1 < d * o3) :
    0 < (c - f) - (c*e - b*f) + o3*(d*(1-b) - a*(1-e)) := by
  have key : s * ((c - f) - (c*e - b*f) + o3*(d*(1-b) - a*(1-e))) =
      (1 - (s*b+t*e)) * (d*o3 - (e+f-1)) + (s+t-1) * f * (o3*o5 - 1) := by
    linear_combination (-(1-e)) * ho3def + (-(s+t-1)*o3) * ho5def
  have : 0 < s * ((c - f) - (c*e - b*f) + o3*(d*(1-b) - a*(1-e))) := by
    rw [key]
    have h1 : 0 < 1 - (s*b+t*e) := by linarith
    have h2 : 0 < o3*o5 - 1 := by linarith
    have h3 : 0 < d*o3 - (e+f-1) := by linarith
    have h4 : 0 < s+t-1 := by linarith
    positivity
  exact pos_of_mul_pos_right this hs.le

end Minimality.Cell1Rims
