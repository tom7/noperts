module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Fifteen triangles of views for a solid with a three-fold axis

A view is written in the basis `p₀, p₁, p₂` of the edges at the apex. Up to the symmetries and the sign, it is a combination with coefficients `≥ 0` of
`(1,1,1)`, `(2,-1,-1)`, `(1,1,-2)`. `cover` cuts this cone into fifteen smaller cones, whose corners are linear in the parameters `x`, `z` of the solid:
a property that holds on each of the fifteen holds on the whole cone.
-/

@[expose] public section

namespace ThreefoldRigid

/-- The property `G` holds on the cone over `X`, `Y`, `Z`. -/
def Tri (G : (Fin 3 → ℝ) → Prop) (X Y Z : Fin 3 → ℝ) : Prop := ∀ l m n : ℝ, 0 ≤ l → 0 ≤ m → 0 ≤ n → G (l • X + m • Y + n • Z)

variable {G : (Fin 3 → ℝ) → Prop} {X Y Z D E T U : Fin 3 → ℝ}

theorem Tri.rot (h : Tri G X Y Z) : Tri G Y Z X := fun l m n hl hm hn => by
  convert h n l m hn hl hm using 1; module

theorem Tri.swap (h : Tri G X Y Z) : Tri G Y X Z := fun l m n hl hm hn => by
  convert h m l n hm hl hn using 1; module

/-- Cut a cone along a line from the corner `T` to a point `D` on the opposite side. -/
theorem Tri.split {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (e : s • D = a • X + b • Y) (h1 : Tri G X D T) (h2 : Tri G D Y T) :
    Tri G X Y T := by
  intro l m n hl hm hn
  have eD : D = (a / s) • X + (b / s) • Y := by
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← e, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rcases le_total (m * a) (l * b) with h | h
  · convert h1 (l - m * a / b) (m * s / b) n (by rw [sub_nonneg, div_le_iff₀ hb]; exact h) (by positivity) hn using 1
    rw [eD]; ext i; simp; field_simp; ring
  · convert h2 (l * s / a) (m - l * b / a) n (by positivity) (by rw [sub_nonneg, div_le_iff₀ ha]; exact h) hn using 1
    rw [eD]; ext i; simp; field_simp; ring

/-- A smaller cone: `E` lies in the side `Y Z`. -/
theorem Tri.shrink {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : E = a • Y + b • Z) (h : Tri G X Y Z) : Tri G X Y E ∧ Tri G X E Z := by
  subst e
  refine ⟨fun l m n hl hm hn => ?_, fun l m n hl hm hn => ?_⟩
  · convert h l (m + n * a) (n * b) hl (by positivity) (by positivity) using 1; module
  · convert h l (m * a) (m * b + n) hl (by positivity) (by positivity) using 1; module

/-- The other diagonal of a quadrilateral `X, Y, Z, U`. The diagonals `X Z` and `Y U` meet. -/
theorem Tri.flip {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (e : a • X + b • Z = c • Y + d • U)
    (h1 : Tri G X Y U) (h2 : Tri G Z Y U) : Tri G X Z Y ∧ Tri G X Z U := by
  obtain ⟨p1, p2⟩ := h1.shrink hc.le hd.le rfl
  obtain ⟨q1, q2⟩ := h2.shrink hc.le hd.le rfl
  have s : (1 : ℝ) • (c • Y + d • U) = a • X + b • Z := by rw [one_smul, e]
  exact ⟨Tri.split one_pos ha hb s p1.rot.swap.rot.rot q1.rot.rot.swap.rot.rot.swap.rot.rot.swap.rot.rot.swap.rot.rot, Tri.split one_pos ha hb s p2 q2.swap⟩

/-- The property holds on the cone, with the corners in any order. -/
local macro "tri " h:term : tactic =>
  `(tactic| first | exact $h | exact Tri.rot $h | exact Tri.rot (Tri.rot $h) | exact Tri.swap $h | exact Tri.rot (Tri.swap $h) | exact Tri.rot (Tri.rot (Tri.swap $h)))

/-- Cut a cone into three at a point `D` inside. -/
theorem Tri.fan {s a b c : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (e : s • D = a • X + b • Y + c • Z)
    (h1 : Tri G X Y D) (h2 : Tri G Y Z D) (h3 : Tri G X Z D) : Tri G X Y Z := by
  obtain ⟨p, q⟩ := h1.rot.rot.shrink ha.le hb.le rfl
  have e' : s • D = (1 : ℝ) • (a • X + b • Y) + c • Z := by rw [one_smul, e]
  refine Tri.split one_pos ha hb (one_smul ℝ (a • X + b • Y)) ?_ ?_
  · have := Tri.split (T := X) hs one_pos hc e' (by tri p) (by tri h3)
    tri this
  · have := Tri.split (T := Y) hs one_pos hc e' (by tri q) (by tri h2)
    tri this

/-- An identity between combinations of the corners. -/
local macro "corner" : tactic => `(tactic| (ext i; fin_cases i <;> simp <;> ring))

/-- **The cover.** The letters are the corners: `O, A, K, N, Q, R, W` are fixed, and `Z, H, U, C, B, M, P` depend on `x` and `z`. -/
theorem cover {x z : ℝ} (hz : 0 < z) (hx : x < 1) (h : 1 / 2 < x - z) (hW : 14 * z < 9 * (2 * x - 1)) {O A K N Q R W Z H U C B M P : Fin 3 → ℝ}
    (eO : O = ![1, 1, 1]) (eA : A = ![1, 0, 0]) (eK : K = ![1, 1, 0]) (eN : N = ![1, 0, -1]) (eQ : Q = ![2, -1, -1]) (eR : R = ![1, 1, -2])
    (eW : W = ![14, 9, 0]) (eZ : Z = ![2 * x - 1, z, 0]) (eH : H = ![2 * x - 1 - z, z, z]) (eU : U = ![2 * x - 1, 2 * x - 1, 2 * z])
    (eC : C = ![x, z, x - 1]) (eB : B = ![x + z, 0, x - 1]) (eM : M = ![x + z, x + z, 2 * (x - 1)]) (eP : P = ![1 + z, x - 1, x - 1])
    (AHZ : Tri G A H Z) (HZU : Tri G H Z U) (ZWU : Tri G Z W U) (WKU : Tri G W K U) (OHU : Tri G O H U) (BNC : Tri G B N C) (ABC : Tri G A B C)
    (ACZ : Tri G A C Z) (NRM : Tri G N R M) (NMC : Tri G N M C) (MKZ : Tri G M K Z) (MZC : Tri G M Z C) (PQN : Tri G P Q N) (PNB : Tri G P N B)
    (APB : Tri G A P B) : Tri G O Q R := by
  have p1 : 0 < 2 * x - 1 - 2 * z := by linarith
  have p2 : 0 < 2 * x - 1 - z := by linarith
  have p3 : 0 < 9 * (2 * x - 1) - 14 * z := sub_pos.2 hW
  have p4 : 0 < x - z := by linarith
  have p5 : 0 < 2 * x + z - 1 := by linarith
  have p6 : 0 < 1 - x := by linarith
  have p7 : 0 < x + z := by linarith
  have p8 : 0 < z * (2 * x - 1 + z) := mul_pos hz (by linarith)
  have p9 : 0 < (x - z) * (2 * x - 1 + z) := mul_pos p4 (by linarith)
  have p10 : 0 < (1 - x) * (x - z) := mul_pos p6 p4
  have p11 : 0 < (x - z) * (2 * x + z - 1) := mul_pos p4 p5
  have two : (0 : ℝ) < 2 := two_pos
  have three : (0 : ℝ) < 3 := three_pos
  have five : (0 : ℝ) < 5 := by norm_num
  have ZKU : Tri G Z K U := Tri.split p2 five p3 (by subst eW eZ eK; corner) ZWU WKU
  obtain ⟨OZH, OZU⟩ : Tri G O Z H ∧ Tri G O Z U := Tri.flip p8 p1 p2 hz (by subst eO eZ eH eU; corner) OHU (by tri HZU)
  have OKZ : Tri G O K Z := Tri.split (D := U) one_pos (mul_pos two hz) p1 (by subst eO eU eK; corner) (by tri OZU) (by tri ZKU)
  have OAZ : Tri G O A Z := Tri.split (D := H) one_pos hz p1 (by subst eO eA eH; corner) (by tri OZH) (by tri AHZ)
  have AKO : Tri G A K O := Tri.split (D := Z) one_pos p2 hz (by subst eA eK eZ; corner) (by tri OAZ) (by tri OKZ)
  obtain ⟨AMC, AMZ⟩ : Tri G A M C ∧ Tri G A M Z := Tri.flip p9 hz (mul_pos two hz) p4 (by subst eA eM eC eZ; corner) ACZ (by tri MZC)
  have AKM : Tri G A K M := Tri.split (D := Z) one_pos p2 hz (by subst eA eK eZ; corner) (by tri AMZ) (by tri MKZ)
  have ANC : Tri G A N C := Tri.split (D := B) one_pos p5 p6 (by subst eA eN eB; corner) ABC BNC
  have ANM : Tri G A N M := Tri.fan (D := C) p7 p11 p10 hz (by subst eA eN eM eC; corner) ANC NMC AMC
  obtain ⟨ARN, ARM⟩ : Tri G A R N ∧ Tri G A R M :=
    Tri.flip (mul_pos two p5) p7 (mul_pos two p5) one_pos (by subst eA eR eN eM; corner) ANM (by tri NRM)
  have KRA : Tri G K R A := Tri.split (D := M) one_pos p5 p6 (by subst eK eR eM; corner) (by tri AKM) (by tri ARM)
  have ANP : Tri G A N P := Tri.split (D := B) one_pos p5 p6 (by subst eA eN eB; corner) (by tri APB) (by tri PNB)
  have AQN : Tri G A Q N := Tri.split (D := P) one_pos p5 p6 (by subst eA eQ eP; corner) (by tri ANP) PQN
  have QRA : Tri G Q R A := Tri.split (D := N) three one_pos one_pos (by subst eQ eR eN; corner) (by tri AQN) (by tri ARN)
  have ORA : Tri G O R A := Tri.split (D := K) three two one_pos (by subst eO eR eK; corner) (by tri AKO) KRA
  exact Tri.split (D := A) three one_pos one_pos (by subst eO eQ eA; corner) (by tri ORA) (by tri QRA)

end ThreefoldRigid
