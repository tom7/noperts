module

public import MinimalityExtra.ThreefoldOneFront

/-!
# Solids with seven faces, a threefold axis and a hexagon on the axis

These are the solids `sevenFaces g β s h` with `1 < g < (2 - s) ^ 2 / (1 - s + s * s)`: a triangular pyramid with its three lower corners cut off. The
vertices are the apex, three points on the upper edges and six points of the plane `z = 0`. Instead of `g` the parameter is `c` with
`g q = q + 3 c (1 - s)`, where `q = 1 - s + s * s`, so that `0 < c < 1`. The polynomials, the boxes and the witnesses are those of `ThreefoldBoxes`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.ThreefoldHexagon
open ThreefoldBoxes

section Rows
variable {R : Type} [Add R] [Sub R] [Mul R] [IntCast R]

/-- The parameters: `a` is `c`, `g` is `c (1 - s)`, and `h` is `g q + b m` for the number `g` of `sevenFaces`. -/
def hexPar (c b s : R) : Par R :=
  let m := ((2 : ℤ) : R) - s
  let q := ((1 : ℤ) : R) - s + s * s
  let u := c * (((1 : ℤ) : R) - s)
  ⟨c, b, ((1 : ℤ) : R), s, m, q, q + ((3 : ℤ) : R) * u + b * m, u, b⟩

/-- The vertices, with a common denominator as the fourth coordinate. -/
def vert (P : Par R) (v : ℕ) : R × R × R × R :=
  let A := twice (((1 : ℤ) : R) + P.g)
  let B := twice (P.s + twice P.g)
  let C := twice (((1 : ℤ) : R) - P.a)
  let D := twice (P.s - twice P.a)
  let H := twice P.h
  let z := ((3 : ℤ) : R) * ((((1 : ℤ) : R) - P.a) * (((1 : ℤ) : R) - P.s))
  let w := P.m * (P.m + P.b)
  let o := ((0 : ℤ) : R)
  match v with
  | 0 => (o, o, ((1 : ℤ) : R), ((1 : ℤ) : R))
  | 1 => (A, B, o, P.m)
  | 2 => (o - B, A - B, o, P.m)
  | 3 => (B - A, o - A, o, P.m)
  | 4 => (o - D, C - D, o, P.m)
  | 5 => (D - C, o - C, o, P.m)
  | 6 => (C, D, o, P.m)
  | 7 => (H, H, z, w)
  | 8 => (o - H, o, z, w)
  | _ => (o, o - H, z, w)

/-- The three faces of a vertex. -/
def faces : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 2)
  | 1 => (0, 3, 6)
  | 2 => (1, 4, 6)
  | 3 => (2, 5, 6)
  | 4 => (1, 3, 6)
  | 5 => (2, 4, 6)
  | 6 => (0, 5, 6)
  | 7 => (0, 1, 3)
  | 8 => (1, 2, 4)
  | _ => (2, 0, 5)
end Rows

def vertOK (P : Par TM) (l : TM) (W : Wit TM) (fr : ℕ → Bool) (v : ℕ) : Bool :=
  let F := faces v
  if fr F.1 = fr F.2.1 ∧ fr F.2.1 = fr F.2.2 then true else
    let M := vel l W (vert P v)
    let p₁ := wall P W F.1
    let p₂ := wall P W F.2.1
    let p₃ := wall P W F.2.2
    let m₁ := pair (cov P F.1) M
    let m₂ := pair (cov P F.2.1) M
    let m₃ := pair (cov P F.2.2) M
    rowOK (fr F.1) (fr F.2.1) p₁ p₂ m₁ m₂ && (rowOK (fr F.2.1) (fr F.2.2) p₂ p₃ m₂ m₃ && rowOK (fr F.1) (fr F.2.2) p₁ p₃ m₁ m₃)

/-- Some view has the front faces `fr` and a strictly inward motion: the inequalities. -/
def Free (P : Par ℝ) (l : ℝ) (W : Wit ℝ) (fr : ℕ → Bool) : Prop :=
  (∀ f < 7, if fr f then 0 < wall P W f else wall P W f < 0) ∧
  ∀ v < 10, ∀ f g : ℕ, (f = (faces v).1 ∨ f = (faces v).2.1 ∨ f = (faces v).2.2) →
    (g = (faces v).1 ∨ g = (faces v).2.1 ∨ g = (faces v).2.2) → fr f = true → fr g = false →
    wall P W f * pair (cov P g) (vel l W (vert P v)) - wall P W g * pair (cov P f) (vel l W (vert P v)) < 0

section Sound
open TM
variable {t : ℕ → ℝ} (ht : ∀ i, |t i| ≤ 1)
include ht

theorem relP {c b s : TM} {c' b' s' : ℝ} (hc : Rel t c c') (hb : Rel t b b') (hs : Rel t s s') :
    RelP t (hexPar c b s) (hexPar c' b' s') := by
  constructor <;> (simp only [hexPar]; rel)

theorem relVert {P : Par TM} {Q : Par ℝ} (h : RelP t P Q) (v : ℕ) : Rel4 t (vert P v) (vert Q v) := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  unfold vert
  dsimp only
  split <;> (refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rel)

theorem free_of_check {P : Par TM} {Q : Par ℝ} {l : TM} {l' : ℝ} {W : Wit TM} {X : Wit ℝ} {fr : ℕ → Bool} (h : RelP t P Q)
    (hl : Rel t l l') (hW : RelW t W X) (h1 : ∀ f < 7, wallOK P W fr f = true) (h2 : ∀ v < 10, vertOK P l W fr v = true) :
    Free Q l' X fr := by
  refine ⟨fun f hf => ?_, fun v hv f g hf hg hfr hgr => ?_⟩
  · have h3 := h1 f hf
    have h4 := relWall ht h hW f
    unfold wallOK at h3
    split at h3
    · rename_i h5; simp only [h5, ite_true]
      have := Rel.neg_of_isNeg ht ((Rel.int 0).sub h4) h3
      push_cast at this; linarith
    · rename_i h5; simp only [h5]
      exact Rel.neg_of_isNeg ht h4 h3
  · have h3 := h2 v hv
    have hM := relVel ht hl hW (relVert ht h v)
    have hw := relWall ht h hW
    have hp := fun f => relPair ht (relCov ht h f) hM
    unfold vertOK at h3
    dsimp only at h3
    split at h3
    · rename_i h5
      rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl <;> simp_all
    · simp only [Bool.and_eq_true] at h3
      obtain ⟨r1, r2, r3⟩ := h3
      have r1 := rowOK_sound ht (hw _) (hw _) (hp _) (hp _) r1
      have r2 := rowOK_sound ht (hw _) (hw _) (hp _) (hp _) r2
      have r3 := rowOK_sound ht (hw _) (hw _) (hp _) (hp _) r3
      rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl
      · rw [hfr] at hgr; exact absurd hgr (by decide)
      · exact r1.1 hfr hgr
      · exact r3.1 hfr hgr
      · exact r1.2 hfr hgr
      · rw [hfr] at hgr; exact absurd hgr (by decide)
      · exact r2.1 hfr hgr
      · exact r3.2 hfr hgr
      · exact r2.2 hfr hgr
      · rw [hfr] at hgr; exact absurd hgr (by decide)
end Sound

section Solid

noncomputable def con (P : Par ℝ) (f : ℕ) : ℝ := if f < 3 then 1 else if f < 6 then (P.q + 3 * P.g) / P.m else 0

/-- The distance of a vertex from the plane of a face, up to a positive factor. -/
noncomputable def slack (P : Par ℝ) (f v : ℕ) : ℝ :=
  let d := (f + 4 - v % 3) % 3
  if v = 0 then if f < 3 then 0 else if f < 6 then P.h / P.m else 1
  else if f = 6 then if v < 7 then 0 else 3 * ((1 - P.a) * (1 - P.s))
  else if v < 4 then
    if f < 3 then if d = 0 then 0 else if d = 1 then 3 * ((1 - P.s) * (1 - P.a)) else 3 * (1 + P.g)
    else if d = 0 then 0 else if d = 1 then 3 * (P.q + P.g * (1 + P.s)) else 3 * (P.g * P.m)
  else if v < 7 then
    if f < 3 then if d = 0 then 3 * (1 - P.a) else if d = 1 then 0 else 3 * (1 - P.s + P.a)
    else if d = 0 then 0 else if d = 1 then 3 * (P.a * P.m) else 3 * ((1 - P.a) * P.q + P.g * P.m)
  else
    if f < 3 then if d = 2 then 3 * P.h else 0
    else if d = 0 then 0 else if d = 1 then 3 * P.h else 3 * ((1 - P.s) * P.h)

structure Range (c' b' s' h' : ℝ) : Prop where
  c : 0 < c'
  c1 : c' < 1
  b : 0 ≤ b'
  s : 0 ≤ s'
  s1 : s' < 1
  h : 0 < h'

variable {c b s h : ℝ}

theorem Range.facts (H : Range c b s h) : 0 < (hexPar c b s).m ∧ 0 < (hexPar c b s).q ∧ 0 < (hexPar c b s).h ∧ 0 < (hexPar c b s).g := by
  obtain ⟨hc, hc1, hb, hs, hs1, hh⟩ := H
  have hm : 0 < 2 - s := by linarith
  have hq : 0 < 1 - s + s * s := by nlinarith
  have hu : 0 < c * (1 - s) := mul_pos hc (by linarith)
  simp only [hexPar, Int.cast_ofNat, Int.cast_one]
  exact ⟨hm, hq, by positivity, hu⟩

theorem slack_eq (H : Range c b s h) (f : Fin 7) (v : Fin 10) :
    let P := hexPar c b s
    let N := cov P f
    let X := vert P v
    con P f * X.2.2.2 - (N.1 * X.1 + N.2.1 * X.2.1 + N.2.2 * X.2.2.1) / 2 = slack P f v := by
  have hm : 2 - s ≠ 0 := by linarith [H.s1]
  fin_cases f <;> fin_cases v <;> simp [con, slack, cov, vert, hexPar, twice] <;> field_simp <;> ring

theorem vert_pos (H : Range c b s h) (v : Fin 10) : 0 < (vert (hexPar c b s) v).2.2.2 := by
  obtain ⟨hm, -, -, -⟩ := H.facts
  have hb : 0 ≤ (hexPar c b s).b := H.b
  fin_cases v <;> simp only [vert, Int.cast_one, zero_lt_one] <;> positivity

def OnFace (f v : ℕ) : Prop := f = (faces v).1 ∨ f = (faces v).2.1 ∨ f = (faces v).2.2
instance (f v : ℕ) : Decidable (OnFace f v) := by unfold OnFace; infer_instance

theorem slack_zero (P : Par ℝ) (f : Fin 7) (v : Fin 10) (h : OnFace f v) : slack P f v = 0 := by
  fin_cases f <;> fin_cases v <;> first | (exact absurd h (by decide)) | simp [slack]

theorem slack_pos (H : Range c b s h) (f : Fin 7) (v : Fin 10) (hf : ¬ OnFace f v) : 0 < slack (hexPar c b s) f v := by
  obtain ⟨hm, hq, hh, hg⟩ := H.facts
  have hs1 : 0 < 1 - (hexPar c b s).s := sub_pos.2 H.s1
  have hs0 : 0 ≤ (hexPar c b s).s := H.s
  have ha : 0 < (hexPar c b s).a := H.c
  have ha1 : 0 < 1 - (hexPar c b s).a := sub_pos.2 H.c1
  generalize hexPar c b s = P at *
  fin_cases f <;> fin_cases v <;> first
    | exact absurd (by decide) hf
    | (simp [slack]; done)
    | (simp [slack]; first | assumption | positivity | linarith)

def faceTable : Fin 10 → Fin 3 → Fin 7 :=
  ![![0, 1, 2], ![0, 3, 6], ![1, 4, 6], ![2, 5, 6], ![1, 3, 6], ![2, 4, 6], ![0, 5, 6], ![0, 1, 3], ![1, 2, 4], ![2, 0, 5]]

/-- The other end of the edge at `v` that leaves the `i`-th face of `v`. -/
def nextTable : Fin 10 → Fin 3 → Fin 10 :=
  ![![8, 9, 7], ![4, 6, 7], ![5, 4, 8], ![6, 5, 9], ![1, 2, 7], ![2, 3, 8], ![3, 1, 9], ![4, 1, 0], ![5, 2, 0], ![6, 3, 0]]

noncomputable def normal (c b s h : ℝ) (f : Fin 7) : ℝ³ := nrm 1 h (cov (hexPar c b s) f)
noncomputable def vertex (c b s h : ℝ) (v : Fin 10) : ℝ³ := pt 1 h (vert (hexPar c b s) v)

theorem inner_vertex (H : Range c b s h) (f : Fin 7) (v : Fin 10) :
    ⟪normal c b s h f, vertex c b s h v⟫ =
      con (hexPar c b s) f - slack (hexPar c b s) f v / (vert (hexPar c b s) v).2.2.2 := by
  have hW := (vert_pos H v).ne'
  rw [normal, vertex, pt, inner_nrm one_ne_zero H.h.ne', ← slack_eq H f v]
  field_simp; ring

theorem simple (H : Range c b s h) :
    Simple (normal c b s h) (fun f => con (hexPar c b s) f) (vertex c b s h) faceTable nextTable := by
  have h0 : ∀ (f : Fin 7) (v : Fin 10), OnFace f v → ⟪normal c b s h f, vertex c b s h v⟫ = con (hexPar c b s) f := fun f v hf => by
    rw [inner_vertex H, slack_zero _ f v hf, zero_div, sub_zero]
  have h1 : ∀ (f : Fin 7) (v : Fin 10), ¬ OnFace f v → ⟪normal c b s h f, vertex c b s h v⟫ < con (hexPar c b s) f := fun f v hf => by
    rw [inner_vertex H]; exact sub_lt_self _ (div_pos (slack_pos H f v hf) (vert_pos H v))
  refine ⟨fun f v => ?_, fun v i => h0 _ _ ?_, fun v i j hij => h0 _ _ ?_, fun v i => h1 _ _ ?_⟩
  · by_cases hf : OnFace f v
    · exact (h0 f v hf).le
    · exact (h1 f v hf).le
  · revert v i; decide
  · revert v i j; decide
  · revert v i; decide

/-- The rows of a witness give a strictly inward motion. -/
theorem hasInwardMotion_of_free (H : Range c b s h) {l : ℝ} (hl : (1 : ℝ) * 1 * l = h * h * (1 - l)) {W : Wit ℝ} {fr : ℕ → Bool}
    (hF : Free (hexPar c b s) l W fr) {V : Finset ℝ³} (hV : (V : Set ℝ³) = Set.range (vertex c b s h)) : Minimality.HasInwardMotion V := by
  have hw : ∀ f : Fin 7, ⟪normal c b s h f, pl 1 h W.u₀ W.u₁ W.u₂⟫ = wall (hexPar c b s) W f / 2 := fun f => by
    rw [normal, inner_nrm one_ne_zero H.h.ne', wall]
  have hm : ∀ (f : Fin 7) (v : Fin 10), ⟪normal c b s h f, Minimality.cross (turn 1 h l W) (vertex c b s h v) + pl 1 h W.t₀ W.t₁ W.t₂⟫ =
      pair (cov (hexPar c b s) f) (vel l W (vert (hexPar c b s) v)) / (4 * (vert (hexPar c b s) v).2.2.2) := fun f v => by
    have hX := (vert_pos H v).ne'
    rw [normal, vertex, velocity one_ne_zero H.h.ne' hl W _ hX, inner_nrm one_ne_zero H.h.ne', pair]
    field_simp; ring
  refine (simple H).hasInwardMotion hV (u := pl 1 h W.u₀ W.u₁ W.u₂) (ω := turn 1 h l W) (τ := pl 1 h W.t₀ W.t₁ W.t₂) (fun f => ?_) fun v i j hi hj => ?_
  · have h1 := hF.1 f f.2
    rw [hw]
    split at h1
    · exact (half_pos h1).ne'
    · exact (div_neg_of_neg_of_pos h1 two_pos).ne
  · rw [hw] at hi hj
    have ti : fr (faceTable v i) = true := by
      by_contra hc
      have h1 := hF.1 (faceTable v i) (Fin.is_lt _)
      simp only [hc] at h1
      simp only [ite_false] at h1; linarith
    have tj : fr (faceTable v j) = false := by
      by_contra hc
      have h1 := hF.1 (faceTable v j) (Fin.is_lt _)
      simp only [Bool.not_eq_false] at hc
      simp only [hc, ite_true] at h1; linarith
    have hon : ∀ (v : Fin 10) (i : Fin 3), OnFace (faceTable v i) v := by decide
    have h1 := hF.2 v v.2 _ _ (hon v i) (hon v j) ti tj
    rw [hw, hw, hm, hm]
    have hX := vert_pos H v
    have h2 : ∀ p q x y z : ℝ, z ≠ 0 → p / 2 * (y / (4 * z)) - q / 2 * (x / (4 * z)) = (p * y - q * x) / (8 * z) := by
      intro p q x y z hz; field_simp; ring
    rw [h2 _ _ _ _ _ hX.ne']
    exact div_neg_of_neg_of_pos h1 (by positivity)

/-- The number `g` of `sevenFaces`. -/
noncomputable def size (c s : ℝ) : ℝ := (1 - s + s * s + 3 * (c * (1 - s))) / (1 - s + s * s)

theorem sevenFaces_eq (H : Range c b s h) :
    sevenFaces (size c s) b s h = {x | ∀ f : Fin 7, ⟪normal c b s h f, x⟫ ≤ con (hexPar c b s) f} := by
  have hh := H.h
  have hm : 0 < 2 - s := by linarith [H.s1]
  have hq : 0 < 1 - s + s * s := by nlinarith [H.s, H.s1]
  ext x
  simp only [sevenFaces, Set.mem_ofPred_eq]
  have q0 : ⟪normal c b s h 0, x⟫ = ⟪third 0, x⟫ + x 2 / h := by
    rw [normal, inner_nrm']
    simp [cov, hexPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have q1 : ⟪normal c b s h 1, x⟫ = ⟪third 1, x⟫ + x 2 / h := by
    rw [normal, inner_nrm']
    simp [cov, hexPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have q2 : ⟪normal c b s h 2, x⟫ = ⟪third 2, x⟫ + x 2 / h := by
    rw [normal, inner_nrm']
    simp [cov, hexPar, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have p0 : ⟪normal c b s h 3, x⟫ = ⟪s • third 1 - (1 - s) • third 2, x⟫ - b * (x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov, hexPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have p1 : ⟪normal c b s h 4, x⟫ = ⟪s • third 2 - (1 - s) • third 0, x⟫ - b * (x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov, hexPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have p2 : ⟪normal c b s h 5, x⟫ = ⟪s • third 0 - (1 - s) • third 1, x⟫ - b * (x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov, hexPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have t0 : ⟪normal c b s h 6, x⟫ = -(x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov]; field_simp
  have hz : 0 ≤ x 2 ↔ -(x 2 / h) ≤ 0 := by
    refine ⟨fun h1 => neg_nonpos.2 (div_nonneg h1 hh.le), fun h1 => ?_⟩
    have := mul_nonneg (neg_nonpos.1 h1) hh.le
    rwa [div_mul_cancel₀ _ hh.ne'] at this
  have c0 : ∀ f : Fin 7, f.1 < 3 → con (hexPar c b s) f = 1 := fun f hf => by simp [con, hf]
  have c1 : ∀ f : Fin 7, 3 ≤ f.1 → f.1 < 6 → con (hexPar c b s) f = size c s * (1 - s + s * s) / (2 - s) := fun f h1 h2 => by
    simp [con, not_lt.2 h1, h2, hexPar, size, hq.ne']
  have c2 : con (hexPar c b s) (6 : Fin 7) = 0 := by simp [con]
  constructor
  · rintro ⟨h1, h2⟩ f
    fin_cases f
    · exact (q0.trans_le (h2 0).1).trans_eq (c0 0 (by decide)).symm
    · exact (q1.trans_le (h2 1).1).trans_eq (c0 1 (by decide)).symm
    · exact (q2.trans_le (h2 2).1).trans_eq (c0 2 (by decide)).symm
    · exact (p0.trans_le (h2 0).2).trans_eq (c1 3 (by decide) (by decide)).symm
    · exact (p1.trans_le (h2 1).2).trans_eq (c1 4 (by decide) (by decide)).symm
    · exact (p2.trans_le (h2 2).2).trans_eq (c1 5 (by decide) (by decide)).symm
    · exact (t0.trans_le (hz.1 h1)).trans_eq c2.symm
  · intro H
    refine ⟨hz.2 (t0.symm.trans_le ((H 6).trans_eq c2)), fun i => ?_⟩
    fin_cases i
    · exact ⟨q0.symm.trans_le ((H 0).trans_eq (c0 0 (by decide))), p0.symm.trans_le ((H 3).trans_eq (c1 3 (by decide) (by decide)))⟩
    · exact ⟨q1.symm.trans_le ((H 1).trans_eq (c0 1 (by decide))), p1.symm.trans_le ((H 4).trans_eq (c1 4 (by decide) (by decide)))⟩
    · exact ⟨q2.symm.trans_le ((H 2).trans_eq (c0 2 (by decide))), p2.symm.trans_le ((H 5).trans_eq (c1 5 (by decide) (by decide)))⟩

/-- A solid of this kind has at least three vertices. -/
theorem three_le_card {g β s h : ℝ} (hg : 0 < g) (hs : 0 ≤ s) (hs1 : s < 1) {V : Finset ℝ³}
    (hS : convexHull ℝ (V : Set ℝ³) = sevenFaces g β s h) : 3 ≤ V.card := by
  have hq : 0 < 1 - s + s * s := by nlinarith
  have hm : 0 < 2 - s := by linarith
  set k := g * (1 - s + s * s) / (2 - s) with hk
  have hk0 : 0 < k := by positivity
  set δ := min 1 k with hδ
  have hδ0 : 0 < δ := lt_min one_pos hk0
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδk : δ ≤ k := min_le_right _ _
  have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 (by norm_num)
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  -- points of the horizontal plane close to the axis
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ δ → (!₂[x, y, 0] : ℝ³) ∈ convexHull ℝ (V : Set ℝ³) := by
    intro x y hx hy hxy
    rw [hS]
    have e : ∀ i : Fin 3, |⟪third i, (!₂[x, y, 0] : ℝ³)⟫| ≤ x + y := by
      intro i
      rw [abs_le]
      fin_cases i <;> simp [third, PiLp.inner_apply, Fin.sum_univ_three] <;> constructor <;> nlinarith
    refine ⟨by simp, fun i => ⟨?_, ?_⟩⟩
    · have := (abs_le.1 (e i)).2
      simp only [Matrix.cons_val, zero_div, add_zero]; linarith
    · have h1 := (abs_le.1 (e (i + 1))).2
      have h2 := (abs_le.1 (e (i + 2))).1
      rw [inner_sub_left, inner_smul_left, inner_smul_left]
      simp only [Matrix.cons_val, zero_div, mul_zero, sub_zero, RCLike.conj_to_real, ← hk]
      nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hs1.le)]
  by_contra hcard
  have h2 : V.card ≤ 2 := by omega
  obtain ⟨v, w, hvw⟩ : ∃ v w : ℝ³, (V : Set ℝ³) ⊆ {v, w} := by
    have hne : V.Nonempty := by
      rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]; exact ⟨_, key 0 0 le_rfl le_rfl (by linarith)⟩
    obtain ⟨v, hv⟩ := hne
    have h4 : (V.erase v).card ≤ 1 := by rw [Finset.card_erase_of_mem hv]; omega
    rcases (V.erase v).eq_empty_or_nonempty with h5 | ⟨w, hw⟩
    · refine ⟨v, v, fun x hx => ?_⟩
      by_contra hc
      have : x ∈ V.erase v := Finset.mem_erase.2 ⟨fun e => hc (by simp [e]), hx⟩
      simp [h5] at this
    · refine ⟨v, w, fun x hx => ?_⟩
      by_cases e : x = v
      · simp [e]
      · exact Or.inr (Finset.card_le_one.1 h4 x (Finset.mem_erase.2 ⟨e, hx⟩) w hw)
  have seg : ∀ x ∈ convexHull ℝ (V : Set ℝ³), ∃ r : ℝ, x = v + r • (w - v) := by
    intro x hx
    have h5 := convexHull_mono hvw hx
    rw [convexHull_pair, segment_eq_image'] at h5
    obtain ⟨r, -, rfl⟩ := h5
    exact ⟨r, rfl⟩
  obtain ⟨r₀, e₀⟩ := seg _ (key 0 0 le_rfl le_rfl (by linarith))
  obtain ⟨r₁, e₁⟩ := seg _ (key δ 0 hδ0.le le_rfl (by linarith))
  obtain ⟨r₂, e₂⟩ := seg _ (key 0 δ le_rfl hδ0.le (by linarith))
  have a0 := congrArg (fun x : ℝ³ => x 0) e₀
  have a1 := congrArg (fun x : ℝ³ => x 0) e₁
  have b0 := congrArg (fun x : ℝ³ => x 1) e₀
  have b1 := congrArg (fun x : ℝ³ => x 1) e₁
  have b2 := congrArg (fun x : ℝ³ => x 1) e₂
  simp at a0 a1 b0 b1 b2
  have c1 : (r₁ - r₀) * (w 0 - v 0) = δ := by linarith
  have c2 : (r₁ - r₀) * (w 1 - v 1) = 0 := by linarith
  have c3 : (r₂ - r₀) * (w 1 - v 1) = δ := by linarith
  rcases mul_eq_zero.1 c2 with h6 | h6
  · rw [h6, zero_mul] at c1; linarith
  · rw [h6, mul_zero] at c3; linarith
end Solid

/-! ### Boxes of parameters -/

open TM

/-- The front faces of the ten kinds of views. -/
def front : ℕ → ℕ → Bool
  | 0, f => f == 1 || f == 2 || f == 3 || f == 4 || f == 6
  | 1, f => f == 1 || f == 3 || f == 4 || f == 6
  | 2, f => f == 1 || f == 3 || f == 4
  | 3, f => f == 0 || f == 1 || f == 2
  | 4, f => f == 0 || f == 1 || f == 2 || f == 3 || f == 4
  | 5, f => f == 0 || f == 1 || f == 3 || f == 6
  | 6, f => f == 1 || f == 3
  | 7, f => f == 0 || f == 1 || f == 3
  | 8, f => f == 3 || f == 4 || f == 6
  | _, f => f == 0 || f == 3 || f == 4 || f == 5 || f == 6

/-- The parameters of a box: `c`, `B'` with `b = B' (1 + s)`, and `s`. -/
def par {R : Type} [Add R] [Sub R] [Mul R] [IntCast R] (c B' s : R) : Par R := hexPar c (B' * (((1 : ℤ) : R) + s)) s

def leafOK (b : Box) (k : ℕ) (x : Array ℤ) : Bool :=
  let P := par (⟨[[[[b.c₀, b.h₀]]]], 0⟩ : TM) ⟨[[[[b.c₁], [b.h₁]]]], 0⟩ ⟨[[[[b.c₂]], [[b.h₂]]]], 0⟩
  let l : TM := ⟨[[[[b.c₃]]], [[[b.h₃]]]], 0⟩
  let W : Wit TM := ⟨wit x 0, wit x 1, wit x 2, wit x 3, wit x 4, wit x 5, wit x 6, wit x 7, wit x 8⟩
  (List.range 7).all (wallOK P W (front k)) && (List.range 10).all (vertOK P l W (front k))

def leafCheck : ℕ → Box → ℕ → Array ℤ → Bool
  | 0, b, k, x => leafOK b k x
  | n + 1, b, k, x => leafOK b k x ||
    (let d := (11 - n) % 4
     b.even d && (leafCheck n (b.half (-1) d) k (halfWit x (-1) d) && leafCheck n (b.half 1 d) k (halfWit x 1 d)))

def check : Tree → Box → Bool
  | .split d t₁ t₂, b => b.even d && (check t₁ (b.half (-1) d) && check t₂ (b.half 1 d))
  | .inside, _ => false
  | .leaf k x, b => leafCheck 12 b k x

def HasWitness (c B' s l : ℝ) : Prop := ∃ (W : Wit ℝ) (fr : ℕ → Bool), Free (par c B' s) l W fr

theorem leafOK_sound {b : Box} {k : ℕ} {x : Array ℤ} {g B' s l : ℝ} (hb : b.Mem g B' s l) (h : leafOK b k x = true) :
    HasWitness g B' s l := by
  have hB : (0 : ℝ) < Po.B := by norm_num [Po.B]
  have ex : ∀ {y : ℝ} {c h : ℤ}, |y * Po.B - c| ≤ h → ∃ t : ℝ, |t| ≤ 1 ∧ y * Po.B = c + h * t := by
    intro y c h hy
    rcases ((abs_nonneg _).trans hy).lt_or_eq with h0 | h0
    · refine ⟨(y * Po.B - c) / h, ?_, by field_simp; ring⟩
      rw [abs_div, abs_of_pos h0]; exact (div_le_one h0).2 hy
    · rw [← h0] at hy
      exact ⟨0, by simp, by linarith [abs_nonpos_iff.1 hy]⟩
  obtain ⟨h0, h1, h2, h3⟩ := hb
  obtain ⟨t0, a0, e0⟩ := ex h0
  obtain ⟨t1, a1, e1⟩ := ex h1
  obtain ⟨t2, a2, e2⟩ := ex h2
  obtain ⟨t3, a3, e3⟩ := ex h3
  let t : ℕ → ℝ := fun i => match i with | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3 | _ => 0
  have ht : ∀ i, |t i| ≤ 1 := by
    intro i
    match i with
    | 0 => exact a0
    | 1 => exact a1
    | 2 => exact a2
    | 3 => exact a3
    | _ + 4 => simp [t]
  have r0 : TM.Rel t ⟨[[[[b.c₀, b.h₀]]]], 0⟩ g := by simp [TM.Rel, Po.eval, evalL, t, e0]; ring_nf
  have r1 : TM.Rel t ⟨[[[[b.c₁], [b.h₁]]]], 0⟩ B' := by simp [TM.Rel, Po.eval, evalL, t, e1]; ring_nf
  have r2 : TM.Rel t ⟨[[[[b.c₂]], [[b.h₂]]]], 0⟩ s := by simp [TM.Rel, Po.eval, evalL, t, e2]; ring_nf
  have r3 : TM.Rel t ⟨[[[[b.c₃]]], [[[b.h₃]]]], 0⟩ l := by simp [TM.Rel, Po.eval, evalL, t, e3]; ring_nf
  have hP : RelP t (par ⟨[[[[b.c₀, b.h₀]]]], 0⟩ ⟨[[[[b.c₁], [b.h₁]]]], 0⟩ ⟨[[[[b.c₂]], [[b.h₂]]]], 0⟩) (par g B' s) :=
    relP ht r0 (r1.mul ht ((Rel.int 1).add r2)) r2
  simp only [leafOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨⟨_, _, _, _, _, _, _, _, _⟩, front k, free_of_check ht hP r3
    ⟨Rel.aff .., Rel.aff .., Rel.aff .., Rel.aff .., Rel.aff .., Rel.aff .., Rel.aff .., Rel.aff .., Rel.aff ..⟩ h.1 h.2⟩

theorem leafCheck_sound {k : ℕ} {g B' s l : ℝ} : ∀ (n : ℕ) (b : Box) (x : Array ℤ), b.Mem g B' s l →
    leafCheck n b k x = true → HasWitness g B' s l
  | 0, _, _, hb, h => leafOK_sound hb h
  | n + 1, b, x, hb, h => by
    simp only [leafCheck, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨he, h1, h2⟩
    · exact leafOK_sound hb h
    · rcases Box.mem_half he hb with h3 | h3
      · exact leafCheck_sound n _ _ h3 h1
      · exact leafCheck_sound n _ _ h3 h2

theorem check_sound {g B' s l : ℝ} : ∀ (T : Tree) (b : Box), b.Mem g B' s l → check T b = true → HasWitness g B' s l
  | .split d t₁ t₂, b, hb, h => by
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨he, h1, h2⟩ := h
    rcases Box.mem_half he hb with h3 | h3
    · exact check_sound t₁ _ h3 h1
    · exact check_sound t₂ _ h3 h2
  | .leaf k x, b, hb, h => leafCheck_sound 12 b x hb h
  | .inside, b, hb, h => absurd h (by simp [check])

/-- There are a view and a motion for all parameters. -/
def HasWitnesses : Prop :=
  ∀ c y s l : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ s → s ≤ 1 → 0 ≤ l → l ≤ 1 → HasWitness c y s l

theorem hasWitnesses_of_check {T : Tree} (h : check T (root true) = true) : HasWitnesses :=
  fun _ _ _ _ hc hc1 hy hy1 hs hs1 hl hl1 => check_sound T _ (mem_root_true hc hc1 hy hy1 hs hs1 hl hl1) h

/-- **Seven faces, a threefold axis and a hexagon on the axis.** The solids `sevenFaces g β s h` with a hexagonal face `z = 0`, for all slopes `β` and all
heights `h`: a triangular pyramid with its three lower corners cut off by planes that a third of a turn permutes. -/
def HexagonOnThreefoldAxisIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (g β s h : ℝ), 1 < g → g < (2 - s) ^ 2 / (1 - s + s ^ 2) → 0 ≤ s → s < 1 → 0 < h → ConvexIndependent ℝ ((↑) : V → ℝ³) →
    convexHull ℝ (V : Set ℝ³) = sevenFaces g β s h → IsLocallyRupert V

/-- If there are witnesses for all parameters, then all the solids are locally Rupert. -/
theorem isLocallyRupert_of_witnesses (hW : HasWitnesses) : HexagonOnThreefoldAxisIsLocallyRupert := by
  intro V g β s h hg hg1 hs hs1 hh hV hS
  have hs0 : 0 < 1 + s := by linarith
  have hcard := three_le_card (by linarith) hs hs1 hS
  rcases lt_or_ge β 0 with hβ | hβ
  · exact isLocallyRupert_of_neg hh hβ hV hcard hS
  rcases lt_or_ge (1 + s) β with hst | hst
  · exact isLocallyRupert_of_steep' hs hh hst hV hcard hS
  have hq : 0 < 1 - s + s * s := by nlinarith
  have h1s : 0 < 1 - s := by linarith
  rw [show 1 - s + s ^ 2 = 1 - s + s * s by ring, lt_div_iff₀ hq] at hg1
  set c := (g - 1) * (1 - s + s * s) / (3 * (1 - s)) with hc
  have hc0 : 0 < c := div_pos (mul_pos (by linarith) hq) (by linarith)
  have hc1 : c < 1 := (div_lt_one (by linarith)).2 (by nlinarith)
  have H : Range c β s h := ⟨hc0, hc1, hβ, hs, hs1, hh⟩
  have hsize : size c s = g := by rw [size, hc]; field_simp; ring
  have hE := sevenFaces_eq H
  rw [hsize] at hE
  obtain ⟨W, fr, hF⟩ := hW c (β / (1 + s)) s (h * h / (1 + h * h)) hc0.le hc1.le (by positivity) ((div_le_one hs0).2 hst) hs hs1.le
    (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  simp only [par, Int.cast_one, div_mul_cancel₀ _ hs0.ne'] at hF
  exact (hasInwardMotion_of_free H (by field_simp; ring) hF ((simple H).range_eq hV (hS.trans hE))).isLocallyRupert

/-- If the checker accepts a tree of boxes for all parameters, then all the solids are locally Rupert. -/
theorem isLocallyRupert_of_check {T : Tree} (hT : check T (root true) = true) : HexagonOnThreefoldAxisIsLocallyRupert :=
  isLocallyRupert_of_witnesses (hasWitnesses_of_check hT)

/-- The solids exist: for all parameters there is a finite set of vertices, and it has ten elements at the points `vertex c β s h`. -/
theorem exists_vertices {c β s h : ℝ} (hc : 0 < c) (hc1 : c < 1) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s < 1) (hh : 0 < h) :
    ∃ V : Finset ℝ³, ConvexIndependent ℝ ((↑) : V → ℝ³) ∧ convexHull ℝ (V : Set ℝ³) = sevenFaces (size c s) β s h ∧
      (V : Set ℝ³) = Set.range (vertex c β s h) := by
  have H : Range c β s h := ⟨hc, hc1, hβ, hs, hs1, hh⟩
  have hE := sevenFaces_eq H
  have hfin := Set.finite_range (vertex c β s h)
  set K := convexHull ℝ (Set.range (vertex c β s h)) with hK
  have hsub : K.extremePoints ℝ ⊆ Set.range (vertex c β s h) := extremePoints_convexHull_subset
  have hf := hfin.subset hsub
  have h1 : ConvexIndependent ℝ ((↑) : hf.toFinset → ℝ³) := by
    have := (convex_convexHull ℝ (Set.range (vertex c β s h))).convexIndependent_extremePoints
    rw [← hK, ← hf.coe_toFinset] at this
    exact this
  have h2 : convexHull ℝ (hf.toFinset : Set ℝ³) = sevenFaces (size c s) β s h := by
    rw [hf.coe_toFinset, hE, ← (simple H).hull_eq, ← hK, ← (hf.isClosed_convexHull ℝ).closure_eq]
    exact closure_convexHull_extremePoints (hfin.isCompact_convexHull ℝ) (convex_convexHull ℝ _)
  exact ⟨hf.toFinset, h1, h2, (simple H).range_eq h1 (h2.trans hE)⟩

end MinimalityExtra.ThreefoldHexagon
