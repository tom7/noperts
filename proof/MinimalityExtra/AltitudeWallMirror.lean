module

public import MinimalityExtra.AltitudeWall
public import MinimalityExtra.ChordWallsMirror

/-!
# The altitude walls for solids of type 34 with a mirror

`altitudeWalls_of_mirror`: A solid of type 34 with a mirror has two edges perpendicular to the mirror
plane, and each of them belongs to two faces. For each of these four pairs of a chord and a face,
`AltitudeWall.altitudeWall` gives a necessary condition for solids that are not locally Rupert.
-/

@[expose] public section

namespace MinimalityExtra.AltitudeWall

open scoped RealInnerProductSpace
open Minimality hiding pt
open MinimalityExtra.SliceMirror Simplicial MinimalityExtra.ThreefoldNormalForm ChordWalls

/-- **The condition for one chord and one face.** The chord with middle `C` and half the length `c` and the
point `X` are a face; `D` and `d` are the middle and half the length of the other chord, and `Y₁`, `Y₂` are
the other two points of the plane with normal `n`. Measure heights over the line `C X`, and depths along
this line from `C` toward `X`. Then one of the points `Y₁`, `Y₂`, call it `Y`, is the highest of the two and
at least as high as `D`, and `c (height Y - height D) ≤ d (height Y)`. If this is strict, the depth of `D`
is not between `0` and the depth of `Y`. -/
def BehindAltitudeWall (n C D X Y₁ Y₂ : ℝ³) (c d : ℝ) : Prop :=
  ∀ f : ℝ³, ⟪f, n⟫ = 0 → ⟪f, X - C⟫ = 0 → 0 < ⟪f, D - C⟫ →
    ∃ Y, (Y = Y₁ ∨ Y = Y₂) ∧ ⟪f, Y₁ - C⟫ ≤ ⟪f, Y - C⟫ ∧ ⟪f, Y₂ - C⟫ ≤ ⟪f, Y - C⟫ ∧
      ⟪f, D - C⟫ ≤ ⟪f, Y - C⟫ ∧ c * (⟪f, Y - C⟫ - ⟪f, D - C⟫) ≤ d * ⟪f, Y - C⟫ ∧
      (c * (⟪f, Y - C⟫ - ⟪f, D - C⟫) < d * ⟪f, Y - C⟫ →
        ¬ (0 < ⟪X - C, D - C⟫ ∧ ⟪X - C, D - C⟫ < ⟪X - C, Y - C⟫) ∧
          ¬ (⟪X - C, Y - C⟫ ≤ ⟪X - C, D - C⟫ ∧ ⟪X - C, D - C⟫ ≤ 0))

/-- If `g` is perpendicular to `x - c` and points to the side of `d`, it points to the side of `y`. -/
theorem side_pos {c x d y g : ℝ × ℝ} (h0 : dot g (x - c) = 0) (h1 : 0 < dot g (d - c))
    (h : 0 < orient c x d * orient c x y) : 0 < dot g (y - c) := by
  have key : ∀ q : ℝ × ℝ, dot (x - c) (x - c) * dot g (q - c) =
      det2 (x - c) g * orient c x q := by
    intro q
    simp only [dot, orient, det2, Prod.fst_sub, Prod.snd_sub] at h0 ⊢
    linear_combination ((x.1 - c.1) * (q.1 - c.1) + (x.2 - c.2) * (q.2 - c.2)) * h0
  have hv : 0 < dot (x - c) (x - c) := by
    have h2 : 0 ≤ dot (x - c) (x - c) := by
      simp only [dot]; nlinarith [mul_self_nonneg (x - c).1, mul_self_nonneg (x - c).2]
    refine h2.lt_of_ne fun h2 => ?_
    simp only [dot] at h2
    have e1 : (x - c).1 = 0 := by
      nlinarith [mul_self_nonneg (x - c).1, mul_self_nonneg (x - c).2]
    have e2 : (x - c).2 = 0 := by
      nlinarith [mul_self_nonneg (x - c).1, mul_self_nonneg (x - c).2]
    simp [orient, det2, e1, e2] at h
  have k1 := key d ▸ mul_pos hv h1
  refine (mul_pos_iff_of_pos_left hv).1 ?_
  rw [key y]
  have := mul_pos k1 h
  have e : det2 (x - c) g * orient c x d * (orient c x d * orient c x y) =
      orient c x d ^ 2 * (det2 (x - c) g * orient c x y) := by ring
  rw [e] at this
  exact (pos_iff_pos_of_mul_pos this).1 (lt_of_le_of_ne (sq_nonneg _) fun h' => by
    rw [← h', zero_mul] at this; exact lt_irrefl _ this)

theorem orient_ne {c d y : ℝ × ℝ} (h : orient c d y ≠ 0) : d ≠ y := by
  rintro rfl; apply h; simp only [orient, det2]; ring

theorem inner_frame_left (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (o f : ℝ³) (p q : ℝ × ℝ) :
    ⟪f, (o + Φ (pt 0 p)) - (o + Φ (pt 0 q))⟫ = dot ((Φ.symm f) 1, (Φ.symm f) 2) (p - q) := by
  rw [add_sub_add_left_eq_sub, ← map_sub, pt_sub, ← Φ.symm.inner_map_map, Φ.symm_apply_apply]
  simp only [pt, dot, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

open Classical in
/-- The wall in a frame. -/
theorem behindAltitudeWall_of_frame (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (o : ℝ³) {n : ℝ³} (hn : ‖n‖ = 1)
    (hp : ∀ p q : ℝ × ℝ, ⟪n, (o + Φ (pt 0 p)) - (o + Φ (pt 0 q))⟫ = 0) {c d x y₁ y₂ : ℝ × ℝ}
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h1 : 0 < orient c x d * orient c x y₁) (h2 : 0 < orient c x d * orient c x y₂)
    (h3 : orient c d y₁ ≠ 0) (h4 : orient c d y₂ ≠ 0)
    (hN : ¬ IsLocallyRupert (solid {o + Φ (pt 0 x), o + Φ (pt 0 y₁), o + Φ (pt 0 y₂)}
      (o + Φ (pt 0 c)) (o + Φ (pt 0 d)) n s s t t)) :
    BehindAltitudeWall n (o + Φ (pt 0 c)) (o + Φ (pt 0 d)) (o + Φ (pt 0 x)) (o + Φ (pt 0 y₁))
      (o + Φ (pt 0 y₂)) s t := by
  intro f hf hfx hfd
  have inj : ∀ {p q : ℝ × ℝ}, o + Φ (pt 0 p) = o + Φ (pt 0 q) → p = q := by
    intro p q h
    have h := Φ.injective (add_left_cancel h)
    have e1 := congrFun (congrArg WithLp.ofLp h) 1
    have e2 := congrFun (congrArg WithLp.ofLp h) 2
    exact Prod.ext (by simpa [pt] using e1) (by simpa [pt] using e2)
  have k : ∀ y, 0 < orient c x d * orient c x y →
      0 < ⟪f, (o + Φ (pt 0 y)) - (o + Φ (pt 0 c))⟫ := by
    intro y h
    rw [inner_frame_left] at hfx hfd ⊢
    exact side_pos hfx hfd h
  have hx : o + Φ (pt 0 x) - (o + Φ (pt 0 c)) ≠ 0 := by
    intro h
    have := inj (sub_eq_zero.1 h)
    rw [this] at h1
    simp [orient, det2] at h1
  have S : Setup {o + Φ (pt 0 x), o + Φ (pt 0 y₁), o + Φ (pt 0 y₂)} (o + Φ (pt 0 c))
      (o + Φ (pt 0 d)) n f (o + Φ (pt 0 x) - (o + Φ (pt 0 c))) s s t t :=
    { hn := hn
      he := hx
      hf := by rintro rfl; rw [inner_zero_left] at hfd; exact lt_irrefl _ hfd
      hef := by rw [real_inner_comm]; exact hfx
      hen := by rw [real_inner_comm]; exact hp _ _
      hfn := hf
      hb₁ := hs
      hb₂ := hs
      ha₁ := ht
      ha₂ := ht
      hA := hp _ _
      hF := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> exact hp _ _
      hkA := hfd
      hkF := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact Or.inr ⟨hfx.symm, real_inner_self_pos.2 hx⟩
        · exact Or.inl (k _ h1)
        · exact Or.inl (k _ h2) }
  have hDF : o + Φ (pt 0 d) ∉
      ({o + Φ (pt 0 x), o + Φ (pt 0 y₁), o + Φ (pt 0 y₂)} : Finset ℝ³) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => orient_ne h3 (inj h), fun h => orient_ne h4 (inj h)⟩
    rw [h, hfx] at hfd; exact lt_irrefl _ hfd
  obtain ⟨Y, hY, g1, g2, g3, g4⟩ := altitudeWall S hDF hN
  refine ⟨Y, ?_, g1 _ (by simp), g1 _ (by simp), g2, g3, g4⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hY
  rcases hY with rfl | hY
  · rw [hfx] at g2; exact absurd hfd (not_lt.2 g2)
  · exact hY

/-- The signs that we need, for a pentagon that turns left or right. -/
theorem pentagon_signs {T S A R B : ℝ × ℝ} (h : EitherPentagon T S A R B) :
    ((0 < orient B R A * orient B R T ∧ 0 < orient B R A * orient B R S) ∧
      (0 < orient B T A * orient B T R ∧ 0 < orient B T A * orient B T S) ∧
      (0 < orient A R B * orient A R T ∧ 0 < orient A R B * orient A R S) ∧
      (0 < orient A S B * orient A S T ∧ 0 < orient A S B * orient A S R)) ∧
    (orient B A T ≠ 0 ∧ orient B A S ≠ 0 ∧ orient B A R ≠ 0) ∧
    (orient A B T ≠ 0 ∧ orient A B S ≠ 0 ∧ orient A B R ≠ 0) := by
  have rot : ∀ a b c : ℝ × ℝ, orient a b c = orient b c a := by
    intro a b c; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have sw : ∀ a b c : ℝ × ℝ, orient a b c = -orient b a c := by
    intro a b c; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have key : ∃ ε : ℝ, ε * ε = 1 ∧ 0 < ε * orient T S A ∧ 0 < ε * orient T S B ∧
      0 < ε * orient T A R ∧ 0 < ε * orient T A B ∧ 0 < ε * orient T R B ∧ 0 < ε * orient S A R ∧
      0 < ε * orient S A B ∧ 0 < ε * orient S R B ∧ 0 < ε * orient A R B := by
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    · exact ⟨1, by norm_num, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa,
        by simpa, by simpa⟩
    · rw [orient_refl] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      exact ⟨-1, by norm_num, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨ε, e, tsa, tsb, tar, tab, trb, sar, sab, srb, arb⟩ := key
  have pos : ∀ {u v : ℝ}, 0 < ε * u → 0 < ε * v → 0 < u * v := by
    intro u v hu hv
    have := mul_pos hu hv
    have e' : ε * u * (ε * v) = u * v := by linear_combination u * v * e
    rwa [e'] at this
  have neg : ∀ {u v : ℝ}, 0 < ε * u → 0 < ε * v → 0 < -u * -v := by
    intro u v hu hv; rw [neg_mul_neg]; exact pos hu hv
  have ne : ∀ {u : ℝ}, 0 < ε * u → u ≠ 0 := by
    rintro u hu rfl; rw [mul_zero] at hu; exact lt_irrefl _ hu
  have a1 : orient B R A = -orient A R B := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have a2 : orient B R T = -orient T R B := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have a3 : orient B R S = -orient S R B := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have a4 : orient B T A = orient T A B := by rw [rot]
  have a5 : orient B T R = orient T R B := by rw [rot]
  have a6 : orient B T S = orient T S B := by rw [rot]
  have a7 : orient A R T = orient T A R := by rw [← rot]
  have a8 : orient A R S = orient S A R := by rw [← rot]
  have a9 : orient A S B = -orient S A B := sw _ _ _
  have a10 : orient A S T = -orient T S A := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have a11 : orient A S R = -orient S A R := sw _ _ _
  have b1 : orient A B T = orient T A B := by rw [← rot]
  have b2 : orient A B S = orient S A B := by rw [← rot]
  have b3 : orient A B R = -orient A R B := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [a1, a2]; exact neg arb trb
  · rw [a1, a3]; exact neg arb srb
  · rw [a4, a5]; exact pos tab trb
  · rw [a4, a6]; exact pos tab tsb
  · rw [a7]; exact pos arb tar
  · rw [a8]; exact pos arb sar
  · rw [a9, a10]; exact neg sab tsa
  · rw [a9, a11]; exact neg sab sar
  · rw [sw, b1]; exact neg_ne_zero.2 (ne tab)
  · rw [sw, b2]; exact neg_ne_zero.2 (ne sab)
  · rw [sw, b3, neg_neg]; exact ne arb
  · rw [b1]; exact ne tab
  · rw [b2]; exact ne sab
  · rw [b3]; exact neg_ne_zero.2 (ne arb)

/-- A chord perpendicular to the mirror is `C ± s n`. -/
theorem chord_of_mirror {n o p q C : ℝ³} (hn : ‖n‖ = 1) (h : q = p - (2 * ⟪p - o, n⟫) • n)
    (hC : C = midpoint ℝ p q) :
    ∃ s : ℝ, p = C + s • n ∧ q = C - s • n ∧ dist p q / 2 = |s| := by
  refine ⟨⟪p - o, n⟫, ?_, ?_, ?_⟩
  · rw [hC, midpoint_eq_smul_add, h, invOf_eq_inv]; module
  · rw [hC, midpoint_eq_smul_add, h, invOf_eq_inv]; module
  · rw [dist_eq_norm, h, sub_sub_cancel, norm_smul, hn, Real.norm_eq_abs, abs_mul]; norm_num

/-- The plane of the pentagon is perpendicular to `n`. -/
theorem perp_of_chord {Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} {o n : ℝ³} {s γ : ℝ} {p : ℝ × ℝ} (hγ : γ ≠ 0)
    (h : o + Φ (pt γ p) = o + Φ (pt 0 p) + s • n) : s ≠ 0 ∧ ∀ q, ⟪n, Φ (pt 0 q)⟫ = 0 := by
  rw [pt_eq γ, map_add, map_smul] at h
  have e : γ • Φ (EuclideanSpace.single 0 1) = s • n := by
    have := congrArg (fun v => v - (o + Φ (pt 0 p))) h
    simp only [add_sub_cancel_left] at this
    rw [← this]; abel
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, smul_eq_zero] at e
    have := congrArg norm (e.resolve_left hγ)
    rw [Φ.norm_map] at this
    simp at this
  refine ⟨hs, fun q => ?_⟩
  have : s * ⟪n, Φ (pt 0 q)⟫ = 0 := by
    rw [← real_inner_smul_left, ← e, real_inner_smul_left, Φ.inner_map_map,
      EuclideanSpace.inner_single_left]
    simp [pt]
  exact (mul_eq_zero.1 this).resolve_left hs

theorem ends_abs (C n : ℝ³) (s : ℝ) (y : ℝ³) : (y = C + s • n ∨ y = C - s • n) ↔
    (y = C - |s| • n ∨ y = C + |s| • n) := by
  rcases abs_choice s with h | h <;> rw [h]
  · exact or_comm
  · simp only [neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]

theorem eq_solid {V : Finset ℝ³} {x₀ x₃ x₆ n B A X Y Z : ℝ³} {b a : ℝ}
    (hV : ∀ y, y ∈ V ↔ y = x₀ ∨ y = x₃ ∨ y = x₆ ∨ (y = B - b • n ∨ y = B + b • n) ∨
      (y = A - a • n ∨ y = A + a • n))
    (h : ∀ y, (y = X ∨ y = Y ∨ y = Z) ↔ (y = x₀ ∨ y = x₃ ∨ y = x₆)) :
    V = solid {X, Y, Z} B A n b b a a ∧ V = solid {X, Y, Z} A B n a a b b := by
  constructor <;>
  · ext y
    rw [hV, mem_solid]
    simp only [Finset.mem_insert, Finset.mem_singleton, h y]
    tauto

theorem perm1 {p q r : Prop} : (q ∨ r ∨ p) ↔ (p ∨ q ∨ r) := by tauto
theorem perm2 {p q r : Prop} : (r ∨ q ∨ p) ↔ (p ∨ q ∨ r) := by tauto
theorem perm3 {p q r : Prop} : (p ∨ r ∨ q) ↔ (p ∨ q ∨ r) := by tauto

/-- **The four altitude walls for type 34 with a mirror.** The solid `x` is labelled as in type 34 (possibly
mirrored), and the reflection in the plane through `o` with unit normal `n` fixes `0`, `3`, `6` and
swaps `1, 2` and `4, 5`. Let `mB`, `mA` be the middles and `b`, `a` half the lengths of the two
chords `x 1 x 2` and `x 4 x 5`. The chord `x 1 x 2` forms a face with `x 3` and one with `x 6`, the chord
`x 4 x 5` one with `x 3` and one with `x 0`. If the solid is not locally Rupert, it is behind the
altitude wall for each of these four faces. -/
theorem altitudeWalls_of_mirror {x : Fin 7 → ℝ³} {n o mB mA : ℝ³} {a b : ℝ} (hx : HasType 4 x)
    (hn : ‖n‖ = 1)
    (hm : ∀ i, x ((![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i) = x i - (2 * ⟪x i - o, n⟫) • n)
    (hmB : mB = midpoint ℝ (x 1) (x 2)) (hmA : mA = midpoint ℝ (x 4) (x 5))
    (hb : b = dist (x 1) (x 2) / 2) (ha : a = dist (x 4) (x 5) / 2)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    BehindAltitudeWall n mB mA (x 3) (x 6) (x 0) b a ∧
      BehindAltitudeWall n mB mA (x 6) (x 3) (x 0) b a ∧
      BehindAltitudeWall n mA mB (x 3) (x 6) (x 0) a b ∧
      BehindAltitudeWall n mA mB (x 0) (x 6) (x 3) a b := by
  classical
  obtain ⟨Φ, T, B0, A0, pB, pA, β, α, hαβ, hP, hxy⟩ := exists_frame_of_mirror hx hn hm
  have hβ0 : β ≠ 0 := fun h => by rw [h, mul_zero] at hαβ; exact lt_irrefl _ hαβ
  have hα0 : α ≠ 0 := fun h => by rw [h, zero_mul] at hαβ; exact lt_irrefl _ hαβ
  have x0 : x 0 = o + Φ (pt 0 B0) := hxy 0
  have x1 : x 1 = o + Φ (pt β pB) := hxy 1
  have x2 : x 2 = o + Φ (pt (-β) pB) := hxy 2
  have x3 : x 3 = o + Φ (pt 0 A0) := hxy 3
  have x4 : x 4 = o + Φ (pt α pA) := hxy 4
  have x5 : x 5 = o + Φ (pt (-α) pA) := hxy 5
  have x6 : x 6 = o + Φ (pt 0 T) := hxy 6
  have mid : ∀ (s : ℝ) (p : ℝ × ℝ), midpoint ℝ (o + Φ (pt s p)) (o + Φ (pt (-s) p)) =
      o + Φ (pt 0 p) := by
    intro s p
    rw [midpoint_eq_smul_add, pt_eq s, pt_eq (-s), map_add, map_add, map_smul, map_smul,
      invOf_eq_inv]
    module
  rw [x1, x2, mid] at hmB
  rw [x4, x5, mid] at hmA
  obtain ⟨s, s1, s2, s3⟩ := chord_of_mirror (q := x 2) (C := mB) hn (hm 1) (by rw [x1, x2, mid, hmB])
  obtain ⟨t, t1, t2, t3⟩ := chord_of_mirror (q := x 5) (C := mA) hn (hm 4) (by rw [x4, x5, mid, hmA])
  rw [s3] at hb
  rw [t3] at ha
  obtain ⟨hs, hpl⟩ := perp_of_chord (s := s) (n := n) hβ0 (by rw [← x1, ← hmB]; exact s1)
  obtain ⟨ht, -⟩ := perp_of_chord (s := t) (n := n) hα0 (by rw [← x4, ← hmA]; exact t1)
  have hp : ∀ p q : ℝ × ℝ, ⟪n, (o + Φ (pt 0 p)) - (o + Φ (pt 0 q))⟫ = 0 := by
    intro p q; rw [add_sub_add_left_eq_sub, inner_sub_right, hpl, hpl, sub_zero]
  have hbp : 0 < b := hb ▸ abs_pos.2 hs
  have hap : 0 < a := ha ▸ abs_pos.2 ht
  have img : ∀ y, y ∈ Finset.univ.image x ↔ y = x 0 ∨ y = x 3 ∨ y = x 6 ∨
      (y = mB - b • n ∨ y = mB + b • n) ∨ (y = mA - a • n ∨ y = mA + a • n) := by
    intro y
    rw [hb, ha, ← ends_abs, ← ends_abs, ← s1, ← s2, ← t1, ← t2]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, IsEmpty.exists_iff,
      or_false, eq_comm (b := y)]
    change y = x 0 ∨ y = x 1 ∨ y = x 2 ∨ y = x 3 ∨ y = x 4 ∨ y = x 5 ∨ y = x 6 ↔ _
    tauto
  obtain ⟨⟨⟨g1, g2⟩, ⟨g3, g4⟩, ⟨g5, g6⟩, ⟨g7, g8⟩⟩, ⟨n1, n2, n3⟩, ⟨n4, n5, n6⟩⟩ := pentagon_signs hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(eq_solid img fun _ => perm1).1] at hN
    rw [x0, x3, x6, hmB, hmA] at hN ⊢
    exact behindAltitudeWall_of_frame Φ o hn hp hbp hap g1 g2 n1 n2 hN
  · rw [(eq_solid img fun _ => perm2).1] at hN
    rw [x0, x3, x6, hmB, hmA] at hN ⊢
    exact behindAltitudeWall_of_frame Φ o hn hp hbp hap g3 g4 n3 n2 hN
  · rw [(eq_solid img fun _ => perm1).2] at hN
    rw [x0, x3, x6, hmB, hmA] at hN ⊢
    exact behindAltitudeWall_of_frame Φ o hn hp hap hbp g5 g6 n4 n5 hN
  · rw [(eq_solid img fun _ => perm3).2] at hN
    rw [x0, x3, x6, hmB, hmA] at hN ⊢
    exact behindAltitudeWall_of_frame Φ o hn hp hap hbp g7 g8 n4 n6 hN

end MinimalityExtra.AltitudeWall
