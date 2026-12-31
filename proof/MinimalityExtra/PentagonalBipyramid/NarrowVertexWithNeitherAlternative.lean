module

public import MinimalityExtra.PentagonalBipyramid.NarrowVertexAndUnseenFaces
public import MinimalityExtra.PentagonalBipyramid.NarrowVertexWithOnlyTheFace046Hidden
public import MinimalityExtra.PentagonalBipyramid.NarrowVertexWithTwoParallelFaces
public import MinimalityExtra.PentagonalBipyramid.NarrowVertexBehindAFaceWithACenter
public import MinimalityExtra.PentagonalBipyramid.NonpositiveSecondHeight
public import MinimalityExtra.PentagonalBipyramid.OnlyTheFace046HiddenBelowOne

@[expose] public section

/-!
# A narrow vertex with a face not seen, outside both alternatives

Proofs of `BipyramidInNeitherRegionWithAFaceNotVisibleIsLocallyRupert` and `BipyramidThatIsNotRupertIsInOneOfTwoRegions`.

The cases are the signs of `X4 = (1-b) k + m (1-J-c)` and `Y4 = 1-c-k + J (m-b)`, after `m < b` is done (`J_neighbor`).
The other proof needs the center at the ring vertex `4` that the main case has (`settled_of_regions`).
-/

open scoped RealInnerProductSpace

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)

variable {x : Fin 7 → ℝ³}

/-- `K ≤ 0` and neither alternative: every linear image is locally Rupert. A center at `4` is used only if both faces at the ring
vertex `0` are not seen and `S0 ≤ 0`. -/
theorem bipyramid_locallyRupert_of_neither_alternative {a b m i d f J c k H s0 s1 : ℝ} (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1)
    (K : b * (1 - i) ≤ d * (a - 1))
    (notA : ¬ (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).AltA) (notB : ¬ (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).AltB)
    (c4 : (1 - b) * k + m * (1 - J - c) < 0 → 1 - c - k + J * (m - b) < 0 → H + m ≤ b * s0 → Center x 4) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j)) := by
  obtain ⟨U, V, R, L⟩ := exists_ring h
  rcases lt_or_ge b m with bm | mb
  · exact J_neighbor R L bm
  have a1 : 1 < a := NarrowB.a_gt_one L K
  have J0 : 0 < J := L.J0
  rcases lt_or_ge ((1 - b) * k + m * (1 - J - c)) 0 with X | X <;> rcases lt_or_ge (1 - c - k + J * (m - b)) 0 with Y | Y
  · rcases lt_or_ge (b * s0) (H + m) with S0 | S0
    · exact bipyramid_locallyRupert_of_both_faces_hidden_above h notA X Y S0
    · exact bipyramid_locallyRupert_of_low_face_with_a_center h (c4 X Y S0) Y K S0
  · have hJ : J * (m - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos J0.le (sub_nonpos.2 mb)
    rcases lt_or_ge (c + k) 1 with ck | ck
    · exact bipyramid_locallyRupert_of_first_face_seen h X Y mb ck
    have ck' : c + k = 1 := le_antisymm (by linarith) ck
    have mb' : m = b := by
      have : J * (m - b) = 0 := le_antisymm hJ (by linarith)
      linarith [(mul_eq_zero.1 this).resolve_left J0.ne']
    refine bipyramid_locallyRupert_of_tie_with_parallel_faces h mb' ck' ?_
    have e : (1 - b) * k + m * (1 - J - c) = k - b * J := by
      rw [mb', show c = 1 - k by linarith]; ring
    linarith
  · exact bipyramid_locallyRupert_of_second_face_seen h X Y K
  · exact absurd (show (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).AltB from ⟨X, Y, show m < a - 1 + b by linarith⟩) notB

/-- `BipyramidThatIsNotRupertIsInOneOfThreeRegions`, with `K > 0` outside both alternatives. -/
theorem in_three_regions_with_visible_face (W : Finset ℝ³) (hW : IsPentagonalBipyramid W) (hR : ¬ IsRupert W) :
    ∃ y : Fin 7 → ℝ³, Finset.univ.image y = W ∧ ∃ N : Nums, HasBipyramidNumbers y N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 ∧ N.m ≤ N.b ∧
      N.InRegions ∧ (¬ N.AltA → ¬ N.AltB → 0 < N.K) := by
  let Q : Finset ℝ³ → Prop := fun W => ∃ y : Fin 7 → ℝ³, Finset.univ.image y = W ∧ ∃ N : Nums,
    HasBipyramidNumbers y N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 ∧ N.m ≤ N.b ∧ N.InRegions ∧ (¬ N.AltA → ¬ N.AltB → 0 < N.K)
  have main : MainClass Q := settled_of_regions fun y U V N R L c4 mb r => by
    by_cases q : ¬ N.AltA → ¬ N.AltB → 0 < N.K
    · exact fun A => .inr ⟨fun j => A (y j), rfl, N, numbers_of (R.map A) L, mb, r, q⟩
    simp only [Classical.not_imp, not_lt] at q
    obtain ⟨notA, notB, K⟩ := q
    have l : Loc y := bipyramid_locallyRupert_of_neither_alternative (numbers_of R L) (sub_nonpos.1 K) notA notB fun _ _ _ => c4
    exact (Loc.rup l).settled
  exact (settled_of_main main
    (fun x U V S b c1 c4 t => (em (TwoZeros x U V)).elim (Ties.twoZerosBetweenCenters x U V S b c1 c4 t) (Ties.oneZeroBetweenCenters x U V S b c1 c4 t)) W hW).resolve_left hR

end MinimalityExtra.PentagonalBipyramid

namespace MinimalityExtra

open PentagonalBipyramid

theorem bipyramidInNeitherRegionWithAFaceNotVisibleIsLocallyRupert : BipyramidInNeitherRegionWithAFaceNotVisibleIsLocallyRupert := by
  intro x a b m i d f J c k H s0 s1 h K notA notB c4
  exact bipyramid_locallyRupert_of_neither_alternative h K notA notB fun X Y S => c4 X Y S

theorem bipyramidThatIsNotRupertIsInOneOfTwoRegions : BipyramidThatIsNotRupertIsInOneOfTwoRegions := by
  intro W hW hR
  obtain ⟨x, hx, ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩, h, mb, r, q⟩ := in_three_regions_with_visible_face W hW hR
  refine ⟨x, hx, a, b, m, i, d, f, J, c, k, H, s0, s1, h, mb, ?_⟩
  have no : (∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))) → False :=
    fun l => hR (hx ▸ (l (LinearEquiv.refl ℝ ℝ³)).isRupert)
  rcases r with ⟨A, K, -, km, am, T, s⟩ | ⟨⟨B1, B2, B3⟩, -⟩ | C
  · have l := bipyramidWithANarrowVertexAndTwoUnseenFacesIsLocallyRupert x a b m i d f J c k H s0 s1 h A.2.2.2 K T
    have H0 : 0 < H := lt_of_not_ge fun H0 => no (l (.inr ⟨A.2.2.1, am, .inl ⟨H0, km⟩⟩))
    have S0 : b * s0 < H + m := lt_of_not_ge fun S => no (l (.inl ⟨H0.le, S⟩))
    have ck : 1 ≤ c + k := le_of_not_gt fun ck => no (l (.inr ⟨A.2.2.1, am, .inr ⟨A.1, A.2.1, ck⟩⟩))
    have N0 : 0 < b * (1 - f) + d * (m - a) := lt_of_not_ge fun N0 =>
      no (SecondHeight.isLocallyRupert_of_nonpositive x a b m i d f J c k H s0 s1 h mb A.1 A.2.1 A.2.2.2 K H0 S0 ck km am T s N0)
    exact .inl ⟨A, K, H0, S0, ck, km, am, T, s, N0⟩
  · exact (no (bipyramidWithANarrowVertexAndTwoFacesNotHiddenIsLocallyRupert x a b m i d f J c k H s0 s1 h B1 B2 B3)).elim
  · have K := sub_pos.1 (q C.1 C.2.1)
    refine .inr ⟨C.1, C.2.1, C.2.2, K, fun Y => ?_⟩
    rcases lt_or_ge ((1 - b) * k + m * (1 - J - c)) 0 with X | X
    · exact .inl X
    exact .inr <| by_contra fun t => no (bipyramidWithOnlyTheFace046HiddenAndTheFace125VisibleIsLocallyRupert x a b m i d f J c k H s0 s1 h K X Y t)

end MinimalityExtra
