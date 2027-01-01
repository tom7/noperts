module

public import MinimalityExtra.SevenVertexTypes
public import MinimalityExtra.PentagonalBipyramid.NarrowVertexAndUnseenFaces
public import MinimalityExtra.PentagonalBipyramid.NarrowVertexWithOnlyTheFace046Hidden
public import MinimalityExtra.PentagonalBipyramid.NarrowVertexWithTwoParallelFaces
public import MinimalityExtra.PentagonalBipyramid.NarrowVertexBehindAFaceWithACenter
public import MinimalityExtra.PentagonalBipyramid.NonpositiveSecondHeight
public import MinimalityExtra.PentagonalBipyramid.PositiveSecondHeight
public import MinimalityExtra.PentagonalBipyramid.OnlyTheFace046HiddenBelowOne
public import MinimalityExtra.PentagonalBipyramid.OnlyTheFace046HiddenAtTheTie
public import MinimalityExtra.PentagonalBipyramid.BothFacesHidden
public import MinimalityExtra.PentagonalBipyramid.Statements4
public import MinimalityExtra.SevenVertex.Statements1

@[expose] public section

/-!
# Every bipyramid over a pentagon is Rupert

Proofs of `BipyramidNumbersOutsideOneRegionLocally` and `PentagonalBipyramidIsRupert`.

`Nums.AltA`: in the view from `3` to `2` the faces `045` and `046` are hidden and `016` is not, and the vertex is narrow. `Nums.AltB`: neither `045` nor
`046` is hidden, and `m < a - 1 + b`. `K > 0`: the face `125` is visible in the view from `3` to `6`.

- `AltA`, `K > 0`: `rup_of_visible`. This is the only case where the passage can be far from the trivial position.
- `AltA`, `K ≤ 0`: `locallyRupert_of_altA`, by the sign of the letter of the face `126` after some regions.
- `AltB`: `altB_isLocallyRupert`.
- Neither: `bipyramid_locallyRupert_of_neither_alternative` (`K ≤ 0`) and `bipyramid_locallyRupert_of_visible_face` (`K > 0`), by the signs of
  `X4 = (1-b) k + m (1-J-c)` (the face `045`) and `Y4 = 1-c-k + J (m-b)` (the face `046`), after `m > b` is done (`J_neighbor`).

A center at the ring vertex `4` (a view with the outline `3 5 0 6`) is used in some of the cases. The main case of the proof has it.
-/

open scoped RealInnerProductSpace

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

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

/-- `K > 0` and neither alternative: every linear image is locally Rupert. A center at `4` is used only if both faces at the ring
vertex `0` are not seen and `S0 ≤ 0`. -/
theorem bipyramid_locallyRupert_of_visible_face {a b m i d f J c k H s0 s1 : ℝ} (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1)
    (K : 0 < b * (1 - i) - d * (a - 1))
    (notA : ¬ (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).AltA) (notB : ¬ (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).AltB)
    (c4 : (1 - b) * k + m * (1 - J - c) < 0 → 1 - c - k + J * (m - b) < 0 → H + m ≤ b * s0 → Center x 4) : Loc x := by
  obtain ⟨U, V, R, L⟩ := exists_ring h
  rcases lt_or_ge b m with bm | mb
  · exact J_neighbor R L bm
  have J0 : 0 < J := L.J0
  have hJ : J * (m - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos J0.le (sub_nonpos.2 mb)
  rcases lt_or_ge ((1 - b) * k + m * (1 - J - c)) 0 with X | X <;> rcases lt_or_ge (1 - c - k + J * (m - b)) 0 with Y | Y
  -- both hidden
  · rcases lt_or_ge (b * s0) (H + m) with S0 | S0
    · exact bipyramid_locallyRupert_of_both_faces_hidden_above h notA X Y S0
    · exact bipyramid_locallyRupert_of_both_faces_hidden R L (c4 X Y S0) K X Y S0
  -- `045` hidden, `046` not
  · rcases lt_or_ge (c + k) 1 with ck | ck
    · exact bipyramid_locallyRupert_of_first_face_seen h X Y mb ck
    have ck' : c + k = 1 := le_antisymm (by linarith) ck
    have mb' : m = b := by
      have : J * (m - b) = 0 := le_antisymm hJ (by linarith)
      linarith [(mul_eq_zero.1 this).resolve_left J0.ne']
    refine bipyramid_locallyRupert_of_tie_with_parallel_faces h mb' ck' ?_
    have e : (1 - b) * k + m * (1 - J - c) = k - b * J := by
      rw [mb', show c = 1 - k by linarith]; ring
    linarith
  -- `046` hidden, `045` not
  · by_cases t : b = 1 ∧ J + c = 1
    swap
    · exact bipyramid_locallyRupert_of_only_the_face_046_hidden h K X Y t
    refine TieOneHidden.tie R L t.1 t.2 K ?_
    show J * m < k
    rw [t.1, show c = 1 - J by linarith [t.2]] at Y
    linarith
  -- neither hidden
  · by_contra hx
    have a1 : 1 < a := (LoneHiddenFace.facts R L hx K X).a1
    exact notB ⟨X, Y, show m < a - 1 + b by linarith⟩

/-- `AltA` and `K ≤ 0`: every linear image is locally Rupert. A center at `4` is used only for `J m ≤ k`. -/
theorem locallyRupert_of_altA (R : N.Ring x U V) (L : N.Label) (A : N.AltA) (K : N.K ≤ 0) (c4 : N.J * N.m ≤ N.k → Center x 4) : Loc x := by
  by_contra hN
  have h := numbers_of R L
  have K' : N.b * (1 - N.i) ≤ N.d * (N.a - 1) := sub_nonpos.1 K
  have S : Sol x U V := by
    have e : ∀ {t t' : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x t n → t' = t → IsOuterNormal x t' n := fun h r => r ▸ h
    constructor <;> intro j <;> fin_cases j
    exacts [e R.a0 (by decide), e R.a1 (by decide), e R.a2 (by decide), e R.a3 (by decide), e R.a4 (by decide),
      e R.b0 (by decide), e R.b1 (by decide), e R.b2 (by decide), e R.b3 (by decide), e R.b4 (by decide)]
  have km : N.k < N.J * N.m := not_le.1 fun km => hN (J_tree S R L (c4 km) A K km)
  have am : N.m ≤ N.a := not_lt.1 fun am => hN (J_plane R L A K am)
  have T : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k) :=
    not_lt.1 fun T => hN (J_pentagonShadow R L A.1 km.le T (by linarith [A.2.2.2]))
  have s : 1 < (N.b * N.J + N.c) * N.s0 := lt_of_not_ge fun s => hN (J_small R L km (J_cd L T) (J_g A km.le) s)
  have l := bipyNarrowVertexAndTwoUnseenFacesLocally x _ _ _ _ _ _ _ _ _ _ _ _ h A.2.2.2 K' T
  have H0 : 0 < N.H := lt_of_not_ge fun H0 => hN (l (.inr ⟨A.2.2.1, am, .inl ⟨H0, km⟩⟩))
  have S0 : N.b * N.s0 < N.H + N.m := lt_of_not_ge fun S => hN (l (.inl ⟨H0.le, S⟩))
  have ck : 1 ≤ N.c + N.k := le_of_not_gt fun ck => hN (l (.inr ⟨A.2.2.1, am, .inr ⟨A.1, A.2.1, ck⟩⟩))
  have mb := (noOne R L hN).1
  rcases le_or_gt (N.b * (1 - N.f) + N.d * (N.m - N.a)) 0 with n | n
  · exact hN (SecondHeight.isLocallyRupert_of_nonpositive x _ _ _ _ _ _ _ _ _ _ _ _ h mb A.1 A.2.1 A.2.2.2 K' H0 S0 ck km am T s n)
  · exact hN (PositiveSecondHeight.isLocallyRupert_of_positive h mb A.1 A.2.1 A.2.2.2 K' H0 S0 ck km am T s n)

/-- Every solid with numbers, except `AltA` with `K > 0`, is locally Rupert, and so is every linear image. -/
theorem locallyRupert_of_numbers (R : N.Ring x U V) (L : N.Label) (no : ¬ (N.AltA ∧ 0 < N.K))
    (c4 : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0 → 1 - N.c - N.k + N.J * (N.m - N.b) < 0 →
      N.H + N.m ≤ N.b * N.s0 ∨ N.J * N.m ≤ N.k → Center x 4) : Loc x := by
  by_cases A : N.AltA
  · exact locallyRupert_of_altA R L A (not_lt.1 fun K => no ⟨A, K⟩) fun km => c4 A.1 A.2.1 (.inr km)
  by_cases B : N.AltB
  · exact altB_isLocallyRupert R L B
  rcases le_or_gt N.K 0 with K | K
  · exact bipyramid_locallyRupert_of_neither_alternative (numbers_of R L) (sub_nonpos.1 K) A B fun X Y S => c4 X Y (.inl S)
  · exact bipyramid_locallyRupert_of_visible_face (numbers_of R L) K A B fun X Y S => c4 X Y (.inl S)

/-- The main class: a balanced vertex between two centers, with a view as in the last line of `HasBipyramidNumbers`. -/
theorem mainClass : MainClass fun _ => False := by
  intro x U V S b c1 _ l
  by_contra hR
  obtain ⟨N, R, L, -⟩ := numbers S b l
  refine not_settled (CentersOfABipyramid.rot_inj 2) hR ?_
  by_cases q : N.AltA ∧ 0 < N.K
  · exact (rup_of_visible R L q.1 q.2).settled
  · exact (Loc.rup (locallyRupert_of_numbers R L q fun _ _ _ => (center_rot 2 4).2 c1)).settled

end MinimalityExtra.PentagonalBipyramid

namespace MinimalityExtra

open PentagonalBipyramid

theorem bipyramidNumbersOutsideOneRegionLocally : BipyramidNumbersOutsideOneRegionLocally := by
  intro x a b m i d f J c k H s0 s1 h no c4
  obtain ⟨U, V, R, L⟩ := exists_ring h
  exact locallyRupert_of_numbers R L (fun q => no ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, sub_pos.1 q.2⟩) c4

theorem pentagonalBipyramidIsRupert : PentagonalBipyramidIsRupert := fun W hW =>
  (settled_of_main mainClass (fun x U V S b c1 c4 t => (em (TwoZeros x U V)).elim (Ties.twoZerosBetweenCenters x U V S b c1 c4 t)
    (Ties.oneZeroBetweenCenters x U V S b c1 c4 t)) W hW).resolve_right id

theorem sevenVertexNopertHasOneOfTwoTypes : SevenVertexNopertHasOneOfTwoTypes := fun vs hc hN =>
  (sevenVertexNopertTypes vs hc hN).imp_right fun h => h.resolve_left fun hb => hN.2 (pentagonalBipyramidIsRupert vs hb)

end MinimalityExtra
