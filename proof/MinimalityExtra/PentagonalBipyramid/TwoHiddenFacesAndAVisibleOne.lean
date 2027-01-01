module

public import MinimalityExtra.PentagonalBipyramid.Cases
public import MinimalityExtra.PentagonalBipyramid.MainCase
public import MinimalityExtra.PentagonalBipyramid.NonpositiveHeight
public import MinimalityExtra.PentagonalBipyramid.CornerCase
public import MinimalityExtra.RingAgainstAQuadrilateral
public import MinimalityExtra.PentagonalBipyramid.Statements4

/-!
# The numbers of a bipyramid over a pentagon, and two hidden faces with a visible one

- `exists_ring`, `numbers_of`: between `HasBipyramidNumbers` and the structures `Nums.Ring` and `Nums.Label`.
- `J_farSide`: the case `H ≤ 0`.
- `rup_of_visible`: Suppose that in the view from `3` to `2` the faces `045` and `046` are hidden and `016` is not, that the plane of `0`, `5`, `6` has `2`
  strictly on the side of `3` and `4` (`Nums.AltA`), and that the face `125` is visible in the view from `3` to `6` (`K > 0`). Then the solid is Rupert.
  This is the only case with a passage far from the trivial position. Outside of some regions, the heights of the vertices in five views give inequalities
  between nine numbers of the shape and two of the metric without a solution: the main case (`OpenShape.J_main_large`), the corner case (`lowFCorner`),
  where thin solids have a passage that turns by a right angle, and the regions of `Cases`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra FiveRows
open MinimalityExtra.CentersOfABipyramid (rot rot_inj)
open MinimalityExtra.FiveWrongOrders (Loc)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

/-! ## The numbers -/

theorem numbers_of (R : N.Ring x U V) (L : N.Label) : HasBipyramidNumbers x N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 := by
  refine ⟨fun j => ?_, R.hm, R.hA, R.hB, L.e1, L.e2, L.es, L.a0, L.b0, L.m0, L.i0, L.d0, L.f0, L.c0, L.k0, L.iJ, L.J1, L.di, L.L0, L.s10, L.s01, L.s11, L.R1, L.mb, L.v1⟩
  have e : ∀ {t t' : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x t n → t' = t → ∃ n, IsOuterNormal x t' n := fun h r => ⟨_, r ▸ h⟩
  fin_cases j
  exacts [⟨e R.a0 (by decide), e R.b0 (by decide)⟩, ⟨e R.a1 (by decide), e R.b1 (by decide)⟩, ⟨e R.a2 (by decide), e R.b2 (by decide)⟩,
    ⟨e R.a3 (by decide), e R.b3 (by decide)⟩, ⟨e R.a4 (by decide), e R.b4 (by decide)⟩]

theorem exists_ring {a b m i d f J c k H s0 s1 : ℝ} (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1) :
    ∃ U V, (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).Ring x U V ∧ (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).Label := by
  obtain ⟨F, hm, hA, hB, e1, e2, es, a0, b0, m0, i0, d0, f0, c0, k0, iJ, J1, di, L0, s10, s01, s11, R1, mb, v1⟩ := h
  choose U hU using fun j => (F j).1
  choose V hV using fun j => (F j).2
  have e : ∀ {t t' : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x t n → t' = t → IsOuterNormal x t' n := fun h r => r ▸ h
  exact ⟨U, V, ⟨e (hU 0) (by decide), e (hU 1) (by decide), e (hU 2) (by decide), e (hU 3) (by decide), e (hU 4) (by decide),
    e (hV 0) (by decide), e (hV 1) (by decide), e (hV 2) (by decide), e (hV 3) (by decide), e (hV 4) (by decide), hm, hA, hB, c0, d0, iJ, J1⟩,
    ⟨a0, b0, m0, i0, d0, f0, c0, k0, iJ, J1, e1, e2, es, s10, s01, s11, R1, mb, v1, di, L0⟩⟩

/-! ## An apex on the far side of a face -/

/-- **`H ≤ 0`.** `BipyramidWithApexOnFarSideOfFaceLocally`, with a label at `3`: `J + k < 1` and the wide angle are free, as
otherwise `J_twoViewsAll` or `J_wideAngle` applies. The sign of `K` and the number `(b J + c) s0` are not used. -/
theorem J_farSide {N : Nums} (R : N.Ring x U V) (L : N.Label) (front : N.b * N.s0 ≤ N.H + N.m) (delta : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m))
    (km : N.k < N.J * N.m) (am : N.m ≤ N.a) (low : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k)) (H0 : N.H ≤ 0) : Loc x := by
  rcases le_or_gt 1 (N.J + N.k) with Jk | Jk
  · exact J_twoViewsAll R L Jk delta.le
  rcases le_or_gt (N.a * (N.i + N.f - N.d) + N.b) (1 + N.m) with wide | wide
  · exact J_wideAngle R L delta.le wide
  exact bipyramidWithApexOnFarSideOfFaceLocally x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.k0 L.i0 L.iJ L.J1 L.di L.L0 L.e1 L.e2 H0 (by linarith) delta km am low Jk (by linarith)

/-! ## The face `125` is visible in the view from `3` to `6` -/

/-- With `J m ≤ k`, also `J d < c (1 - i)`, or the ring and a quadrilateral give a passage. -/
theorem ring_loc (R : N.Ring x U V) (L : N.Label) (A : N.AltA) (km : N.J * N.m ≤ N.k) (cj : N.c * (1 - N.i) ≤ N.J * N.d) : Loc x :=
  RingAgainstQuadrilateral.solid_loc R L.e1 L.e2 L.es L.s10.le L.mb.le A.1 (by linarith [A.2.1]) A.2.2.1 A.2.2.2 km cj

/-- **`A` with `K > 0`.** A solid whose numbers satisfy the alternative `A` and `K > 0` is Rupert. -/
theorem rup_of_visible (R : N.Ring x U V) (L : N.Label) (A : N.AltA) (K : 0 < N.K) : Rup x := by
  by_contra hR
  have hN : ¬ Loc x := fun l => hR (Loc.rup l)
  have leaf : ∀ {P : Nums → Prop}, JLeaf P → ¬ P N := fun q p => hR (q _ _ _ N R L p)
  have np : N.NoPushed := fun F I G M s hF hI hG hM sF sI Hs Ms sG => hN (pushed R L A hF hI hG hM sF sI Hs Ms sG)
  have Jc : 1 ≤ N.J + N.c := not_lt.1 fun h => hN (J_narrow R L (AltA.narrow L A) K h)
  rcases le_or_gt (N.J * (N.f - N.d)) ((1 - N.i) * (1 - N.c - N.k)) with fd | fd
  · rcases lt_or_ge N.k (N.J * N.m) with km | km
    · have g : 1 < (N.b * N.J + N.c) * N.s0 := lt_of_not_ge fun s => hN (J_small R L km (J_cd L fd) (J_g A km.le) s)
      obtain ⟨Jk, c1, bs, H0, ck, wall, far⟩ := lowF_facts R L hN A K km fd g
      have P : N.b * (1 - N.f) + N.d * (N.m - N.a) ≤ 0 :=
        not_lt.1 fun q => hN (J_bothHeights R L (Nums.lowF_height L (noTwo R L hN) A K fd Jc g c1 bs ck far q))
      have am : 0 < N.a - N.m := by
        have h : 0 < N.c * (N.a - 1 - N.m + N.b * N.s1) := by
          linarith [A.2.2.2, mul_pos L.b0 (show 0 < N.c * N.s1 - (1 - N.J - N.k) by linarith [L.R1])]
        linarith [pos_of_mul_pos_right h L.c0.le]
      have N0 : N.b * (1 - N.f) + N.d * (N.m - N.a) < (N.a - N.m) * (N.i * N.b - N.d) := P.trans_lt (mul_pos am (sub_pos.2 L.di))
      exact leaf (JLeafA.of_twoViews lowFCorner) ⟨np, A, K, km, fd, Jc, g, Jk, c1, bs, H0, ⟨ck, wall, fun p => ⟨(far p).1, (far p).2 N0⟩⟩, P⟩
    · exact hN (ring_loc R L A km (J_cd L fd).le)
  · rcases le_or_gt N.k (N.J * N.m) with km | km
    · exact hN (J_pentagonShadow R L A.1 km fd (by linarith [A.2.2.2]))
    · rcases le_or_gt 1 N.b with b1 | b1
      · have cj : N.J * N.d < N.c * (1 - N.i) := lt_of_not_ge fun cj => hN (ring_loc R L A km.le cj)
        refine leaf (JLeafA.of_twoViews OpenShape.J_main_large) ⟨np, A, K, km, fd, Jc, b1, cj, ck_facts R L hN A K, not_lt.1 fun t => hN fun B => ?_⟩
        exact RingAgainstQuadrilateral.solid_row (R.map B) L.e1 L.e2 L.es L.s10 L.mb L.v1 A.1 (by linarith [A.2.1]) A.2.2.1 A.2.2.2 K km cj b1 Jc
          (mul_div_cancel₀ _ (sub_pos.2 L.J1).ne') (by rw [mul_sub, mul_div_cancel₀ _ L.J0.ne']) (mul_div_cancel₀ _ L.c0.ne') t
      · exact (J_smallB R L hN A K km Jc b1).elim

end MinimalityExtra.PentagonalBipyramid
