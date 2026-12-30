module

public import MinimalityExtra.TricappedMiddleRange.CaseTwoPolynomial
public import MinimalityExtra.TricappedMiddleRange.CaseThreeDefinitions
public import MinimalityExtra.TricappedMiddleRange.CaseThreeCertificates3
public import MinimalityExtra.TricappedMiddleRange.CaseThreeCertificates1
public import MinimalityExtra.TricappedMiddleRange.CaseThreeCertificates2
public import MinimalityExtra.TricappedMiddleRange.CaseThreeCertificates4
public import MinimalityExtra.TricappedMiddleRange.CaseThreeCertificates5
public import MinimalityExtra.TricappedMiddleRange.CaseThreeCertificates7
public import MinimalityExtra.TricappedMiddleRange.CaseThreeCertificates6
public import MinimalityExtra.TricappedMiddleRange.CaseThreeCertificates8

/-!
The two ends of case S3 for `x ≤ 1`, `c * β ≤ 1`, assembled from the certificates.
-/

@[expose] public section

namespace MinimalityExtra.TricappedMiddleRange.CaseThree

open PosCert PosCert.PE

/-- Case `u2`. -/
theorem Su2 {m H β c Z w δ p x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hcb : c * β ≤ 1) (hδ : 0 ≤ δ)
    (ep : p = 1 - 1) (ex : x = m + δ)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gD : 0 ≤ rD A V i β H c Z w (x - p))
    (gnbc : 0 ≤ 1 - 1 - rb x t A L V k H c Z p) (gDm : 0 ≤ rD A V i β H c Z w m)
    (gbm : 0 ≤ rb x t A L V k H c Z (x - m)) :
    0 ≤ rW x t A V k U B β H c Z w m p - ((x + Z) * H + w) * rb x t A L V k H c Z p := by
  have gm : 0 ≤ m := hm
  have gcb : 0 ≤ 1 - c * β := by linarith
  have hL1 : 0 < L := by rw [eL, eV]; linarith
  have gpn : 0 ≤ x - m := by linarith
  rcases le_total w β with hwβ | hwβ
  · have s0 : 0 ≤ β - w := by linarith
    have es : β = (β - w) + w := by ring
    rcases le_total c H with h_hc | h_hc
    · have ghc : 0 ≤ H - c := by linarith
      rcases le_total H m with h_mH | h_mH
      · have gmH : 0 ≤ m - H := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu2BhcmH.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq
           gqe gcb gnbc ghc gmH gbm
      · have gHm : 0 ≤ H - m := by linarith
        rcases le_total ((1 + 1) * x) 1 with h_x2 | h_x2
        · have gx2 : 0 ≤ 1 - (1 + 1) * x := by linarith
          refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
          exact Lu2BhcHmx2.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD
             geq gqe gcb gnbc ghc gHm gx2 gbm
        · have g2x : 0 ≤ (1 + 1) * x - 1 := by linarith
          refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
          exact Lu2BhcHm2x.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD
             geq gqe gcb gnbc ghc gHm g2x gbm
    · have gch : 0 ≤ c - H := by linarith
      rcases le_total H m with h_mH | h_mH
      · have gmH : 0 ≤ m - H := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu2BchmH.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq
           gqe gcb gnbc gch gmH gbm
      · have gHm : 0 ≤ H - m := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu2BchHm.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq
           gqe gcb gnbc gch gHm gbm
  · have s0 : 0 ≤ w - β := by linarith
    have es : w = β + (w - β) := by ring
    rcases le_total c H with h_hc | h_hc
    · have ghc : 0 ≤ H - c := by linarith
      rcases le_total H m with h_mH | h_mH
      · have gmH : 0 ≤ m - H := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu2WhcmH.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq
           gqe gcb gnbc ghc gmH gs gbm
      · have gHm : 0 ≤ H - m := by linarith
        rcases le_total ((1 + 1) * x) 1 with h_x2 | h_x2
        · have gx2 : 0 ≤ 1 - (1 + 1) * x := by linarith
          refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
          exact Lu2WhcHmx2.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD
             geq gqe gcb gnbc ghc gHm gx2 gs gbm
        · have g2x : 0 ≤ (1 + 1) * x - 1 := by linarith
          refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
          exact Lu2WhcHm2x.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD
             geq gqe gcb gnbc ghc gHm g2x gs gbm
    · have gch : 0 ≤ c - H := by linarith
      rcases le_total H m with h_mH | h_mH
      · have gmH : 0 ≤ m - H := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu2WchmH.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq
           gqe gcb gnbc gch gmH gs gbm
      · have gHm : 0 ≤ H - m := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu2WchHm.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq
           gqe gcb gnbc gch gHm gs gbm

/-- Case `u3`. -/
theorem Su3 {m H β c Z w δ p x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hcb : c * β ≤ 1) (hδ : 0 ≤ δ)
    (ep : p = 1 - 1) (ex : x = m + δ)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gnD : 0 ≤ 1 - 1 - rD A V i β H c Z w (x - p))
    (gDm : 0 ≤ rD A V i β H c Z w m) (gbc : 0 ≤ rb x t A L V k H c Z p) (ghc : 0 ≤ H - c) (h1 : w ≤ β → β ≤ 1) :
    0 ≤ rW x t A V k U B β H c Z w m p - ((H + c) * x) * rD A V i β H c Z w (x - p) := by
  have gm : 0 ≤ m := hm
  have gcb : 0 ≤ 1 - c * β := by linarith
  have hL1 : 0 < L := by rw [eL, eV]; linarith
  have gpn : 0 ≤ x - m := by linarith
  rcases le_total w β with hwβ | hwβ
  · have s0 : 0 ≤ β - w := by linarith
    have es : β = (β - w) + w := by ring
    have g1b : 0 ≤ 1 - β := by linarith [h1 hwβ]
    rcases le_total H m with h_mH | h_mH
    · have gmH : 0 ≤ m - H := by linarith
      rcases le_total ((1 + 1) * x) 1 with h_x2 | h_x2
      · have gx2 : 0 ≤ 1 - (1 + 1) * x := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu3BhcmHx2.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD
           geq gqe gcb gbc ghc gmH gx2
      · have g2x : 0 ≤ (1 + 1) * x - 1 := by linarith
        rcases le_total c Z with h_Zc | h_Zc
        · have gZc : 0 ≤ Z - c := by linarith
          refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
          exact Lu3BhcmH2x1bZc.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH
             gnD geq gqe gcb gbc ghc gmH g2x g1b gZc gDm
        · have gcZ : 0 ≤ c - Z := by linarith
          refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
          exact Lu3BhcmH2x1bcZ.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH
             gnD geq gqe gcb gbc ghc gmH g2x g1b gcZ gDm
    · have gHm : 0 ≤ H - m := by linarith
      rcases le_total ((1 + 1) * x) 1 with h_x2 | h_x2
      · have gx2 : 0 ≤ 1 - (1 + 1) * x := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu3BhcHmx2.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD
           geq gqe gcb gbc ghc gHm gx2
      · have g2x : 0 ≤ (1 + 1) * x - 1 := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu3BhcHm2x.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD
           geq gqe gcb gbc ghc gHm g2x gDm
  · have s0 : 0 ≤ w - β := by linarith
    have es : w = β + (w - β) := by ring
    rcases le_total H m with h_mH | h_mH
    · have gmH : 0 ≤ m - H := by linarith
      rcases le_total ((1 + 1) * x) 1 with h_x2 | h_x2
      · have gx2 : 0 ≤ 1 - (1 + 1) * x := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu3WhcmHx2.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD
           geq gqe gcb ghc gmH gx2 gs gDm gbc
      · have g2x : 0 ≤ (1 + 1) * x - 1 := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu3WhcmH2x.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD
           geq gqe gcb gbc ghc gmH g2x gs gDm
    · have gHm : 0 ≤ H - m := by linarith
      rcases le_total ((1 + 1) * x) 1 with h_x2 | h_x2
      · have gx2 : 0 ≤ 1 - (1 + 1) * x := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu3WhcHmx2.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD
           geq gqe gcb ghc gbc gHm gx2 gs gDm
      · have g2x : 0 ≤ (1 + 1) * x - 1 := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu3WhcHm2x.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD
           geq gqe gcb ghc gHm gbc g2x gs gDm

/-- Case `u4`. -/
theorem Su4 {m H β c Z w δ p x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hcb : c * β ≤ 1) (hδ : 0 ≤ δ)
    (ep : p = 1 - 1) (ex : x = m + δ)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gnD : 0 ≤ 1 - 1 - rD A V i β H c Z w (x - p))
    (gDm : 0 ≤ rD A V i β H c Z w m) (gnbc : 0 ≤ 1 - 1 - rb x t A L V k H c Z p)
    (gbm : 0 ≤ rb x t A L V k H c Z (x - m)) (ghc : 0 ≤ H - c) (h1 : w ≤ β → β ≤ 1) :
    0 ≤ rW x t A V k U B β H c Z w m p - ((x + Z) * H + w) * rb x t A L V k H c Z p - ((H + c) * x) * rD A V i β H c Z w (x - p) := by
  have gm : 0 ≤ m := hm
  have gcb : 0 ≤ 1 - c * β := by linarith
  have hL1 : 0 < L := by rw [eL, eV]; linarith
  have gpn : 0 ≤ x - m := by linarith
  rcases le_total w β with hwβ | hwβ
  · have s0 : 0 ≤ β - w := by linarith
    have es : β = (β - w) + w := by ring
    have g1b : 0 ≤ 1 - β := by linarith [h1 hwβ]
    rcases le_total H m with h_mH | h_mH
    · have gmH : 0 ≤ m - H := by linarith
      refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
      exact Lu4BhcmH.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD geq
         gqe gcb gnbc ghc gmH gDm gbm
    · have gHm : 0 ≤ H - m := by linarith
      rcases le_total ((1 + 1) * x) 1 with h_x2 | h_x2
      · have gx2 : 0 ≤ 1 - (1 + 1) * x := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu4BhcHmx2.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD
           geq gqe gcb gnbc ghc gHm gx2 gDm gbm
      · have g2x : 0 ≤ (1 + 1) * x - 1 := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu4BhcHm2x1b.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD
           geq gqe gcb gnbc ghc gHm g2x g1b gDm gbm
  · have s0 : 0 ≤ w - β := by linarith
    have es : w = β + (w - β) := by ring
    rcases le_total H m with h_mH | h_mH
    · have gmH : 0 ≤ m - H := by linarith
      refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
      exact Lu4WhcmH.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD geq
         gqe gcb gnbc ghc gmH gs gDm gbm
    · have gHm : 0 ≤ H - m := by linarith
      rcases le_total ((1 + 1) * x) 1 with h_x2 | h_x2
      · have gx2 : 0 ≤ 1 - (1 + 1) * x := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu4WhcHmx2.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD
           geq gqe gcb gnbc ghc gHm gx2 gs gDm gbm
      · have g2x : 0 ≤ (1 + 1) * x - 1 := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu4WhcHm2x.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD
           geq gqe gcb gnbc ghc gHm g2x gs gDm gbm

/-- Case `u5`. -/
theorem Su5 {m H β c Z w δ p x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hcb : c * β ≤ 1) (hδ : 0 ≤ δ)
    (ep : p = 1 - 1) (ex : x = m + δ)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gnD : 0 ≤ 1 - 1 - rD A V i β H c Z w (x - p))
    (gDm : 0 ≤ rD A V i β H c Z w m) (gch : 0 ≤ c - H) :
    0 ≤ (1 + 1 + 1 + 1) * rW x t A V k U B β H c Z w m p - (((1 + 1 + 1 + 1) * x + (1 + 1 + 1) * Z) * H + (1 + 1 + 1 + 1) * w) * rb x t A L V k H c Z p - (1 + 1 + 1 + 1) * ((H + c) * x) * rD A V i β H c Z w (x - p) := by
  have gm : 0 ≤ m := hm
  have gcb : 0 ≤ 1 - c * β := by linarith
  have hL1 : 0 < L := by rw [eL, eV]; linarith
  have gpn : 0 ≤ x - m := by linarith
  rcases le_total w β with hwβ | hwβ
  · have s0 : 0 ≤ β - w := by linarith
    have es : β = (β - w) + w := by ring
    rcases le_total H m with h_mH | h_mH
    · have gmH : 0 ≤ m - H := by linarith
      rcases le_total ((1 + 1) * x) 1 with h_x2 | h_x2
      · have gx2 : 0 ≤ 1 - (1 + 1) * x := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + β) ?_ (by linarith)
        exact Lu5BchmHx2.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD
           geq gqe gcb gch gmH gx2 gDm
      · have g2x : 0 ≤ (1 + 1) * x - 1 := by linarith
        refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
        exact Lu5BchmH2x.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD
           geq gqe gcb gch gmH g2x gDm
    · have gHm : 0 ≤ H - m := by linarith
      refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
      exact Lu5BchHm.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD geq
         gqe gcb gch gHm
  · have s0 : 0 ≤ w - β := by linarith
    have es : w = β + (w - β) := by ring
    rcases le_total H m with h_mH | h_mH
    · have gmH : 0 ≤ m - H := by linarith
      refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
      exact Lu5WchmH.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD geq
         gqe gcb gch gmH gs gDm
    · have gHm : 0 ≤ H - m := by linarith
      refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
      exact Lu5WchHm.main hm hH hβ hc hZ s0 hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gnD geq
         gqe gcb gch gHm gs gDm

/-- Case `m5`. -/
theorem Sm5 {m p H β c Z w x q B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hcb : c * β ≤ 1) (hp : 0 ≤ p)
    (ex : x = m + p) (eq : q = 1 - 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gex : 0 ≤ 1 - x)
    (gD : 0 ≤ rD A V i β H c Z w (x - p)) (gnDx : 0 ≤ 1 - 1 - rD A V i β H c Z w x) (gch : 0 ≤ c - H) :
    0 ≤ (1 + 1 + 1 + 1) * rW x t A V k U B β H c Z w m p - (((1 + 1 + 1 + 1) * x + (1 + 1 + 1) * Z) * H + (1 + 1 + 1 + 1) * w) * rb x t A L V k H c Z p - (1 + 1 + 1 + 1) * ((H + c) * x) * rD A V i β H c Z w (x - p) := by
  have gm : 0 ≤ m := hm
  have gcb : 0 ≤ 1 - c * β := by linarith
  have hL1 : 0 < L := by rw [eL, eV]; linarith
  have gpn : 0 ≤ x - m := by linarith
  rcases le_total w β with hwβ | hwβ
  · have s0 : 0 ≤ β - w := by linarith
    have es : β = (β - w) + w := by ring
    rcases le_total H m with h_mH | h_mH
    · have gmH : 0 ≤ m - H := by linarith
      refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
      exact Lm5BchmH.main hm hp hH s0 hc hZ hw es ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq gqe
         gcb gch gmH gex gnDx
    · have gHm : 0 ≤ H - m := by linarith
      refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
      exact Lm5BchHm.main hm hp hH s0 hc hZ hw es ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq gqe
         gcb gch gHm gex gnDx
  · have s0 : 0 ≤ w - β := by linarith
    have es : w = β + (w - β) := by ring
    rcases le_total H m with h_mH | h_mH
    · have gmH : 0 ≤ m - H := by linarith
      refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
      exact Lm5WchmH.main hm hp hH hβ hc hZ s0 es ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq gqe
         gcb gch gmH gs gex gnDx
    · have gHm : 0 ≤ H - m := by linarith
      refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
      exact Lm5WchHm.main hm hp hH hβ hc hZ s0 es ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq gqe
         gcb gch gHm gs gex gnDx

/-- Case `m3`. -/
theorem Sm3 {m p H β c Z w x q B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hcb : c * β ≤ 1) (hp : 0 ≤ p)
    (ex : x = m + p) (eq : q = 1 - 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gex : 0 ≤ 1 - x)
    (gD : 0 ≤ rD A V i β H c Z w (x - p)) (gnDx : 0 ≤ 1 - 1 - rD A V i β H c Z w x)
    (gbx : 0 ≤ rb x t A L V k H c Z q) (ghc : 0 ≤ H - c) (h1 : w ≤ β → β ≤ 1) :
    0 ≤ rW x t A V k U B β H c Z w m p - ((H + c) * x) * rD A V i β H c Z w (x - p) := by
  have gm : 0 ≤ m := hm
  have gcb : 0 ≤ 1 - c * β := by linarith
  have hL1 : 0 < L := by rw [eL, eV]; linarith
  have gpn : 0 ≤ x - m := by linarith
  rcases le_total w β with hwβ | hwβ
  · have s0 : 0 ≤ β - w := by linarith
    have es : β = (β - w) + w := by ring
    have g1b : 0 ≤ 1 - β := by linarith [h1 hwβ]
    rcases le_total H m with h_mH | h_mH
    · have gmH : 0 ≤ m - H := by linarith
      refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
      exact Lm3BhcmH1b.main hm hp hH s0 hc hZ hw es ex eq eB ei eU ek eV et eA eL eD gj gE g3 gd glH geq gqe
         gcb ghc gD gmH g1b gex gbx gnDx
    · have gHm : 0 ≤ H - m := by linarith
      refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
      exact Lm3BhcHm1b.main hm hp hH s0 hc hZ hw es ex eq eB ei eU ek eV et eA eL eD gj gE g3 gd glH geq gqe
         gcb ghc gHm g1b gex gbx gnDx
  · have s0 : 0 ≤ w - β := by linarith
    have es : w = β + (w - β) := by ring
    exact Lm3Whc.main hm hp hH hβ hc hZ s0 es ex eq eB ei eU ek eV et eA eL eD gj gE g3 gd glH geq gqe gcb
       ghc gD gs gex gbx gnDx

/-- Case `m4`. -/
theorem Sm4 {m p H β c Z w x q B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hcb : c * β ≤ 1) (hp : 0 ≤ p)
    (ex : x = m + p) (eq : q = 1 - 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gex : 0 ≤ 1 - x)
    (gD : 0 ≤ rD A V i β H c Z w (x - p)) (gnDx : 0 ≤ 1 - 1 - rD A V i β H c Z w x)
    (gnbx : 0 ≤ 1 - 1 - rb x t A L V k H c Z q) (ghc : 0 ≤ H - c) (h1 : w ≤ β → β ≤ 1) :
    0 ≤ rW x t A V k U B β H c Z w m p - ((x + Z) * H + w) * rb x t A L V k H c Z p - ((H + c) * x) * rD A V i β H c Z w (x - p) := by
  have gm : 0 ≤ m := hm
  have gcb : 0 ≤ 1 - c * β := by linarith
  have hL1 : 0 < L := by rw [eL, eV]; linarith
  have gpn : 0 ≤ x - m := by linarith
  rcases le_total w β with hwβ | hwβ
  · have s0 : 0 ≤ β - w := by linarith
    have es : β = (β - w) + w := by ring
    have g1b : 0 ≤ 1 - β := by linarith [h1 hwβ]
    rcases le_total H m with h_mH | h_mH
    · have gmH : 0 ≤ m - H := by linarith
      refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
      exact Lm4BhcmH1b.main hm hp hH s0 hc hZ hw es ex eq eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq
         gqe gcb ghc gmH g1b gex gnbx gnDx
    · have gHm : 0 ≤ H - m := by linarith
      refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
      exact Lm4BhcHm1b.main hm hp hH s0 hc hZ hw es ex eq eB ei eU ek eV et eA eL eD gj gE g3 gd glH geq gqe
         gcb ghc gD gHm g1b gex gnbx gnDx
  · have s0 : 0 ≤ w - β := by linarith
    have es : w = β + (w - β) := by ring
    exact Lm4Whc.main hm hp hH hβ hc hZ s0 es ex eq eB ei eU ek eV et eA eL eD gj gE g3 gd glH gD geq gqe
       gcb ghc gs gex gnbx gnDx

/-- Case `u6`. -/
theorem Su6 {m H β c Z w δ p x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hcb : c * β ≤ 1) (hδ : 0 ≤ δ)
    (ep : p = 1 - 1) (ex : x = m + δ)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gnD : 0 ≤ 1 - 1 - rD A V i β H c Z w (x - p))
    (gDm : 0 ≤ rD A V i β H c Z w m) (gbc : 0 ≤ rb x t A L V k H c Z p) (ghc : 0 ≤ H - c) (gb1x : 0 ≤ β - 1)
    (hwβ : w ≤ β) :
    0 ≤ rW x t A V k U B β H c Z w m p := by
  have gm : 0 ≤ m := hm
  have gcb : 0 ≤ 1 - c * β := by linarith
  have hL1 : 0 < L := by rw [eL, eV]; linarith
  have gpn : 0 ≤ x - m := by linarith
  have s0 : 0 ≤ β - w := by linarith
  have es : β = (β - w) + w := by ring
  rcases le_total H m with h_mH | h_mH
  · have gmH : 0 ≤ m - H := by linarith
    refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
    exact Lu6Bhcb1xmH.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH geq gqe
       gcb gbc ghc gb1x gmH gDm
  · have gHm : 0 ≤ H - m := by linarith
    refine nonneg_of_mul_nonneg_right (a := 1 + c) ?_ (by linarith)
    exact Lu6Bhcb1xHm.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH geq gqe
       gcb gbc ghc gb1x gHm gDm

/-- Case `u7`. -/
theorem Su7 {m H β c Z w δ p x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hcb : c * β ≤ 1) (hδ : 0 ≤ δ)
    (ep : p = 1 - 1) (ex : x = m + δ)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gnD : 0 ≤ 1 - 1 - rD A V i β H c Z w (x - p))
    (gDm : 0 ≤ rD A V i β H c Z w m) (gnbc : 0 ≤ 1 - 1 - rb x t A L V k H c Z p)
    (gbm : 0 ≤ rb x t A L V k H c Z (x - m)) (ghc : 0 ≤ H - c) (gb1x : 0 ≤ β - 1) (hwβ : w ≤ β) :
    0 ≤ rW x t A V k U B β H c Z w m p - ((x + Z) * H + w) * rb x t A L V k H c Z p := by
  have gm : 0 ≤ m := hm
  have gcb : 0 ≤ 1 - c * β := by linarith
  have hL1 : 0 < L := by rw [eL, eV]; linarith
  have gpn : 0 ≤ x - m := by linarith
  have s0 : 0 ≤ β - w := by linarith
  have es : β = (β - w) + w := by ring
  exact Lu7Bhcb1x.main hm hH s0 hc hZ hw hδ es ep ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH geq gqe gcb
     ghc gnD gb1x gnbc gDm gbm

/-- Case `m6`. -/
theorem Sm6 {m p H β c Z w x q B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hcb : c * β ≤ 1) (hp : 0 ≤ p)
    (ex : x = m + p) (eq : q = 1 - 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gex : 0 ≤ 1 - x)
    (gD : 0 ≤ rD A V i β H c Z w (x - p)) (gnDx : 0 ≤ 1 - 1 - rD A V i β H c Z w x)
    (gbx : 0 ≤ rb x t A L V k H c Z q) (ghc : 0 ≤ H - c) (gb1x : 0 ≤ β - 1) (hwβ : w ≤ β) :
    0 ≤ rW x t A V k U B β H c Z w m p := by
  have gm : 0 ≤ m := hm
  have gcb : 0 ≤ 1 - c * β := by linarith
  have hL1 : 0 < L := by rw [eL, eV]; linarith
  have gpn : 0 ≤ x - m := by linarith
  have s0 : 0 ≤ β - w := by linarith
  have es : β = (β - w) + w := by ring
  exact Lm6Bhcb1x.main hm hp hH s0 hc hZ hw es ex eB ei eU ek eV et eA eL eD gj gE g3 gd glH geq gqe ghc
     gb1x

/-- Case `m7`. -/
theorem Sm7 {m p H β c Z w x q B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hcb : c * β ≤ 1) (hp : 0 ≤ p)
    (ex : x = m + p) (eq : q = 1 - 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U)
    (eV : V = Z + w) (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V)
    (eD : D = x + (t + 1) * k)
    (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m) (gd : 0 ≤ 1 - c) (gE : 0 ≤ 1 - (x - p))
    (geq : 0 ≤ L * (x - m - p) - Z * D + L * (p + t * H)) (gqe : 0 ≤ Z * D - L * (x - m - p) - L * (p + t * H))
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gex : 0 ≤ 1 - x)
    (gD : 0 ≤ rD A V i β H c Z w (x - p)) (gnDx : 0 ≤ 1 - 1 - rD A V i β H c Z w x)
    (gnbx : 0 ≤ 1 - 1 - rb x t A L V k H c Z q) (ghc : 0 ≤ H - c) (gb1x : 0 ≤ β - 1) (hwβ : w ≤ β) :
    0 ≤ rW x t A V k U B β H c Z w m p - ((x + Z) * H + w) * rb x t A L V k H c Z p := by
  have gm : 0 ≤ m := hm
  have gcb : 0 ≤ 1 - c * β := by linarith
  have hL1 : 0 < L := by rw [eL, eV]; linarith
  have gpn : 0 ≤ x - m := by linarith
  have s0 : 0 ≤ β - w := by linarith
  have es : β = (β - w) + w := by ring
  exact Lm7Bhcb1x.main hm hp hH s0 hc hZ hw es ex eq eB ei eU ek eV et eA eL eD gj gE g3 gd glH geq gqe gcb
     ghc gb1x gex gnbx

end MinimalityExtra.TricappedMiddleRange.CaseThree
