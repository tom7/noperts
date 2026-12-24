module

public import Pipeline.CapStrict
public import Pipeline.HalfTurnBasic

@[expose] public section

/-!
# Fits with contact in a cap at the mirror normal (1, 0, -1)

The part of `Septopert.capFitHolds_of_cert` and its relatives that does not depend on the solid, for a cap with the frame `(0, 1, 0)`,
`(1, 0, 1)`, `(1, 0, -1)` and the size `μ`, and the main function of a program that checks a certificate of this kind.
-/

namespace Noperts.Pipeline.Cap

open scoped Matrix

/-- With a strictly checked certificate for the solid `S` the identity is the only fit with contact in the cap. -/
theorem CapCert.eq_zero_of_mirrorCap (c : CapCert) (hc : c.checkS = true) (hS : c.st.strongScale = 2) (hmcm : 1 ≤ c.st.mcm)
    (hf : ∀ v, frameCoord c.st v 0 = v 1 ∧ frameCoord c.st v 1 = (v 0 + v 2) / 2 ∧ frameCoord c.st v 2 = (v 0 - v 2) / 2)
    {μ : ℚ} (hmu : c.pr.mu0 = μ) {S : Set ℝ³} (hV : S = convexHull ℝ {v | ∃ vj ∈ c.verts.toList.map kv, v = toEuc vj}) {p : MatrixPose}
    (hu : 0 < p.view 0 - p.view 2 ∧ 2 * |p.view 1| ≤ (μ : ℝ) * (p.view 0 - p.view 2) ∧ |p.view 0 + p.view 2| ≤ (μ : ℝ) * (p.view 0 - p.view 2))
    {w : Fin 3 → ℝ} (hR : p.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2))
    (hw : |w 1| ≤ 2 * (μ : ℝ) ∧ |w 0 + w 2| ≤ 4 * (μ : ℝ) ∧ |w 0 - w 2| ≤ 4 * (μ : ℝ) ^ 2)
    (hcell : Matrix.trace (halfTurnMat p.view * p.relativeRotation * gMat c.Gcol) ≤ Matrix.trace p.relativeRotation)
    (hfit : FitsWithin 0 p S) : w = 0 := by
  have hrange : ∀ i : Fin 3, (c.st.range i : ℝ) = 2 := by
    intro i; simp only [Setup.range, hS]; split_ifs <;> norm_num
  obtain ⟨hu0, hu1, hu2⟩ := hu
  obtain ⟨hw1, hw2, hw3⟩ := hw
  refine c.eq_zero_of_fits hc (by omega) hmcm S hV p ?_ ?_ ?_ w hR ?_ (fun _ => hcell) hfit
  · rw [(hf p.view).2.2]; linarith
  · rw [(hf p.view).1, (hf p.view).2.2, hmu]; linarith
  · rw [(hf p.view).2.1, (hf p.view).2.2, hmu, abs_div, abs_two]; linarith
  · intro i
    rw [hrange i, hmu]
    fin_cases i
    · change |frameCoord c.st w 0| ≤ 2 * (μ : ℝ) ^ 1
      rw [(hf w).1, pow_one]; exact hw1
    · change |frameCoord c.st w 1| ≤ 2 * (μ : ℝ) ^ 1
      rw [(hf w).2.1, pow_one, abs_div, abs_two]; linarith
    · change |frameCoord c.st w 2| ≤ 2 * (μ : ℝ) ^ 2
      rw [(hf w).2.2, abs_div, abs_two]; linarith

/-- The main function of a program `name` that decodes a certificate, checks it with `ok`, and instantiates the claim `P`. With the argument `diag`
it only prints the result and the time of each chart. -/
def capFitMain (name claim : String) (decode : Array String → CapCert) (ok : CapCert → Bool) {P : Prop} (sound : ∀ c, ok c = true → P)
    (args : List String) : IO UInt32 := do
  let (file, diag) ← match args with
    | [f] => pure (f, false)
    | [f, "diag"] => pure (f, true)
    | _ => throw (IO.userError s!"usage: {name} <cap.cert> [diag]")
  let c := decode (← IO.FS.lines file)
  IO.println s!"cap: {c.charts.length} charts of {(chartList c.st c.pr c.zOf).length}, {c.verts.size} vertices, {c.wits.size} witnesses, mu0 {c.pr.mu0}"
  if diag then
    for e in c.charts do
      let t0 ← IO.monoMsNow
      let r := chartParS c 6 e
      IO.println s!"chart {repr e.1.kind} side {e.1.side} axis {e.1.axis} sign {e.1.sign}: {r}, {(← IO.monoMsNow) - t0} ms"
      (← IO.getStdout).flush
    return 0
  let t0 ← IO.monoMsNow
  if h : ok c = true then
    let _holds : PLift P := ⟨sound c h⟩
    IO.println s!"valid strict cap certificate: {claim} verified, {(← IO.monoMsNow) - t0} ms"
    return 0
  else
    IO.eprintln s!"the strict cap check fails ({(← IO.monoMsNow) - t0} ms)"
    return 1

end Noperts.Pipeline.Cap
