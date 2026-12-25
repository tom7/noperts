import Septopert.ArcFit

/-!
Checks an arc cap certificate of the Septopert strictly and instantiates the claim about fits with contact
(`Septopert.arcFitHolds_of_cert`).

Usage: `checkSeptopertArcFit <cert.txt> [diag]` (`diag`: only the results of the charts in the file).
-/

open Noperts.Pipeline
open Noperts.Pipeline.ArcCap
open Septopert

def main (args : List String) : IO Unit := do
  let (file, diag) ← match args with
    | [f] => pure (f, false)
    | [f, "diag"] => pure (f, true)
    | _ => throw (IO.userError "usage: checkSeptopertArcFit <cert.txt> [diag]")
  let c := decodeCert arcBlends (← IO.FS.lines file)
  IO.println s!"arc cap: {c.length} charts of {requiredCharts.length} required"
  let t0 ← IO.monoMsNow
  if diag then
    let tasks := c.map fun e => Task.spawn fun _ => (e.1, strictChartCheck arcVerts apexFrame m7Params e.1 e.2)
    for task in tasks do
      let (id, ok) := task.get
      IO.println s!"chart {repr id}: {ok}"
  else if h : arcFitOkPar c = true then
    IO.println s!"valid strict arc cap certificate: {(← IO.monoMsNow) - t0} ms"
    let _holds : ArcFitHolds := arcFitHolds_of_cert c (arcFitOk_of_par c h)
    IO.println "instantiated: ArcFitHolds (Septopert.arcFitHolds_of_cert)"
  else
    throw (IO.userError s!"the strict check fails ({(← IO.monoMsNow) - t0} ms)")
