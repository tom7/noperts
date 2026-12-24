import SeptopertM18.CapFit

/-!
Checks a cap certificate of the SeptopertM18 at its mirror normal with the strict test, and instantiates the claim about fits
with contact (`SeptopertM18.capFitHolds_of_cert`).

Usage: `checkSeptopertM18CapFit <cap.cert> [diag]` (`diag`: only the result and the time of each chart in the file).
-/

open Noperts.Pipeline.Cap
open SeptopertM18

def main (args : List String) : IO UInt32 := do
  let (file, diag) ← match args with
    | [f] => pure (f, false)
    | [f, "diag"] => pure (f, true)
    | _ => throw (IO.userError "usage: checkSeptopertM18CapFit <cap.cert> [diag]")
  let c := decodeCert (← IO.FS.lines file)
  IO.println s!"cap: {c.charts.length} charts of {(chartList c.st c.pr c.zOf).length}, {c.verts.size} vertices, {c.wits.size} witnesses, mu0 {c.pr.mu0}"
  if diag then
    for e in c.charts do
      let t0 ← IO.monoMsNow
      let ok := chartParS c 6 e
      IO.println s!"chart {repr e.1.kind} side {e.1.side} axis {e.1.axis} sign {e.1.sign}: {ok}, {(← IO.monoMsNow) - t0} ms"
      (← IO.getStdout).flush
    return 0
  let t0 ← IO.monoMsNow
  if h : capFitOk c = true then
    let _holds : CapFitHolds := capFitHolds_of_cert c h
    IO.println s!"valid strict cap certificate: CapFitHolds verified, {(← IO.monoMsNow) - t0} ms"
    return 0
  else
    IO.eprintln s!"the strict cap check fails ({(← IO.monoMsNow) - t0} ms)"
    return 1
