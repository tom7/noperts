import SnubCube.CurveCaps

/-!
Checks a certificate for the caps along the curve of solids through the snub cube
(`SnubCube.Curve.cert`): one check over `ℚ[w]`, valid for all `w` in `[t², t² + 10⁻¹²]`.
Usage: checkSnubCubeCurveCap SnubCube/data/sc-curve.cert (over two hours with three threads)
-/

open Noperts.Pipeline Noperts.Pipeline.KCap Pointwise

def main (args : List String) : IO UInt32 := do
  let charts := (decodeKCert (← IO.FS.lines (args.headD "SnubCube/data/sc-curve.cert"))).charts
  IO.println s!"{charts.length} charts"
  (← IO.getStdout).flush
  let s ← IO.monoMsNow
  if h : (SnubCube.Curve.cert charts).checkPar = true then
    let _caps : ∀ (w : ℝ) (hw : SnubCube.Curve.OnCurve w) (s : ℝ), 0 < s →
        SnubCube.CapsHold (s • SnubCube.Curve.solid hw charts) :=
      fun _ hw s hs => SnubCube.Curve.capsHold charts (KCert.check_of_par _ h) hw s hs
    IO.println s!"valid: the caps hold for every solid of the curve ({(← IO.monoMsNow) - s} ms)"
    return 0
  else
    IO.println s!"INVALID ({(← IO.monoMsNow) - s} ms)"
    return 1
