import SnubCube.CurveFamily

/-!
Checks a certificate for the caps along the curve of solids through the snub cube
(`SnubCube.Curve.cert`): one check over `ℚ[w]`, valid for all `w` in `[t², t² + 10⁻¹²]`.
If it is valid, the noperts near the snub cube on this curve follow from `SnubCube.CertificatesValid`, which is
what `constructSnubCube` establishes from the snub cube's own tables; this program does not read those.
Usage: checkSnubCubeCurveCap SnubCube/data/sc-curve.cert (over two hours with three threads)
-/

open Noperts Noperts.Pipeline Noperts.Pipeline.KCap Pointwise

def main (args : List String) : IO UInt32 := do
  let charts := (decodeKCert (← IO.FS.lines (args.headD "SnubCube/data/sc-curve.cert"))).charts
  IO.println s!"{charts.length} charts"
  (← IO.getStdout).flush
  let s ← IO.monoMsNow
  if h : (SnubCube.Curve.cert charts).checkPar = true then
    let _caps : ∀ (w : ℝ) (hw : SnubCube.Curve.OnCurve w) (s : ℝ), 0 < s →
        SnubCube.CapsHold (s • SnubCube.Curve.solid hw charts) :=
      fun _ hw s hs => SnubCube.Curve.capsHold charts (KCert.check_of_par _ h) hw s hs
    let _curve : SnubCube.CertificatesValid → ∀ (w : ℝ) (h : SnubCube.Curve.Near w), IsNopert (SnubCube.Curve.V h) :=
      fun hcv => (SnubCube.Curve.curve_of_noperts hcv charts (KCert.check_of_par _ h)).1
    IO.println s!"valid: the caps hold for every solid of the curve ({(← IO.monoMsNow) - s} ms)"
    IO.println "instantiated: if the snub cube's own tables are valid (constructSnubCube), a curve of noperts ends at the snub cube"
    return 0
  else
    IO.println s!"INVALID ({(← IO.monoMsNow) - s} ms)"
    return 1
