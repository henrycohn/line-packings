module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.Bounds

/-! # Gram checks for row 30373 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram71_left.bind (run row30373Orientation.signs 4 0x8093958398709210))).map Grid.toRows)
private def box30373_15_gram72_run0 : Option (Grid 12) := box30373_15_gram72_run0Rows.map Grid.ofRows
private theorem box30373_15_gram72_run0_eq : (box30373_15_gram71_left.bind (run row30373Orientation.signs 4 0x8093958398709210)) = box30373_15_gram72_run0 := by decide +kernel

private theorem box30373_15_gram72_run : box30373_15_gram71_left.bind (run row30373Orientation.signs 4 0x8093958398709210) = box30373_15_gram72_run0 :=
  box30373_15_gram72_run0_eq

private def box30373_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram72_run0 0 0 0 5 (117627336938131) false).map Grid.toRows)
private def box30373_15_gram72_left : Option (Grid 12) := box30373_15_gram72_leftRows.map Grid.ofRows
private theorem box30373_15_gram72_left_eq : splitChild? row30373Orientation.signs box30373_15_gram72_run0 0 0 0 5 (117627336938131) false = box30373_15_gram72_left := by decide +kernel

private def box30373_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram72_run0 0 0 0 5 (117627336938131) true).map Grid.toRows)
private def box30373_15_gram72_right : Option (Grid 12) := box30373_15_gram72_rightRows.map Grid.ofRows
private theorem box30373_15_gram72_right_eq : splitChild? row30373Orientation.signs box30373_15_gram72_run0 0 0 0 5 (117627336938131) true = box30373_15_gram72_right := by decide +kernel

private def box30373_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram72_left.bind (run row30373Orientation.signs 32 0xb780b0974392a0814231b780b097a194a972b780b097a276b7809270b0977285825376923152325042104390b7803270b197b09772859783985370534091915081509510921082107085805391529250315021509530))).map Grid.toRows)
private def box30373_15_gram73_run0 : Option (Grid 12) := box30373_15_gram73_run0Rows.map Grid.ofRows
private theorem box30373_15_gram73_run0_eq : (box30373_15_gram72_left.bind (run row30373Orientation.signs 32 0xb780b0974392a0814231b780b097a194a972b780b097a276b7809270b0977285825376923152325042104390b7803270b197b09772859783985370534091915081509510921082107085805391529250315021509530)) = box30373_15_gram73_run0 := by decide +kernel

private def box30373_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram73_run0.bind (run row30373Orientation.signs 11 0xb780b0974392a0814231b780b097a194a972b780b097))).map Grid.toRows)
private def box30373_15_gram73_run32 : Option (Grid 12) := box30373_15_gram73_run32Rows.map Grid.ofRows
private theorem box30373_15_gram73_run32_eq : (box30373_15_gram73_run0.bind (run row30373Orientation.signs 11 0xb780b0974392a0814231b780b097a194a972b780b097)) = box30373_15_gram73_run32 := by decide +kernel

private theorem box30373_15_gram73_run : box30373_15_gram72_left.bind (run row30373Orientation.signs 43 0xb780b0974392a0814231b780b097a194a972b780b097a276b7809270b0977285825376923152325042104390b7803270b197b09772859783985370534091915081509510921082107085805391529250315021509530) = box30373_15_gram73_run32 :=
  run_from_eq row30373Orientation.signs 32 11 0xb780b0974392a0814231b780b097a194a972b780b097a276b7809270b0977285825376923152325042104390b7803270b197b09772859783985370534091915081509510921082107085805391529250315021509530 box30373_15_gram73_run0_eq (box30373_15_gram73_run32_eq)

private def box30373_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram73_run32 0 0 0 9 (180040709272288) false).map Grid.toRows)
private def box30373_15_gram73_left : Option (Grid 12) := box30373_15_gram73_leftRows.map Grid.ofRows
private theorem box30373_15_gram73_left_eq : splitChild? row30373Orientation.signs box30373_15_gram73_run32 0 0 0 9 (180040709272288) false = box30373_15_gram73_left := by decide +kernel

private def box30373_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram73_run32 0 0 0 9 (180040709272288) true).map Grid.toRows)
private def box30373_15_gram73_right : Option (Grid 12) := box30373_15_gram73_rightRows.map Grid.ofRows
private theorem box30373_15_gram73_right_eq : splitChild? row30373Orientation.signs box30373_15_gram73_run32 0 0 0 9 (180040709272288) true = box30373_15_gram73_right := by decide +kernel

private def box30373_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram73_left.bind (run row30373Orientation.signs 32 0xa194a974917474a271a27492a972a9429742a12042a7a297a2b6a19474a27492a972a072a942a081ba80ba7042a7a2b6a194a972a072a942a081ba70a2b6a1947492a972a072a942a0814231ba70b097a2b6a1944392a972a072a0814231ba80b780ba70b097a2b6a1944392a972a072ba80b780ba70b097a2b6a072a0814231ba80b780b097a2b6a1944392a972a072a0814231ba80b780b097a2b6a194a972ba80b780b097a2b6a081ba80b780718081509210b297b097a09780939783985331909150953095109210))).map Grid.toRows)
private def box30373_15_gram74_run0 : Option (Grid 12) := box30373_15_gram74_run0Rows.map Grid.ofRows
private theorem box30373_15_gram74_run0_eq : (box30373_15_gram73_left.bind (run row30373Orientation.signs 32 0xa194a974917474a271a27492a972a9429742a12042a7a297a2b6a19474a27492a972a072a942a081ba80ba7042a7a2b6a194a972a072a942a081ba70a2b6a1947492a972a072a942a0814231ba70b097a2b6a1944392a972a072a0814231ba80b780ba70b097a2b6a1944392a972a072ba80b780ba70b097a2b6a072a0814231ba80b780b097a2b6a1944392a972a072a0814231ba80b780b097a2b6a194a972ba80b780b097a2b6a081ba80b780718081509210b297b097a09780939783985331909150953095109210)) = box30373_15_gram74_run0 := by decide +kernel

private def box30373_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram74_run0.bind (run row30373Orientation.signs 32 0xa194a974917474a271a27492a972a9429742a12042a7a297a2b6a19474a27492a972a072a942a081ba80ba7042a7a2b6a194a972a072a942a081ba70a2b6a1947492a972a072a942a0814231ba70b097a2b6a1944392a972a072a0814231ba80b780ba70b097a2b6a1944392a972a072ba80b780ba70b097a2b6a072a0814231ba80b780b097a2b6a194))).map Grid.toRows)
private def box30373_15_gram74_run32 : Option (Grid 12) := box30373_15_gram74_run32Rows.map Grid.ofRows
private theorem box30373_15_gram74_run32_eq : (box30373_15_gram74_run0.bind (run row30373Orientation.signs 32 0xa194a974917474a271a27492a972a9429742a12042a7a297a2b6a19474a27492a972a072a942a081ba80ba7042a7a2b6a194a972a072a942a081ba70a2b6a1947492a972a072a942a0814231ba70b097a2b6a1944392a972a072a0814231ba80b780ba70b097a2b6a1944392a972a072ba80b780ba70b097a2b6a072a0814231ba80b780b097a2b6a194)) = box30373_15_gram74_run32 := by decide +kernel

private def box30373_15_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram74_run32.bind (run row30373Orientation.signs 32 0xa194a974917474a271a27492a972a9429742a12042a7a297a2b6a19474a27492a972a072a942a081ba80ba7042a7a2b6a194a972a072a942a081ba70a2b6a1947492a972a072a942a081))).map Grid.toRows)
private def box30373_15_gram74_run64 : Option (Grid 12) := box30373_15_gram74_run64Rows.map Grid.ofRows
private theorem box30373_15_gram74_run64_eq : (box30373_15_gram74_run32.bind (run row30373Orientation.signs 32 0xa194a974917474a271a27492a972a9429742a12042a7a297a2b6a19474a27492a972a072a942a081ba80ba7042a7a2b6a194a972a072a942a081ba70a2b6a1947492a972a072a942a081)) = box30373_15_gram74_run64 := by decide +kernel

private def box30373_15_gram74_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram74_run64.bind (run row30373Orientation.signs 5 0xa194a974917474a271a2))).map Grid.toRows)
private def box30373_15_gram74_run96 : Option (Grid 12) := box30373_15_gram74_run96Rows.map Grid.ofRows
private theorem box30373_15_gram74_run96_eq : (box30373_15_gram74_run64.bind (run row30373Orientation.signs 5 0xa194a974917474a271a2)) = box30373_15_gram74_run96 := by decide +kernel

private theorem box30373_15_gram74_run : box30373_15_gram73_left.bind (run row30373Orientation.signs 101 0xa194a974917474a271a27492a972a9429742a12042a7a297a2b6a19474a27492a972a072a942a081ba80ba7042a7a2b6a194a972a072a942a081ba70a2b6a1947492a972a072a942a0814231ba70b097a2b6a1944392a972a072a0814231ba80b780ba70b097a2b6a1944392a972a072ba80b780ba70b097a2b6a072a0814231ba80b780b097a2b6a1944392a972a072a0814231ba80b780b097a2b6a194a972ba80b780b097a2b6a081ba80b780718081509210b297b097a09780939783985331909150953095109210) = box30373_15_gram74_run96 :=
  run_from_eq row30373Orientation.signs 32 69 0xa194a974917474a271a27492a972a9429742a12042a7a297a2b6a19474a27492a972a072a942a081ba80ba7042a7a2b6a194a972a072a942a081ba70a2b6a1947492a972a072a942a0814231ba70b097a2b6a1944392a972a072a0814231ba80b780ba70b097a2b6a1944392a972a072ba80b780ba70b097a2b6a072a0814231ba80b780b097a2b6a1944392a972a072a0814231ba80b780b097a2b6a194a972ba80b780b097a2b6a081ba80b780718081509210b297b097a09780939783985331909150953095109210 box30373_15_gram74_run0_eq (run_from_eq row30373Orientation.signs 32 37 0xa194a974917474a271a27492a972a9429742a12042a7a297a2b6a19474a27492a972a072a942a081ba80ba7042a7a2b6a194a972a072a942a081ba70a2b6a1947492a972a072a942a0814231ba70b097a2b6a1944392a972a072a0814231ba80b780ba70b097a2b6a1944392a972a072ba80b780ba70b097a2b6a072a0814231ba80b780b097a2b6a194 box30373_15_gram74_run32_eq (run_from_eq row30373Orientation.signs 32 5 0xa194a974917474a271a27492a972a9429742a12042a7a297a2b6a19474a27492a972a072a942a081ba80ba7042a7a2b6a194a972a072a942a081ba70a2b6a1947492a972a072a942a081 box30373_15_gram74_run64_eq (box30373_15_gram74_run96_eq)))

def box30373_15_gram74 : Tree 12 := .close 101 0xa194a974917474a271a27492a972a9429742a12042a7a297a2b6a19474a27492a972a072a942a081ba80ba7042a7a2b6a194a972a072a942a081ba70a2b6a1947492a972a072a942a0814231ba70b097a2b6a1944392a972a072a0814231ba80b780ba70b097a2b6a1944392a972a072ba80b780ba70b097a2b6a072a0814231ba80b780b097a2b6a1944392a972a072a0814231ba80b780b097a2b6a194a972ba80b780b097a2b6a081ba80b780718081509210b297b097a09780939783985331909150953095109210
private theorem box30373_15_gram74_checked : box30373_15_gram74.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram74_run (by decide +kernel)

private def box30373_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram73_right.bind (run row30373Orientation.signs 32 0x432142a7a2b6b2a6a27474a27492ba7042a7b297b097a2b6a08484534392a0724081ba80b780ba70541084b974b942a7b297b097a2b6a08440934392a07240814231ba80b780b4805480ba7084b974b9b297b097a2b6a084a07240818431ba80b780b480ba70841084b9b297b097a2b640934392a081b4314231ba80b780b18092708150b398b397b297b097a097a1948093978398534392a97240914231319092709150953095109210))).map Grid.toRows)
private def box30373_15_gram75_run0 : Option (Grid 12) := box30373_15_gram75_run0Rows.map Grid.ofRows
private theorem box30373_15_gram75_run0_eq : (box30373_15_gram73_right.bind (run row30373Orientation.signs 32 0x432142a7a2b6b2a6a27474a27492ba7042a7b297b097a2b6a08484534392a0724081ba80b780ba70541084b974b942a7b297b097a2b6a08440934392a07240814231ba80b780b4805480ba7084b974b9b297b097a2b6a084a07240818431ba80b780b480ba70841084b9b297b097a2b640934392a081b4314231ba80b780b18092708150b398b397b297b097a097a1948093978398534392a97240914231319092709150953095109210)) = box30373_15_gram75_run0 := by decide +kernel

private def box30373_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram75_run0.bind (run row30373Orientation.signs 32 0x432142a7a2b6b2a6a27474a27492ba7042a7b297b097a2b6a08484534392a0724081ba80b780ba70541084b974b942a7b297b097a2b6a08440934392a07240814231ba80b780b4805480ba7084b974b9b297b097a2b6a084a07240818431ba80b780b480ba70841084b9))).map Grid.toRows)
private def box30373_15_gram75_run32 : Option (Grid 12) := box30373_15_gram75_run32Rows.map Grid.ofRows
private theorem box30373_15_gram75_run32_eq : (box30373_15_gram75_run0.bind (run row30373Orientation.signs 32 0x432142a7a2b6b2a6a27474a27492ba7042a7b297b097a2b6a08484534392a0724081ba80b780ba70541084b974b942a7b297b097a2b6a08440934392a07240814231ba80b780b4805480ba7084b974b9b297b097a2b6a084a07240818431ba80b780b480ba70841084b9)) = box30373_15_gram75_run32 := by decide +kernel

private def box30373_15_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram75_run32.bind (run row30373Orientation.signs 21 0x432142a7a2b6b2a6a27474a27492ba7042a7b297b097a2b6a08484534392a0724081ba80b780ba705410))).map Grid.toRows)
private def box30373_15_gram75_run64 : Option (Grid 12) := box30373_15_gram75_run64Rows.map Grid.ofRows
private theorem box30373_15_gram75_run64_eq : (box30373_15_gram75_run32.bind (run row30373Orientation.signs 21 0x432142a7a2b6b2a6a27474a27492ba7042a7b297b097a2b6a08484534392a0724081ba80b780ba705410)) = box30373_15_gram75_run64 := by decide +kernel

private theorem box30373_15_gram75_run : box30373_15_gram73_right.bind (run row30373Orientation.signs 85 0x432142a7a2b6b2a6a27474a27492ba7042a7b297b097a2b6a08484534392a0724081ba80b780ba70541084b974b942a7b297b097a2b6a08440934392a07240814231ba80b780b4805480ba7084b974b9b297b097a2b6a084a07240818431ba80b780b480ba70841084b9b297b097a2b640934392a081b4314231ba80b780b18092708150b398b397b297b097a097a1948093978398534392a97240914231319092709150953095109210) = box30373_15_gram75_run64 :=
  run_from_eq row30373Orientation.signs 32 53 0x432142a7a2b6b2a6a27474a27492ba7042a7b297b097a2b6a08484534392a0724081ba80b780ba70541084b974b942a7b297b097a2b6a08440934392a07240814231ba80b780b4805480ba7084b974b9b297b097a2b6a084a07240818431ba80b780b480ba70841084b9b297b097a2b640934392a081b4314231ba80b780b18092708150b398b397b297b097a097a1948093978398534392a97240914231319092709150953095109210 box30373_15_gram75_run0_eq (run_from_eq row30373Orientation.signs 32 21 0x432142a7a2b6b2a6a27474a27492ba7042a7b297b097a2b6a08484534392a0724081ba80b780ba70541084b974b942a7b297b097a2b6a08440934392a07240814231ba80b780b4805480ba7084b974b9b297b097a2b6a084a07240818431ba80b780b480ba70841084b9 box30373_15_gram75_run32_eq (box30373_15_gram75_run64_eq))

def box30373_15_gram75 : Tree 12 := .close 85 0x432142a7a2b6b2a6a27474a27492ba7042a7b297b097a2b6a08484534392a0724081ba80b780ba70541084b974b942a7b297b097a2b6a08440934392a07240814231ba80b780b4805480ba7084b974b9b297b097a2b6a084a07240818431ba80b780b480ba70841084b9b297b097a2b640934392a081b4314231ba80b780b18092708150b398b397b297b097a097a1948093978398534392a97240914231319092709150953095109210
private theorem box30373_15_gram75_checked : box30373_15_gram75.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram73_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram75_run (by decide +kernel)

def box30373_15_gram73 : Tree 12 := .split 43 0xb780b0974392a0814231b780b097a194a972b780b097a276b7809270b0977285825376923152325042104390b7803270b197b09772859783985370534091915081509510921082107085805391529250315021509530 0 9 (180040709272288) box30373_15_gram74 box30373_15_gram75
private theorem box30373_15_gram73_checked : box30373_15_gram73.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram72_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram73_run box30373_15_gram73_left_eq box30373_15_gram73_right_eq box30373_15_gram74_checked box30373_15_gram75_checked

private def box30373_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram72_right.bind (run row30373Orientation.signs 7 0x9152921070539152925021509530))).map Grid.toRows)
private def box30373_15_gram76_run0 : Option (Grid 12) := box30373_15_gram76_run0Rows.map Grid.ofRows
private theorem box30373_15_gram76_run0_eq : (box30373_15_gram72_right.bind (run row30373Orientation.signs 7 0x9152921070539152925021509530)) = box30373_15_gram76_run0 := by decide +kernel

private theorem box30373_15_gram76_run : box30373_15_gram72_right.bind (run row30373Orientation.signs 7 0x9152921070539152925021509530) = box30373_15_gram76_run0 :=
  box30373_15_gram76_run0_eq

private def box30373_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram76_run0 0 0 0 9 (180040709272288) false).map Grid.toRows)
private def box30373_15_gram76_left : Option (Grid 12) := box30373_15_gram76_leftRows.map Grid.ofRows
private theorem box30373_15_gram76_left_eq : splitChild? row30373Orientation.signs box30373_15_gram76_run0 0 0 0 9 (180040709272288) false = box30373_15_gram76_left := by decide +kernel

private def box30373_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram76_run0 0 0 0 9 (180040709272288) true).map Grid.toRows)
private def box30373_15_gram76_right : Option (Grid 12) := box30373_15_gram76_rightRows.map Grid.ofRows
private theorem box30373_15_gram76_right_eq : splitChild? row30373Orientation.signs box30373_15_gram76_run0 0 0 0 9 (180040709272288) true = box30373_15_gram76_right := by decide +kernel

private def box30373_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram76_left.bind (run row30373Orientation.signs 16 0xb780b097a2764390b78082104210b097a1948093978398534091915095309210))).map Grid.toRows)
private def box30373_15_gram77_run0 : Option (Grid 12) := box30373_15_gram77_run0Rows.map Grid.ofRows
private theorem box30373_15_gram77_run0_eq : (box30373_15_gram76_left.bind (run row30373Orientation.signs 16 0xb780b097a2764390b78082104210b097a1948093978398534091915095309210)) = box30373_15_gram77_run0 := by decide +kernel

private theorem box30373_15_gram77_run : box30373_15_gram76_left.bind (run row30373Orientation.signs 16 0xb780b097a2764390b78082104210b097a1948093978398534091915095309210) = box30373_15_gram77_run0 :=
  box30373_15_gram77_run0_eq

private def box30373_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram77_run0 0 0 0 5 (125219738487472) false).map Grid.toRows)
private def box30373_15_gram77_left : Option (Grid 12) := box30373_15_gram77_leftRows.map Grid.ofRows
private theorem box30373_15_gram77_left_eq : splitChild? row30373Orientation.signs box30373_15_gram77_run0 0 0 0 5 (125219738487472) false = box30373_15_gram77_left := by decide +kernel

private def box30373_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram77_run0 0 0 0 5 (125219738487472) true).map Grid.toRows)
private def box30373_15_gram77_right : Option (Grid 12) := box30373_15_gram77_rightRows.map Grid.ofRows
private theorem box30373_15_gram77_right_eq : splitChild? row30373Orientation.signs box30373_15_gram77_run0 0 0 0 5 (125219738487472) true = box30373_15_gram77_right := by decide +kernel

private def box30373_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram77_left.bind (run row30373Orientation.signs 32 0x7421719074b942a7a2b6b2a691a474a27492a972b472ba62a2814231ba70a12042a7a2b6a19474a274924392a972a072a0814231ba70a12042a7a2b64392a072ba70a2b67492a072ba80b780ba70b297b097a2b6a072ba80b780ba70a2b6a0724231ba80b097a2b672853285a081ba80b780ba7082508150712092108210b297b097a0977285a19480937093978398534392a972a081423131908250325091508150315021509530))).map Grid.toRows)
private def box30373_15_gram78_run0 : Option (Grid 12) := box30373_15_gram78_run0Rows.map Grid.ofRows
private theorem box30373_15_gram78_run0_eq : (box30373_15_gram77_left.bind (run row30373Orientation.signs 32 0x7421719074b942a7a2b6b2a691a474a27492a972b472ba62a2814231ba70a12042a7a2b6a19474a274924392a972a072a0814231ba70a12042a7a2b64392a072ba70a2b67492a072ba80b780ba70b297b097a2b6a072ba80b780ba70a2b6a0724231ba80b097a2b672853285a081ba80b780ba7082508150712092108210b297b097a0977285a19480937093978398534392a972a081423131908250325091508150315021509530)) = box30373_15_gram78_run0 := by decide +kernel

private def box30373_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram78_run0.bind (run row30373Orientation.signs 32 0x7421719074b942a7a2b6b2a691a474a27492a972b472ba62a2814231ba70a12042a7a2b6a19474a274924392a972a072a0814231ba70a12042a7a2b64392a072ba70a2b67492a072ba80b780ba70b297b097a2b6a072ba80b780ba70a2b6a0724231ba80b097a2b6))).map Grid.toRows)
private def box30373_15_gram78_run32 : Option (Grid 12) := box30373_15_gram78_run32Rows.map Grid.ofRows
private theorem box30373_15_gram78_run32_eq : (box30373_15_gram78_run0.bind (run row30373Orientation.signs 32 0x7421719074b942a7a2b6b2a691a474a27492a972b472ba62a2814231ba70a12042a7a2b6a19474a274924392a972a072a0814231ba70a12042a7a2b64392a072ba70a2b67492a072ba80b780ba70b297b097a2b6a072ba80b780ba70a2b6a0724231ba80b097a2b6)) = box30373_15_gram78_run32 := by decide +kernel

private def box30373_15_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram78_run32.bind (run row30373Orientation.signs 20 0x7421719074b942a7a2b6b2a691a474a27492a972b472ba62a2814231ba70a12042a7a2b6a19474a2))).map Grid.toRows)
private def box30373_15_gram78_run64 : Option (Grid 12) := box30373_15_gram78_run64Rows.map Grid.ofRows
private theorem box30373_15_gram78_run64_eq : (box30373_15_gram78_run32.bind (run row30373Orientation.signs 20 0x7421719074b942a7a2b6b2a691a474a27492a972b472ba62a2814231ba70a12042a7a2b6a19474a2)) = box30373_15_gram78_run64 := by decide +kernel

private theorem box30373_15_gram78_run : box30373_15_gram77_left.bind (run row30373Orientation.signs 84 0x7421719074b942a7a2b6b2a691a474a27492a972b472ba62a2814231ba70a12042a7a2b6a19474a274924392a972a072a0814231ba70a12042a7a2b64392a072ba70a2b67492a072ba80b780ba70b297b097a2b6a072ba80b780ba70a2b6a0724231ba80b097a2b672853285a081ba80b780ba7082508150712092108210b297b097a0977285a19480937093978398534392a972a081423131908250325091508150315021509530) = box30373_15_gram78_run64 :=
  run_from_eq row30373Orientation.signs 32 52 0x7421719074b942a7a2b6b2a691a474a27492a972b472ba62a2814231ba70a12042a7a2b6a19474a274924392a972a072a0814231ba70a12042a7a2b64392a072ba70a2b67492a072ba80b780ba70b297b097a2b6a072ba80b780ba70a2b6a0724231ba80b097a2b672853285a081ba80b780ba7082508150712092108210b297b097a0977285a19480937093978398534392a972a081423131908250325091508150315021509530 box30373_15_gram78_run0_eq (run_from_eq row30373Orientation.signs 32 20 0x7421719074b942a7a2b6b2a691a474a27492a972b472ba62a2814231ba70a12042a7a2b6a19474a274924392a972a072a0814231ba70a12042a7a2b64392a072ba70a2b67492a072ba80b780ba70b297b097a2b6a072ba80b780ba70a2b6a0724231ba80b097a2b6 box30373_15_gram78_run32_eq (box30373_15_gram78_run64_eq))

def box30373_15_gram78 : Tree 12 := .close 84 0x7421719074b942a7a2b6b2a691a474a27492a972b472ba62a2814231ba70a12042a7a2b6a19474a274924392a972a072a0814231ba70a12042a7a2b64392a072ba70a2b67492a072ba80b780ba70b297b097a2b6a072ba80b780ba70a2b6a0724231ba80b097a2b672853285a081ba80b780ba7082508150712092108210b297b097a0977285a19480937093978398534392a972a081423131908250325091508150315021509530
private theorem box30373_15_gram78_checked : box30373_15_gram78.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram78_run (by decide +kernel)

private def box30373_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram77_right.bind (run row30373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30373_15_gram79_run0 : Option (Grid 12) := box30373_15_gram79_run0Rows.map Grid.ofRows
private theorem box30373_15_gram79_run0_eq : (box30373_15_gram77_right.bind (run row30373Orientation.signs 1 0x5130)) = box30373_15_gram79_run0 := by decide +kernel

private theorem box30373_15_gram79_run : box30373_15_gram77_right.bind (run row30373Orientation.signs 1 0x5130) = box30373_15_gram79_run0 :=
  box30373_15_gram79_run0_eq

def box30373_15_gram79 : Tree 12 := .close 1 0x5130
private theorem box30373_15_gram79_checked : box30373_15_gram79.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram79_run (by decide +kernel)

def box30373_15_gram77 : Tree 12 := .split 16 0xb780b097a2764390b78082104210b097a1948093978398534091915095309210 0 5 (125219738487472) box30373_15_gram78 box30373_15_gram79
private theorem box30373_15_gram77_checked : box30373_15_gram77.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram77_run box30373_15_gram77_left_eq box30373_15_gram77_right_eq box30373_15_gram78_checked box30373_15_gram79_checked

private def box30373_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram76_right.bind (run row30373Orientation.signs 8 0xa97243904210a2764093978398534390))).map Grid.toRows)
private def box30373_15_gram80_run0 : Option (Grid 12) := box30373_15_gram80_run0Rows.map Grid.ofRows
private theorem box30373_15_gram80_run0_eq : (box30373_15_gram76_right.bind (run row30373Orientation.signs 8 0xa97243904210a2764093978398534390)) = box30373_15_gram80_run0 := by decide +kernel

private theorem box30373_15_gram80_run : box30373_15_gram76_right.bind (run row30373Orientation.signs 8 0xa97243904210a2764093978398534390) = box30373_15_gram80_run0 :=
  box30373_15_gram80_run0_eq

private def box30373_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram80_run0 0 0 0 5 (125219738487472) false).map Grid.toRows)
private def box30373_15_gram80_left : Option (Grid 12) := box30373_15_gram80_leftRows.map Grid.ofRows
private theorem box30373_15_gram80_left_eq : splitChild? row30373Orientation.signs box30373_15_gram80_run0 0 0 0 5 (125219738487472) false = box30373_15_gram80_left := by decide +kernel

private def box30373_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram80_run0 0 0 0 5 (125219738487472) true).map Grid.toRows)
private def box30373_15_gram80_right : Option (Grid 12) := box30373_15_gram80_rightRows.map Grid.ofRows
private theorem box30373_15_gram80_right_eq : splitChild? row30373Orientation.signs box30373_15_gram80_run0 0 0 0 5 (125219738487472) true = box30373_15_gram80_right := by decide +kernel

private def box30373_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram80_left.bind (run row30373Orientation.signs 14 0xb780b097a081b780b097a19497839853325091508150315021509530))).map Grid.toRows)
private def box30373_15_gram81_run0 : Option (Grid 12) := box30373_15_gram81_run0Rows.map Grid.ofRows
private theorem box30373_15_gram81_run0_eq : (box30373_15_gram80_left.bind (run row30373Orientation.signs 14 0xb780b097a081b780b097a19497839853325091508150315021509530)) = box30373_15_gram81_run0 := by decide +kernel

private theorem box30373_15_gram81_run : box30373_15_gram80_left.bind (run row30373Orientation.signs 14 0xb780b097a081b780b097a19497839853325091508150315021509530) = box30373_15_gram81_run0 :=
  box30373_15_gram81_run0_eq

private def box30373_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram81_run0 0 0 0 9 (184983734001813) false).map Grid.toRows)
private def box30373_15_gram81_left : Option (Grid 12) := box30373_15_gram81_leftRows.map Grid.ofRows
private theorem box30373_15_gram81_left_eq : splitChild? row30373Orientation.signs box30373_15_gram81_run0 0 0 0 9 (184983734001813) false = box30373_15_gram81_left := by decide +kernel

private def box30373_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram81_run0 0 0 0 9 (184983734001813) true).map Grid.toRows)
private def box30373_15_gram81_right : Option (Grid 12) := box30373_15_gram81_rightRows.map Grid.ofRows
private theorem box30373_15_gram81_right_eq : splitChild? row30373Orientation.signs box30373_15_gram81_run0 0 0 0 9 (184983734001813) true = box30373_15_gram81_right := by decide +kernel

private def box30373_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram81_left.bind (run row30373Orientation.signs 32 0xa97497a274a27492a972a94242313190921042a7a2b691a474924392a9724231ba70a12042a7a2b6a072ba70a2b64392a0724231b780ba70b097a2b674924392a072ba80b780ba70b097a2b67285a072ba80b780ba708210b097a2b67285a0814231ba80b780ba70825081508210b297b097a097a1948093978398534392a97242313190915095309210))).map Grid.toRows)
private def box30373_15_gram82_run0 : Option (Grid 12) := box30373_15_gram82_run0Rows.map Grid.ofRows
private theorem box30373_15_gram82_run0_eq : (box30373_15_gram81_left.bind (run row30373Orientation.signs 32 0xa97497a274a27492a972a94242313190921042a7a2b691a474924392a9724231ba70a12042a7a2b6a072ba70a2b64392a0724231b780ba70b097a2b674924392a072ba80b780ba70b097a2b67285a072ba80b780ba708210b097a2b67285a0814231ba80b780ba70825081508210b297b097a097a1948093978398534392a97242313190915095309210)) = box30373_15_gram82_run0 := by decide +kernel

private def box30373_15_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram82_run0.bind (run row30373Orientation.signs 32 0xa97497a274a27492a972a94242313190921042a7a2b691a474924392a9724231ba70a12042a7a2b6a072ba70a2b64392a0724231b780ba70b097a2b674924392a072ba80b780ba70b097))).map Grid.toRows)
private def box30373_15_gram82_run32 : Option (Grid 12) := box30373_15_gram82_run32Rows.map Grid.ofRows
private theorem box30373_15_gram82_run32_eq : (box30373_15_gram82_run0.bind (run row30373Orientation.signs 32 0xa97497a274a27492a972a94242313190921042a7a2b691a474924392a9724231ba70a12042a7a2b6a072ba70a2b64392a0724231b780ba70b097a2b674924392a072ba80b780ba70b097)) = box30373_15_gram82_run32 := by decide +kernel

private def box30373_15_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram82_run32.bind (run row30373Orientation.signs 5 0xa97497a274a27492a972))).map Grid.toRows)
private def box30373_15_gram82_run64 : Option (Grid 12) := box30373_15_gram82_run64Rows.map Grid.ofRows
private theorem box30373_15_gram82_run64_eq : (box30373_15_gram82_run32.bind (run row30373Orientation.signs 5 0xa97497a274a27492a972)) = box30373_15_gram82_run64 := by decide +kernel

private theorem box30373_15_gram82_run : box30373_15_gram81_left.bind (run row30373Orientation.signs 69 0xa97497a274a27492a972a94242313190921042a7a2b691a474924392a9724231ba70a12042a7a2b6a072ba70a2b64392a0724231b780ba70b097a2b674924392a072ba80b780ba70b097a2b67285a072ba80b780ba708210b097a2b67285a0814231ba80b780ba70825081508210b297b097a097a1948093978398534392a97242313190915095309210) = box30373_15_gram82_run64 :=
  run_from_eq row30373Orientation.signs 32 37 0xa97497a274a27492a972a94242313190921042a7a2b691a474924392a9724231ba70a12042a7a2b6a072ba70a2b64392a0724231b780ba70b097a2b674924392a072ba80b780ba70b097a2b67285a072ba80b780ba708210b097a2b67285a0814231ba80b780ba70825081508210b297b097a097a1948093978398534392a97242313190915095309210 box30373_15_gram82_run0_eq (run_from_eq row30373Orientation.signs 32 5 0xa97497a274a27492a972a94242313190921042a7a2b691a474924392a9724231ba70a12042a7a2b6a072ba70a2b64392a0724231b780ba70b097a2b674924392a072ba80b780ba70b097 box30373_15_gram82_run32_eq (box30373_15_gram82_run64_eq))

def box30373_15_gram82 : Tree 12 := .close 69 0xa97497a274a27492a972a94242313190921042a7a2b691a474924392a9724231ba70a12042a7a2b6a072ba70a2b64392a0724231b780ba70b097a2b674924392a072ba80b780ba70b097a2b67285a072ba80b780ba708210b097a2b67285a0814231ba80b780ba70825081508210b297b097a097a1948093978398534392a97242313190915095309210
private theorem box30373_15_gram82_checked : box30373_15_gram82.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram81_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram82_run (by decide +kernel)

private def box30373_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram81_right.bind (run row30373Orientation.signs 32 0x42a74297a2b6b2a692a4a29474a2a97274b942a7a2b6b472ba7074b974a2b472a072a081a120a2b674a24231ba70a2b674924392a0724231ba70a2b64392a0724231b780ba70a2b64392a0724231ba80b097a2b6ba80b780ba70b297b0974392a0724231b780b097a2b6728543924231ba80b780ba708210b297b0977285a081b780825081508210b097a097a1948093978398534392a97242313190915095109210))).map Grid.toRows)
private def box30373_15_gram83_run0 : Option (Grid 12) := box30373_15_gram83_run0Rows.map Grid.ofRows
private theorem box30373_15_gram83_run0_eq : (box30373_15_gram81_right.bind (run row30373Orientation.signs 32 0x42a74297a2b6b2a692a4a29474a2a97274b942a7a2b6b472ba7074b974a2b472a072a081a120a2b674a24231ba70a2b674924392a0724231ba70a2b64392a0724231b780ba70a2b64392a0724231ba80b097a2b6ba80b780ba70b297b0974392a0724231b780b097a2b6728543924231ba80b780ba708210b297b0977285a081b780825081508210b097a097a1948093978398534392a97242313190915095109210)) = box30373_15_gram83_run0 := by decide +kernel

private def box30373_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram83_run0.bind (run row30373Orientation.signs 32 0x42a74297a2b6b2a692a4a29474a2a97274b942a7a2b6b472ba7074b974a2b472a072a081a120a2b674a24231ba70a2b674924392a0724231ba70a2b64392a0724231b780ba70a2b64392a0724231ba80b097a2b6ba80b780ba70b297b0974392a072))).map Grid.toRows)
private def box30373_15_gram83_run32 : Option (Grid 12) := box30373_15_gram83_run32Rows.map Grid.ofRows
private theorem box30373_15_gram83_run32_eq : (box30373_15_gram83_run0.bind (run row30373Orientation.signs 32 0x42a74297a2b6b2a692a4a29474a2a97274b942a7a2b6b472ba7074b974a2b472a072a081a120a2b674a24231ba70a2b674924392a0724231ba70a2b64392a0724231b780ba70a2b64392a0724231ba80b097a2b6ba80b780ba70b297b0974392a072)) = box30373_15_gram83_run32 := by decide +kernel

private def box30373_15_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram83_run32.bind (run row30373Orientation.signs 17 0x42a74297a2b6b2a692a4a29474a2a97274b942a7a2b6b472ba7074b974a2b472a072))).map Grid.toRows)
private def box30373_15_gram83_run64 : Option (Grid 12) := box30373_15_gram83_run64Rows.map Grid.ofRows
private theorem box30373_15_gram83_run64_eq : (box30373_15_gram83_run32.bind (run row30373Orientation.signs 17 0x42a74297a2b6b2a692a4a29474a2a97274b942a7a2b6b472ba7074b974a2b472a072)) = box30373_15_gram83_run64 := by decide +kernel

private theorem box30373_15_gram83_run : box30373_15_gram81_right.bind (run row30373Orientation.signs 81 0x42a74297a2b6b2a692a4a29474a2a97274b942a7a2b6b472ba7074b974a2b472a072a081a120a2b674a24231ba70a2b674924392a0724231ba70a2b64392a0724231b780ba70a2b64392a0724231ba80b097a2b6ba80b780ba70b297b0974392a0724231b780b097a2b6728543924231ba80b780ba708210b297b0977285a081b780825081508210b097a097a1948093978398534392a97242313190915095109210) = box30373_15_gram83_run64 :=
  run_from_eq row30373Orientation.signs 32 49 0x42a74297a2b6b2a692a4a29474a2a97274b942a7a2b6b472ba7074b974a2b472a072a081a120a2b674a24231ba70a2b674924392a0724231ba70a2b64392a0724231b780ba70a2b64392a0724231ba80b097a2b6ba80b780ba70b297b0974392a0724231b780b097a2b6728543924231ba80b780ba708210b297b0977285a081b780825081508210b097a097a1948093978398534392a97242313190915095109210 box30373_15_gram83_run0_eq (run_from_eq row30373Orientation.signs 32 17 0x42a74297a2b6b2a692a4a29474a2a97274b942a7a2b6b472ba7074b974a2b472a072a081a120a2b674a24231ba70a2b674924392a0724231ba70a2b64392a0724231b780ba70a2b64392a0724231ba80b097a2b6ba80b780ba70b297b0974392a072 box30373_15_gram83_run32_eq (box30373_15_gram83_run64_eq))

def box30373_15_gram83 : Tree 12 := .close 81 0x42a74297a2b6b2a692a4a29474a2a97274b942a7a2b6b472ba7074b974a2b472a072a081a120a2b674a24231ba70a2b674924392a0724231ba70a2b64392a0724231b780ba70a2b64392a0724231ba80b097a2b6ba80b780ba70b297b0974392a0724231b780b097a2b6728543924231ba80b780ba708210b297b0977285a081b780825081508210b097a097a1948093978398534392a97242313190915095109210
private theorem box30373_15_gram83_checked : box30373_15_gram83.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram81_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram83_run (by decide +kernel)

def box30373_15_gram81 : Tree 12 := .split 14 0xb780b097a081b780b097a19497839853325091508150315021509530 0 9 (184983734001813) box30373_15_gram82 box30373_15_gram83
private theorem box30373_15_gram81_checked : box30373_15_gram81.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram80_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram81_run box30373_15_gram81_left_eq box30373_15_gram81_right_eq box30373_15_gram82_checked box30373_15_gram83_checked

private def box30373_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram80_right.bind (run row30373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30373_15_gram84_run0 : Option (Grid 12) := box30373_15_gram84_run0Rows.map Grid.ofRows
private theorem box30373_15_gram84_run0_eq : (box30373_15_gram80_right.bind (run row30373Orientation.signs 1 0x5130)) = box30373_15_gram84_run0 := by decide +kernel

private theorem box30373_15_gram84_run : box30373_15_gram80_right.bind (run row30373Orientation.signs 1 0x5130) = box30373_15_gram84_run0 :=
  box30373_15_gram84_run0_eq

def box30373_15_gram84 : Tree 12 := .close 1 0x5130
private theorem box30373_15_gram84_checked : box30373_15_gram84.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram80_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram84_run (by decide +kernel)

def box30373_15_gram80 : Tree 12 := .split 8 0xa97243904210a2764093978398534390 0 5 (125219738487472) box30373_15_gram81 box30373_15_gram84
private theorem box30373_15_gram80_checked : box30373_15_gram80.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram76_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram80_run box30373_15_gram80_left_eq box30373_15_gram80_right_eq box30373_15_gram81_checked box30373_15_gram84_checked

def box30373_15_gram76 : Tree 12 := .split 7 0x9152921070539152925021509530 0 9 (180040709272288) box30373_15_gram77 box30373_15_gram80
private theorem box30373_15_gram76_checked : box30373_15_gram76.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram72_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram76_run box30373_15_gram76_left_eq box30373_15_gram76_right_eq box30373_15_gram77_checked box30373_15_gram80_checked

def box30373_15_gram72 : Tree 12 := .split 4 0x8093958398709210 0 5 (117627336938131) box30373_15_gram73 box30373_15_gram76
theorem box30373_15_gram72_checked : box30373_15_gram72.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram71_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram72_run box30373_15_gram72_left_eq box30373_15_gram72_right_eq box30373_15_gram73_checked box30373_15_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
