module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1397_right.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_9_gram1413_run0 : Option (Grid 11) := box17503_9_gram1413_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1413_run0_eq : (box17503_9_gram1397_right.bind (run row17503Orientation.signs 1 0x9183)) = box17503_9_gram1413_run0 := by decide +kernel

private theorem box17503_9_gram1413_run : box17503_9_gram1397_right.bind (run row17503Orientation.signs 1 0x9183) = box17503_9_gram1413_run0 :=
  box17503_9_gram1413_run0_eq

private def box17503_9_gram1413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1413_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram1413_left : Option (Grid 11) := box17503_9_gram1413_leftRows.map Grid.ofRows
private theorem box17503_9_gram1413_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1413_run0 0 0 1 10 (135645544046627) false = box17503_9_gram1413_left := by decide +kernel

private def box17503_9_gram1413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1413_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram1413_right : Option (Grid 11) := box17503_9_gram1413_rightRows.map Grid.ofRows
private theorem box17503_9_gram1413_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1413_run0 0 0 1 10 (135645544046627) true = box17503_9_gram1413_right := by decide +kernel

private def box17503_9_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1413_left.bind (run row17503Orientation.signs 8 0x938187a5918375a1938151a8918484a1a371))).map Grid.toRows)
private def box17503_9_gram1414_run0 : Option (Grid 11) := box17503_9_gram1414_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1414_run0_eq : (box17503_9_gram1413_left.bind (run row17503Orientation.signs 8 0x938187a5918375a1938151a8918484a1a371)) = box17503_9_gram1414_run0 := by decide +kernel

private def box17503_9_gram1414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1414_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_9_gram1414_run8 : Option (Grid 11) := box17503_9_gram1414_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1414_run8_eq : (box17503_9_gram1414_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_9_gram1414_run8 := by decide +kernel

private theorem box17503_9_gram1414_run : box17503_9_gram1413_left.bind (run row17503Orientation.signs 9 0x938187a5918375a1938151a8918484a1a371) = box17503_9_gram1414_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x938187a5918375a1938151a8918484a1a371 box17503_9_gram1414_run0_eq (box17503_9_gram1414_run8_eq)

private def box17503_9_gram1414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1414_run8 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1414_left : Option (Grid 11) := box17503_9_gram1414_leftRows.map Grid.ofRows
private theorem box17503_9_gram1414_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1414_run8 0 0 8 10 (-9903862959274) false = box17503_9_gram1414_left := by decide +kernel

private def box17503_9_gram1414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1414_run8 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1414_right : Option (Grid 11) := box17503_9_gram1414_rightRows.map Grid.ofRows
private theorem box17503_9_gram1414_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1414_run8 0 0 8 10 (-9903862959274) true = box17503_9_gram1414_right := by decide +kernel

private def box17503_9_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1414_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941a285918387a1a381))).map Grid.toRows)
private def box17503_9_gram1415_run0 : Option (Grid 11) := box17503_9_gram1415_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1415_run0_eq : (box17503_9_gram1414_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941a285918387a1a381)) = box17503_9_gram1415_run0 := by decide +kernel

private def box17503_9_gram1415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1415_run0.bind (run row17503Orientation.signs 2 0x918393a8))).map Grid.toRows)
private def box17503_9_gram1415_run8 : Option (Grid 11) := box17503_9_gram1415_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1415_run8_eq : (box17503_9_gram1415_run0.bind (run row17503Orientation.signs 2 0x918393a8)) = box17503_9_gram1415_run8 := by decide +kernel

private theorem box17503_9_gram1415_run : box17503_9_gram1414_left.bind (run row17503Orientation.signs 10 0x918393a8a941918393a8a941a285918387a1a381) = box17503_9_gram1415_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x918393a8a941918393a8a941a285918387a1a381 box17503_9_gram1415_run0_eq (box17503_9_gram1415_run8_eq)

private def box17503_9_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1415_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1415_left : Option (Grid 11) := box17503_9_gram1415_leftRows.map Grid.ofRows
private theorem box17503_9_gram1415_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1415_run8 0 0 1 8 (186321595754437) false = box17503_9_gram1415_left := by decide +kernel

private def box17503_9_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1415_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1415_right : Option (Grid 11) := box17503_9_gram1415_rightRows.map Grid.ofRows
private theorem box17503_9_gram1415_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1415_run8 0 0 1 8 (186321595754437) true = box17503_9_gram1415_right := by decide +kernel

private def box17503_9_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1415_left.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a87296918392a1a981a94197a893a891a89183a981a94193a891a89183a251a94193a851a870a8918487a184a1a381a081a9418031))).map Grid.toRows)
private def box17503_9_gram1416_run0 : Option (Grid 11) := box17503_9_gram1416_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1416_run0_eq : (box17503_9_gram1415_left.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a87296918392a1a981a94197a893a891a89183a981a94193a891a89183a251a94193a851a870a8918487a184a1a381a081a9418031)) = box17503_9_gram1416_run0 := by decide +kernel

private def box17503_9_gram1416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1416_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a87296918392a1a981a94197a893a891a89183a981a94193a891a89183a251a94193a851a8))).map Grid.toRows)
private def box17503_9_gram1416_run8 : Option (Grid 11) := box17503_9_gram1416_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1416_run8_eq : (box17503_9_gram1416_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a87296918392a1a981a94197a893a891a89183a981a94193a891a89183a251a94193a851a8)) = box17503_9_gram1416_run8 := by decide +kernel

private def box17503_9_gram1416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1416_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a87296918392a1a981a94197a893a891a89183a981))).map Grid.toRows)
private def box17503_9_gram1416_run16 : Option (Grid 11) := box17503_9_gram1416_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1416_run16_eq : (box17503_9_gram1416_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a87296918392a1a981a94197a893a891a89183a981)) = box17503_9_gram1416_run16 := by decide +kernel

private def box17503_9_gram1416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1416_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a872969183))).map Grid.toRows)
private def box17503_9_gram1416_run24 : Option (Grid 11) := box17503_9_gram1416_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1416_run24_eq : (box17503_9_gram1416_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a872969183)) = box17503_9_gram1416_run24 := by decide +kernel

private def box17503_9_gram1416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1416_run24.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a981))).map Grid.toRows)
private def box17503_9_gram1416_run32 : Option (Grid 11) := box17503_9_gram1416_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1416_run32_eq : (box17503_9_gram1416_run24.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a981)) = box17503_9_gram1416_run32 := by decide +kernel

private def box17503_9_gram1416_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1416_run32.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072))).map Grid.toRows)
private def box17503_9_gram1416_run40 : Option (Grid 11) := box17503_9_gram1416_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1416_run40_eq : (box17503_9_gram1416_run32.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072)) = box17503_9_gram1416_run40 := by decide +kernel

private def box17503_9_gram1416_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1416_run40.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a0989076))).map Grid.toRows)
private def box17503_9_gram1416_run48 : Option (Grid 11) := box17503_9_gram1416_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1416_run48_eq : (box17503_9_gram1416_run40.bind (run row17503Orientation.signs 8 0x931093a890a891a4906292a1a391a941a290a9809180a0989076)) = box17503_9_gram1416_run48 := by decide +kernel

private def box17503_9_gram1416_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1416_run48.bind (run row17503Orientation.signs 5 0x931093a890a891a49062))).map Grid.toRows)
private def box17503_9_gram1416_run56 : Option (Grid 11) := box17503_9_gram1416_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1416_run56_eq : (box17503_9_gram1416_run48.bind (run row17503Orientation.signs 5 0x931093a890a891a49062)) = box17503_9_gram1416_run56 := by decide +kernel

private theorem box17503_9_gram1416_run : box17503_9_gram1415_left.bind (run row17503Orientation.signs 61 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a87296918392a1a981a94197a893a891a89183a981a94193a891a89183a251a94193a851a870a8918487a184a1a381a081a9418031) = box17503_9_gram1416_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a87296918392a1a981a94197a893a891a89183a981a94193a891a89183a251a94193a851a870a8918487a184a1a381a081a9418031 box17503_9_gram1416_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a87296918392a1a981a94197a893a891a89183a981a94193a891a89183a251a94193a851a8 box17503_9_gram1416_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a87296918392a1a981a94197a893a891a89183a981 box17503_9_gram1416_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a872969183 box17503_9_gram1416_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a981 box17503_9_gram1416_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072 box17503_9_gram1416_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x931093a890a891a4906292a1a391a941a290a9809180a0989076 box17503_9_gram1416_run48_eq (box17503_9_gram1416_run56_eq)))))))

def box17503_9_gram1416 : Tree 11 := .close 61 0x931093a890a891a4906292a1a391a941a290a9809180a098907691a46072a98097a890a8729690766072a9819271a94197a891a872969183a9819271a941903197a893a891a87296918392a1a981a94197a893a891a89183a981a94193a891a89183a251a94193a851a870a8918487a184a1a381a081a9418031
private theorem box17503_9_gram1416_checked : box17503_9_gram1416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1415_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1416_run (by decide +kernel)

private def box17503_9_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1415_right.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a89183a391a94193a891a89183a94193a891a89183a94193a891a8a251a94151a870a843989184918384a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1417_run0 : Option (Grid 11) := box17503_9_gram1417_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1417_run0_eq : (box17503_9_gram1415_right.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a89183a391a94193a891a89183a94193a891a89183a94193a891a8a251a94151a870a843989184918384a1a381a0818031)) = box17503_9_gram1417_run0 := by decide +kernel

private def box17503_9_gram1417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1417_run0.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a89183a391a94193a891a89183a94193a891a89183a94193a891a8a251a94151a8))).map Grid.toRows)
private def box17503_9_gram1417_run8 : Option (Grid 11) := box17503_9_gram1417_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1417_run8_eq : (box17503_9_gram1417_run0.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a89183a391a94193a891a89183a94193a891a89183a94193a891a8a251a94151a8)) = box17503_9_gram1417_run8 := by decide +kernel

private def box17503_9_gram1417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1417_run8.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a89183a391a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_9_gram1417_run16 : Option (Grid 11) := box17503_9_gram1417_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1417_run16_eq : (box17503_9_gram1417_run8.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a89183a391a94193a891a89183a94193a8)) = box17503_9_gram1417_run16 := by decide +kernel

private def box17503_9_gram1417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1417_run16.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a8))).map Grid.toRows)
private def box17503_9_gram1417_run24 : Option (Grid 11) := box17503_9_gram1417_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1417_run24_eq : (box17503_9_gram1417_run16.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a8)) = box17503_9_gram1417_run24 := by decide +kernel

private def box17503_9_gram1417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1417_run24.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a8))).map Grid.toRows)
private def box17503_9_gram1417_run32 : Option (Grid 11) := box17503_9_gram1417_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1417_run32_eq : (box17503_9_gram1417_run24.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a8)) = box17503_9_gram1417_run32 := by decide +kernel

private def box17503_9_gram1417_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1417_run32.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391))).map Grid.toRows)
private def box17503_9_gram1417_run40 : Option (Grid 11) := box17503_9_gram1417_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1417_run40_eq : (box17503_9_gram1417_run32.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391)) = box17503_9_gram1417_run40 := by decide +kernel

private def box17503_9_gram1417_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1417_run40.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a8729684939183))).map Grid.toRows)
private def box17503_9_gram1417_run48 : Option (Grid 11) := box17503_9_gram1417_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1417_run48_eq : (box17503_9_gram1417_run40.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a8729684939183)) = box17503_9_gram1417_run48 := by decide +kernel

private def box17503_9_gram1417_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1417_run48.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072))).map Grid.toRows)
private def box17503_9_gram1417_run56 : Option (Grid 11) := box17503_9_gram1417_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1417_run56_eq : (box17503_9_gram1417_run48.bind (run row17503Orientation.signs 8 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072)) = box17503_9_gram1417_run56 := by decide +kernel

private def box17503_9_gram1417_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1417_run56.bind (run row17503Orientation.signs 6 0x4098906292a14031a29090a8))).map Grid.toRows)
private def box17503_9_gram1417_run64 : Option (Grid 11) := box17503_9_gram1417_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1417_run64_eq : (box17503_9_gram1417_run56.bind (run row17503Orientation.signs 6 0x4098906292a14031a29090a8)) = box17503_9_gram1417_run64 := by decide +kernel

private theorem box17503_9_gram1417_run : box17503_9_gram1415_right.bind (run row17503Orientation.signs 70 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a89183a391a94193a891a89183a94193a891a89183a94193a891a8a251a94151a870a843989184918384a1a381a0818031) = box17503_9_gram1417_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a89183a391a94193a891a89183a94193a891a89183a94193a891a8a251a94151a870a843989184918384a1a381a0818031 box17503_9_gram1417_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a89183a391a94193a891a89183a94193a891a89183a94193a891a8a251a94151a8 box17503_9_gram1417_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a89183a391a94193a891a89183a94193a8 box17503_9_gram1417_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a8 box17503_9_gram1417_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a8 box17503_9_gram1417_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391 box17503_9_gram1417_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a8729684939183 box17503_9_gram1417_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072 box17503_9_gram1417_run56_eq (box17503_9_gram1417_run64_eq))))))))

private def box17503_9_gram1417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1417_run64 0 0 1 10 (129358459992259) false).map Grid.toRows)
private def box17503_9_gram1417_left : Option (Grid 11) := box17503_9_gram1417_leftRows.map Grid.ofRows
private theorem box17503_9_gram1417_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1417_run64 0 0 1 10 (129358459992259) false = box17503_9_gram1417_left := by decide +kernel

private def box17503_9_gram1417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1417_run64 0 0 1 10 (129358459992259) true).map Grid.toRows)
private def box17503_9_gram1417_right : Option (Grid 11) := box17503_9_gram1417_rightRows.map Grid.ofRows
private theorem box17503_9_gram1417_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1417_run64 0 0 1 10 (129358459992259) true = box17503_9_gram1417_right := by decide +kernel

private def box17503_9_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1417_left.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_9_gram1418_run0 : Option (Grid 11) := box17503_9_gram1418_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1418_run0_eq : (box17503_9_gram1417_left.bind (run row17503Orientation.signs 1 0x4310)) = box17503_9_gram1418_run0 := by decide +kernel

private theorem box17503_9_gram1418_run : box17503_9_gram1417_left.bind (run row17503Orientation.signs 1 0x4310) = box17503_9_gram1418_run0 :=
  box17503_9_gram1418_run0_eq

def box17503_9_gram1418 : Tree 11 := .close 1 0x4310
private theorem box17503_9_gram1418_checked : box17503_9_gram1418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1417_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1418_run (by decide +kernel)

private def box17503_9_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1417_right.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_9_gram1419_run0 : Option (Grid 11) := box17503_9_gram1419_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1419_run0_eq : (box17503_9_gram1417_right.bind (run row17503Orientation.signs 1 0x4310)) = box17503_9_gram1419_run0 := by decide +kernel

private theorem box17503_9_gram1419_run : box17503_9_gram1417_right.bind (run row17503Orientation.signs 1 0x4310) = box17503_9_gram1419_run0 :=
  box17503_9_gram1419_run0_eq

def box17503_9_gram1419 : Tree 11 := .close 1 0x4310
private theorem box17503_9_gram1419_checked : box17503_9_gram1419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1417_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1419_run (by decide +kernel)

def box17503_9_gram1417 : Tree 11 := .split 70 0x4098906292a14031a29090a8a0986073906292a163a993a8a6976072a3914381a94197a891a872968493918392a14381a94197a893a891a89183a391a941903193a891a89183a391a94193a891a884939183a3914381a94193a891a89183a391a94193a891a89183a94193a891a89183a94193a891a8a251a94151a870a843989184918384a1a381a0818031 1 10 (129358459992259) box17503_9_gram1418 box17503_9_gram1419
private theorem box17503_9_gram1417_checked : box17503_9_gram1417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1415_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1417_run box17503_9_gram1417_left_eq box17503_9_gram1417_right_eq box17503_9_gram1418_checked box17503_9_gram1419_checked

def box17503_9_gram1415 : Tree 11 := .split 10 0x918393a8a941918393a8a941a285918387a1a381 1 8 (186321595754437) box17503_9_gram1416 box17503_9_gram1417
private theorem box17503_9_gram1415_checked : box17503_9_gram1415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1414_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1415_run box17503_9_gram1415_left_eq box17503_9_gram1415_right_eq box17503_9_gram1416_checked box17503_9_gram1417_checked

private def box17503_9_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1414_right.bind (run row17503Orientation.signs 6 0x918375a893a854a1a9419183))).map Grid.toRows)
private def box17503_9_gram1420_run0 : Option (Grid 11) := box17503_9_gram1420_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1420_run0_eq : (box17503_9_gram1414_right.bind (run row17503Orientation.signs 6 0x918375a893a854a1a9419183)) = box17503_9_gram1420_run0 := by decide +kernel

private theorem box17503_9_gram1420_run : box17503_9_gram1414_right.bind (run row17503Orientation.signs 6 0x918375a893a854a1a9419183) = box17503_9_gram1420_run0 :=
  box17503_9_gram1420_run0_eq

private def box17503_9_gram1420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1420_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1420_left : Option (Grid 11) := box17503_9_gram1420_leftRows.map Grid.ofRows
private theorem box17503_9_gram1420_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1420_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1420_left := by decide +kernel

private def box17503_9_gram1420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1420_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1420_right : Option (Grid 11) := box17503_9_gram1420_rightRows.map Grid.ofRows
private theorem box17503_9_gram1420_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1420_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1420_right := by decide +kernel

private def box17503_9_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1420_left.bind (run row17503Orientation.signs 8 0x40989076605454a165719031403197a851a870a850a84398619487a184a1a9814381a081a9418031))).map Grid.toRows)
private def box17503_9_gram1421_run0 : Option (Grid 11) := box17503_9_gram1421_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1421_run0_eq : (box17503_9_gram1420_left.bind (run row17503Orientation.signs 8 0x40989076605454a165719031403197a851a870a850a84398619487a184a1a9814381a081a9418031)) = box17503_9_gram1421_run0 := by decide +kernel

private def box17503_9_gram1421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1421_run0.bind (run row17503Orientation.signs 8 0x40989076605454a165719031403197a851a870a850a84398))).map Grid.toRows)
private def box17503_9_gram1421_run8 : Option (Grid 11) := box17503_9_gram1421_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1421_run8_eq : (box17503_9_gram1421_run0.bind (run row17503Orientation.signs 8 0x40989076605454a165719031403197a851a870a850a84398)) = box17503_9_gram1421_run8 := by decide +kernel

private def box17503_9_gram1421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1421_run8.bind (run row17503Orientation.signs 4 0x40989076605454a1))).map Grid.toRows)
private def box17503_9_gram1421_run16 : Option (Grid 11) := box17503_9_gram1421_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1421_run16_eq : (box17503_9_gram1421_run8.bind (run row17503Orientation.signs 4 0x40989076605454a1)) = box17503_9_gram1421_run16 := by decide +kernel

private theorem box17503_9_gram1421_run : box17503_9_gram1420_left.bind (run row17503Orientation.signs 20 0x40989076605454a165719031403197a851a870a850a84398619487a184a1a9814381a081a9418031) = box17503_9_gram1421_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x40989076605454a165719031403197a851a870a850a84398619487a184a1a9814381a081a9418031 box17503_9_gram1421_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x40989076605454a165719031403197a851a870a850a84398 box17503_9_gram1421_run8_eq (box17503_9_gram1421_run16_eq))

def box17503_9_gram1421 : Tree 11 := .close 20 0x40989076605454a165719031403197a851a870a850a84398619487a184a1a9814381a081a9418031
private theorem box17503_9_gram1421_checked : box17503_9_gram1421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1420_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1421_run (by decide +kernel)

private def box17503_9_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1420_right.bind (run row17503Orientation.signs 8 0x906292313240213091a890a83254605454a165714251a9419031403153a891a851a850a843986194918384a1a3814381a081a9418031))).map Grid.toRows)
private def box17503_9_gram1422_run0 : Option (Grid 11) := box17503_9_gram1422_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1422_run0_eq : (box17503_9_gram1420_right.bind (run row17503Orientation.signs 8 0x906292313240213091a890a83254605454a165714251a9419031403153a891a851a850a843986194918384a1a3814381a081a9418031)) = box17503_9_gram1422_run0 := by decide +kernel

private def box17503_9_gram1422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1422_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a83254605454a165714251a9419031403153a891a851a850a84398))).map Grid.toRows)
private def box17503_9_gram1422_run8 : Option (Grid 11) := box17503_9_gram1422_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1422_run8_eq : (box17503_9_gram1422_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a83254605454a165714251a9419031403153a891a851a850a84398)) = box17503_9_gram1422_run8 := by decide +kernel

private def box17503_9_gram1422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1422_run8.bind (run row17503Orientation.signs 8 0x906292313240213091a890a83254605454a165714251))).map Grid.toRows)
private def box17503_9_gram1422_run16 : Option (Grid 11) := box17503_9_gram1422_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1422_run16_eq : (box17503_9_gram1422_run8.bind (run row17503Orientation.signs 8 0x906292313240213091a890a83254605454a165714251)) = box17503_9_gram1422_run16 := by decide +kernel

private def box17503_9_gram1422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1422_run16.bind (run row17503Orientation.signs 3 0x906292313240))).map Grid.toRows)
private def box17503_9_gram1422_run24 : Option (Grid 11) := box17503_9_gram1422_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1422_run24_eq : (box17503_9_gram1422_run16.bind (run row17503Orientation.signs 3 0x906292313240)) = box17503_9_gram1422_run24 := by decide +kernel

private theorem box17503_9_gram1422_run : box17503_9_gram1420_right.bind (run row17503Orientation.signs 27 0x906292313240213091a890a83254605454a165714251a9419031403153a891a851a850a843986194918384a1a3814381a081a9418031) = box17503_9_gram1422_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x906292313240213091a890a83254605454a165714251a9419031403153a891a851a850a843986194918384a1a3814381a081a9418031 box17503_9_gram1422_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x906292313240213091a890a83254605454a165714251a9419031403153a891a851a850a84398 box17503_9_gram1422_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x906292313240213091a890a83254605454a165714251 box17503_9_gram1422_run16_eq (box17503_9_gram1422_run24_eq)))

def box17503_9_gram1422 : Tree 11 := .close 27 0x906292313240213091a890a83254605454a165714251a9419031403153a891a851a850a843986194918384a1a3814381a081a9418031
private theorem box17503_9_gram1422_checked : box17503_9_gram1422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1420_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1422_run (by decide +kernel)

def box17503_9_gram1420 : Tree 11 := .split 6 0x918375a893a854a1a9419183 1 8 (186321595754437) box17503_9_gram1421 box17503_9_gram1422
private theorem box17503_9_gram1420_checked : box17503_9_gram1420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1414_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1420_run box17503_9_gram1420_left_eq box17503_9_gram1420_right_eq box17503_9_gram1421_checked box17503_9_gram1422_checked

def box17503_9_gram1414 : Tree 11 := .split 9 0x938187a5918375a1938151a8918484a1a371 8 10 (-9903862959274) box17503_9_gram1415 box17503_9_gram1420
private theorem box17503_9_gram1414_checked : box17503_9_gram1414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1413_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1414_run box17503_9_gram1414_left_eq box17503_9_gram1414_right_eq box17503_9_gram1415_checked box17503_9_gram1420_checked

private def box17503_9_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1413_right.bind (run row17503Orientation.signs 7 0x9031938191a451a491839381a371))).map Grid.toRows)
private def box17503_9_gram1423_run0 : Option (Grid 11) := box17503_9_gram1423_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1423_run0_eq : (box17503_9_gram1413_right.bind (run row17503Orientation.signs 7 0x9031938191a451a491839381a371)) = box17503_9_gram1423_run0 := by decide +kernel

private theorem box17503_9_gram1423_run : box17503_9_gram1413_right.bind (run row17503Orientation.signs 7 0x9031938191a451a491839381a371) = box17503_9_gram1423_run0 :=
  box17503_9_gram1423_run0_eq

private def box17503_9_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1423_run0 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1423_left : Option (Grid 11) := box17503_9_gram1423_leftRows.map Grid.ofRows
private theorem box17503_9_gram1423_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1423_run0 0 0 8 10 (-9903862959274) false = box17503_9_gram1423_left := by decide +kernel

private def box17503_9_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1423_run0 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1423_right : Option (Grid 11) := box17503_9_gram1423_rightRows.map Grid.ofRows
private theorem box17503_9_gram1423_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1423_run0 0 0 8 10 (-9903862959274) true = box17503_9_gram1423_right := by decide +kernel

private def box17503_9_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1423_left.bind (run row17503Orientation.signs 4 0x93a8a94195a89183))).map Grid.toRows)
private def box17503_9_gram1424_run0 : Option (Grid 11) := box17503_9_gram1424_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1424_run0_eq : (box17503_9_gram1423_left.bind (run row17503Orientation.signs 4 0x93a8a94195a89183)) = box17503_9_gram1424_run0 := by decide +kernel

private theorem box17503_9_gram1424_run : box17503_9_gram1423_left.bind (run row17503Orientation.signs 4 0x93a8a94195a89183) = box17503_9_gram1424_run0 :=
  box17503_9_gram1424_run0_eq

private def box17503_9_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1424_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1424_left : Option (Grid 11) := box17503_9_gram1424_leftRows.map Grid.ofRows
private theorem box17503_9_gram1424_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1424_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1424_left := by decide +kernel

private def box17503_9_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1424_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1424_right : Option (Grid 11) := box17503_9_gram1424_rightRows.map Grid.ofRows
private theorem box17503_9_gram1424_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1424_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1424_right := by decide +kernel

private def box17503_9_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1424_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a851a8918487a384a1a38143818031))).map Grid.toRows)
private def box17503_9_gram1425_run0 : Option (Grid 11) := box17503_9_gram1425_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1425_run0_eq : (box17503_9_gram1424_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a851a8918487a384a1a38143818031)) = box17503_9_gram1425_run0 := by decide +kernel

private def box17503_9_gram1425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1425_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a9419183))).map Grid.toRows)
private def box17503_9_gram1425_run8 : Option (Grid 11) := box17503_9_gram1425_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1425_run8_eq : (box17503_9_gram1425_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a9419183)) = box17503_9_gram1425_run8 := by decide +kernel

private def box17503_9_gram1425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1425_run8.bind (run row17503Orientation.signs 6 0x93a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_9_gram1425_run16 : Option (Grid 11) := box17503_9_gram1425_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1425_run16_eq : (box17503_9_gram1425_run8.bind (run row17503Orientation.signs 6 0x93a891a89183a94193a891a8)) = box17503_9_gram1425_run16 := by decide +kernel

private theorem box17503_9_gram1425_run : box17503_9_gram1424_left.bind (run row17503Orientation.signs 22 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a851a8918487a384a1a38143818031) = box17503_9_gram1425_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a851a8918487a384a1a38143818031 box17503_9_gram1425_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a9419183 box17503_9_gram1425_run8_eq (box17503_9_gram1425_run16_eq))

private def box17503_9_gram1425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1425_run16 0 0 1 10 (141932628100995) false).map Grid.toRows)
private def box17503_9_gram1425_left : Option (Grid 11) := box17503_9_gram1425_leftRows.map Grid.ofRows
private theorem box17503_9_gram1425_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1425_run16 0 0 1 10 (141932628100995) false = box17503_9_gram1425_left := by decide +kernel

private def box17503_9_gram1425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1425_run16 0 0 1 10 (141932628100995) true).map Grid.toRows)
private def box17503_9_gram1425_right : Option (Grid 11) := box17503_9_gram1425_rightRows.map Grid.ofRows
private theorem box17503_9_gram1425_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1425_run16 0 0 1 10 (141932628100995) true = box17503_9_gram1425_right := by decide +kernel

private def box17503_9_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1425_left.bind (run row17503Orientation.signs 8 0x90629251213091a890a892853254607295a14251a94191a872969285918395a154a1a94182a097a893a853a891a851a870a8918387a1a381a081a251a941))).map Grid.toRows)
private def box17503_9_gram1426_run0 : Option (Grid 11) := box17503_9_gram1426_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1426_run0_eq : (box17503_9_gram1425_left.bind (run row17503Orientation.signs 8 0x90629251213091a890a892853254607295a14251a94191a872969285918395a154a1a94182a097a893a853a891a851a870a8918387a1a381a081a251a941)) = box17503_9_gram1426_run0 := by decide +kernel

private def box17503_9_gram1426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1426_run0.bind (run row17503Orientation.signs 8 0x90629251213091a890a892853254607295a14251a94191a872969285918395a154a1a94182a097a893a853a891a8))).map Grid.toRows)
private def box17503_9_gram1426_run8 : Option (Grid 11) := box17503_9_gram1426_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1426_run8_eq : (box17503_9_gram1426_run0.bind (run row17503Orientation.signs 8 0x90629251213091a890a892853254607295a14251a94191a872969285918395a154a1a94182a097a893a853a891a8)) = box17503_9_gram1426_run8 := by decide +kernel

private def box17503_9_gram1426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1426_run8.bind (run row17503Orientation.signs 8 0x90629251213091a890a892853254607295a14251a94191a8729692859183))).map Grid.toRows)
private def box17503_9_gram1426_run16 : Option (Grid 11) := box17503_9_gram1426_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1426_run16_eq : (box17503_9_gram1426_run8.bind (run row17503Orientation.signs 8 0x90629251213091a890a892853254607295a14251a94191a8729692859183)) = box17503_9_gram1426_run16 := by decide +kernel

private def box17503_9_gram1426_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1426_run16.bind (run row17503Orientation.signs 7 0x90629251213091a890a892853254))).map Grid.toRows)
private def box17503_9_gram1426_run24 : Option (Grid 11) := box17503_9_gram1426_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1426_run24_eq : (box17503_9_gram1426_run16.bind (run row17503Orientation.signs 7 0x90629251213091a890a892853254)) = box17503_9_gram1426_run24 := by decide +kernel

private theorem box17503_9_gram1426_run : box17503_9_gram1425_left.bind (run row17503Orientation.signs 31 0x90629251213091a890a892853254607295a14251a94191a872969285918395a154a1a94182a097a893a853a891a851a870a8918387a1a381a081a251a941) = box17503_9_gram1426_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x90629251213091a890a892853254607295a14251a94191a872969285918395a154a1a94182a097a893a853a891a851a870a8918387a1a381a081a251a941 box17503_9_gram1426_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x90629251213091a890a892853254607295a14251a94191a872969285918395a154a1a94182a097a893a853a891a8 box17503_9_gram1426_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x90629251213091a890a892853254607295a14251a94191a8729692859183 box17503_9_gram1426_run16_eq (box17503_9_gram1426_run24_eq)))

def box17503_9_gram1426 : Tree 11 := .close 31 0x90629251213091a890a892853254607295a14251a94191a872969285918395a154a1a94182a097a893a853a891a851a870a8918387a1a381a081a251a941
private theorem box17503_9_gram1426_checked : box17503_9_gram1426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1425_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1426_run (by decide +kernel)

private def box17503_9_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1425_right.bind (run row17503Orientation.signs 8 0x9062607290a872969285a941954182a097a854a1a25191a851a870a851a487a3a381a081a941))).map Grid.toRows)
private def box17503_9_gram1427_run0 : Option (Grid 11) := box17503_9_gram1427_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1427_run0_eq : (box17503_9_gram1425_right.bind (run row17503Orientation.signs 8 0x9062607290a872969285a941954182a097a854a1a25191a851a870a851a487a3a381a081a941)) = box17503_9_gram1427_run0 := by decide +kernel

private def box17503_9_gram1427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1427_run0.bind (run row17503Orientation.signs 8 0x9062607290a872969285a941954182a097a854a1a251))).map Grid.toRows)
private def box17503_9_gram1427_run8 : Option (Grid 11) := box17503_9_gram1427_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1427_run8_eq : (box17503_9_gram1427_run0.bind (run row17503Orientation.signs 8 0x9062607290a872969285a941954182a097a854a1a251)) = box17503_9_gram1427_run8 := by decide +kernel

private def box17503_9_gram1427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1427_run8.bind (run row17503Orientation.signs 3 0x9062607290a8))).map Grid.toRows)
private def box17503_9_gram1427_run16 : Option (Grid 11) := box17503_9_gram1427_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1427_run16_eq : (box17503_9_gram1427_run8.bind (run row17503Orientation.signs 3 0x9062607290a8)) = box17503_9_gram1427_run16 := by decide +kernel

private theorem box17503_9_gram1427_run : box17503_9_gram1425_right.bind (run row17503Orientation.signs 19 0x9062607290a872969285a941954182a097a854a1a25191a851a870a851a487a3a381a081a941) = box17503_9_gram1427_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9062607290a872969285a941954182a097a854a1a25191a851a870a851a487a3a381a081a941 box17503_9_gram1427_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9062607290a872969285a941954182a097a854a1a251 box17503_9_gram1427_run8_eq (box17503_9_gram1427_run16_eq))

def box17503_9_gram1427 : Tree 11 := .close 19 0x9062607290a872969285a941954182a097a854a1a25191a851a870a851a487a3a381a081a941
private theorem box17503_9_gram1427_checked : box17503_9_gram1427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1425_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1427_run (by decide +kernel)

def box17503_9_gram1425 : Tree 11 := .split 22 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a851a8918487a384a1a38143818031 1 10 (141932628100995) box17503_9_gram1426 box17503_9_gram1427
private theorem box17503_9_gram1425_checked : box17503_9_gram1425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1424_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1425_run box17503_9_gram1425_left_eq box17503_9_gram1425_right_eq box17503_9_gram1426_checked box17503_9_gram1427_checked

private def box17503_9_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1424_right.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8918354a1a251a94193a851a89184918384a1a381a08150818031))).map Grid.toRows)
private def box17503_9_gram1428_run0 : Option (Grid 11) := box17503_9_gram1428_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1428_run0_eq : (box17503_9_gram1424_right.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8918354a1a251a94193a851a89184918384a1a381a08150818031)) = box17503_9_gram1428_run0 := by decide +kernel

private def box17503_9_gram1428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1428_run0.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8918354a1a251a94193a8))).map Grid.toRows)
private def box17503_9_gram1428_run8 : Option (Grid 11) := box17503_9_gram1428_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1428_run8_eq : (box17503_9_gram1428_run0.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8918354a1a251a94193a8)) = box17503_9_gram1428_run8 := by decide +kernel

private def box17503_9_gram1428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1428_run8.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_9_gram1428_run16 : Option (Grid 11) := box17503_9_gram1428_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1428_run16_eq : (box17503_9_gram1428_run8.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8)) = box17503_9_gram1428_run16 := by decide +kernel

private def box17503_9_gram1428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1428_run16.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_9_gram1428_run24 : Option (Grid 11) := box17503_9_gram1428_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1428_run24_eq : (box17503_9_gram1428_run16.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a8)) = box17503_9_gram1428_run24 := by decide +kernel

private def box17503_9_gram1428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1428_run24.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a8))).map Grid.toRows)
private def box17503_9_gram1428_run32 : Option (Grid 11) := box17503_9_gram1428_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1428_run32_eq : (box17503_9_gram1428_run24.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a8)) = box17503_9_gram1428_run32 := by decide +kernel

private def box17503_9_gram1428_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1428_run32.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a89285))).map Grid.toRows)
private def box17503_9_gram1428_run40 : Option (Grid 11) := box17503_9_gram1428_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1428_run40_eq : (box17503_9_gram1428_run32.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a89285)) = box17503_9_gram1428_run40 := by decide +kernel

private def box17503_9_gram1428_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1428_run40.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a098))).map Grid.toRows)
private def box17503_9_gram1428_run48 : Option (Grid 11) := box17503_9_gram1428_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1428_run48_eq : (box17503_9_gram1428_run40.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a098)) = box17503_9_gram1428_run48 := by decide +kernel

private def box17503_9_gram1428_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1428_run48.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a098))).map Grid.toRows)
private def box17503_9_gram1428_run56 : Option (Grid 11) := box17503_9_gram1428_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1428_run56_eq : (box17503_9_gram1428_run48.bind (run row17503Orientation.signs 8 0x91a850a8a09891839052a941954193a891a850a8a098)) = box17503_9_gram1428_run56 := by decide +kernel

private def box17503_9_gram1428_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1428_run56.bind (run row17503Orientation.signs 3 0x91a850a8a098))).map Grid.toRows)
private def box17503_9_gram1428_run64 : Option (Grid 11) := box17503_9_gram1428_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1428_run64_eq : (box17503_9_gram1428_run56.bind (run row17503Orientation.signs 3 0x91a850a8a098)) = box17503_9_gram1428_run64 := by decide +kernel

private theorem box17503_9_gram1428_run : box17503_9_gram1424_right.bind (run row17503Orientation.signs 67 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8918354a1a251a94193a851a89184918384a1a381a08150818031) = box17503_9_gram1428_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8918354a1a251a94193a851a89184918384a1a381a08150818031 box17503_9_gram1428_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8918354a1a251a94193a8 box17503_9_gram1428_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8 box17503_9_gram1428_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a8 box17503_9_gram1428_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a8 box17503_9_gram1428_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a89285 box17503_9_gram1428_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a098 box17503_9_gram1428_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x91a850a8a09891839052a941954193a891a850a8a098 box17503_9_gram1428_run56_eq (box17503_9_gram1428_run64_eq))))))))

private def box17503_9_gram1428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1428_run64 0 0 1 10 (141932628100995) false).map Grid.toRows)
private def box17503_9_gram1428_left : Option (Grid 11) := box17503_9_gram1428_leftRows.map Grid.ofRows
private theorem box17503_9_gram1428_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1428_run64 0 0 1 10 (141932628100995) false = box17503_9_gram1428_left := by decide +kernel

private def box17503_9_gram1428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1428_run64 0 0 1 10 (141932628100995) true).map Grid.toRows)
private def box17503_9_gram1428_right : Option (Grid 11) := box17503_9_gram1428_rightRows.map Grid.ofRows
private theorem box17503_9_gram1428_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1428_run64 0 0 1 10 (141932628100995) true = box17503_9_gram1428_right := by decide +kernel

private def box17503_9_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1428_left.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a851a890a850a8a0989285905254a1a081a941954182a0))).map Grid.toRows)
private def box17503_9_gram1429_run0 : Option (Grid 11) := box17503_9_gram1429_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1429_run0_eq : (box17503_9_gram1428_left.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a851a890a850a8a0989285905254a1a081a941954182a0)) = box17503_9_gram1429_run0 := by decide +kernel

private def box17503_9_gram1429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1429_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a851a890a850a8))).map Grid.toRows)
private def box17503_9_gram1429_run8 : Option (Grid 11) := box17503_9_gram1429_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1429_run8_eq : (box17503_9_gram1429_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a851a890a850a8)) = box17503_9_gram1429_run8 := by decide +kernel

private def box17503_9_gram1429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1429_run8.bind (run row17503Orientation.signs 4 0x905292a1a251a941))).map Grid.toRows)
private def box17503_9_gram1429_run16 : Option (Grid 11) := box17503_9_gram1429_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1429_run16_eq : (box17503_9_gram1429_run8.bind (run row17503Orientation.signs 4 0x905292a1a251a941)) = box17503_9_gram1429_run16 := by decide +kernel

private theorem box17503_9_gram1429_run : box17503_9_gram1428_left.bind (run row17503Orientation.signs 20 0x905292a1a251a9419541a290a980215091a851a890a850a8a0989285905254a1a081a941954182a0) = box17503_9_gram1429_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x905292a1a251a9419541a290a980215091a851a890a850a8a0989285905254a1a081a941954182a0 box17503_9_gram1429_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a1a251a9419541a290a980215091a851a890a850a8 box17503_9_gram1429_run8_eq (box17503_9_gram1429_run16_eq))

def box17503_9_gram1429 : Tree 11 := .close 20 0x905292a1a251a9419541a290a980215091a851a890a850a8a0989285905254a1a081a941954182a0
private theorem box17503_9_gram1429_checked : box17503_9_gram1429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1428_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1429_run (by decide +kernel)

private def box17503_9_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1428_right.bind (run row17503Orientation.signs 8 0x809484934093905240a14381508195414398a09851a4905284a154a1))).map Grid.toRows)
private def box17503_9_gram1430_run0 : Option (Grid 11) := box17503_9_gram1430_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1430_run0_eq : (box17503_9_gram1428_right.bind (run row17503Orientation.signs 8 0x809484934093905240a14381508195414398a09851a4905284a154a1)) = box17503_9_gram1430_run0 := by decide +kernel

private def box17503_9_gram1430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1430_run0.bind (run row17503Orientation.signs 6 0x809484934093905240a14381))).map Grid.toRows)
private def box17503_9_gram1430_run8 : Option (Grid 11) := box17503_9_gram1430_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1430_run8_eq : (box17503_9_gram1430_run0.bind (run row17503Orientation.signs 6 0x809484934093905240a14381)) = box17503_9_gram1430_run8 := by decide +kernel

private theorem box17503_9_gram1430_run : box17503_9_gram1428_right.bind (run row17503Orientation.signs 14 0x809484934093905240a14381508195414398a09851a4905284a154a1) = box17503_9_gram1430_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809484934093905240a14381508195414398a09851a4905284a154a1 box17503_9_gram1430_run0_eq (box17503_9_gram1430_run8_eq)

def box17503_9_gram1430 : Tree 11 := .close 14 0x809484934093905240a14381508195414398a09851a4905284a154a1
private theorem box17503_9_gram1430_checked : box17503_9_gram1430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1428_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1430_run (by decide +kernel)

def box17503_9_gram1428 : Tree 11 := .split 67 0x91a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a8a09891839052a941954193a891a850a892859183a941954182a093a891a8a94191a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8918354a1a251a94193a851a89184918384a1a381a08150818031 1 10 (141932628100995) box17503_9_gram1429 box17503_9_gram1430
private theorem box17503_9_gram1428_checked : box17503_9_gram1428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1424_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1428_run box17503_9_gram1428_left_eq box17503_9_gram1428_right_eq box17503_9_gram1429_checked box17503_9_gram1430_checked

def box17503_9_gram1424 : Tree 11 := .split 4 0x93a8a94195a89183 1 8 (186321595754437) box17503_9_gram1425 box17503_9_gram1428
private theorem box17503_9_gram1424_checked : box17503_9_gram1424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1423_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1424_run box17503_9_gram1424_left_eq box17503_9_gram1424_right_eq box17503_9_gram1425_checked box17503_9_gram1428_checked

private def box17503_9_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1423_right.bind (run row17503Orientation.signs 8 0x918393a891a882a5a251a941918354a195a893a851a8918484a1a381a941))).map Grid.toRows)
private def box17503_9_gram1431_run0 : Option (Grid 11) := box17503_9_gram1431_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1431_run0_eq : (box17503_9_gram1423_right.bind (run row17503Orientation.signs 8 0x918393a891a882a5a251a941918354a195a893a851a8918484a1a381a941)) = box17503_9_gram1431_run0 := by decide +kernel

private def box17503_9_gram1431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1431_run0.bind (run row17503Orientation.signs 7 0x918393a891a882a5a251a9419183))).map Grid.toRows)
private def box17503_9_gram1431_run8 : Option (Grid 11) := box17503_9_gram1431_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1431_run8_eq : (box17503_9_gram1431_run0.bind (run row17503Orientation.signs 7 0x918393a891a882a5a251a9419183)) = box17503_9_gram1431_run8 := by decide +kernel

private theorem box17503_9_gram1431_run : box17503_9_gram1423_right.bind (run row17503Orientation.signs 15 0x918393a891a882a5a251a941918354a195a893a851a8918484a1a381a941) = box17503_9_gram1431_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x918393a891a882a5a251a941918354a195a893a851a8918484a1a381a941 box17503_9_gram1431_run0_eq (box17503_9_gram1431_run8_eq)

private def box17503_9_gram1431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1431_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1431_left : Option (Grid 11) := box17503_9_gram1431_leftRows.map Grid.ofRows
private theorem box17503_9_gram1431_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1431_run8 0 0 1 8 (186321595754437) false = box17503_9_gram1431_left := by decide +kernel

private def box17503_9_gram1431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1431_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1431_right : Option (Grid 11) := box17503_9_gram1431_rightRows.map Grid.ofRows
private theorem box17503_9_gram1431_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1431_run8 0 0 1 8 (186321595754437) true = box17503_9_gram1431_right := by decide +kernel

private def box17503_9_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1431_left.bind (run row17503Orientation.signs 8 0x90629251954192312130325460546571403175a853a891a890a850a8439884a1a3814381a0814251a9418031))).map Grid.toRows)
private def box17503_9_gram1432_run0 : Option (Grid 11) := box17503_9_gram1432_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1432_run0_eq : (box17503_9_gram1431_left.bind (run row17503Orientation.signs 8 0x90629251954192312130325460546571403175a853a891a890a850a8439884a1a3814381a0814251a9418031)) = box17503_9_gram1432_run0 := by decide +kernel

private def box17503_9_gram1432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1432_run0.bind (run row17503Orientation.signs 8 0x90629251954192312130325460546571403175a853a891a890a850a8))).map Grid.toRows)
private def box17503_9_gram1432_run8 : Option (Grid 11) := box17503_9_gram1432_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1432_run8_eq : (box17503_9_gram1432_run0.bind (run row17503Orientation.signs 8 0x90629251954192312130325460546571403175a853a891a890a850a8)) = box17503_9_gram1432_run8 := by decide +kernel

private def box17503_9_gram1432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1432_run8.bind (run row17503Orientation.signs 6 0x906292519541923121303254))).map Grid.toRows)
private def box17503_9_gram1432_run16 : Option (Grid 11) := box17503_9_gram1432_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1432_run16_eq : (box17503_9_gram1432_run8.bind (run row17503Orientation.signs 6 0x906292519541923121303254)) = box17503_9_gram1432_run16 := by decide +kernel

private theorem box17503_9_gram1432_run : box17503_9_gram1431_left.bind (run row17503Orientation.signs 22 0x90629251954192312130325460546571403175a853a891a890a850a8439884a1a3814381a0814251a9418031) = box17503_9_gram1432_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90629251954192312130325460546571403175a853a891a890a850a8439884a1a3814381a0814251a9418031 box17503_9_gram1432_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90629251954192312130325460546571403175a853a891a890a850a8 box17503_9_gram1432_run8_eq (box17503_9_gram1432_run16_eq))

def box17503_9_gram1432 : Tree 11 := .close 22 0x90629251954192312130325460546571403175a853a891a890a850a8439884a1a3814381a0814251a9418031
private theorem box17503_9_gram1432_checked : box17503_9_gram1432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1431_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1432_run (by decide +kernel)

private def box17503_9_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1431_right.bind (run row17503Orientation.signs 8 0x4310409884939052925195414031215091a851a850a843989285918384a14381a0815081a94195418031))).map Grid.toRows)
private def box17503_9_gram1433_run0 : Option (Grid 11) := box17503_9_gram1433_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1433_run0_eq : (box17503_9_gram1431_right.bind (run row17503Orientation.signs 8 0x4310409884939052925195414031215091a851a850a843989285918384a14381a0815081a94195418031)) = box17503_9_gram1433_run0 := by decide +kernel

private def box17503_9_gram1433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1433_run0.bind (run row17503Orientation.signs 8 0x4310409884939052925195414031215091a851a850a843989285))).map Grid.toRows)
private def box17503_9_gram1433_run8 : Option (Grid 11) := box17503_9_gram1433_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1433_run8_eq : (box17503_9_gram1433_run0.bind (run row17503Orientation.signs 8 0x4310409884939052925195414031215091a851a850a843989285)) = box17503_9_gram1433_run8 := by decide +kernel

private def box17503_9_gram1433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1433_run8.bind (run row17503Orientation.signs 5 0x43104098849390529251))).map Grid.toRows)
private def box17503_9_gram1433_run16 : Option (Grid 11) := box17503_9_gram1433_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1433_run16_eq : (box17503_9_gram1433_run8.bind (run row17503Orientation.signs 5 0x43104098849390529251)) = box17503_9_gram1433_run16 := by decide +kernel

private theorem box17503_9_gram1433_run : box17503_9_gram1431_right.bind (run row17503Orientation.signs 21 0x4310409884939052925195414031215091a851a850a843989285918384a14381a0815081a94195418031) = box17503_9_gram1433_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x4310409884939052925195414031215091a851a850a843989285918384a14381a0815081a94195418031 box17503_9_gram1433_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x4310409884939052925195414031215091a851a850a843989285 box17503_9_gram1433_run8_eq (box17503_9_gram1433_run16_eq))

def box17503_9_gram1433 : Tree 11 := .close 21 0x4310409884939052925195414031215091a851a850a843989285918384a14381a0815081a94195418031
private theorem box17503_9_gram1433_checked : box17503_9_gram1433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1431_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1433_run (by decide +kernel)

def box17503_9_gram1431 : Tree 11 := .split 15 0x918393a891a882a5a251a941918354a195a893a851a8918484a1a381a941 1 8 (186321595754437) box17503_9_gram1432 box17503_9_gram1433
private theorem box17503_9_gram1431_checked : box17503_9_gram1431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1423_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1431_run box17503_9_gram1431_left_eq box17503_9_gram1431_right_eq box17503_9_gram1432_checked box17503_9_gram1433_checked

def box17503_9_gram1423 : Tree 11 := .split 7 0x9031938191a451a491839381a371 8 10 (-9903862959274) box17503_9_gram1424 box17503_9_gram1431
private theorem box17503_9_gram1423_checked : box17503_9_gram1423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1413_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1423_run box17503_9_gram1423_left_eq box17503_9_gram1423_right_eq box17503_9_gram1424_checked box17503_9_gram1431_checked

def box17503_9_gram1413 : Tree 11 := .split 1 0x9183 1 10 (135645544046627) box17503_9_gram1414 box17503_9_gram1423
theorem box17503_9_gram1413_checked : box17503_9_gram1413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1397_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1413_run box17503_9_gram1413_left_eq box17503_9_gram1413_right_eq box17503_9_gram1414_checked box17503_9_gram1423_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
