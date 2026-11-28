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
private def box17503_9_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1397_left.bind (run row17503Orientation.signs 2 0x43818031))).map Grid.toRows)
private def box17503_9_gram1398_run0 : Option (Grid 11) := box17503_9_gram1398_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1398_run0_eq : (box17503_9_gram1397_left.bind (run row17503Orientation.signs 2 0x43818031)) = box17503_9_gram1398_run0 := by decide +kernel

private theorem box17503_9_gram1398_run : box17503_9_gram1397_left.bind (run row17503Orientation.signs 2 0x43818031) = box17503_9_gram1398_run0 :=
  box17503_9_gram1398_run0_eq

private def box17503_9_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1398_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram1398_left : Option (Grid 11) := box17503_9_gram1398_leftRows.map Grid.ofRows
private theorem box17503_9_gram1398_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1398_run0 0 0 1 10 (135645544046627) false = box17503_9_gram1398_left := by decide +kernel

private def box17503_9_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1398_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram1398_right : Option (Grid 11) := box17503_9_gram1398_rightRows.map Grid.ofRows
private theorem box17503_9_gram1398_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1398_run0 0 0 1 10 (135645544046627) true = box17503_9_gram1398_right := by decide +kernel

private def box17503_9_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1398_left.bind (run row17503Orientation.signs 4 0x93819183918484a1))).map Grid.toRows)
private def box17503_9_gram1399_run0 : Option (Grid 11) := box17503_9_gram1399_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1399_run0_eq : (box17503_9_gram1398_left.bind (run row17503Orientation.signs 4 0x93819183918484a1)) = box17503_9_gram1399_run0 := by decide +kernel

private theorem box17503_9_gram1399_run : box17503_9_gram1398_left.bind (run row17503Orientation.signs 4 0x93819183918484a1) = box17503_9_gram1399_run0 :=
  box17503_9_gram1399_run0_eq

private def box17503_9_gram1399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1399_run0 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1399_left : Option (Grid 11) := box17503_9_gram1399_leftRows.map Grid.ofRows
private theorem box17503_9_gram1399_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1399_run0 0 0 8 10 (-9903862959274) false = box17503_9_gram1399_left := by decide +kernel

private def box17503_9_gram1399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1399_run0 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1399_right : Option (Grid 11) := box17503_9_gram1399_rightRows.map Grid.ofRows
private theorem box17503_9_gram1399_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1399_run0 0 0 8 10 (-9903862959274) true = box17503_9_gram1399_right := by decide +kernel

private def box17503_9_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1399_left.bind (run row17503Orientation.signs 8 0x918393a8a941a37171a887a187a5918375a1a25151a8a285a381))).map Grid.toRows)
private def box17503_9_gram1400_run0 : Option (Grid 11) := box17503_9_gram1400_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1400_run0_eq : (box17503_9_gram1399_left.bind (run row17503Orientation.signs 8 0x918393a8a941a37171a887a187a5918375a1a25151a8a285a381)) = box17503_9_gram1400_run0 := by decide +kernel

private def box17503_9_gram1400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1400_run0.bind (run row17503Orientation.signs 5 0x918393a8a941a37171a8))).map Grid.toRows)
private def box17503_9_gram1400_run8 : Option (Grid 11) := box17503_9_gram1400_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1400_run8_eq : (box17503_9_gram1400_run0.bind (run row17503Orientation.signs 5 0x918393a8a941a37171a8)) = box17503_9_gram1400_run8 := by decide +kernel

private theorem box17503_9_gram1400_run : box17503_9_gram1399_left.bind (run row17503Orientation.signs 13 0x918393a8a941a37171a887a187a5918375a1a25151a8a285a381) = box17503_9_gram1400_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x918393a8a941a37171a887a187a5918375a1a25151a8a285a381 box17503_9_gram1400_run0_eq (box17503_9_gram1400_run8_eq)

private def box17503_9_gram1400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1400_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1400_left : Option (Grid 11) := box17503_9_gram1400_leftRows.map Grid.ofRows
private theorem box17503_9_gram1400_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1400_run8 0 0 1 8 (161932018082701) false = box17503_9_gram1400_left := by decide +kernel

private def box17503_9_gram1400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1400_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1400_right : Option (Grid 11) := box17503_9_gram1400_rightRows.map Grid.ofRows
private theorem box17503_9_gram1400_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1400_run8 0 0 1 8 (161932018082701) true = box17503_9_gram1400_right := by decide +kernel

private def box17503_9_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1400_left.bind (run row17503Orientation.signs 8 0x92769781923132a021a0a3803270a2502150723093a871a851a870a850a8a087918487a184a1a981a381a081a9418031))).map Grid.toRows)
private def box17503_9_gram1401_run0 : Option (Grid 11) := box17503_9_gram1401_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1401_run0_eq : (box17503_9_gram1400_left.bind (run row17503Orientation.signs 8 0x92769781923132a021a0a3803270a2502150723093a871a851a870a850a8a087918487a184a1a981a381a081a9418031)) = box17503_9_gram1401_run0 := by decide +kernel

private def box17503_9_gram1401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1401_run0.bind (run row17503Orientation.signs 8 0x92769781923132a021a0a3803270a2502150723093a871a851a870a850a8a087))).map Grid.toRows)
private def box17503_9_gram1401_run8 : Option (Grid 11) := box17503_9_gram1401_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1401_run8_eq : (box17503_9_gram1401_run0.bind (run row17503Orientation.signs 8 0x92769781923132a021a0a3803270a2502150723093a871a851a870a850a8a087)) = box17503_9_gram1401_run8 := by decide +kernel

private def box17503_9_gram1401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1401_run8.bind (run row17503Orientation.signs 8 0x92769781923132a021a0a3803270a250))).map Grid.toRows)
private def box17503_9_gram1401_run16 : Option (Grid 11) := box17503_9_gram1401_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1401_run16_eq : (box17503_9_gram1401_run8.bind (run row17503Orientation.signs 8 0x92769781923132a021a0a3803270a250)) = box17503_9_gram1401_run16 := by decide +kernel

private theorem box17503_9_gram1401_run : box17503_9_gram1400_left.bind (run row17503Orientation.signs 24 0x92769781923132a021a0a3803270a2502150723093a871a851a870a850a8a087918487a184a1a981a381a081a9418031) = box17503_9_gram1401_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x92769781923132a021a0a3803270a2502150723093a871a851a870a850a8a087918487a184a1a981a381a081a9418031 box17503_9_gram1401_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x92769781923132a021a0a3803270a2502150723093a871a851a870a850a8a087 box17503_9_gram1401_run8_eq (box17503_9_gram1401_run16_eq))

def box17503_9_gram1401 : Tree 11 := .close 24 0x92769781923132a021a0a3803270a2502150723093a871a851a870a850a8a087918487a184a1a981a381a081a9418031
private theorem box17503_9_gram1401_checked : box17503_9_gram1401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1400_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1401_run (by decide +kernel)

private def box17503_9_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1400_right.bind (run row17503Orientation.signs 8 0x409890766072403197a843987296a9819231213097a893a832859184a94184a082a053a870a8a0879184918384a1a3814381a081908140818031))).map Grid.toRows)
private def box17503_9_gram1402_run0 : Option (Grid 11) := box17503_9_gram1402_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1402_run0_eq : (box17503_9_gram1400_right.bind (run row17503Orientation.signs 8 0x409890766072403197a843987296a9819231213097a893a832859184a94184a082a053a870a8a0879184918384a1a3814381a081908140818031)) = box17503_9_gram1402_run0 := by decide +kernel

private def box17503_9_gram1402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1402_run0.bind (run row17503Orientation.signs 8 0x409890766072403197a843987296a9819231213097a893a832859184a94184a082a053a870a8a0879184))).map Grid.toRows)
private def box17503_9_gram1402_run8 : Option (Grid 11) := box17503_9_gram1402_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1402_run8_eq : (box17503_9_gram1402_run0.bind (run row17503Orientation.signs 8 0x409890766072403197a843987296a9819231213097a893a832859184a94184a082a053a870a8a0879184)) = box17503_9_gram1402_run8 := by decide +kernel

private def box17503_9_gram1402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1402_run8.bind (run row17503Orientation.signs 8 0x409890766072403197a843987296a9819231213097a893a83285))).map Grid.toRows)
private def box17503_9_gram1402_run16 : Option (Grid 11) := box17503_9_gram1402_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1402_run16_eq : (box17503_9_gram1402_run8.bind (run row17503Orientation.signs 8 0x409890766072403197a843987296a9819231213097a893a83285)) = box17503_9_gram1402_run16 := by decide +kernel

private def box17503_9_gram1402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1402_run16.bind (run row17503Orientation.signs 5 0x409890766072403197a8))).map Grid.toRows)
private def box17503_9_gram1402_run24 : Option (Grid 11) := box17503_9_gram1402_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1402_run24_eq : (box17503_9_gram1402_run16.bind (run row17503Orientation.signs 5 0x409890766072403197a8)) = box17503_9_gram1402_run24 := by decide +kernel

private theorem box17503_9_gram1402_run : box17503_9_gram1400_right.bind (run row17503Orientation.signs 29 0x409890766072403197a843987296a9819231213097a893a832859184a94184a082a053a870a8a0879184918384a1a3814381a081908140818031) = box17503_9_gram1402_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x409890766072403197a843987296a9819231213097a893a832859184a94184a082a053a870a8a0879184918384a1a3814381a081908140818031 box17503_9_gram1402_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x409890766072403197a843987296a9819231213097a893a832859184a94184a082a053a870a8a0879184 box17503_9_gram1402_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x409890766072403197a843987296a9819231213097a893a83285 box17503_9_gram1402_run16_eq (box17503_9_gram1402_run24_eq)))

def box17503_9_gram1402 : Tree 11 := .close 29 0x409890766072403197a843987296a9819231213097a893a832859184a94184a082a053a870a8a0879184918384a1a3814381a081908140818031
private theorem box17503_9_gram1402_checked : box17503_9_gram1402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1400_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1402_run (by decide +kernel)

def box17503_9_gram1400 : Tree 11 := .split 13 0x918393a8a941a37171a887a187a5918375a1a25151a8a285a381 1 8 (161932018082701) box17503_9_gram1401 box17503_9_gram1402
private theorem box17503_9_gram1400_checked : box17503_9_gram1400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1399_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1400_run box17503_9_gram1400_left_eq box17503_9_gram1400_right_eq box17503_9_gram1401_checked box17503_9_gram1402_checked

private def box17503_9_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1399_right.bind (run row17503Orientation.signs 8 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a870a84398a08787a174a187a59184918375a17451a2514251403184a054a853a851a850a84398a28584a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1403_run0 : Option (Grid 11) := box17503_9_gram1403_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1403_run0_eq : (box17503_9_gram1399_right.bind (run row17503Orientation.signs 8 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a870a84398a08787a174a187a59184918375a17451a2514251403184a054a853a851a850a84398a28584a140a1a381a081)) = box17503_9_gram1403_run0 := by decide +kernel

private def box17503_9_gram1403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1403_run0.bind (run row17503Orientation.signs 8 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a870a84398a08787a174a187a59184918375a17451a2514251403184a054a853a8))).map Grid.toRows)
private def box17503_9_gram1403_run8 : Option (Grid 11) := box17503_9_gram1403_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1403_run8_eq : (box17503_9_gram1403_run0.bind (run row17503Orientation.signs 8 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a870a84398a08787a174a187a59184918375a17451a2514251403184a054a853a8)) = box17503_9_gram1403_run8 := by decide +kernel

private def box17503_9_gram1403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1403_run8.bind (run row17503Orientation.signs 8 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a870a84398a08787a174a187a591849183))).map Grid.toRows)
private def box17503_9_gram1403_run16 : Option (Grid 11) := box17503_9_gram1403_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1403_run16_eq : (box17503_9_gram1403_run8.bind (run row17503Orientation.signs 8 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a870a84398a08787a174a187a591849183)) = box17503_9_gram1403_run16 := by decide +kernel

private def box17503_9_gram1403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1403_run16.bind (run row17503Orientation.signs 8 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a8))).map Grid.toRows)
private def box17503_9_gram1403_run24 : Option (Grid 11) := box17503_9_gram1403_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1403_run24_eq : (box17503_9_gram1403_run16.bind (run row17503Orientation.signs 8 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a8)) = box17503_9_gram1403_run24 := by decide +kernel

private def box17503_9_gram1403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1403_run24.bind (run row17503Orientation.signs 8 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a59781))).map Grid.toRows)
private def box17503_9_gram1403_run32 : Option (Grid 11) := box17503_9_gram1403_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1403_run32_eq : (box17503_9_gram1403_run24.bind (run row17503Orientation.signs 8 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a59781)) = box17503_9_gram1403_run32 := by decide +kernel

private def box17503_9_gram1403_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1403_run32.bind (run row17503Orientation.signs 8 0x8094906292319031403184a03240213093a860a843989276427686949184a941))).map Grid.toRows)
private def box17503_9_gram1403_run40 : Option (Grid 11) := box17503_9_gram1403_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1403_run40_eq : (box17503_9_gram1403_run32.bind (run row17503Orientation.signs 8 0x8094906292319031403184a03240213093a860a843989276427686949184a941)) = box17503_9_gram1403_run40 := by decide +kernel

private def box17503_9_gram1403_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1403_run40.bind (run row17503Orientation.signs 8 0x8094906292319031403184a032402130))).map Grid.toRows)
private def box17503_9_gram1403_run48 : Option (Grid 11) := box17503_9_gram1403_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1403_run48_eq : (box17503_9_gram1403_run40.bind (run row17503Orientation.signs 8 0x8094906292319031403184a032402130)) = box17503_9_gram1403_run48 := by decide +kernel

private theorem box17503_9_gram1403_run : box17503_9_gram1399_right.bind (run row17503Orientation.signs 56 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a870a84398a08787a174a187a59184918375a17451a2514251403184a054a853a851a850a84398a28584a140a1a381a081) = box17503_9_gram1403_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a870a84398a08787a174a187a59184918375a17451a2514251403184a054a853a851a850a84398a28584a140a1a381a081 box17503_9_gram1403_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a870a84398a08787a174a187a59184918375a17451a2514251403184a054a853a8 box17503_9_gram1403_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a870a84398a08787a174a187a591849183 box17503_9_gram1403_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a8 box17503_9_gram1403_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a59781 box17503_9_gram1403_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x8094906292319031403184a03240213093a860a843989276427686949184a941 box17503_9_gram1403_run40_eq (box17503_9_gram1403_run48_eq))))))

def box17503_9_gram1403 : Tree 11 := .close 56 0x8094906292319031403184a03240213093a860a843989276427686949184a941403184a06450723054a8439832a597816571a37172517031403184a075a871a870a84398a08787a174a187a59184918375a17451a2514251403184a054a853a851a850a84398a28584a140a1a381a081
private theorem box17503_9_gram1403_checked : box17503_9_gram1403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1399_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1403_run (by decide +kernel)

def box17503_9_gram1399 : Tree 11 := .split 4 0x93819183918484a1 8 10 (-9903862959274) box17503_9_gram1400 box17503_9_gram1403
private theorem box17503_9_gram1399_checked : box17503_9_gram1399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1398_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1399_run box17503_9_gram1399_left_eq box17503_9_gram1399_right_eq box17503_9_gram1400_checked box17503_9_gram1403_checked

private def box17503_9_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1398_right.bind (run row17503Orientation.signs 6 0x938151a4918484a1a371a041))).map Grid.toRows)
private def box17503_9_gram1404_run0 : Option (Grid 11) := box17503_9_gram1404_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1404_run0_eq : (box17503_9_gram1398_right.bind (run row17503Orientation.signs 6 0x938151a4918484a1a371a041)) = box17503_9_gram1404_run0 := by decide +kernel

private theorem box17503_9_gram1404_run : box17503_9_gram1398_right.bind (run row17503Orientation.signs 6 0x938151a4918484a1a371a041) = box17503_9_gram1404_run0 :=
  box17503_9_gram1404_run0_eq

private def box17503_9_gram1404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1404_run0 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1404_left : Option (Grid 11) := box17503_9_gram1404_leftRows.map Grid.ofRows
private theorem box17503_9_gram1404_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1404_run0 0 0 8 10 (-9903862959274) false = box17503_9_gram1404_left := by decide +kernel

private def box17503_9_gram1404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1404_run0 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1404_right : Option (Grid 11) := box17503_9_gram1404_rightRows.map Grid.ofRows
private theorem box17503_9_gram1404_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1404_run0 0 0 8 10 (-9903862959274) true = box17503_9_gram1404_right := by decide +kernel

private def box17503_9_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1404_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a9419183))).map Grid.toRows)
private def box17503_9_gram1405_run0 : Option (Grid 11) := box17503_9_gram1405_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1405_run0_eq : (box17503_9_gram1404_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a9419183)) = box17503_9_gram1405_run0 := by decide +kernel

private def box17503_9_gram1405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1405_run0.bind (run row17503Orientation.signs 2 0x918393a8))).map Grid.toRows)
private def box17503_9_gram1405_run8 : Option (Grid 11) := box17503_9_gram1405_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1405_run8_eq : (box17503_9_gram1405_run0.bind (run row17503Orientation.signs 2 0x918393a8)) = box17503_9_gram1405_run8 := by decide +kernel

private theorem box17503_9_gram1405_run : box17503_9_gram1404_left.bind (run row17503Orientation.signs 10 0x918393a8a941918393a8a941918393a8a9419183) = box17503_9_gram1405_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x918393a8a941918393a8a941918393a8a9419183 box17503_9_gram1405_run0_eq (box17503_9_gram1405_run8_eq)

private def box17503_9_gram1405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1405_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1405_left : Option (Grid 11) := box17503_9_gram1405_leftRows.map Grid.ofRows
private theorem box17503_9_gram1405_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1405_run8 0 0 1 8 (161932018082701) false = box17503_9_gram1405_left := by decide +kernel

private def box17503_9_gram1405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1405_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1405_right : Option (Grid 11) := box17503_9_gram1405_rightRows.map Grid.ofRows
private theorem box17503_9_gram1405_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1405_run8 0 0 1 8 (161932018082701) true = box17503_9_gram1405_right := by decide +kernel

private def box17503_9_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1405_left.bind (run row17503Orientation.signs 8 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941403184a082a093a870a89184918387a1938143814081a251a94184a053a851a8918487a384a1a981a381a08140818031))).map Grid.toRows)
private def box17503_9_gram1406_run0 : Option (Grid 11) := box17503_9_gram1406_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1406_run0_eq : (box17503_9_gram1405_left.bind (run row17503Orientation.signs 8 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941403184a082a093a870a89184918387a1938143814081a251a94184a053a851a8918487a384a1a981a381a08140818031)) = box17503_9_gram1406_run0 := by decide +kernel

private def box17503_9_gram1406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1406_run0.bind (run row17503Orientation.signs 8 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941403184a082a093a870a89184918387a1938143814081a251a94184a053a851a8))).map Grid.toRows)
private def box17503_9_gram1406_run8 : Option (Grid 11) := box17503_9_gram1406_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1406_run8_eq : (box17503_9_gram1406_run0.bind (run row17503Orientation.signs 8 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941403184a082a093a870a89184918387a1938143814081a251a94184a053a851a8)) = box17503_9_gram1406_run8 := by decide +kernel

private def box17503_9_gram1406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1406_run8.bind (run row17503Orientation.signs 8 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941403184a082a093a870a89184918387a1))).map Grid.toRows)
private def box17503_9_gram1406_run16 : Option (Grid 11) := box17503_9_gram1406_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1406_run16_eq : (box17503_9_gram1406_run8.bind (run row17503Orientation.signs 8 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941403184a082a093a870a89184918387a1)) = box17503_9_gram1406_run16 := by decide +kernel

private def box17503_9_gram1406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1406_run16.bind (run row17503Orientation.signs 8 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941))).map Grid.toRows)
private def box17503_9_gram1406_run24 : Option (Grid 11) := box17503_9_gram1406_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1406_run24_eq : (box17503_9_gram1406_run16.bind (run row17503Orientation.signs 8 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941)) = box17503_9_gram1406_run24 := by decide +kernel

private def box17503_9_gram1406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1406_run24.bind (run row17503Orientation.signs 8 0x40989076607297819031403184a072969183978143819231403184a032a02130))).map Grid.toRows)
private def box17503_9_gram1406_run32 : Option (Grid 11) := box17503_9_gram1406_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1406_run32_eq : (box17503_9_gram1406_run24.bind (run row17503Orientation.signs 8 0x40989076607297819031403184a072969183978143819231403184a032a02130)) = box17503_9_gram1406_run32 := by decide +kernel

private def box17503_9_gram1406_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1406_run32.bind (run row17503Orientation.signs 8 0x40989076607297819031403184a07296))).map Grid.toRows)
private def box17503_9_gram1406_run40 : Option (Grid 11) := box17503_9_gram1406_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1406_run40_eq : (box17503_9_gram1406_run32.bind (run row17503Orientation.signs 8 0x40989076607297819031403184a07296)) = box17503_9_gram1406_run40 := by decide +kernel

private theorem box17503_9_gram1406_run : box17503_9_gram1405_left.bind (run row17503Orientation.signs 48 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941403184a082a093a870a89184918387a1938143814081a251a94184a053a851a8918487a384a1a981a381a08140818031) = box17503_9_gram1406_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941403184a082a093a870a89184918387a1938143814081a251a94184a053a851a8918487a384a1a981a381a08140818031 box17503_9_gram1406_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941403184a082a093a870a89184918387a1938143814081a251a94184a053a851a8 box17503_9_gram1406_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941403184a082a093a870a89184918387a1 box17503_9_gram1406_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941 box17503_9_gram1406_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x40989076607297819031403184a072969183978143819231403184a032a02130 box17503_9_gram1406_run32_eq (box17503_9_gram1406_run40_eq)))))

def box17503_9_gram1406 : Tree 11 := .close 48 0x40989076607297819031403184a072969183978143819231403184a032a0213093a8a285328591849183a9814381a941403184a082a093a870a89184918387a1938143814081a251a94184a053a851a8918487a384a1a981a381a08140818031
private theorem box17503_9_gram1406_checked : box17503_9_gram1406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1405_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1406_run (by decide +kernel)

private def box17503_9_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1405_right.bind (run row17503Orientation.signs 8 0x918393a8a9419081a25151a8918487a3918384a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1407_run0 : Option (Grid 11) := box17503_9_gram1407_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1407_run0_eq : (box17503_9_gram1405_right.bind (run row17503Orientation.signs 8 0x918393a8a9419081a25151a8918487a3918384a1a3814381a0818031)) = box17503_9_gram1407_run0 := by decide +kernel

private def box17503_9_gram1407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1407_run0.bind (run row17503Orientation.signs 6 0x918393a8a9419081a25151a8))).map Grid.toRows)
private def box17503_9_gram1407_run8 : Option (Grid 11) := box17503_9_gram1407_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1407_run8_eq : (box17503_9_gram1407_run0.bind (run row17503Orientation.signs 6 0x918393a8a9419081a25151a8)) = box17503_9_gram1407_run8 := by decide +kernel

private theorem box17503_9_gram1407_run : box17503_9_gram1405_right.bind (run row17503Orientation.signs 14 0x918393a8a9419081a25151a8918487a3918384a1a3814381a0818031) = box17503_9_gram1407_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x918393a8a9419081a25151a8918487a3918384a1a3814381a0818031 box17503_9_gram1407_run0_eq (box17503_9_gram1407_run8_eq)

private def box17503_9_gram1407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1407_run8 0 0 1 10 (141932628100995) false).map Grid.toRows)
private def box17503_9_gram1407_left : Option (Grid 11) := box17503_9_gram1407_leftRows.map Grid.ofRows
private theorem box17503_9_gram1407_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1407_run8 0 0 1 10 (141932628100995) false = box17503_9_gram1407_left := by decide +kernel

private def box17503_9_gram1407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1407_run8 0 0 1 10 (141932628100995) true).map Grid.toRows)
private def box17503_9_gram1407_right : Option (Grid 11) := box17503_9_gram1407_rightRows.map Grid.ofRows
private theorem box17503_9_gram1407_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1407_run8 0 0 1 10 (141932628100995) true = box17503_9_gram1407_right := by decide +kernel

private def box17503_9_gram1408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1407_left.bind (run row17503Orientation.signs 8 0x431040989076607297a872969285954354a1a981a941403182a097a853a851a870a84398918487a184a1a081a251a941))).map Grid.toRows)
private def box17503_9_gram1408_run0 : Option (Grid 11) := box17503_9_gram1408_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1408_run0_eq : (box17503_9_gram1407_left.bind (run row17503Orientation.signs 8 0x431040989076607297a872969285954354a1a981a941403182a097a853a851a870a84398918487a184a1a081a251a941)) = box17503_9_gram1408_run0 := by decide +kernel

private def box17503_9_gram1408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1408_run0.bind (run row17503Orientation.signs 8 0x431040989076607297a872969285954354a1a981a941403182a097a853a851a8))).map Grid.toRows)
private def box17503_9_gram1408_run8 : Option (Grid 11) := box17503_9_gram1408_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1408_run8_eq : (box17503_9_gram1408_run0.bind (run row17503Orientation.signs 8 0x431040989076607297a872969285954354a1a981a941403182a097a853a851a8)) = box17503_9_gram1408_run8 := by decide +kernel

private def box17503_9_gram1408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1408_run8.bind (run row17503Orientation.signs 8 0x431040989076607297a8729692859543))).map Grid.toRows)
private def box17503_9_gram1408_run16 : Option (Grid 11) := box17503_9_gram1408_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1408_run16_eq : (box17503_9_gram1408_run8.bind (run row17503Orientation.signs 8 0x431040989076607297a8729692859543)) = box17503_9_gram1408_run16 := by decide +kernel

private theorem box17503_9_gram1408_run : box17503_9_gram1407_left.bind (run row17503Orientation.signs 24 0x431040989076607297a872969285954354a1a981a941403182a097a853a851a870a84398918487a184a1a081a251a941) = box17503_9_gram1408_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x431040989076607297a872969285954354a1a981a941403182a097a853a851a870a84398918487a184a1a081a251a941 box17503_9_gram1408_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x431040989076607297a872969285954354a1a981a941403182a097a853a851a8 box17503_9_gram1408_run8_eq (box17503_9_gram1408_run16_eq))

def box17503_9_gram1408 : Tree 11 := .close 24 0x431040989076607297a872969285954354a1a981a941403182a097a853a851a870a84398918487a184a1a081a251a941
private theorem box17503_9_gram1408_checked : box17503_9_gram1408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1407_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1408_run (by decide +kernel)

private def box17503_9_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1407_right.bind (run row17503Orientation.signs 8 0x43104098906292a8a2856072a94182a07296a2859285954354a182a097a853a851a870a84398918487a384a140a1a381a941a041))).map Grid.toRows)
private def box17503_9_gram1409_run0 : Option (Grid 11) := box17503_9_gram1409_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1409_run0_eq : (box17503_9_gram1407_right.bind (run row17503Orientation.signs 8 0x43104098906292a8a2856072a94182a07296a2859285954354a182a097a853a851a870a84398918487a384a140a1a381a941a041)) = box17503_9_gram1409_run0 := by decide +kernel

private def box17503_9_gram1409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1409_run0.bind (run row17503Orientation.signs 8 0x43104098906292a8a2856072a94182a07296a2859285954354a182a097a853a851a870a8))).map Grid.toRows)
private def box17503_9_gram1409_run8 : Option (Grid 11) := box17503_9_gram1409_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1409_run8_eq : (box17503_9_gram1409_run0.bind (run row17503Orientation.signs 8 0x43104098906292a8a2856072a94182a07296a2859285954354a182a097a853a851a870a8)) = box17503_9_gram1409_run8 := by decide +kernel

private def box17503_9_gram1409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1409_run8.bind (run row17503Orientation.signs 8 0x43104098906292a8a2856072a94182a07296a285))).map Grid.toRows)
private def box17503_9_gram1409_run16 : Option (Grid 11) := box17503_9_gram1409_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1409_run16_eq : (box17503_9_gram1409_run8.bind (run row17503Orientation.signs 8 0x43104098906292a8a2856072a94182a07296a285)) = box17503_9_gram1409_run16 := by decide +kernel

private def box17503_9_gram1409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1409_run16.bind (run row17503Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box17503_9_gram1409_run24 : Option (Grid 11) := box17503_9_gram1409_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1409_run24_eq : (box17503_9_gram1409_run16.bind (run row17503Orientation.signs 2 0x43104098)) = box17503_9_gram1409_run24 := by decide +kernel

private theorem box17503_9_gram1409_run : box17503_9_gram1407_right.bind (run row17503Orientation.signs 26 0x43104098906292a8a2856072a94182a07296a2859285954354a182a097a853a851a870a84398918487a384a140a1a381a941a041) = box17503_9_gram1409_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x43104098906292a8a2856072a94182a07296a2859285954354a182a097a853a851a870a84398918487a384a140a1a381a941a041 box17503_9_gram1409_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x43104098906292a8a2856072a94182a07296a2859285954354a182a097a853a851a870a8 box17503_9_gram1409_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x43104098906292a8a2856072a94182a07296a285 box17503_9_gram1409_run16_eq (box17503_9_gram1409_run24_eq)))

def box17503_9_gram1409 : Tree 11 := .close 26 0x43104098906292a8a2856072a94182a07296a2859285954354a182a097a853a851a870a84398918487a384a140a1a381a941a041
private theorem box17503_9_gram1409_checked : box17503_9_gram1409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1407_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1409_run (by decide +kernel)

def box17503_9_gram1407 : Tree 11 := .split 14 0x918393a8a9419081a25151a8918487a3918384a1a3814381a0818031 1 10 (141932628100995) box17503_9_gram1408 box17503_9_gram1409
private theorem box17503_9_gram1407_checked : box17503_9_gram1407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1405_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1407_run box17503_9_gram1407_left_eq box17503_9_gram1407_right_eq box17503_9_gram1408_checked box17503_9_gram1409_checked

def box17503_9_gram1405 : Tree 11 := .split 10 0x918393a8a941918393a8a941918393a8a9419183 1 8 (161932018082701) box17503_9_gram1406 box17503_9_gram1407
private theorem box17503_9_gram1405_checked : box17503_9_gram1405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1404_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1405_run box17503_9_gram1405_left_eq box17503_9_gram1405_right_eq box17503_9_gram1406_checked box17503_9_gram1407_checked

private def box17503_9_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1404_right.bind (run row17503Orientation.signs 8 0x9184918354a175a853a851a887a384a1a381))).map Grid.toRows)
private def box17503_9_gram1410_run0 : Option (Grid 11) := box17503_9_gram1410_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1410_run0_eq : (box17503_9_gram1404_right.bind (run row17503Orientation.signs 8 0x9184918354a175a853a851a887a384a1a381)) = box17503_9_gram1410_run0 := by decide +kernel

private def box17503_9_gram1410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1410_run0.bind (run row17503Orientation.signs 1 0x9184))).map Grid.toRows)
private def box17503_9_gram1410_run8 : Option (Grid 11) := box17503_9_gram1410_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1410_run8_eq : (box17503_9_gram1410_run0.bind (run row17503Orientation.signs 1 0x9184)) = box17503_9_gram1410_run8 := by decide +kernel

private theorem box17503_9_gram1410_run : box17503_9_gram1404_right.bind (run row17503Orientation.signs 9 0x9184918354a175a853a851a887a384a1a381) = box17503_9_gram1410_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9184918354a175a853a851a887a384a1a381 box17503_9_gram1410_run0_eq (box17503_9_gram1410_run8_eq)

private def box17503_9_gram1410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1410_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1410_left : Option (Grid 11) := box17503_9_gram1410_leftRows.map Grid.ofRows
private theorem box17503_9_gram1410_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1410_run8 0 0 1 8 (161932018082701) false = box17503_9_gram1410_left := by decide +kernel

private def box17503_9_gram1410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1410_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1410_right : Option (Grid 11) := box17503_9_gram1410_rightRows.map Grid.ofRows
private theorem box17503_9_gram1410_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1410_run8 0 0 1 8 (161932018082701) true = box17503_9_gram1410_right := by decide +kernel

private def box17503_9_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1410_left.bind (run row17503Orientation.signs 8 0x43104398409890766054978387a140816571903184a054a075a893a870a850a887a3a981a381a0814081a9418031))).map Grid.toRows)
private def box17503_9_gram1411_run0 : Option (Grid 11) := box17503_9_gram1411_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1411_run0_eq : (box17503_9_gram1410_left.bind (run row17503Orientation.signs 8 0x43104398409890766054978387a140816571903184a054a075a893a870a850a887a3a981a381a0814081a9418031)) = box17503_9_gram1411_run0 := by decide +kernel

private def box17503_9_gram1411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1411_run0.bind (run row17503Orientation.signs 8 0x43104398409890766054978387a140816571903184a054a075a893a870a8))).map Grid.toRows)
private def box17503_9_gram1411_run8 : Option (Grid 11) := box17503_9_gram1411_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1411_run8_eq : (box17503_9_gram1411_run0.bind (run row17503Orientation.signs 8 0x43104398409890766054978387a140816571903184a054a075a893a870a8)) = box17503_9_gram1411_run8 := by decide +kernel

private def box17503_9_gram1411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1411_run8.bind (run row17503Orientation.signs 7 0x43104398409890766054978387a1))).map Grid.toRows)
private def box17503_9_gram1411_run16 : Option (Grid 11) := box17503_9_gram1411_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1411_run16_eq : (box17503_9_gram1411_run8.bind (run row17503Orientation.signs 7 0x43104398409890766054978387a1)) = box17503_9_gram1411_run16 := by decide +kernel

private theorem box17503_9_gram1411_run : box17503_9_gram1410_left.bind (run row17503Orientation.signs 23 0x43104398409890766054978387a140816571903184a054a075a893a870a850a887a3a981a381a0814081a9418031) = box17503_9_gram1411_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x43104398409890766054978387a140816571903184a054a075a893a870a850a887a3a981a381a0814081a9418031 box17503_9_gram1411_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x43104398409890766054978387a140816571903184a054a075a893a870a8 box17503_9_gram1411_run8_eq (box17503_9_gram1411_run16_eq))

def box17503_9_gram1411 : Tree 11 := .close 23 0x43104398409890766054978387a140816571903184a054a075a893a870a850a887a3a981a381a0814081a9418031
private theorem box17503_9_gram1411_checked : box17503_9_gram1411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1410_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1411_run (by decide +kernel)

private def box17503_9_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1410_right.bind (run row17503Orientation.signs 8 0x8094906292314031324060a84398429686949184325442519231403184a06450213093a850a8439891843254918384a1a3814381a081408165714251a94190318031))).map Grid.toRows)
private def box17503_9_gram1412_run0 : Option (Grid 11) := box17503_9_gram1412_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1412_run0_eq : (box17503_9_gram1410_right.bind (run row17503Orientation.signs 8 0x8094906292314031324060a84398429686949184325442519231403184a06450213093a850a8439891843254918384a1a3814381a081408165714251a94190318031)) = box17503_9_gram1412_run0 := by decide +kernel

private def box17503_9_gram1412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1412_run0.bind (run row17503Orientation.signs 8 0x8094906292314031324060a84398429686949184325442519231403184a06450213093a850a8439891843254918384a1a381))).map Grid.toRows)
private def box17503_9_gram1412_run8 : Option (Grid 11) := box17503_9_gram1412_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1412_run8_eq : (box17503_9_gram1412_run0.bind (run row17503Orientation.signs 8 0x8094906292314031324060a84398429686949184325442519231403184a06450213093a850a8439891843254918384a1a381)) = box17503_9_gram1412_run8 := by decide +kernel

private def box17503_9_gram1412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1412_run8.bind (run row17503Orientation.signs 8 0x8094906292314031324060a84398429686949184325442519231403184a064502130))).map Grid.toRows)
private def box17503_9_gram1412_run16 : Option (Grid 11) := box17503_9_gram1412_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1412_run16_eq : (box17503_9_gram1412_run8.bind (run row17503Orientation.signs 8 0x8094906292314031324060a84398429686949184325442519231403184a064502130)) = box17503_9_gram1412_run16 := by decide +kernel

private def box17503_9_gram1412_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1412_run16.bind (run row17503Orientation.signs 8 0x8094906292314031324060a8439842968694))).map Grid.toRows)
private def box17503_9_gram1412_run24 : Option (Grid 11) := box17503_9_gram1412_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1412_run24_eq : (box17503_9_gram1412_run16.bind (run row17503Orientation.signs 8 0x8094906292314031324060a8439842968694)) = box17503_9_gram1412_run24 := by decide +kernel

private def box17503_9_gram1412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1412_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram1412_run32 : Option (Grid 11) := box17503_9_gram1412_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1412_run32_eq : (box17503_9_gram1412_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram1412_run32 := by decide +kernel

private theorem box17503_9_gram1412_run : box17503_9_gram1410_right.bind (run row17503Orientation.signs 33 0x8094906292314031324060a84398429686949184325442519231403184a06450213093a850a8439891843254918384a1a3814381a081408165714251a94190318031) = box17503_9_gram1412_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8094906292314031324060a84398429686949184325442519231403184a06450213093a850a8439891843254918384a1a3814381a081408165714251a94190318031 box17503_9_gram1412_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8094906292314031324060a84398429686949184325442519231403184a06450213093a850a8439891843254918384a1a381 box17503_9_gram1412_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8094906292314031324060a84398429686949184325442519231403184a064502130 box17503_9_gram1412_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8094906292314031324060a8439842968694 box17503_9_gram1412_run24_eq (box17503_9_gram1412_run32_eq))))

def box17503_9_gram1412 : Tree 11 := .close 33 0x8094906292314031324060a84398429686949184325442519231403184a06450213093a850a8439891843254918384a1a3814381a081408165714251a94190318031
private theorem box17503_9_gram1412_checked : box17503_9_gram1412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1410_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1412_run (by decide +kernel)

def box17503_9_gram1410 : Tree 11 := .split 9 0x9184918354a175a853a851a887a384a1a381 1 8 (161932018082701) box17503_9_gram1411 box17503_9_gram1412
private theorem box17503_9_gram1410_checked : box17503_9_gram1410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1404_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1410_run box17503_9_gram1410_left_eq box17503_9_gram1410_right_eq box17503_9_gram1411_checked box17503_9_gram1412_checked

def box17503_9_gram1404 : Tree 11 := .split 6 0x938151a4918484a1a371a041 8 10 (-9903862959274) box17503_9_gram1405 box17503_9_gram1410
private theorem box17503_9_gram1404_checked : box17503_9_gram1404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1398_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1404_run box17503_9_gram1404_left_eq box17503_9_gram1404_right_eq box17503_9_gram1405_checked box17503_9_gram1410_checked

def box17503_9_gram1398 : Tree 11 := .split 2 0x43818031 1 10 (135645544046627) box17503_9_gram1399 box17503_9_gram1404
theorem box17503_9_gram1398_checked : box17503_9_gram1398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1397_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1398_run box17503_9_gram1398_left_eq box17503_9_gram1398_right_eq box17503_9_gram1399_checked box17503_9_gram1404_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
