module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram870_right.bind (run row17503Orientation.signs 5 0x91a440a1a371a041a031))).map Grid.toRows)
private def box17503_14_gram908_run0 : Option (Grid 11) := box17503_14_gram908_run0Rows.map Grid.ofRows
private theorem box17503_14_gram908_run0_eq : (box17503_14_gram870_right.bind (run row17503Orientation.signs 5 0x91a440a1a371a041a031)) = box17503_14_gram908_run0 := by decide +kernel

private theorem box17503_14_gram908_run : box17503_14_gram870_right.bind (run row17503Orientation.signs 5 0x91a440a1a371a041a031) = box17503_14_gram908_run0 :=
  box17503_14_gram908_run0_eq

private def box17503_14_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram908_run0 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram908_left : Option (Grid 11) := box17503_14_gram908_leftRows.map Grid.ofRows
private theorem box17503_14_gram908_left_eq : splitChild? row17503Orientation.signs box17503_14_gram908_run0 0 0 8 10 (-126695877778564) false = box17503_14_gram908_left := by decide +kernel

private def box17503_14_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram908_run0 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram908_right : Option (Grid 11) := box17503_14_gram908_rightRows.map Grid.ofRows
private theorem box17503_14_gram908_right_eq : splitChild? row17503Orientation.signs box17503_14_gram908_run0 0 0 8 10 (-126695877778564) true = box17503_14_gram908_right := by decide +kernel

private def box17503_14_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram908_left.bind (run row17503Orientation.signs 8 0x91a4a9809081904193a853a891a882a5a28591a487a184a1a981408184a0))).map Grid.toRows)
private def box17503_14_gram909_run0 : Option (Grid 11) := box17503_14_gram909_run0Rows.map Grid.ofRows
private theorem box17503_14_gram909_run0_eq : (box17503_14_gram908_left.bind (run row17503Orientation.signs 8 0x91a4a9809081904193a853a891a882a5a28591a487a184a1a981408184a0)) = box17503_14_gram909_run0 := by decide +kernel

private def box17503_14_gram909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram909_run0.bind (run row17503Orientation.signs 7 0x91a4a9809081904193a853a891a8))).map Grid.toRows)
private def box17503_14_gram909_run8 : Option (Grid 11) := box17503_14_gram909_run8Rows.map Grid.ofRows
private theorem box17503_14_gram909_run8_eq : (box17503_14_gram909_run0.bind (run row17503Orientation.signs 7 0x91a4a9809081904193a853a891a8)) = box17503_14_gram909_run8 := by decide +kernel

private theorem box17503_14_gram909_run : box17503_14_gram908_left.bind (run row17503Orientation.signs 15 0x91a4a9809081904193a853a891a882a5a28591a487a184a1a981408184a0) = box17503_14_gram909_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91a4a9809081904193a853a891a882a5a28591a487a184a1a981408184a0 box17503_14_gram909_run0_eq (box17503_14_gram909_run8_eq)

private def box17503_14_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram909_run8 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram909_left : Option (Grid 11) := box17503_14_gram909_leftRows.map Grid.ofRows
private theorem box17503_14_gram909_left_eq : splitChild? row17503Orientation.signs box17503_14_gram909_run8 0 0 1 8 (80881412316146) false = box17503_14_gram909_left := by decide +kernel

private def box17503_14_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram909_run8 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram909_right : Option (Grid 11) := box17503_14_gram909_rightRows.map Grid.ofRows
private theorem box17503_14_gram909_right_eq : splitChild? row17503Orientation.signs box17503_14_gram909_run8 0 0 1 8 (80881412316146) true = box17503_14_gram909_right := by decide +kernel

private def box17503_14_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram909_left.bind (run row17503Orientation.signs 8 0x8671619440818490a980218084a1978190818031))).map Grid.toRows)
private def box17503_14_gram910_run0 : Option (Grid 11) := box17503_14_gram910_run0Rows.map Grid.ofRows
private theorem box17503_14_gram910_run0_eq : (box17503_14_gram909_left.bind (run row17503Orientation.signs 8 0x8671619440818490a980218084a1978190818031)) = box17503_14_gram910_run0 := by decide +kernel

private def box17503_14_gram910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram910_run0.bind (run row17503Orientation.signs 2 0x86716194))).map Grid.toRows)
private def box17503_14_gram910_run8 : Option (Grid 11) := box17503_14_gram910_run8Rows.map Grid.ofRows
private theorem box17503_14_gram910_run8_eq : (box17503_14_gram910_run0.bind (run row17503Orientation.signs 2 0x86716194)) = box17503_14_gram910_run8 := by decide +kernel

private theorem box17503_14_gram910_run : box17503_14_gram909_left.bind (run row17503Orientation.signs 10 0x8671619440818490a980218084a1978190818031) = box17503_14_gram910_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x8671619440818490a980218084a1978190818031 box17503_14_gram910_run0_eq (box17503_14_gram910_run8_eq)

private def box17503_14_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram910_run8 0 0 1 10 (188337404563329) false).map Grid.toRows)
private def box17503_14_gram910_left : Option (Grid 11) := box17503_14_gram910_leftRows.map Grid.ofRows
private theorem box17503_14_gram910_left_eq : splitChild? row17503Orientation.signs box17503_14_gram910_run8 0 0 1 10 (188337404563329) false = box17503_14_gram910_left := by decide +kernel

private def box17503_14_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram910_run8 0 0 1 10 (188337404563329) true).map Grid.toRows)
private def box17503_14_gram910_right : Option (Grid 11) := box17503_14_gram910_rightRows.map Grid.ofRows
private theorem box17503_14_gram910_right_eq : splitChild? row17503Orientation.signs box17503_14_gram910_run8 0 0 1 10 (188337404563329) true = box17503_14_gram910_right := by decide +kernel

private def box17503_14_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram910_left.bind (run row17503Orientation.signs 8 0xa42121808240842021984296a28564829281428021808240429642814081648084a192714210))).map Grid.toRows)
private def box17503_14_gram911_run0 : Option (Grid 11) := box17503_14_gram911_run0Rows.map Grid.ofRows
private theorem box17503_14_gram911_run0_eq : (box17503_14_gram910_left.bind (run row17503Orientation.signs 8 0xa42121808240842021984296a28564829281428021808240429642814081648084a192714210)) = box17503_14_gram911_run0 := by decide +kernel

private def box17503_14_gram911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram911_run0.bind (run row17503Orientation.signs 8 0xa42121808240842021984296a2856482928142802180))).map Grid.toRows)
private def box17503_14_gram911_run8 : Option (Grid 11) := box17503_14_gram911_run8Rows.map Grid.ofRows
private theorem box17503_14_gram911_run8_eq : (box17503_14_gram911_run0.bind (run row17503Orientation.signs 8 0xa42121808240842021984296a2856482928142802180)) = box17503_14_gram911_run8 := by decide +kernel

private def box17503_14_gram911_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram911_run8.bind (run row17503Orientation.signs 3 0xa42121808240))).map Grid.toRows)
private def box17503_14_gram911_run16 : Option (Grid 11) := box17503_14_gram911_run16Rows.map Grid.ofRows
private theorem box17503_14_gram911_run16_eq : (box17503_14_gram911_run8.bind (run row17503Orientation.signs 3 0xa42121808240)) = box17503_14_gram911_run16 := by decide +kernel

private theorem box17503_14_gram911_run : box17503_14_gram910_left.bind (run row17503Orientation.signs 19 0xa42121808240842021984296a28564829281428021808240429642814081648084a192714210) = box17503_14_gram911_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa42121808240842021984296a28564829281428021808240429642814081648084a192714210 box17503_14_gram911_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa42121808240842021984296a2856482928142802180 box17503_14_gram911_run8_eq (box17503_14_gram911_run16_eq))

def box17503_14_gram911 : Tree 11 := .close 19 0xa42121808240842021984296a28564829281428021808240429642814081648084a192714210
private theorem box17503_14_gram911_checked : box17503_14_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram910_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram911_run (by decide +kernel)

private def box17503_14_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram910_right.bind (run row17503Orientation.signs 8 0xa421218082408420821042962196a28591a461944081927182a0a98064804280618091a886a791a460847183867387a184a142a1a271a041a0314210))).map Grid.toRows)
private def box17503_14_gram912_run0 : Option (Grid 11) := box17503_14_gram912_run0Rows.map Grid.ofRows
private theorem box17503_14_gram912_run0_eq : (box17503_14_gram910_right.bind (run row17503Orientation.signs 8 0xa421218082408420821042962196a28591a461944081927182a0a98064804280618091a886a791a460847183867387a184a142a1a271a041a0314210)) = box17503_14_gram912_run0 := by decide +kernel

private def box17503_14_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram912_run0.bind (run row17503Orientation.signs 8 0xa421218082408420821042962196a28591a461944081927182a0a98064804280618091a886a791a460847183))).map Grid.toRows)
private def box17503_14_gram912_run8 : Option (Grid 11) := box17503_14_gram912_run8Rows.map Grid.ofRows
private theorem box17503_14_gram912_run8_eq : (box17503_14_gram912_run0.bind (run row17503Orientation.signs 8 0xa421218082408420821042962196a28591a461944081927182a0a98064804280618091a886a791a460847183)) = box17503_14_gram912_run8 := by decide +kernel

private def box17503_14_gram912_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram912_run8.bind (run row17503Orientation.signs 8 0xa421218082408420821042962196a28591a461944081927182a0a980))).map Grid.toRows)
private def box17503_14_gram912_run16 : Option (Grid 11) := box17503_14_gram912_run16Rows.map Grid.ofRows
private theorem box17503_14_gram912_run16_eq : (box17503_14_gram912_run8.bind (run row17503Orientation.signs 8 0xa421218082408420821042962196a28591a461944081927182a0a980)) = box17503_14_gram912_run16 := by decide +kernel

private def box17503_14_gram912_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram912_run16.bind (run row17503Orientation.signs 6 0xa42121808240842082104296))).map Grid.toRows)
private def box17503_14_gram912_run24 : Option (Grid 11) := box17503_14_gram912_run24Rows.map Grid.ofRows
private theorem box17503_14_gram912_run24_eq : (box17503_14_gram912_run16.bind (run row17503Orientation.signs 6 0xa42121808240842082104296)) = box17503_14_gram912_run24 := by decide +kernel

private theorem box17503_14_gram912_run : box17503_14_gram910_right.bind (run row17503Orientation.signs 30 0xa421218082408420821042962196a28591a461944081927182a0a98064804280618091a886a791a460847183867387a184a142a1a271a041a0314210) = box17503_14_gram912_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa421218082408420821042962196a28591a461944081927182a0a98064804280618091a886a791a460847183867387a184a142a1a271a041a0314210 box17503_14_gram912_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa421218082408420821042962196a28591a461944081927182a0a98064804280618091a886a791a460847183 box17503_14_gram912_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa421218082408420821042962196a28591a461944081927182a0a980 box17503_14_gram912_run16_eq (box17503_14_gram912_run24_eq)))

def box17503_14_gram912 : Tree 11 := .close 30 0xa421218082408420821042962196a28591a461944081927182a0a98064804280618091a886a791a460847183867387a184a142a1a271a041a0314210
private theorem box17503_14_gram912_checked : box17503_14_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram910_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram912_run (by decide +kernel)

def box17503_14_gram910 : Tree 11 := .split 10 0x8671619440818490a980218084a1978190818031 1 10 (188337404563329) box17503_14_gram911 box17503_14_gram912
private theorem box17503_14_gram910_checked : box17503_14_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram909_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram910_run box17503_14_gram910_left_eq box17503_14_gram910_right_eq box17503_14_gram911_checked box17503_14_gram912_checked

private def box17503_14_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram909_right.bind (run row17503Orientation.signs 8 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a1938143814081a3719271a94142a08490648091a850a8519886a791a495a39783718387a184a1a9819381a081908140818031))).map Grid.toRows)
private def box17503_14_gram913_run0 : Option (Grid 11) := box17503_14_gram913_run0Rows.map Grid.ofRows
private theorem box17503_14_gram913_run0_eq : (box17503_14_gram909_right.bind (run row17503Orientation.signs 8 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a1938143814081a3719271a94142a08490648091a850a8519886a791a495a39783718387a184a1a9819381a081908140818031)) = box17503_14_gram913_run0 := by decide +kernel

private def box17503_14_gram913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram913_run0.bind (run row17503Orientation.signs 8 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a1938143814081a3719271a94142a08490648091a850a8519886a791a495a397837183))).map Grid.toRows)
private def box17503_14_gram913_run8 : Option (Grid 11) := box17503_14_gram913_run8Rows.map Grid.ofRows
private theorem box17503_14_gram913_run8_eq : (box17503_14_gram913_run0.bind (run row17503Orientation.signs 8 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a1938143814081a3719271a94142a08490648091a850a8519886a791a495a397837183)) = box17503_14_gram913_run8 := by decide +kernel

private def box17503_14_gram913_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram913_run8.bind (run row17503Orientation.signs 8 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a1938143814081a3719271a94142a084906480))).map Grid.toRows)
private def box17503_14_gram913_run16 : Option (Grid 11) := box17503_14_gram913_run16Rows.map Grid.ofRows
private theorem box17503_14_gram913_run16_eq : (box17503_14_gram913_run8.bind (run row17503Orientation.signs 8 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a1938143814081a3719271a94142a084906480)) = box17503_14_gram913_run16 := by decide +kernel

private def box17503_14_gram913_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram913_run16.bind (run row17503Orientation.signs 8 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a19381))).map Grid.toRows)
private def box17503_14_gram913_run24 : Option (Grid 11) := box17503_14_gram913_run24Rows.map Grid.ofRows
private theorem box17503_14_gram913_run24_eq : (box17503_14_gram913_run16.bind (run row17503Orientation.signs 8 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a19381)) = box17503_14_gram913_run24 := by decide +kernel

private def box17503_14_gram913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram913_run24.bind (run row17503Orientation.signs 8 0xa24121808240213032a94296a28592a3a253425342a06480))).map Grid.toRows)
private def box17503_14_gram913_run32 : Option (Grid 11) := box17503_14_gram913_run32Rows.map Grid.ofRows
private theorem box17503_14_gram913_run32_eq : (box17503_14_gram913_run24.bind (run row17503Orientation.signs 8 0xa24121808240213032a94296a28592a3a253425342a06480)) = box17503_14_gram913_run32 := by decide +kernel

private def box17503_14_gram913_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram913_run32.bind (run row17503Orientation.signs 4 0xa241218082402130))).map Grid.toRows)
private def box17503_14_gram913_run40 : Option (Grid 11) := box17503_14_gram913_run40Rows.map Grid.ofRows
private theorem box17503_14_gram913_run40_eq : (box17503_14_gram913_run32.bind (run row17503Orientation.signs 4 0xa241218082402130)) = box17503_14_gram913_run40 := by decide +kernel

private theorem box17503_14_gram913_run : box17503_14_gram909_right.bind (run row17503Orientation.signs 44 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a1938143814081a3719271a94142a08490648091a850a8519886a791a495a39783718387a184a1a9819381a081908140818031) = box17503_14_gram913_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a1938143814081a3719271a94142a08490648091a850a8519886a791a495a39783718387a184a1a9819381a081908140818031 box17503_14_gram913_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a1938143814081a3719271a94142a08490648091a850a8519886a791a495a397837183 box17503_14_gram913_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a1938143814081a3719271a94142a084906480 box17503_14_gram913_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a19381 box17503_14_gram913_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa24121808240213032a94296a28592a3a253425342a06480 box17503_14_gram913_run32_eq (box17503_14_gram913_run40_eq)))))

def box17503_14_gram913 : Tree 11 := .close 44 0xa24121808240213032a94296a28592a3a253425342a064808240324053a8429654a3605254a1938143814081a3719271a94142a08490648091a850a8519886a791a495a39783718387a184a1a9819381a081908140818031
private theorem box17503_14_gram913_checked : box17503_14_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram909_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram913_run (by decide +kernel)

def box17503_14_gram909 : Tree 11 := .split 15 0x91a4a9809081904193a853a891a882a5a28591a487a184a1a981408184a0 1 8 (80881412316146) box17503_14_gram910 box17503_14_gram913
private theorem box17503_14_gram909_checked : box17503_14_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram908_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram909_run box17503_14_gram909_left_eq box17503_14_gram909_right_eq box17503_14_gram910_checked box17503_14_gram913_checked

private def box17503_14_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram908_right.bind (run row17503Orientation.signs 3 0x91a4a98153a8))).map Grid.toRows)
private def box17503_14_gram914_run0 : Option (Grid 11) := box17503_14_gram914_run0Rows.map Grid.ofRows
private theorem box17503_14_gram914_run0_eq : (box17503_14_gram908_right.bind (run row17503Orientation.signs 3 0x91a4a98153a8)) = box17503_14_gram914_run0 := by decide +kernel

private theorem box17503_14_gram914_run : box17503_14_gram908_right.bind (run row17503Orientation.signs 3 0x91a4a98153a8) = box17503_14_gram914_run0 :=
  box17503_14_gram914_run0_eq

private def box17503_14_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram914_run0 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram914_left : Option (Grid 11) := box17503_14_gram914_leftRows.map Grid.ofRows
private theorem box17503_14_gram914_left_eq : splitChild? row17503Orientation.signs box17503_14_gram914_run0 0 0 1 8 (80881412316146) false = box17503_14_gram914_left := by decide +kernel

private def box17503_14_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram914_run0 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram914_right : Option (Grid 11) := box17503_14_gram914_rightRows.map Grid.ofRows
private theorem box17503_14_gram914_right_eq : splitChild? row17503Orientation.signs box17503_14_gram914_run0 0 0 1 8 (80881412316146) true = box17503_14_gram914_right := by decide +kernel

private def box17503_14_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram914_left.bind (run row17503Orientation.signs 8 0x91a4a9809081904191a4a98140818031))).map Grid.toRows)
private def box17503_14_gram915_run0 : Option (Grid 11) := box17503_14_gram915_run0Rows.map Grid.ofRows
private theorem box17503_14_gram915_run0_eq : (box17503_14_gram914_left.bind (run row17503Orientation.signs 8 0x91a4a9809081904191a4a98140818031)) = box17503_14_gram915_run0 := by decide +kernel

private theorem box17503_14_gram915_run : box17503_14_gram914_left.bind (run row17503Orientation.signs 8 0x91a4a9809081904191a4a98140818031) = box17503_14_gram915_run0 :=
  box17503_14_gram915_run0_eq

private def box17503_14_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram915_run0 0 0 1 10 (188337404563329) false).map Grid.toRows)
private def box17503_14_gram915_left : Option (Grid 11) := box17503_14_gram915_leftRows.map Grid.ofRows
private theorem box17503_14_gram915_left_eq : splitChild? row17503Orientation.signs box17503_14_gram915_run0 0 0 1 10 (188337404563329) false = box17503_14_gram915_left := by decide +kernel

private def box17503_14_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram915_run0 0 0 1 10 (188337404563329) true).map Grid.toRows)
private def box17503_14_gram915_right : Option (Grid 11) := box17503_14_gram915_rightRows.map Grid.ofRows
private theorem box17503_14_gram915_right_eq : splitChild? row17503Orientation.signs box17503_14_gram915_run0 0 0 1 10 (188337404563329) true = box17503_14_gram915_right := by decide +kernel

private def box17503_14_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram915_left.bind (run row17503Orientation.signs 8 0x92a1408121a0a285908184a082a0a28591a482a0a980605250a8a0819081))).map Grid.toRows)
private def box17503_14_gram916_run0 : Option (Grid 11) := box17503_14_gram916_run0Rows.map Grid.ofRows
private theorem box17503_14_gram916_run0_eq : (box17503_14_gram915_left.bind (run row17503Orientation.signs 8 0x92a1408121a0a285908184a082a0a28591a482a0a980605250a8a0819081)) = box17503_14_gram916_run0 := by decide +kernel

private def box17503_14_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram916_run0.bind (run row17503Orientation.signs 7 0x92a1408121a0a285908184a082a0))).map Grid.toRows)
private def box17503_14_gram916_run8 : Option (Grid 11) := box17503_14_gram916_run8Rows.map Grid.ofRows
private theorem box17503_14_gram916_run8_eq : (box17503_14_gram916_run0.bind (run row17503Orientation.signs 7 0x92a1408121a0a285908184a082a0)) = box17503_14_gram916_run8 := by decide +kernel

private theorem box17503_14_gram916_run : box17503_14_gram915_left.bind (run row17503Orientation.signs 15 0x92a1408121a0a285908184a082a0a28591a482a0a980605250a8a0819081) = box17503_14_gram916_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x92a1408121a0a285908184a082a0a28591a482a0a980605250a8a0819081 box17503_14_gram916_run0_eq (box17503_14_gram916_run8_eq)

private def box17503_14_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram916_run8 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram916_left : Option (Grid 11) := box17503_14_gram916_leftRows.map Grid.ofRows
private theorem box17503_14_gram916_left_eq : splitChild? row17503Orientation.signs box17503_14_gram916_run8 0 0 8 10 (-114367572421611) false = box17503_14_gram916_left := by decide +kernel

private def box17503_14_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram916_run8 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram916_right : Option (Grid 11) := box17503_14_gram916_rightRows.map Grid.ofRows
private theorem box17503_14_gram916_right_eq : splitChild? row17503Orientation.signs box17503_14_gram916_run8 0 0 8 10 (-114367572421611) true = box17503_14_gram916_right := by decide +kernel

private def box17503_14_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram916_left.bind (run row17503Orientation.signs 8 0xa2404296648086a7a28587a192a1408184a0a980))).map Grid.toRows)
private def box17503_14_gram917_run0 : Option (Grid 11) := box17503_14_gram917_run0Rows.map Grid.ofRows
private theorem box17503_14_gram917_run0_eq : (box17503_14_gram916_left.bind (run row17503Orientation.signs 8 0xa2404296648086a7a28587a192a1408184a0a980)) = box17503_14_gram917_run0 := by decide +kernel

private def box17503_14_gram917_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram917_run0.bind (run row17503Orientation.signs 2 0xa2404296))).map Grid.toRows)
private def box17503_14_gram917_run8 : Option (Grid 11) := box17503_14_gram917_run8Rows.map Grid.ofRows
private theorem box17503_14_gram917_run8_eq : (box17503_14_gram917_run0.bind (run row17503Orientation.signs 2 0xa2404296)) = box17503_14_gram917_run8 := by decide +kernel

private theorem box17503_14_gram917_run : box17503_14_gram916_left.bind (run row17503Orientation.signs 10 0xa2404296648086a7a28587a192a1408184a0a980) = box17503_14_gram917_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa2404296648086a7a28587a192a1408184a0a980 box17503_14_gram917_run0_eq (box17503_14_gram917_run8_eq)

def box17503_14_gram917 : Tree 11 := .close 10 0xa2404296648086a7a28587a192a1408184a0a980
private theorem box17503_14_gram917_checked : box17503_14_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram916_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram917_run (by decide +kernel)

private def box17503_14_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram916_right.bind (run row17503Orientation.signs 8 0xa420a21021a94296a28591a4a19491a2408184a082a042a021a06480a92090a886a7a28587a3a381a081408184a082a0))).map Grid.toRows)
private def box17503_14_gram918_run0 : Option (Grid 11) := box17503_14_gram918_run0Rows.map Grid.ofRows
private theorem box17503_14_gram918_run0_eq : (box17503_14_gram916_right.bind (run row17503Orientation.signs 8 0xa420a21021a94296a28591a4a19491a2408184a082a042a021a06480a92090a886a7a28587a3a381a081408184a082a0)) = box17503_14_gram918_run0 := by decide +kernel

private def box17503_14_gram918_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram918_run0.bind (run row17503Orientation.signs 8 0xa420a21021a94296a28591a4a19491a2408184a082a042a021a06480a92090a8))).map Grid.toRows)
private def box17503_14_gram918_run8 : Option (Grid 11) := box17503_14_gram918_run8Rows.map Grid.ofRows
private theorem box17503_14_gram918_run8_eq : (box17503_14_gram918_run0.bind (run row17503Orientation.signs 8 0xa420a21021a94296a28591a4a19491a2408184a082a042a021a06480a92090a8)) = box17503_14_gram918_run8 := by decide +kernel

private def box17503_14_gram918_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram918_run8.bind (run row17503Orientation.signs 8 0xa420a21021a94296a28591a4a19491a2))).map Grid.toRows)
private def box17503_14_gram918_run16 : Option (Grid 11) := box17503_14_gram918_run16Rows.map Grid.ofRows
private theorem box17503_14_gram918_run16_eq : (box17503_14_gram918_run8.bind (run row17503Orientation.signs 8 0xa420a21021a94296a28591a4a19491a2)) = box17503_14_gram918_run16 := by decide +kernel

private theorem box17503_14_gram918_run : box17503_14_gram916_right.bind (run row17503Orientation.signs 24 0xa420a21021a94296a28591a4a19491a2408184a082a042a021a06480a92090a886a7a28587a3a381a081408184a082a0) = box17503_14_gram918_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa420a21021a94296a28591a4a19491a2408184a082a042a021a06480a92090a886a7a28587a3a381a081408184a082a0 box17503_14_gram918_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa420a21021a94296a28591a4a19491a2408184a082a042a021a06480a92090a8 box17503_14_gram918_run8_eq (box17503_14_gram918_run16_eq))

def box17503_14_gram918 : Tree 11 := .close 24 0xa420a21021a94296a28591a4a19491a2408184a082a042a021a06480a92090a886a7a28587a3a381a081408184a082a0
private theorem box17503_14_gram918_checked : box17503_14_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram916_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram918_run (by decide +kernel)

def box17503_14_gram916 : Tree 11 := .split 15 0x92a1408121a0a285908184a082a0a28591a482a0a980605250a8a0819081 8 10 (-114367572421611) box17503_14_gram917 box17503_14_gram918
private theorem box17503_14_gram916_checked : box17503_14_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram915_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram916_run box17503_14_gram916_left_eq box17503_14_gram916_right_eq box17503_14_gram917_checked box17503_14_gram918_checked

private def box17503_14_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram915_right.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253648082403240431042964081927184a042a032a021a0648053a8a28591a471a36052978193814381408184a082a0a980a31050a886a791a487a184a19081a271a041a031))).map Grid.toRows)
private def box17503_14_gram919_run0 : Option (Grid 11) := box17503_14_gram919_run0Rows.map Grid.ofRows
private theorem box17503_14_gram919_run0_eq : (box17503_14_gram915_right.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253648082403240431042964081927184a042a032a021a0648053a8a28591a471a36052978193814381408184a082a0a980a31050a886a791a487a184a19081a271a041a031)) = box17503_14_gram919_run0 := by decide +kernel

private def box17503_14_gram919_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram919_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253648082403240431042964081927184a042a032a021a0648053a8a28591a471a36052978193814381408184a082a0a980a31050a8))).map Grid.toRows)
private def box17503_14_gram919_run8 : Option (Grid 11) := box17503_14_gram919_run8Rows.map Grid.ofRows
private theorem box17503_14_gram919_run8_eq : (box17503_14_gram919_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253648082403240431042964081927184a042a032a021a0648053a8a28591a471a36052978193814381408184a082a0a980a31050a8)) = box17503_14_gram919_run8 := by decide +kernel

private def box17503_14_gram919_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram919_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253648082403240431042964081927184a042a032a021a0648053a8a28591a471a360529781))).map Grid.toRows)
private def box17503_14_gram919_run16 : Option (Grid 11) := box17503_14_gram919_run16Rows.map Grid.ofRows
private theorem box17503_14_gram919_run16_eq : (box17503_14_gram919_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253648082403240431042964081927184a042a032a021a0648053a8a28591a471a360529781)) = box17503_14_gram919_run16 := by decide +kernel

private def box17503_14_gram919_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram919_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253648082403240431042964081927184a042a032a0))).map Grid.toRows)
private def box17503_14_gram919_run24 : Option (Grid 11) := box17503_14_gram919_run24Rows.map Grid.ofRows
private theorem box17503_14_gram919_run24_eq : (box17503_14_gram919_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a253648082403240431042964081927184a042a032a0)) = box17503_14_gram919_run24 := by decide +kernel

private def box17503_14_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram919_run24.bind (run row17503Orientation.signs 7 0xa2404296a28592a3a25364808240))).map Grid.toRows)
private def box17503_14_gram919_run32 : Option (Grid 11) := box17503_14_gram919_run32Rows.map Grid.ofRows
private theorem box17503_14_gram919_run32_eq : (box17503_14_gram919_run24.bind (run row17503Orientation.signs 7 0xa2404296a28592a3a25364808240)) = box17503_14_gram919_run32 := by decide +kernel

private theorem box17503_14_gram919_run : box17503_14_gram915_right.bind (run row17503Orientation.signs 39 0xa2404296a28592a3a253648082403240431042964081927184a042a032a021a0648053a8a28591a471a36052978193814381408184a082a0a980a31050a886a791a487a184a19081a271a041a031) = box17503_14_gram919_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa2404296a28592a3a253648082403240431042964081927184a042a032a021a0648053a8a28591a471a36052978193814381408184a082a0a980a31050a886a791a487a184a19081a271a041a031 box17503_14_gram919_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa2404296a28592a3a253648082403240431042964081927184a042a032a021a0648053a8a28591a471a36052978193814381408184a082a0a980a31050a8 box17503_14_gram919_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa2404296a28592a3a253648082403240431042964081927184a042a032a021a0648053a8a28591a471a360529781 box17503_14_gram919_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa2404296a28592a3a253648082403240431042964081927184a042a032a0 box17503_14_gram919_run24_eq (box17503_14_gram919_run32_eq))))

def box17503_14_gram919 : Tree 11 := .close 39 0xa2404296a28592a3a253648082403240431042964081927184a042a032a021a0648053a8a28591a471a36052978193814381408184a082a0a980a31050a886a791a487a184a19081a271a041a031
private theorem box17503_14_gram919_checked : box17503_14_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram915_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram919_run (by decide +kernel)

def box17503_14_gram915 : Tree 11 := .split 8 0x91a4a9809081904191a4a98140818031 1 10 (188337404563329) box17503_14_gram916 box17503_14_gram919
private theorem box17503_14_gram915_checked : box17503_14_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram914_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram915_run box17503_14_gram915_left_eq box17503_14_gram915_right_eq box17503_14_gram916_checked box17503_14_gram919_checked

private def box17503_14_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram914_right.bind (run row17503Orientation.signs 8 0x6052904191a850a891a47183508387a1a9818031))).map Grid.toRows)
private def box17503_14_gram920_run0 : Option (Grid 11) := box17503_14_gram920_run0Rows.map Grid.ofRows
private theorem box17503_14_gram920_run0_eq : (box17503_14_gram914_right.bind (run row17503Orientation.signs 8 0x6052904191a850a891a47183508387a1a9818031)) = box17503_14_gram920_run0 := by decide +kernel

private def box17503_14_gram920_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram920_run0.bind (run row17503Orientation.signs 2 0x60529041))).map Grid.toRows)
private def box17503_14_gram920_run8 : Option (Grid 11) := box17503_14_gram920_run8Rows.map Grid.ofRows
private theorem box17503_14_gram920_run8_eq : (box17503_14_gram920_run0.bind (run row17503Orientation.signs 2 0x60529041)) = box17503_14_gram920_run8 := by decide +kernel

private theorem box17503_14_gram920_run : box17503_14_gram914_right.bind (run row17503Orientation.signs 10 0x6052904191a850a891a47183508387a1a9818031) = box17503_14_gram920_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x6052904191a850a891a47183508387a1a9818031 box17503_14_gram920_run0_eq (box17503_14_gram920_run8_eq)

private def box17503_14_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram920_run8 0 0 1 10 (188337404563329) false).map Grid.toRows)
private def box17503_14_gram920_left : Option (Grid 11) := box17503_14_gram920_leftRows.map Grid.ofRows
private theorem box17503_14_gram920_left_eq : splitChild? row17503Orientation.signs box17503_14_gram920_run8 0 0 1 10 (188337404563329) false = box17503_14_gram920_left := by decide +kernel

private def box17503_14_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram920_run8 0 0 1 10 (188337404563329) true).map Grid.toRows)
private def box17503_14_gram920_right : Option (Grid 11) := box17503_14_gram920_rightRows.map Grid.ofRows
private theorem box17503_14_gram920_right_eq : splitChild? row17503Orientation.signs box17503_14_gram920_run8 0 0 1 10 (188337404563329) true = box17503_14_gram920_right := by decide +kernel

private def box17503_14_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram920_left.bind (run row17503Orientation.signs 8 0x908191a48490a98054a1908151a4a031))).map Grid.toRows)
private def box17503_14_gram921_run0 : Option (Grid 11) := box17503_14_gram921_run0Rows.map Grid.ofRows
private theorem box17503_14_gram921_run0_eq : (box17503_14_gram920_left.bind (run row17503Orientation.signs 8 0x908191a48490a98054a1908151a4a031)) = box17503_14_gram921_run0 := by decide +kernel

private theorem box17503_14_gram921_run : box17503_14_gram920_left.bind (run row17503Orientation.signs 8 0x908191a48490a98054a1908151a4a031) = box17503_14_gram921_run0 :=
  box17503_14_gram921_run0_eq

private def box17503_14_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram921_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram921_left : Option (Grid 11) := box17503_14_gram921_leftRows.map Grid.ofRows
private theorem box17503_14_gram921_left_eq : splitChild? row17503Orientation.signs box17503_14_gram921_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram921_left := by decide +kernel

private def box17503_14_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram921_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram921_right : Option (Grid 11) := box17503_14_gram921_rightRows.map Grid.ofRows
private theorem box17503_14_gram921_right_eq : splitChild? row17503Orientation.signs box17503_14_gram921_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram921_right := by decide +kernel

private def box17503_14_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram921_left.bind (run row17503Orientation.signs 8 0xa04242a04296a28592a3a25364808240324042964081927142518490648091a451a454a36052a98197819381438190814081a37153a891a851a850a886a791a4718387a184a1a381a980))).map Grid.toRows)
private def box17503_14_gram922_run0 : Option (Grid 11) := box17503_14_gram922_run0Rows.map Grid.ofRows
private theorem box17503_14_gram922_run0_eq : (box17503_14_gram921_left.bind (run row17503Orientation.signs 8 0xa04242a04296a28592a3a25364808240324042964081927142518490648091a451a454a36052a98197819381438190814081a37153a891a851a850a886a791a4718387a184a1a381a980)) = box17503_14_gram922_run0 := by decide +kernel

private def box17503_14_gram922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram922_run0.bind (run row17503Orientation.signs 8 0xa04242a04296a28592a3a25364808240324042964081927142518490648091a451a454a36052a98197819381438190814081a37153a891a851a8))).map Grid.toRows)
private def box17503_14_gram922_run8 : Option (Grid 11) := box17503_14_gram922_run8Rows.map Grid.ofRows
private theorem box17503_14_gram922_run8_eq : (box17503_14_gram922_run0.bind (run row17503Orientation.signs 8 0xa04242a04296a28592a3a25364808240324042964081927142518490648091a451a454a36052a98197819381438190814081a37153a891a851a8)) = box17503_14_gram922_run8 := by decide +kernel

private def box17503_14_gram922_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram922_run8.bind (run row17503Orientation.signs 8 0xa04242a04296a28592a3a25364808240324042964081927142518490648091a451a454a36052a9819781))).map Grid.toRows)
private def box17503_14_gram922_run16 : Option (Grid 11) := box17503_14_gram922_run16Rows.map Grid.ofRows
private theorem box17503_14_gram922_run16_eq : (box17503_14_gram922_run8.bind (run row17503Orientation.signs 8 0xa04242a04296a28592a3a25364808240324042964081927142518490648091a451a454a36052a9819781)) = box17503_14_gram922_run16 := by decide +kernel

private def box17503_14_gram922_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram922_run16.bind (run row17503Orientation.signs 8 0xa04242a04296a28592a3a2536480824032404296408192714251))).map Grid.toRows)
private def box17503_14_gram922_run24 : Option (Grid 11) := box17503_14_gram922_run24Rows.map Grid.ofRows
private theorem box17503_14_gram922_run24_eq : (box17503_14_gram922_run16.bind (run row17503Orientation.signs 8 0xa04242a04296a28592a3a2536480824032404296408192714251)) = box17503_14_gram922_run24 := by decide +kernel

private def box17503_14_gram922_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram922_run24.bind (run row17503Orientation.signs 5 0xa04242a04296a28592a3))).map Grid.toRows)
private def box17503_14_gram922_run32 : Option (Grid 11) := box17503_14_gram922_run32Rows.map Grid.ofRows
private theorem box17503_14_gram922_run32_eq : (box17503_14_gram922_run24.bind (run row17503Orientation.signs 5 0xa04242a04296a28592a3)) = box17503_14_gram922_run32 := by decide +kernel

private theorem box17503_14_gram922_run : box17503_14_gram921_left.bind (run row17503Orientation.signs 37 0xa04242a04296a28592a3a25364808240324042964081927142518490648091a451a454a36052a98197819381438190814081a37153a891a851a850a886a791a4718387a184a1a381a980) = box17503_14_gram922_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa04242a04296a28592a3a25364808240324042964081927142518490648091a451a454a36052a98197819381438190814081a37153a891a851a850a886a791a4718387a184a1a381a980 box17503_14_gram922_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa04242a04296a28592a3a25364808240324042964081927142518490648091a451a454a36052a98197819381438190814081a37153a891a851a8 box17503_14_gram922_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa04242a04296a28592a3a25364808240324042964081927142518490648091a451a454a36052a9819781 box17503_14_gram922_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa04242a04296a28592a3a2536480824032404296408192714251 box17503_14_gram922_run24_eq (box17503_14_gram922_run32_eq))))

def box17503_14_gram922 : Tree 11 := .close 37 0xa04242a04296a28592a3a25364808240324042964081927142518490648091a451a454a36052a98197819381438190814081a37153a891a851a850a886a791a4718387a184a1a381a980
private theorem box17503_14_gram922_checked : box17503_14_gram922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram921_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram922_run (by decide +kernel)

private def box17503_14_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram921_right.bind (run row17503Orientation.signs 4 0x605250a886a784a1))).map Grid.toRows)
private def box17503_14_gram923_run0 : Option (Grid 11) := box17503_14_gram923_run0Rows.map Grid.ofRows
private theorem box17503_14_gram923_run0_eq : (box17503_14_gram921_right.bind (run row17503Orientation.signs 4 0x605250a886a784a1)) = box17503_14_gram923_run0 := by decide +kernel

private theorem box17503_14_gram923_run : box17503_14_gram921_right.bind (run row17503Orientation.signs 4 0x605250a886a784a1) = box17503_14_gram923_run0 :=
  box17503_14_gram923_run0_eq

private def box17503_14_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram923_run0 0 0 1 8 (92859842076559) false).map Grid.toRows)
private def box17503_14_gram923_left : Option (Grid 11) := box17503_14_gram923_leftRows.map Grid.ofRows
private theorem box17503_14_gram923_left_eq : splitChild? row17503Orientation.signs box17503_14_gram923_run0 0 0 1 8 (92859842076559) false = box17503_14_gram923_left := by decide +kernel

private def box17503_14_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram923_run0 0 0 1 8 (92859842076559) true).map Grid.toRows)
private def box17503_14_gram923_right : Option (Grid 11) := box17503_14_gram923_rightRows.map Grid.ofRows
private theorem box17503_14_gram923_right_eq : splitChild? row17503Orientation.signs box17503_14_gram923_run0 0 0 1 8 (92859842076559) true = box17503_14_gram923_right := by decide +kernel

private def box17503_14_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram923_left.bind (run row17503Orientation.signs 8 0x504242a04296928554a34381408182a095806480a25053a850a884a1a381a081908140818031))).map Grid.toRows)
private def box17503_14_gram924_run0 : Option (Grid 11) := box17503_14_gram924_run0Rows.map Grid.ofRows
private theorem box17503_14_gram924_run0_eq : (box17503_14_gram923_left.bind (run row17503Orientation.signs 8 0x504242a04296928554a34381408182a095806480a25053a850a884a1a381a081908140818031)) = box17503_14_gram924_run0 := by decide +kernel

private def box17503_14_gram924_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram924_run0.bind (run row17503Orientation.signs 8 0x504242a04296928554a34381408182a095806480a250))).map Grid.toRows)
private def box17503_14_gram924_run8 : Option (Grid 11) := box17503_14_gram924_run8Rows.map Grid.ofRows
private theorem box17503_14_gram924_run8_eq : (box17503_14_gram924_run0.bind (run row17503Orientation.signs 8 0x504242a04296928554a34381408182a095806480a250)) = box17503_14_gram924_run8 := by decide +kernel

private def box17503_14_gram924_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram924_run8.bind (run row17503Orientation.signs 3 0x504242a04296))).map Grid.toRows)
private def box17503_14_gram924_run16 : Option (Grid 11) := box17503_14_gram924_run16Rows.map Grid.ofRows
private theorem box17503_14_gram924_run16_eq : (box17503_14_gram924_run8.bind (run row17503Orientation.signs 3 0x504242a04296)) = box17503_14_gram924_run16 := by decide +kernel

private theorem box17503_14_gram924_run : box17503_14_gram923_left.bind (run row17503Orientation.signs 19 0x504242a04296928554a34381408182a095806480a25053a850a884a1a381a081908140818031) = box17503_14_gram924_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x504242a04296928554a34381408182a095806480a25053a850a884a1a381a081908140818031 box17503_14_gram924_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x504242a04296928554a34381408182a095806480a250 box17503_14_gram924_run8_eq (box17503_14_gram924_run16_eq))

def box17503_14_gram924 : Tree 11 := .close 19 0x504242a04296928554a34381408182a095806480a25053a850a884a1a381a081908140818031
private theorem box17503_14_gram924_checked : box17503_14_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram923_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram924_run (by decide +kernel)

private def box17503_14_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram923_right.bind (run row17503Orientation.signs 8 0x86908640841040966094906260524081927164802150652051a850a85198608495a3718387a184a1a9819781a3819381a081908140818031))).map Grid.toRows)
private def box17503_14_gram925_run0 : Option (Grid 11) := box17503_14_gram925_run0Rows.map Grid.ofRows
private theorem box17503_14_gram925_run0_eq : (box17503_14_gram923_right.bind (run row17503Orientation.signs 8 0x86908640841040966094906260524081927164802150652051a850a85198608495a3718387a184a1a9819781a3819381a081908140818031)) = box17503_14_gram925_run0 := by decide +kernel

private def box17503_14_gram925_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram925_run0.bind (run row17503Orientation.signs 8 0x86908640841040966094906260524081927164802150652051a850a85198608495a3718387a184a1))).map Grid.toRows)
private def box17503_14_gram925_run8 : Option (Grid 11) := box17503_14_gram925_run8Rows.map Grid.ofRows
private theorem box17503_14_gram925_run8_eq : (box17503_14_gram925_run0.bind (run row17503Orientation.signs 8 0x86908640841040966094906260524081927164802150652051a850a85198608495a3718387a184a1)) = box17503_14_gram925_run8 := by decide +kernel

private def box17503_14_gram925_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram925_run8.bind (run row17503Orientation.signs 8 0x869086408410409660949062605240819271648021506520))).map Grid.toRows)
private def box17503_14_gram925_run16 : Option (Grid 11) := box17503_14_gram925_run16Rows.map Grid.ofRows
private theorem box17503_14_gram925_run16_eq : (box17503_14_gram925_run8.bind (run row17503Orientation.signs 8 0x869086408410409660949062605240819271648021506520)) = box17503_14_gram925_run16 := by decide +kernel

private def box17503_14_gram925_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram925_run16.bind (run row17503Orientation.signs 4 0x8690864084104096))).map Grid.toRows)
private def box17503_14_gram925_run24 : Option (Grid 11) := box17503_14_gram925_run24Rows.map Grid.ofRows
private theorem box17503_14_gram925_run24_eq : (box17503_14_gram925_run16.bind (run row17503Orientation.signs 4 0x8690864084104096)) = box17503_14_gram925_run24 := by decide +kernel

private theorem box17503_14_gram925_run : box17503_14_gram923_right.bind (run row17503Orientation.signs 28 0x86908640841040966094906260524081927164802150652051a850a85198608495a3718387a184a1a9819781a3819381a081908140818031) = box17503_14_gram925_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x86908640841040966094906260524081927164802150652051a850a85198608495a3718387a184a1a9819781a3819381a081908140818031 box17503_14_gram925_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x86908640841040966094906260524081927164802150652051a850a85198608495a3718387a184a1 box17503_14_gram925_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x869086408410409660949062605240819271648021506520 box17503_14_gram925_run16_eq (box17503_14_gram925_run24_eq)))

def box17503_14_gram925 : Tree 11 := .close 28 0x86908640841040966094906260524081927164802150652051a850a85198608495a3718387a184a1a9819781a3819381a081908140818031
private theorem box17503_14_gram925_checked : box17503_14_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram923_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram925_run (by decide +kernel)

def box17503_14_gram923 : Tree 11 := .split 4 0x605250a886a784a1 1 8 (92859842076559) box17503_14_gram924 box17503_14_gram925
private theorem box17503_14_gram923_checked : box17503_14_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram921_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram923_run box17503_14_gram923_left_eq box17503_14_gram923_right_eq box17503_14_gram924_checked box17503_14_gram925_checked

def box17503_14_gram921 : Tree 11 := .split 8 0x908191a48490a98054a1908151a4a031 8 10 (-114367572421611) box17503_14_gram922 box17503_14_gram923
private theorem box17503_14_gram921_checked : box17503_14_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram920_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram921_run box17503_14_gram921_left_eq box17503_14_gram921_right_eq box17503_14_gram922_checked box17503_14_gram923_checked

private def box17503_14_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram920_right.bind (run row17503Orientation.signs 8 0xa085504240814296928654a34381a37184a082a042a0648053a886a7718387a184a140a1a271a341a041a031))).map Grid.toRows)
private def box17503_14_gram926_run0 : Option (Grid 11) := box17503_14_gram926_run0Rows.map Grid.ofRows
private theorem box17503_14_gram926_run0_eq : (box17503_14_gram920_right.bind (run row17503Orientation.signs 8 0xa085504240814296928654a34381a37184a082a042a0648053a886a7718387a184a140a1a271a341a041a031)) = box17503_14_gram926_run0 := by decide +kernel

private def box17503_14_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram926_run0.bind (run row17503Orientation.signs 8 0xa085504240814296928654a34381a37184a082a042a0648053a886a7))).map Grid.toRows)
private def box17503_14_gram926_run8 : Option (Grid 11) := box17503_14_gram926_run8Rows.map Grid.ofRows
private theorem box17503_14_gram926_run8_eq : (box17503_14_gram926_run0.bind (run row17503Orientation.signs 8 0xa085504240814296928654a34381a37184a082a042a0648053a886a7)) = box17503_14_gram926_run8 := by decide +kernel

private def box17503_14_gram926_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram926_run8.bind (run row17503Orientation.signs 6 0xa085504240814296928654a3))).map Grid.toRows)
private def box17503_14_gram926_run16 : Option (Grid 11) := box17503_14_gram926_run16Rows.map Grid.ofRows
private theorem box17503_14_gram926_run16_eq : (box17503_14_gram926_run8.bind (run row17503Orientation.signs 6 0xa085504240814296928654a3)) = box17503_14_gram926_run16 := by decide +kernel

private theorem box17503_14_gram926_run : box17503_14_gram920_right.bind (run row17503Orientation.signs 22 0xa085504240814296928654a34381a37184a082a042a0648053a886a7718387a184a140a1a271a341a041a031) = box17503_14_gram926_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa085504240814296928654a34381a37184a082a042a0648053a886a7718387a184a140a1a271a341a041a031 box17503_14_gram926_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa085504240814296928654a34381a37184a082a042a0648053a886a7 box17503_14_gram926_run8_eq (box17503_14_gram926_run16_eq))

def box17503_14_gram926 : Tree 11 := .close 22 0xa085504240814296928654a34381a37184a082a042a0648053a886a7718387a184a140a1a271a341a041a031
private theorem box17503_14_gram926_checked : box17503_14_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram920_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram926_run (by decide +kernel)

def box17503_14_gram920 : Tree 11 := .split 10 0x6052904191a850a891a47183508387a1a9818031 1 10 (188337404563329) box17503_14_gram921 box17503_14_gram926
private theorem box17503_14_gram920_checked : box17503_14_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram914_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram920_run box17503_14_gram920_left_eq box17503_14_gram920_right_eq box17503_14_gram921_checked box17503_14_gram926_checked

def box17503_14_gram914 : Tree 11 := .split 3 0x91a4a98153a8 1 8 (80881412316146) box17503_14_gram915 box17503_14_gram920
private theorem box17503_14_gram914_checked : box17503_14_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram908_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram914_run box17503_14_gram914_left_eq box17503_14_gram914_right_eq box17503_14_gram915_checked box17503_14_gram920_checked

def box17503_14_gram908 : Tree 11 := .split 5 0x91a440a1a371a041a031 8 10 (-126695877778564) box17503_14_gram909 box17503_14_gram914
theorem box17503_14_gram908_checked : box17503_14_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram870_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram908_run box17503_14_gram908_left_eq box17503_14_gram908_right_eq box17503_14_gram909_checked box17503_14_gram914_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
