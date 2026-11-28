module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram772_run : box17503_15_gram771_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram771_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram771_left

private def box17503_15_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram771_left 0 0 8 10 (-29194608781758) false).map Grid.toRows)
private def box17503_15_gram772_left : Option (Grid 11) := box17503_15_gram772_leftRows.map Grid.ofRows
private theorem box17503_15_gram772_left_eq : splitChild? row17503Orientation.signs box17503_15_gram771_left 0 0 8 10 (-29194608781758) false = box17503_15_gram772_left := by decide +kernel

private def box17503_15_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram771_left 0 0 8 10 (-29194608781758) true).map Grid.toRows)
private def box17503_15_gram772_right : Option (Grid 11) := box17503_15_gram772_rightRows.map Grid.ofRows
private theorem box17503_15_gram772_right_eq : splitChild? row17503Orientation.signs box17503_15_gram771_left 0 0 8 10 (-29194608781758) true = box17503_15_gram772_right := by decide +kernel

private theorem box17503_15_gram773_run : box17503_15_gram772_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram772_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram772_left

private def box17503_15_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram772_left 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram773_left : Option (Grid 11) := box17503_15_gram773_leftRows.map Grid.ofRows
private theorem box17503_15_gram773_left_eq : splitChild? row17503Orientation.signs box17503_15_gram772_left 0 0 1 8 (177226635255925) false = box17503_15_gram773_left := by decide +kernel

private def box17503_15_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram772_left 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram773_right : Option (Grid 11) := box17503_15_gram773_rightRows.map Grid.ofRows
private theorem box17503_15_gram773_right_eq : splitChild? row17503Orientation.signs box17503_15_gram772_left 0 0 1 8 (177226635255925) true = box17503_15_gram773_right := by decide +kernel

private def box17503_15_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram773_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_15_gram774_run0 : Option (Grid 11) := box17503_15_gram774_run0Rows.map Grid.ofRows
private theorem box17503_15_gram774_run0_eq : (box17503_15_gram773_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_15_gram774_run0 := by decide +kernel

private theorem box17503_15_gram774_run : box17503_15_gram773_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_15_gram774_run0 :=
  box17503_15_gram774_run0_eq

def box17503_15_gram774 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_15_gram774_checked : box17503_15_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram773_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram774_run (by decide +kernel)

private def box17503_15_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram773_right.bind (run row17503Orientation.signs 8 0x748171a8708387a187a5918375a1518353a851a8a3818431))).map Grid.toRows)
private def box17503_15_gram775_run0 : Option (Grid 11) := box17503_15_gram775_run0Rows.map Grid.ofRows
private theorem box17503_15_gram775_run0_eq : (box17503_15_gram773_right.bind (run row17503Orientation.signs 8 0x748171a8708387a187a5918375a1518353a851a8a3818431)) = box17503_15_gram775_run0 := by decide +kernel

private def box17503_15_gram775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram775_run0.bind (run row17503Orientation.signs 4 0x748171a8708387a1))).map Grid.toRows)
private def box17503_15_gram775_run8 : Option (Grid 11) := box17503_15_gram775_run8Rows.map Grid.ofRows
private theorem box17503_15_gram775_run8_eq : (box17503_15_gram775_run0.bind (run row17503Orientation.signs 4 0x748171a8708387a1)) = box17503_15_gram775_run8 := by decide +kernel

private theorem box17503_15_gram775_run : box17503_15_gram773_right.bind (run row17503Orientation.signs 12 0x748171a8708387a187a5918375a1518353a851a8a3818431) = box17503_15_gram775_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x748171a8708387a187a5918375a1518353a851a8a3818431 box17503_15_gram775_run0_eq (box17503_15_gram775_run8_eq)

private def box17503_15_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram775_run8 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram775_left : Option (Grid 11) := box17503_15_gram775_leftRows.map Grid.ofRows
private theorem box17503_15_gram775_left_eq : splitChild? row17503Orientation.signs box17503_15_gram775_run8 0 0 8 10 (-41473249224938) false = box17503_15_gram775_left := by decide +kernel

private def box17503_15_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram775_run8 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram775_right : Option (Grid 11) := box17503_15_gram775_rightRows.map Grid.ofRows
private theorem box17503_15_gram775_right_eq : splitChild? row17503Orientation.signs box17503_15_gram775_run8 0 0 8 10 (-41473249224938) true = box17503_15_gram775_right := by decide +kernel

private def box17503_15_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram775_left.bind (run row17503Orientation.signs 8 0x5187918375a19384918484a184a743a7a1875187a08774a175a8))).map Grid.toRows)
private def box17503_15_gram776_run0 : Option (Grid 11) := box17503_15_gram776_run0Rows.map Grid.ofRows
private theorem box17503_15_gram776_run0_eq : (box17503_15_gram775_left.bind (run row17503Orientation.signs 8 0x5187918375a19384918484a184a743a7a1875187a08774a175a8)) = box17503_15_gram776_run0 := by decide +kernel

private def box17503_15_gram776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram776_run0.bind (run row17503Orientation.signs 5 0x5187918375a193849184))).map Grid.toRows)
private def box17503_15_gram776_run8 : Option (Grid 11) := box17503_15_gram776_run8Rows.map Grid.ofRows
private theorem box17503_15_gram776_run8_eq : (box17503_15_gram776_run0.bind (run row17503Orientation.signs 5 0x5187918375a193849184)) = box17503_15_gram776_run8 := by decide +kernel

private theorem box17503_15_gram776_run : box17503_15_gram775_left.bind (run row17503Orientation.signs 13 0x5187918375a19384918484a184a743a7a1875187a08774a175a8) = box17503_15_gram776_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x5187918375a19384918484a184a743a7a1875187a08774a175a8 box17503_15_gram776_run0_eq (box17503_15_gram776_run8_eq)

private def box17503_15_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram776_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram776_left : Option (Grid 11) := box17503_15_gram776_leftRows.map Grid.ofRows
private theorem box17503_15_gram776_left_eq : splitChild? row17503Orientation.signs box17503_15_gram776_run8 0 0 1 8 (189161105121101) false = box17503_15_gram776_left := by decide +kernel

private def box17503_15_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram776_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram776_right : Option (Grid 11) := box17503_15_gram776_rightRows.map Grid.ofRows
private theorem box17503_15_gram776_right_eq : splitChild? row17503Orientation.signs box17503_15_gram776_run8 0 0 1 8 (189161105121101) true = box17503_15_gram776_right := by decide +kernel

private def box17503_15_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram776_left.bind (run row17503Orientation.signs 8 0x21a721977296927672859184924375a184a192a142a1a981978193814381a25182a042a021a03270a250723071a851a850a884a7a1875187a087728591849183708387a175a184a140a19381a0818031))).map Grid.toRows)
private def box17503_15_gram777_run0 : Option (Grid 11) := box17503_15_gram777_run0Rows.map Grid.ofRows
private theorem box17503_15_gram777_run0_eq : (box17503_15_gram776_left.bind (run row17503Orientation.signs 8 0x21a721977296927672859184924375a184a192a142a1a981978193814381a25182a042a021a03270a250723071a851a850a884a7a1875187a087728591849183708387a175a184a140a19381a0818031)) = box17503_15_gram777_run0 := by decide +kernel

private def box17503_15_gram777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram777_run0.bind (run row17503Orientation.signs 8 0x21a721977296927672859184924375a184a192a142a1a981978193814381a25182a042a021a03270a250723071a851a850a884a7a1875187a087728591849183))).map Grid.toRows)
private def box17503_15_gram777_run8 : Option (Grid 11) := box17503_15_gram777_run8Rows.map Grid.ofRows
private theorem box17503_15_gram777_run8_eq : (box17503_15_gram777_run0.bind (run row17503Orientation.signs 8 0x21a721977296927672859184924375a184a192a142a1a981978193814381a25182a042a021a03270a250723071a851a850a884a7a1875187a087728591849183)) = box17503_15_gram777_run8 := by decide +kernel

private def box17503_15_gram777_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram777_run8.bind (run row17503Orientation.signs 8 0x21a721977296927672859184924375a184a192a142a1a981978193814381a25182a042a021a03270a250723071a851a8))).map Grid.toRows)
private def box17503_15_gram777_run16 : Option (Grid 11) := box17503_15_gram777_run16Rows.map Grid.ofRows
private theorem box17503_15_gram777_run16_eq : (box17503_15_gram777_run8.bind (run row17503Orientation.signs 8 0x21a721977296927672859184924375a184a192a142a1a981978193814381a25182a042a021a03270a250723071a851a8)) = box17503_15_gram777_run16 := by decide +kernel

private def box17503_15_gram777_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram777_run16.bind (run row17503Orientation.signs 8 0x21a721977296927672859184924375a184a192a142a1a981978193814381a251))).map Grid.toRows)
private def box17503_15_gram777_run24 : Option (Grid 11) := box17503_15_gram777_run24Rows.map Grid.ofRows
private theorem box17503_15_gram777_run24_eq : (box17503_15_gram777_run16.bind (run row17503Orientation.signs 8 0x21a721977296927672859184924375a184a192a142a1a981978193814381a251)) = box17503_15_gram777_run24 := by decide +kernel

private def box17503_15_gram777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram777_run24.bind (run row17503Orientation.signs 8 0x21a721977296927672859184924375a1))).map Grid.toRows)
private def box17503_15_gram777_run32 : Option (Grid 11) := box17503_15_gram777_run32Rows.map Grid.ofRows
private theorem box17503_15_gram777_run32_eq : (box17503_15_gram777_run24.bind (run row17503Orientation.signs 8 0x21a721977296927672859184924375a1)) = box17503_15_gram777_run32 := by decide +kernel

private theorem box17503_15_gram777_run : box17503_15_gram776_left.bind (run row17503Orientation.signs 40 0x21a721977296927672859184924375a184a192a142a1a981978193814381a25182a042a021a03270a250723071a851a850a884a7a1875187a087728591849183708387a175a184a140a19381a0818031) = box17503_15_gram777_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x21a721977296927672859184924375a184a192a142a1a981978193814381a25182a042a021a03270a250723071a851a850a884a7a1875187a087728591849183708387a175a184a140a19381a0818031 box17503_15_gram777_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x21a721977296927672859184924375a184a192a142a1a981978193814381a25182a042a021a03270a250723071a851a850a884a7a1875187a087728591849183 box17503_15_gram777_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x21a721977296927672859184924375a184a192a142a1a981978193814381a25182a042a021a03270a250723071a851a8 box17503_15_gram777_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x21a721977296927672859184924375a184a192a142a1a981978193814381a251 box17503_15_gram777_run24_eq (box17503_15_gram777_run32_eq))))

def box17503_15_gram777 : Tree 11 := .close 40 0x21a721977296927672859184924375a184a192a142a1a981978193814381a25182a042a021a03270a250723071a851a850a884a7a1875187a087728591849183708387a175a184a140a19381a0818031
private theorem box17503_15_gram777_checked : box17503_15_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram776_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram777_run (by decide +kernel)

private def box17503_15_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram776_right.bind (run row17503Orientation.signs 8 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781938182a0a1875187a08791839381a25190317031215071a851a850a8518793849184918375a184a193814381a0818031))).map Grid.toRows)
private def box17503_15_gram778_run0 : Option (Grid 11) := box17503_15_gram778_run0Rows.map Grid.ofRows
private theorem box17503_15_gram778_run0_eq : (box17503_15_gram776_right.bind (run row17503Orientation.signs 8 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781938182a0a1875187a08791839381a25190317031215071a851a850a8518793849184918375a184a193814381a0818031)) = box17503_15_gram778_run0 := by decide +kernel

private def box17503_15_gram778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram778_run0.bind (run row17503Orientation.signs 8 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781938182a0a1875187a08791839381a25190317031215071a851a850a851879384))).map Grid.toRows)
private def box17503_15_gram778_run8 : Option (Grid 11) := box17503_15_gram778_run8Rows.map Grid.ofRows
private theorem box17503_15_gram778_run8_eq : (box17503_15_gram778_run0.bind (run row17503Orientation.signs 8 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781938182a0a1875187a08791839381a25190317031215071a851a850a851879384)) = box17503_15_gram778_run8 := by decide +kernel

private def box17503_15_gram778_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram778_run8.bind (run row17503Orientation.signs 8 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781938182a0a1875187a08791839381a251))).map Grid.toRows)
private def box17503_15_gram778_run16 : Option (Grid 11) := box17503_15_gram778_run16Rows.map Grid.ofRows
private theorem box17503_15_gram778_run16_eq : (box17503_15_gram778_run8.bind (run row17503Orientation.signs 8 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781938182a0a1875187a08791839381a251)) = box17503_15_gram778_run16 := by decide +kernel

private def box17503_15_gram778_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram778_run16.bind (run row17503Orientation.signs 8 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781))).map Grid.toRows)
private def box17503_15_gram778_run24 : Option (Grid 11) := box17503_15_gram778_run24Rows.map Grid.ofRows
private theorem box17503_15_gram778_run24_eq : (box17503_15_gram778_run16.bind (run row17503Orientation.signs 8 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781)) = box17503_15_gram778_run24 := by decide +kernel

private def box17503_15_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram778_run24.bind (run row17503Orientation.signs 8 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285))).map Grid.toRows)
private def box17503_15_gram778_run32 : Option (Grid 11) := box17503_15_gram778_run32Rows.map Grid.ofRows
private theorem box17503_15_gram778_run32_eq : (box17503_15_gram778_run24.bind (run row17503Orientation.signs 8 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285)) = box17503_15_gram778_run32 := by decide +kernel

private def box17503_15_gram778_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram778_run32.bind (run row17503Orientation.signs 8 0x90848493908343929052934295a192a142a1a2919381a251a941a921))).map Grid.toRows)
private def box17503_15_gram778_run40 : Option (Grid 11) := box17503_15_gram778_run40Rows.map Grid.ofRows
private theorem box17503_15_gram778_run40_eq : (box17503_15_gram778_run32.bind (run row17503Orientation.signs 8 0x90848493908343929052934295a192a142a1a2919381a251a941a921)) = box17503_15_gram778_run40 := by decide +kernel

private def box17503_15_gram778_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram778_run40.bind (run row17503Orientation.signs 6 0x908484939083439290529342))).map Grid.toRows)
private def box17503_15_gram778_run48 : Option (Grid 11) := box17503_15_gram778_run48Rows.map Grid.ofRows
private theorem box17503_15_gram778_run48_eq : (box17503_15_gram778_run40.bind (run row17503Orientation.signs 6 0x908484939083439290529342)) = box17503_15_gram778_run48 := by decide +kernel

private theorem box17503_15_gram778_run : box17503_15_gram776_right.bind (run row17503Orientation.signs 54 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781938182a0a1875187a08791839381a25190317031215071a851a850a8518793849184918375a184a193814381a0818031) = box17503_15_gram778_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781938182a0a1875187a08791839381a25190317031215071a851a850a8518793849184918375a184a193814381a0818031 box17503_15_gram778_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781938182a0a1875187a08791839381a25190317031215071a851a850a851879384 box17503_15_gram778_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781938182a0a1875187a08791839381a251 box17503_15_gram778_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781 box17503_15_gram778_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285 box17503_15_gram778_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x90848493908343929052934295a192a142a1a2919381a251a941a921 box17503_15_gram778_run40_eq (box17503_15_gram778_run48_eq))))))

def box17503_15_gram778 : Tree 11 := .close 54 0x90848493908343929052934295a192a142a1a2919381a251a941a92142a021a095803270518742969276a285728591849084918375a184a140a19781938182a0a1875187a08791839381a25190317031215071a851a850a8518793849184918375a184a193814381a0818031
private theorem box17503_15_gram778_checked : box17503_15_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram776_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram778_run (by decide +kernel)

def box17503_15_gram776 : Tree 11 := .split 13 0x5187918375a19384918484a184a743a7a1875187a08774a175a8 1 8 (189161105121101) box17503_15_gram777 box17503_15_gram778
private theorem box17503_15_gram776_checked : box17503_15_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram775_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram776_run box17503_15_gram776_left_eq box17503_15_gram776_right_eq box17503_15_gram777_checked box17503_15_gram778_checked

private def box17503_15_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram775_right.bind (run row17503Orientation.signs 8 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a087427672859384a97487a175a184a174a154a197814381a371a25180317031723095a875a871a851a884a781a7a387a187708387a1))).map Grid.toRows)
private def box17503_15_gram779_run0 : Option (Grid 11) := box17503_15_gram779_run0Rows.map Grid.ofRows
private theorem box17503_15_gram779_run0_eq : (box17503_15_gram775_right.bind (run row17503Orientation.signs 8 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a087427672859384a97487a175a184a174a154a197814381a371a25180317031723095a875a871a851a884a781a7a387a187708387a1)) = box17503_15_gram779_run0 := by decide +kernel

private def box17503_15_gram779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram779_run0.bind (run row17503Orientation.signs 8 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a087427672859384a97487a175a184a174a154a197814381a371a25180317031723095a875a8))).map Grid.toRows)
private def box17503_15_gram779_run8 : Option (Grid 11) := box17503_15_gram779_run8Rows.map Grid.ofRows
private theorem box17503_15_gram779_run8_eq : (box17503_15_gram779_run0.bind (run row17503Orientation.signs 8 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a087427672859384a97487a175a184a174a154a197814381a371a25180317031723095a875a8)) = box17503_15_gram779_run8 := by decide +kernel

private def box17503_15_gram779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram779_run8.bind (run row17503Orientation.signs 8 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a087427672859384a97487a175a184a174a154a19781))).map Grid.toRows)
private def box17503_15_gram779_run16 : Option (Grid 11) := box17503_15_gram779_run16Rows.map Grid.ofRows
private theorem box17503_15_gram779_run16_eq : (box17503_15_gram779_run8.bind (run row17503Orientation.signs 8 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a087427672859384a97487a175a184a174a154a19781)) = box17503_15_gram779_run16 := by decide +kernel

private def box17503_15_gram779_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram779_run16.bind (run row17503Orientation.signs 8 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a08742767285))).map Grid.toRows)
private def box17503_15_gram779_run24 : Option (Grid 11) := box17503_15_gram779_run24Rows.map Grid.ofRows
private theorem box17503_15_gram779_run24_eq : (box17503_15_gram779_run16.bind (run row17503Orientation.signs 8 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a08742767285)) = box17503_15_gram779_run24 := by decide +kernel

private def box17503_15_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram779_run24.bind (run row17503Orientation.signs 8 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a84398))).map Grid.toRows)
private def box17503_15_gram779_run32 : Option (Grid 11) := box17503_15_gram779_run32Rows.map Grid.ofRows
private theorem box17503_15_gram779_run32_eq : (box17503_15_gram779_run24.bind (run row17503Orientation.signs 8 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a84398)) = box17503_15_gram779_run32 := by decide +kernel

private def box17503_15_gram779_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram779_run32.bind (run row17503Orientation.signs 8 0x9276978572859543924375a154a142a1a251425182a021a0))).map Grid.toRows)
private def box17503_15_gram779_run40 : Option (Grid 11) := box17503_15_gram779_run40Rows.map Grid.ofRows
private theorem box17503_15_gram779_run40_eq : (box17503_15_gram779_run32.bind (run row17503Orientation.signs 8 0x9276978572859543924375a154a142a1a251425182a021a0)) = box17503_15_gram779_run40 := by decide +kernel

private def box17503_15_gram779_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram779_run40.bind (run row17503Orientation.signs 4 0x9276978572859543))).map Grid.toRows)
private def box17503_15_gram779_run48 : Option (Grid 11) := box17503_15_gram779_run48Rows.map Grid.ofRows
private theorem box17503_15_gram779_run48_eq : (box17503_15_gram779_run40.bind (run row17503Orientation.signs 4 0x9276978572859543)) = box17503_15_gram779_run48 := by decide +kernel

private theorem box17503_15_gram779_run : box17503_15_gram775_right.bind (run row17503Orientation.signs 52 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a087427672859384a97487a175a184a174a154a197814381a371a25180317031723095a875a871a851a884a781a7a387a187708387a1) = box17503_15_gram779_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a087427672859384a97487a175a184a174a154a197814381a371a25180317031723095a875a871a851a884a781a7a387a187708387a1 box17503_15_gram779_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a087427672859384a97487a175a184a174a154a197814381a371a25180317031723095a875a8 box17503_15_gram779_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a087427672859384a97487a175a184a174a154a19781 box17503_15_gram779_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a08742767285 box17503_15_gram779_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a84398 box17503_15_gram779_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x9276978572859543924375a154a142a1a251425182a021a0 box17503_15_gram779_run40_eq (box17503_15_gram779_run48_eq))))))

def box17503_15_gram779 : Tree 11 := .close 52 0x9276978572859543924375a154a142a1a251425182a021a03270a2502150723093a853a850a8439884a743a75387a1875187a087427672859384a97487a175a184a174a154a197814381a371a25180317031723095a875a871a851a884a781a7a387a187708387a1
private theorem box17503_15_gram779_checked : box17503_15_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram775_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram779_run (by decide +kernel)

def box17503_15_gram775 : Tree 11 := .split 12 0x748171a8708387a187a5918375a1518353a851a8a3818431 8 10 (-41473249224938) box17503_15_gram776 box17503_15_gram779
private theorem box17503_15_gram775_checked : box17503_15_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram773_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram775_run box17503_15_gram775_left_eq box17503_15_gram775_right_eq box17503_15_gram776_checked box17503_15_gram779_checked

def box17503_15_gram773 : Tree 11 := .split 0 0x0 1 8 (177226635255925) box17503_15_gram774 box17503_15_gram775
private theorem box17503_15_gram773_checked : box17503_15_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram772_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram773_run box17503_15_gram773_left_eq box17503_15_gram773_right_eq box17503_15_gram774_checked box17503_15_gram775_checked

private def box17503_15_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram772_right.bind (run row17503Orientation.signs 8 0x87a1a18787a575a151a7518375a853a8a381))).map Grid.toRows)
private def box17503_15_gram780_run0 : Option (Grid 11) := box17503_15_gram780_run0Rows.map Grid.ofRows
private theorem box17503_15_gram780_run0_eq : (box17503_15_gram772_right.bind (run row17503Orientation.signs 8 0x87a1a18787a575a151a7518375a853a8a381)) = box17503_15_gram780_run0 := by decide +kernel

private def box17503_15_gram780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram780_run0.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_15_gram780_run8 : Option (Grid 11) := box17503_15_gram780_run8Rows.map Grid.ofRows
private theorem box17503_15_gram780_run8_eq : (box17503_15_gram780_run0.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_15_gram780_run8 := by decide +kernel

private theorem box17503_15_gram780_run : box17503_15_gram772_right.bind (run row17503Orientation.signs 9 0x87a1a18787a575a151a7518375a853a8a381) = box17503_15_gram780_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x87a1a18787a575a151a7518375a853a8a381 box17503_15_gram780_run0_eq (box17503_15_gram780_run8_eq)

def box17503_15_gram780 : Tree 11 := .close 9 0x87a1a18787a575a151a7518375a853a8a381
private theorem box17503_15_gram780_checked : box17503_15_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram772_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram780_run (by decide +kernel)

def box17503_15_gram772 : Tree 11 := .split 0 0x0 8 10 (-29194608781758) box17503_15_gram773 box17503_15_gram780
theorem box17503_15_gram772_checked : box17503_15_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram771_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram772_run box17503_15_gram772_left_eq box17503_15_gram772_right_eq box17503_15_gram773_checked box17503_15_gram780_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
