module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.Bounds

/-! # Gram checks for row 13172 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram19_right.bind (run row13172Orientation.signs 32 0x2130321021a370a3a2732130321021a3a273a372a231a0312130321021a3a273a372a2312130321021a3a2732130321021a3a273a372a2312130321021a3a273213032a7))).map Grid.toRows)
private def box13172_13_gram61_run0 : Option (Grid 12) := box13172_13_gram61_run0Rows.map Grid.ofRows
private theorem box13172_13_gram61_run0_eq : (box13172_13_gram19_right.bind (run row13172Orientation.signs 32 0x2130321021a370a3a2732130321021a3a273a372a231a0312130321021a3a273a372a2312130321021a3a2732130321021a3a273a372a2312130321021a3a273213032a7)) = box13172_13_gram61_run0 := by decide +kernel

private def box13172_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram61_run0.bind (run row13172Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box13172_13_gram61_run32 : Option (Grid 12) := box13172_13_gram61_run32Rows.map Grid.ofRows
private theorem box13172_13_gram61_run32_eq : (box13172_13_gram61_run0.bind (run row13172Orientation.signs 2 0x21303210)) = box13172_13_gram61_run32 := by decide +kernel

private theorem box13172_13_gram61_run : box13172_13_gram19_right.bind (run row13172Orientation.signs 34 0x2130321021a370a3a2732130321021a3a273a372a231a0312130321021a3a273a372a2312130321021a3a2732130321021a3a273a372a2312130321021a3a273213032a7) = box13172_13_gram61_run32 :=
  run_from_eq row13172Orientation.signs 32 2 0x2130321021a370a3a2732130321021a3a273a372a231a0312130321021a3a273a372a2312130321021a3a2732130321021a3a273a372a2312130321021a3a273213032a7 box13172_13_gram61_run0_eq (box13172_13_gram61_run32_eq)

private def box13172_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram61_run32 0 0 3 4 (69572285929046) false).map Grid.toRows)
private def box13172_13_gram61_left : Option (Grid 12) := box13172_13_gram61_leftRows.map Grid.ofRows
private theorem box13172_13_gram61_left_eq : splitChild? row13172Orientation.signs box13172_13_gram61_run32 0 0 3 4 (69572285929046) false = box13172_13_gram61_left := by decide +kernel

private def box13172_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram61_run32 0 0 3 4 (69572285929046) true).map Grid.toRows)
private def box13172_13_gram61_right : Option (Grid 12) := box13172_13_gram61_rightRows.map Grid.ofRows
private theorem box13172_13_gram61_right_eq : splitChild? row13172Orientation.signs box13172_13_gram61_run32 0 0 3 4 (69572285929046) true = box13172_13_gram61_right := by decide +kernel

private def box13172_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram61_left.bind (run row13172Orientation.signs 3 0x407370437032))).map Grid.toRows)
private def box13172_13_gram62_run0 : Option (Grid 12) := box13172_13_gram62_run0Rows.map Grid.ofRows
private theorem box13172_13_gram62_run0_eq : (box13172_13_gram61_left.bind (run row13172Orientation.signs 3 0x407370437032)) = box13172_13_gram62_run0 := by decide +kernel

private theorem box13172_13_gram62_run : box13172_13_gram61_left.bind (run row13172Orientation.signs 3 0x407370437032) = box13172_13_gram62_run0 :=
  box13172_13_gram62_run0_eq

def box13172_13_gram62 : Tree 12 := .close 3 0x407370437032
private theorem box13172_13_gram62_checked : box13172_13_gram62.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram62_run (by decide +kernel)

private def box13172_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram61_right.bind (run row13172Orientation.signs 32 0x42a621a370a3a03121306420321042a621a3a273a073a372a1327032a23121306420321042a621a3a27321306420321042a621a3a273a372607221306420321042a6a231423121306420321042a621a370a3a273a3726072a2314231a03121306420321042a621a370a3a273a3726072a132a2314231a03121306420321042a621a370a3a273a3726072a132a2314231a0312130321021a370a3a273a372a132a231a0312130321021a3a273a372a132a2312130321021a3a273a372a2312130321021a3a273a372a231403121303210))).map Grid.toRows)
private def box13172_13_gram63_run0 : Option (Grid 12) := box13172_13_gram63_run0Rows.map Grid.ofRows
private theorem box13172_13_gram63_run0_eq : (box13172_13_gram61_right.bind (run row13172Orientation.signs 32 0x42a621a370a3a03121306420321042a621a3a273a073a372a1327032a23121306420321042a621a3a27321306420321042a621a3a273a372607221306420321042a6a231423121306420321042a621a370a3a273a3726072a2314231a03121306420321042a621a370a3a273a3726072a132a2314231a03121306420321042a621a370a3a273a3726072a132a2314231a0312130321021a370a3a273a372a132a231a0312130321021a3a273a372a132a2312130321021a3a273a372a2312130321021a3a273a372a231403121303210)) = box13172_13_gram63_run0 := by decide +kernel

private def box13172_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram63_run0.bind (run row13172Orientation.signs 32 0x42a621a370a3a03121306420321042a621a3a273a073a372a1327032a23121306420321042a621a3a27321306420321042a621a3a273a372607221306420321042a6a231423121306420321042a621a370a3a273a3726072a2314231a03121306420321042a621a370a3a273a3726072a132a2314231a03121306420321042a621a370a3a273a3726072a132a2314231))).map Grid.toRows)
private def box13172_13_gram63_run32 : Option (Grid 12) := box13172_13_gram63_run32Rows.map Grid.ofRows
private theorem box13172_13_gram63_run32_eq : (box13172_13_gram63_run0.bind (run row13172Orientation.signs 32 0x42a621a370a3a03121306420321042a621a3a273a073a372a1327032a23121306420321042a621a3a27321306420321042a621a3a273a372607221306420321042a6a231423121306420321042a621a370a3a273a3726072a2314231a03121306420321042a621a370a3a273a3726072a132a2314231a03121306420321042a621a370a3a273a3726072a132a2314231)) = box13172_13_gram63_run32 := by decide +kernel

private def box13172_13_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram63_run32.bind (run row13172Orientation.signs 32 0x42a621a370a3a03121306420321042a621a3a273a073a372a1327032a23121306420321042a621a3a27321306420321042a621a3a273a372607221306420321042a6a231423121306420321042a621a3))).map Grid.toRows)
private def box13172_13_gram63_run64 : Option (Grid 12) := box13172_13_gram63_run64Rows.map Grid.ofRows
private theorem box13172_13_gram63_run64_eq : (box13172_13_gram63_run32.bind (run row13172Orientation.signs 32 0x42a621a370a3a03121306420321042a621a3a273a073a372a1327032a23121306420321042a621a3a27321306420321042a621a3a273a372607221306420321042a6a231423121306420321042a621a3)) = box13172_13_gram63_run64 := by decide +kernel

private def box13172_13_gram63_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram63_run64.bind (run row13172Orientation.signs 8 0x42a621a370a3a03121306420321042a6))).map Grid.toRows)
private def box13172_13_gram63_run96 : Option (Grid 12) := box13172_13_gram63_run96Rows.map Grid.ofRows
private theorem box13172_13_gram63_run96_eq : (box13172_13_gram63_run64.bind (run row13172Orientation.signs 8 0x42a621a370a3a03121306420321042a6)) = box13172_13_gram63_run96 := by decide +kernel

private theorem box13172_13_gram63_run : box13172_13_gram61_right.bind (run row13172Orientation.signs 104 0x42a621a370a3a03121306420321042a621a3a273a073a372a1327032a23121306420321042a621a3a27321306420321042a621a3a273a372607221306420321042a6a231423121306420321042a621a370a3a273a3726072a2314231a03121306420321042a621a370a3a273a3726072a132a2314231a03121306420321042a621a370a3a273a3726072a132a2314231a0312130321021a370a3a273a372a132a231a0312130321021a3a273a372a132a2312130321021a3a273a372a2312130321021a3a273a372a231403121303210) = box13172_13_gram63_run96 :=
  run_from_eq row13172Orientation.signs 32 72 0x42a621a370a3a03121306420321042a621a3a273a073a372a1327032a23121306420321042a621a3a27321306420321042a621a3a273a372607221306420321042a6a231423121306420321042a621a370a3a273a3726072a2314231a03121306420321042a621a370a3a273a3726072a132a2314231a03121306420321042a621a370a3a273a3726072a132a2314231a0312130321021a370a3a273a372a132a231a0312130321021a3a273a372a132a2312130321021a3a273a372a2312130321021a3a273a372a231403121303210 box13172_13_gram63_run0_eq (run_from_eq row13172Orientation.signs 32 40 0x42a621a370a3a03121306420321042a621a3a273a073a372a1327032a23121306420321042a621a3a27321306420321042a621a3a273a372607221306420321042a6a231423121306420321042a621a370a3a273a3726072a2314231a03121306420321042a621a370a3a273a3726072a132a2314231a03121306420321042a621a370a3a273a3726072a132a2314231 box13172_13_gram63_run32_eq (run_from_eq row13172Orientation.signs 32 8 0x42a621a370a3a03121306420321042a621a3a273a073a372a1327032a23121306420321042a621a3a27321306420321042a621a3a273a372607221306420321042a6a231423121306420321042a621a3 box13172_13_gram63_run64_eq (box13172_13_gram63_run96_eq)))

private def box13172_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram63_run96 0 0 3 4 (89404018363449) false).map Grid.toRows)
private def box13172_13_gram63_left : Option (Grid 12) := box13172_13_gram63_leftRows.map Grid.ofRows
private theorem box13172_13_gram63_left_eq : splitChild? row13172Orientation.signs box13172_13_gram63_run96 0 0 3 4 (89404018363449) false = box13172_13_gram63_left := by decide +kernel

private def box13172_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram63_run96 0 0 3 4 (89404018363449) true).map Grid.toRows)
private def box13172_13_gram63_right : Option (Grid 12) := box13172_13_gram63_rightRows.map Grid.ofRows
private theorem box13172_13_gram63_right_eq : splitChild? row13172Orientation.signs box13172_13_gram63_run96 0 0 3 4 (89404018363449) true = box13172_13_gram63_right := by decide +kernel

private def box13172_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram63_left.bind (run row13172Orientation.signs 4 0xa073a04370434031))).map Grid.toRows)
private def box13172_13_gram64_run0 : Option (Grid 12) := box13172_13_gram64_run0Rows.map Grid.ofRows
private theorem box13172_13_gram64_run0_eq : (box13172_13_gram63_left.bind (run row13172Orientation.signs 4 0xa073a04370434031)) = box13172_13_gram64_run0 := by decide +kernel

private theorem box13172_13_gram64_run : box13172_13_gram63_left.bind (run row13172Orientation.signs 4 0xa073a04370434031) = box13172_13_gram64_run0 :=
  box13172_13_gram64_run0_eq

def box13172_13_gram64 : Tree 12 := .close 4 0xa073a04370434031
private theorem box13172_13_gram64_checked : box13172_13_gram64.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram64_run (by decide +kernel)

private def box13172_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram63_right.bind (run row13172Orientation.signs 32 0xa36263b993b8b398b3a7a3729342b341a2314231b7403240b140213042a6b0a4a273a0739243b04270323240642092a642a660726432a2314231403163a021303210))).map Grid.toRows)
private def box13172_13_gram65_run0 : Option (Grid 12) := box13172_13_gram65_run0Rows.map Grid.ofRows
private theorem box13172_13_gram65_run0_eq : (box13172_13_gram63_right.bind (run row13172Orientation.signs 32 0xa36263b993b8b398b3a7a3729342b341a2314231b7403240b140213042a6b0a4a273a0739243b04270323240642092a642a660726432a2314231403163a021303210)) = box13172_13_gram65_run0 := by decide +kernel

private def box13172_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram65_run0.bind (run row13172Orientation.signs 1 0xa362))).map Grid.toRows)
private def box13172_13_gram65_run32 : Option (Grid 12) := box13172_13_gram65_run32Rows.map Grid.ofRows
private theorem box13172_13_gram65_run32_eq : (box13172_13_gram65_run0.bind (run row13172Orientation.signs 1 0xa362)) = box13172_13_gram65_run32 := by decide +kernel

private theorem box13172_13_gram65_run : box13172_13_gram63_right.bind (run row13172Orientation.signs 33 0xa36263b993b8b398b3a7a3729342b341a2314231b7403240b140213042a6b0a4a273a0739243b04270323240642092a642a660726432a2314231403163a021303210) = box13172_13_gram65_run32 :=
  run_from_eq row13172Orientation.signs 32 1 0xa36263b993b8b398b3a7a3729342b341a2314231b7403240b140213042a6b0a4a273a0739243b04270323240642092a642a660726432a2314231403163a021303210 box13172_13_gram65_run0_eq (box13172_13_gram65_run32_eq)

def box13172_13_gram65 : Tree 12 := .close 33 0xa36263b993b8b398b3a7a3729342b341a2314231b7403240b140213042a6b0a4a273a0739243b04270323240642092a642a660726432a2314231403163a021303210
private theorem box13172_13_gram65_checked : box13172_13_gram65.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box13172_13_gram65_run (by decide +kernel)

def box13172_13_gram63 : Tree 12 := .split 104 0x42a621a370a3a03121306420321042a621a3a273a073a372a1327032a23121306420321042a621a3a27321306420321042a621a3a273a372607221306420321042a6a231423121306420321042a621a370a3a273a3726072a2314231a03121306420321042a621a370a3a273a3726072a132a2314231a03121306420321042a621a370a3a273a3726072a132a2314231a0312130321021a370a3a273a372a132a231a0312130321021a3a273a372a132a2312130321021a3a273a372a2312130321021a3a273a372a231403121303210 3 4 (89404018363449) box13172_13_gram64 box13172_13_gram65
private theorem box13172_13_gram63_checked : box13172_13_gram63.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram61_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram63_run box13172_13_gram63_left_eq box13172_13_gram63_right_eq box13172_13_gram64_checked box13172_13_gram65_checked

def box13172_13_gram61 : Tree 12 := .split 34 0x2130321021a370a3a2732130321021a3a273a372a231a0312130321021a3a273a372a2312130321021a3a2732130321021a3a273a372a2312130321021a3a273213032a7 3 4 (69572285929046) box13172_13_gram62 box13172_13_gram63
theorem box13172_13_gram61_checked : box13172_13_gram61.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram61_run box13172_13_gram61_left_eq box13172_13_gram61_right_eq box13172_13_gram62_checked box13172_13_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
