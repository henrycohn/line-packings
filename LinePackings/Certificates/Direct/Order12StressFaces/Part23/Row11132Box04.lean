module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11132_4_start : Option (Grid 12) := box11132_4_startRows.map Grid.ofRows
private theorem box11132_4_start_eq : (some (angleStart row11132Pattern row11132Cuts (205265626766245, 205635062673177))) = box11132_4_start := by decide +kernel

private def box11132_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_start.bind (run row11132Orientation.signs 5 0x3210438174a982a4b384))).map Grid.toRows)
private def box11132_4_gram0_run0 : Option (Grid 12) := box11132_4_gram0_run0Rows.map Grid.ofRows
private theorem box11132_4_gram0_run0_eq : (box11132_4_start.bind (run row11132Orientation.signs 5 0x3210438174a982a4b384)) = box11132_4_gram0_run0 := by decide +kernel

private theorem box11132_4_gram0_run : box11132_4_start.bind (run row11132Orientation.signs 5 0x3210438174a982a4b384) = box11132_4_gram0_run0 :=
  box11132_4_gram0_run0_eq

private def box11132_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram0_run0 0 0 4 7 (-124692501956673) false).map Grid.toRows)
private def box11132_4_gram0_left : Option (Grid 12) := box11132_4_gram0_leftRows.map Grid.ofRows
private theorem box11132_4_gram0_left_eq : splitChild? row11132Orientation.signs box11132_4_gram0_run0 0 0 4 7 (-124692501956673) false = box11132_4_gram0_left := by decide +kernel

private def box11132_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram0_run0 0 0 4 7 (-124692501956673) true).map Grid.toRows)
private def box11132_4_gram0_right : Option (Grid 12) := box11132_4_gram0_rightRows.map Grid.ofRows
private theorem box11132_4_gram0_right_eq : splitChild? row11132Orientation.signs box11132_4_gram0_run0 0 0 4 7 (-124692501956673) true = box11132_4_gram0_right := by decide +kernel

private theorem box11132_4_gram1_run : box11132_4_gram0_left.bind (run row11132Orientation.signs 0 0x0) = box11132_4_gram0_left :=
  run_from_zero row11132Orientation.signs 0 box11132_4_gram0_left

private def box11132_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram0_left 0 0 3 4 (71875292097975) false).map Grid.toRows)
private def box11132_4_gram1_left : Option (Grid 12) := box11132_4_gram1_leftRows.map Grid.ofRows
private theorem box11132_4_gram1_left_eq : splitChild? row11132Orientation.signs box11132_4_gram0_left 0 0 3 4 (71875292097975) false = box11132_4_gram1_left := by decide +kernel

private def box11132_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram0_left 0 0 3 4 (71875292097975) true).map Grid.toRows)
private def box11132_4_gram1_right : Option (Grid 12) := box11132_4_gram1_rightRows.map Grid.ofRows
private theorem box11132_4_gram1_right_eq : splitChild? row11132Orientation.signs box11132_4_gram0_left 0 0 3 4 (71875292097975) true = box11132_4_gram1_right := by decide +kernel

private theorem box11132_4_gram2_run : box11132_4_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_4_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_4_gram1_left

private def box11132_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram1_left 0 0 4 7 (-165163782314925) false).map Grid.toRows)
private def box11132_4_gram2_left : Option (Grid 12) := box11132_4_gram2_leftRows.map Grid.ofRows
private theorem box11132_4_gram2_left_eq : splitChild? row11132Orientation.signs box11132_4_gram1_left 0 0 4 7 (-165163782314925) false = box11132_4_gram2_left := by decide +kernel

private def box11132_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram1_left 0 0 4 7 (-165163782314925) true).map Grid.toRows)
private def box11132_4_gram2_right : Option (Grid 12) := box11132_4_gram2_rightRows.map Grid.ofRows
private theorem box11132_4_gram2_right_eq : splitChild? row11132Orientation.signs box11132_4_gram1_left 0 0 4 7 (-165163782314925) true = box11132_4_gram2_right := by decide +kernel

private theorem box11132_4_gram3_run : box11132_4_gram2_left.bind (run row11132Orientation.signs 0 0x0) = box11132_4_gram2_left :=
  run_from_zero row11132Orientation.signs 0 box11132_4_gram2_left

private def box11132_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram2_left 0 0 3 4 (44890116012942) false).map Grid.toRows)
private def box11132_4_gram3_left : Option (Grid 12) := box11132_4_gram3_leftRows.map Grid.ofRows
private theorem box11132_4_gram3_left_eq : splitChild? row11132Orientation.signs box11132_4_gram2_left 0 0 3 4 (44890116012942) false = box11132_4_gram3_left := by decide +kernel

private def box11132_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram2_left 0 0 3 4 (44890116012942) true).map Grid.toRows)
private def box11132_4_gram3_right : Option (Grid 12) := box11132_4_gram3_rightRows.map Grid.ofRows
private theorem box11132_4_gram3_right_eq : splitChild? row11132Orientation.signs box11132_4_gram2_left 0 0 3 4 (44890116012942) true = box11132_4_gram3_right := by decide +kernel

private theorem box11132_4_gram4_run : box11132_4_gram3_left.bind (run row11132Orientation.signs 0 0x0) = box11132_4_gram3_left :=
  run_from_zero row11132Orientation.signs 0 box11132_4_gram3_left

private def box11132_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram3_left 0 0 4 7 (-185399422494051) false).map Grid.toRows)
private def box11132_4_gram4_left : Option (Grid 12) := box11132_4_gram4_leftRows.map Grid.ofRows
private theorem box11132_4_gram4_left_eq : splitChild? row11132Orientation.signs box11132_4_gram3_left 0 0 4 7 (-185399422494051) false = box11132_4_gram4_left := by decide +kernel

private def box11132_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram3_left 0 0 4 7 (-185399422494051) true).map Grid.toRows)
private def box11132_4_gram4_right : Option (Grid 12) := box11132_4_gram4_rightRows.map Grid.ofRows
private theorem box11132_4_gram4_right_eq : splitChild? row11132Orientation.signs box11132_4_gram3_left 0 0 4 7 (-185399422494051) true = box11132_4_gram4_right := by decide +kernel

private def box11132_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram4_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_4_gram5_run0 : Option (Grid 12) := box11132_4_gram5_run0Rows.map Grid.ofRows
private theorem box11132_4_gram5_run0_eq : (box11132_4_gram4_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_4_gram5_run0 := by decide +kernel

private theorem box11132_4_gram5_run : box11132_4_gram4_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_4_gram5_run0 :=
  box11132_4_gram5_run0_eq

def box11132_4_gram5 : Tree 12 := .close 1 0x7041
private theorem box11132_4_gram5_checked : box11132_4_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11132_4_gram5_run (by decide +kernel)

private def box11132_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram4_right.bind (run row11132Orientation.signs 4 0xa964a697a6749764))).map Grid.toRows)
private def box11132_4_gram6_run0 : Option (Grid 12) := box11132_4_gram6_run0Rows.map Grid.ofRows
private theorem box11132_4_gram6_run0_eq : (box11132_4_gram4_right.bind (run row11132Orientation.signs 4 0xa964a697a6749764)) = box11132_4_gram6_run0 := by decide +kernel

private theorem box11132_4_gram6_run : box11132_4_gram4_right.bind (run row11132Orientation.signs 4 0xa964a697a6749764) = box11132_4_gram6_run0 :=
  box11132_4_gram6_run0_eq

private def box11132_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram6_run0 0 0 3 4 (31397527970426) false).map Grid.toRows)
private def box11132_4_gram6_left : Option (Grid 12) := box11132_4_gram6_leftRows.map Grid.ofRows
private theorem box11132_4_gram6_left_eq : splitChild? row11132Orientation.signs box11132_4_gram6_run0 0 0 3 4 (31397527970426) false = box11132_4_gram6_left := by decide +kernel

private def box11132_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram6_run0 0 0 3 4 (31397527970426) true).map Grid.toRows)
private def box11132_4_gram6_right : Option (Grid 12) := box11132_4_gram6_rightRows.map Grid.ofRows
private theorem box11132_4_gram6_right_eq : splitChild? row11132Orientation.signs box11132_4_gram6_run0 0 0 3 4 (31397527970426) true = box11132_4_gram6_right := by decide +kernel

private def box11132_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram6_left.bind (run row11132Orientation.signs 8 0x3240214084b998a78743714393414031))).map Grid.toRows)
private def box11132_4_gram7_run0 : Option (Grid 12) := box11132_4_gram7_run0Rows.map Grid.ofRows
private theorem box11132_4_gram7_run0_eq : (box11132_4_gram6_left.bind (run row11132Orientation.signs 8 0x3240214084b998a78743714393414031)) = box11132_4_gram7_run0 := by decide +kernel

private theorem box11132_4_gram7_run : box11132_4_gram6_left.bind (run row11132Orientation.signs 8 0x3240214084b998a78743714393414031) = box11132_4_gram7_run0 :=
  box11132_4_gram7_run0_eq

private def box11132_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram7_run0 0 0 4 7 (-175281602404488) false).map Grid.toRows)
private def box11132_4_gram7_left : Option (Grid 12) := box11132_4_gram7_leftRows.map Grid.ofRows
private theorem box11132_4_gram7_left_eq : splitChild? row11132Orientation.signs box11132_4_gram7_run0 0 0 4 7 (-175281602404488) false = box11132_4_gram7_left := by decide +kernel

private def box11132_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram7_run0 0 0 4 7 (-175281602404488) true).map Grid.toRows)
private def box11132_4_gram7_right : Option (Grid 12) := box11132_4_gram7_rightRows.map Grid.ofRows
private theorem box11132_4_gram7_right_eq : splitChild? row11132Orientation.signs box11132_4_gram7_run0 0 0 4 7 (-175281602404488) true = box11132_4_gram7_right := by decide +kernel

private def box11132_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram7_left.bind (run row11132Orientation.signs 19 0xb394b384b493b48384b998a7b394b384a964b493934184b9b39898a7a974a674937491749764))).map Grid.toRows)
private def box11132_4_gram8_run0 : Option (Grid 12) := box11132_4_gram8_run0Rows.map Grid.ofRows
private theorem box11132_4_gram8_run0_eq : (box11132_4_gram7_left.bind (run row11132Orientation.signs 19 0xb394b384b493b48384b998a7b394b384a964b493934184b9b39898a7a974a674937491749764)) = box11132_4_gram8_run0 := by decide +kernel

private theorem box11132_4_gram8_run : box11132_4_gram7_left.bind (run row11132Orientation.signs 19 0xb394b384b493b48384b998a7b394b384a964b493934184b9b39898a7a974a674937491749764) = box11132_4_gram8_run0 :=
  box11132_4_gram8_run0_eq

def box11132_4_gram8 : Tree 12 := .close 19 0xb394b384b493b48384b998a7b394b384a964b493934184b9b39898a7a974a674937491749764
private theorem box11132_4_gram8_checked : box11132_4_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box11132_4_gram8_run (by decide +kernel)

private def box11132_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram7_right.bind (run row11132Orientation.signs 32 0x32a993b892b832a898a7a296927682a598b487a485a4b394a384b284a284a274b49382437261218084b9b39898a793a782b5a384a964b24382438143804384b985a9b498b39898a75497a974a67493749764))).map Grid.toRows)
private def box11132_4_gram9_run0 : Option (Grid 12) := box11132_4_gram9_run0Rows.map Grid.ofRows
private theorem box11132_4_gram9_run0_eq : (box11132_4_gram7_right.bind (run row11132Orientation.signs 32 0x32a993b892b832a898a7a296927682a598b487a485a4b394a384b284a284a274b49382437261218084b9b39898a793a782b5a384a964b24382438143804384b985a9b498b39898a75497a974a67493749764)) = box11132_4_gram9_run0 := by decide +kernel

private def box11132_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram9_run0.bind (run row11132Orientation.signs 9 0x32a993b892b832a898a7a296927682a598b4))).map Grid.toRows)
private def box11132_4_gram9_run32 : Option (Grid 12) := box11132_4_gram9_run32Rows.map Grid.ofRows
private theorem box11132_4_gram9_run32_eq : (box11132_4_gram9_run0.bind (run row11132Orientation.signs 9 0x32a993b892b832a898a7a296927682a598b4)) = box11132_4_gram9_run32 := by decide +kernel

private theorem box11132_4_gram9_run : box11132_4_gram7_right.bind (run row11132Orientation.signs 41 0x32a993b892b832a898a7a296927682a598b487a485a4b394a384b284a284a274b49382437261218084b9b39898a793a782b5a384a964b24382438143804384b985a9b498b39898a75497a974a67493749764) = box11132_4_gram9_run32 :=
  run_from_eq row11132Orientation.signs 32 9 0x32a993b892b832a898a7a296927682a598b487a485a4b394a384b284a284a274b49382437261218084b9b39898a793a782b5a384a964b24382438143804384b985a9b498b39898a75497a974a67493749764 box11132_4_gram9_run0_eq (box11132_4_gram9_run32_eq)

def box11132_4_gram9 : Tree 12 := .close 41 0x32a993b892b832a898a7a296927682a598b487a485a4b394a384b284a284a274b49382437261218084b9b39898a793a782b5a384a964b24382438143804384b985a9b498b39898a75497a974a67493749764
private theorem box11132_4_gram9_checked : box11132_4_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram9_run (by decide +kernel)

def box11132_4_gram7 : Tree 12 := .split 8 0x3240214084b998a78743714393414031 4 7 (-175281602404488) box11132_4_gram8 box11132_4_gram9
private theorem box11132_4_gram7_checked : box11132_4_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box11132_4_gram7_run box11132_4_gram7_left_eq box11132_4_gram7_right_eq box11132_4_gram8_checked box11132_4_gram9_checked

private def box11132_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram6_right.bind (run row11132Orientation.signs 3 0x324087434031))).map Grid.toRows)
private def box11132_4_gram10_run0 : Option (Grid 12) := box11132_4_gram10_run0Rows.map Grid.ofRows
private theorem box11132_4_gram10_run0_eq : (box11132_4_gram6_right.bind (run row11132Orientation.signs 3 0x324087434031)) = box11132_4_gram10_run0 := by decide +kernel

private theorem box11132_4_gram10_run : box11132_4_gram6_right.bind (run row11132Orientation.signs 3 0x324087434031) = box11132_4_gram10_run0 :=
  box11132_4_gram10_run0_eq

private def box11132_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram10_run0 0 0 4 7 (-175281602404488) false).map Grid.toRows)
private def box11132_4_gram10_left : Option (Grid 12) := box11132_4_gram10_leftRows.map Grid.ofRows
private theorem box11132_4_gram10_left_eq : splitChild? row11132Orientation.signs box11132_4_gram10_run0 0 0 4 7 (-175281602404488) false = box11132_4_gram10_left := by decide +kernel

private def box11132_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram10_run0 0 0 4 7 (-175281602404488) true).map Grid.toRows)
private def box11132_4_gram10_right : Option (Grid 12) := box11132_4_gram10_rightRows.map Grid.ofRows
private theorem box11132_4_gram10_right_eq : splitChild? row11132Orientation.signs box11132_4_gram10_run0 0 0 4 7 (-175281602404488) true = box11132_4_gram10_right := by decide +kernel

private def box11132_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram10_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_4_gram11_run0 : Option (Grid 12) := box11132_4_gram11_run0Rows.map Grid.ofRows
private theorem box11132_4_gram11_run0_eq : (box11132_4_gram10_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_4_gram11_run0 := by decide +kernel

private theorem box11132_4_gram11_run : box11132_4_gram10_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_4_gram11_run0 :=
  box11132_4_gram11_run0_eq

def box11132_4_gram11 : Tree 12 := .close 1 0x7043
private theorem box11132_4_gram11_checked : box11132_4_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box11132_4_gram11_run (by decide +kernel)

private def box11132_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram10_right.bind (run row11132Orientation.signs 10 0x82a5824384b985a998a7a2969276a67497647243))).map Grid.toRows)
private def box11132_4_gram12_run0 : Option (Grid 12) := box11132_4_gram12_run0Rows.map Grid.ofRows
private theorem box11132_4_gram12_run0_eq : (box11132_4_gram10_right.bind (run row11132Orientation.signs 10 0x82a5824384b985a998a7a2969276a67497647243)) = box11132_4_gram12_run0 := by decide +kernel

private theorem box11132_4_gram12_run : box11132_4_gram10_right.bind (run row11132Orientation.signs 10 0x82a5824384b985a998a7a2969276a67497647243) = box11132_4_gram12_run0 :=
  box11132_4_gram12_run0_eq

def box11132_4_gram12 : Tree 12 := .close 10 0x82a5824384b985a998a7a2969276a67497647243
private theorem box11132_4_gram12_checked : box11132_4_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram12_run (by decide +kernel)

def box11132_4_gram10 : Tree 12 := .split 3 0x324087434031 4 7 (-175281602404488) box11132_4_gram11 box11132_4_gram12
private theorem box11132_4_gram10_checked : box11132_4_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box11132_4_gram10_run box11132_4_gram10_left_eq box11132_4_gram10_right_eq box11132_4_gram11_checked box11132_4_gram12_checked

def box11132_4_gram6 : Tree 12 := .split 4 0xa964a697a6749764 3 4 (31397527970426) box11132_4_gram7 box11132_4_gram10
private theorem box11132_4_gram6_checked : box11132_4_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box11132_4_gram6_run box11132_4_gram6_left_eq box11132_4_gram6_right_eq box11132_4_gram7_checked box11132_4_gram10_checked

def box11132_4_gram4 : Tree 12 := .split 0 0x0 4 7 (-185399422494051) box11132_4_gram5 box11132_4_gram6
private theorem box11132_4_gram4_checked : box11132_4_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box11132_4_gram4_run box11132_4_gram4_left_eq box11132_4_gram4_right_eq box11132_4_gram5_checked box11132_4_gram6_checked

private def box11132_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram3_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_4_gram13_run0 : Option (Grid 12) := box11132_4_gram13_run0Rows.map Grid.ofRows
private theorem box11132_4_gram13_run0_eq : (box11132_4_gram3_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_4_gram13_run0 := by decide +kernel

private theorem box11132_4_gram13_run : box11132_4_gram3_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_4_gram13_run0 :=
  box11132_4_gram13_run0_eq

def box11132_4_gram13 : Tree 12 := .close 1 0x7043
private theorem box11132_4_gram13_checked : box11132_4_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram13_run (by decide +kernel)

def box11132_4_gram3 : Tree 12 := .split 0 0x0 3 4 (44890116012942) box11132_4_gram4 box11132_4_gram13
private theorem box11132_4_gram3_checked : box11132_4_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box11132_4_gram3_run box11132_4_gram3_left_eq box11132_4_gram3_right_eq box11132_4_gram4_checked box11132_4_gram13_checked

private theorem box11132_4_gram14_run : box11132_4_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_4_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_4_gram2_right

private def box11132_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram2_right 0 0 3 4 (44890116012942) false).map Grid.toRows)
private def box11132_4_gram14_left : Option (Grid 12) := box11132_4_gram14_leftRows.map Grid.ofRows
private theorem box11132_4_gram14_left_eq : splitChild? row11132Orientation.signs box11132_4_gram2_right 0 0 3 4 (44890116012942) false = box11132_4_gram14_left := by decide +kernel

private def box11132_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram2_right 0 0 3 4 (44890116012942) true).map Grid.toRows)
private def box11132_4_gram14_right : Option (Grid 12) := box11132_4_gram14_rightRows.map Grid.ofRows
private theorem box11132_4_gram14_right_eq : splitChild? row11132Orientation.signs box11132_4_gram2_right 0 0 3 4 (44890116012942) true = box11132_4_gram14_right := by decide +kernel

private theorem box11132_4_gram15_run : box11132_4_gram14_left.bind (run row11132Orientation.signs 0 0x0) = box11132_4_gram14_left :=
  run_from_zero row11132Orientation.signs 0 box11132_4_gram14_left

private def box11132_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram14_left 0 0 4 7 (-144928142135799) false).map Grid.toRows)
private def box11132_4_gram15_left : Option (Grid 12) := box11132_4_gram15_leftRows.map Grid.ofRows
private theorem box11132_4_gram15_left_eq : splitChild? row11132Orientation.signs box11132_4_gram14_left 0 0 4 7 (-144928142135799) false = box11132_4_gram15_left := by decide +kernel

private def box11132_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram14_left 0 0 4 7 (-144928142135799) true).map Grid.toRows)
private def box11132_4_gram15_right : Option (Grid 12) := box11132_4_gram15_rightRows.map Grid.ofRows
private theorem box11132_4_gram15_right_eq : splitChild? row11132Orientation.signs box11132_4_gram14_left 0 0 4 7 (-144928142135799) true = box11132_4_gram15_right := by decide +kernel

private def box11132_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram15_left.bind (run row11132Orientation.signs 4 0xa964a67493749764))).map Grid.toRows)
private def box11132_4_gram16_run0 : Option (Grid 12) := box11132_4_gram16_run0Rows.map Grid.ofRows
private theorem box11132_4_gram16_run0_eq : (box11132_4_gram15_left.bind (run row11132Orientation.signs 4 0xa964a67493749764)) = box11132_4_gram16_run0 := by decide +kernel

private theorem box11132_4_gram16_run : box11132_4_gram15_left.bind (run row11132Orientation.signs 4 0xa964a67493749764) = box11132_4_gram16_run0 :=
  box11132_4_gram16_run0_eq

private def box11132_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram16_run0 0 0 3 4 (31397527970426) false).map Grid.toRows)
private def box11132_4_gram16_left : Option (Grid 12) := box11132_4_gram16_leftRows.map Grid.ofRows
private theorem box11132_4_gram16_left_eq : splitChild? row11132Orientation.signs box11132_4_gram16_run0 0 0 3 4 (31397527970426) false = box11132_4_gram16_left := by decide +kernel

private def box11132_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram16_run0 0 0 3 4 (31397527970426) true).map Grid.toRows)
private def box11132_4_gram16_right : Option (Grid 12) := box11132_4_gram16_rightRows.map Grid.ofRows
private theorem box11132_4_gram16_right_eq : splitChild? row11132Orientation.signs box11132_4_gram16_run0 0 0 3 4 (31397527970426) true = box11132_4_gram16_right := by decide +kernel

private def box11132_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram16_left.bind (run row11132Orientation.signs 6 0x84b998a78743864393416341))).map Grid.toRows)
private def box11132_4_gram17_run0 : Option (Grid 12) := box11132_4_gram17_run0Rows.map Grid.ofRows
private theorem box11132_4_gram17_run0_eq : (box11132_4_gram16_left.bind (run row11132Orientation.signs 6 0x84b998a78743864393416341)) = box11132_4_gram17_run0 := by decide +kernel

private theorem box11132_4_gram17_run : box11132_4_gram16_left.bind (run row11132Orientation.signs 6 0x84b998a78743864393416341) = box11132_4_gram17_run0 :=
  box11132_4_gram17_run0_eq

private def box11132_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram17_run0 0 0 4 7 (-155045962225362) false).map Grid.toRows)
private def box11132_4_gram17_left : Option (Grid 12) := box11132_4_gram17_leftRows.map Grid.ofRows
private theorem box11132_4_gram17_left_eq : splitChild? row11132Orientation.signs box11132_4_gram17_run0 0 0 4 7 (-155045962225362) false = box11132_4_gram17_left := by decide +kernel

private def box11132_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram17_run0 0 0 4 7 (-155045962225362) true).map Grid.toRows)
private def box11132_4_gram17_right : Option (Grid 12) := box11132_4_gram17_rightRows.map Grid.ofRows
private theorem box11132_4_gram17_right_eq : splitChild? row11132Orientation.signs box11132_4_gram17_run0 0 0 4 7 (-155045962225362) true = box11132_4_gram17_right := by decide +kernel

private def box11132_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram17_left.bind (run row11132Orientation.signs 10 0x84b998a7a964876484b998a786a7a974a6749764))).map Grid.toRows)
private def box11132_4_gram18_run0 : Option (Grid 12) := box11132_4_gram18_run0Rows.map Grid.ofRows
private theorem box11132_4_gram18_run0_eq : (box11132_4_gram17_left.bind (run row11132Orientation.signs 10 0x84b998a7a964876484b998a786a7a974a6749764)) = box11132_4_gram18_run0 := by decide +kernel

private theorem box11132_4_gram18_run : box11132_4_gram17_left.bind (run row11132Orientation.signs 10 0x84b998a7a964876484b998a786a7a974a6749764) = box11132_4_gram18_run0 :=
  box11132_4_gram18_run0_eq

def box11132_4_gram18 : Tree 12 := .close 10 0x84b998a7a964876484b998a786a7a974a6749764
private theorem box11132_4_gram18_checked : box11132_4_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box11132_4_gram18_run (by decide +kernel)

private def box11132_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram17_right.bind (run row11132Orientation.signs 12 0x647343b9b39898a793a763a7a387a376a974a67497648743))).map Grid.toRows)
private def box11132_4_gram19_run0 : Option (Grid 12) := box11132_4_gram19_run0Rows.map Grid.ofRows
private theorem box11132_4_gram19_run0_eq : (box11132_4_gram17_right.bind (run row11132Orientation.signs 12 0x647343b9b39898a793a763a7a387a376a974a67497648743)) = box11132_4_gram19_run0 := by decide +kernel

private theorem box11132_4_gram19_run : box11132_4_gram17_right.bind (run row11132Orientation.signs 12 0x647343b9b39898a793a763a7a387a376a974a67497648743) = box11132_4_gram19_run0 :=
  box11132_4_gram19_run0_eq

def box11132_4_gram19 : Tree 12 := .close 12 0x647343b9b39898a793a763a7a387a376a974a67497648743
private theorem box11132_4_gram19_checked : box11132_4_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram19_run (by decide +kernel)

def box11132_4_gram17 : Tree 12 := .split 6 0x84b998a78743864393416341 4 7 (-155045962225362) box11132_4_gram18 box11132_4_gram19
private theorem box11132_4_gram17_checked : box11132_4_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box11132_4_gram17_run box11132_4_gram17_left_eq box11132_4_gram17_right_eq box11132_4_gram18_checked box11132_4_gram19_checked

private def box11132_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram16_right.bind (run row11132Orientation.signs 12 0x5362a38463849243324084b985a998a786a7936487434031))).map Grid.toRows)
private def box11132_4_gram20_run0 : Option (Grid 12) := box11132_4_gram20_run0Rows.map Grid.ofRows
private theorem box11132_4_gram20_run0_eq : (box11132_4_gram16_right.bind (run row11132Orientation.signs 12 0x5362a38463849243324084b985a998a786a7936487434031)) = box11132_4_gram20_run0 := by decide +kernel

private theorem box11132_4_gram20_run : box11132_4_gram16_right.bind (run row11132Orientation.signs 12 0x5362a38463849243324084b985a998a786a7936487434031) = box11132_4_gram20_run0 :=
  box11132_4_gram20_run0_eq

private def box11132_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram20_run0 0 0 4 7 (-155045962225362) false).map Grid.toRows)
private def box11132_4_gram20_left : Option (Grid 12) := box11132_4_gram20_leftRows.map Grid.ofRows
private theorem box11132_4_gram20_left_eq : splitChild? row11132Orientation.signs box11132_4_gram20_run0 0 0 4 7 (-155045962225362) false = box11132_4_gram20_left := by decide +kernel

private def box11132_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram20_run0 0 0 4 7 (-155045962225362) true).map Grid.toRows)
private def box11132_4_gram20_right : Option (Grid 12) := box11132_4_gram20_rightRows.map Grid.ofRows
private theorem box11132_4_gram20_right_eq : splitChild? row11132Orientation.signs box11132_4_gram20_run0 0 0 4 7 (-155045962225362) true = box11132_4_gram20_right := by decide +kernel

private def box11132_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram20_left.bind (run row11132Orientation.signs 19 0x82b58543b24382435362543284b953a8b498b39898a765a793a75497a974a674a37497648743))).map Grid.toRows)
private def box11132_4_gram21_run0 : Option (Grid 12) := box11132_4_gram21_run0Rows.map Grid.ofRows
private theorem box11132_4_gram21_run0_eq : (box11132_4_gram20_left.bind (run row11132Orientation.signs 19 0x82b58543b24382435362543284b953a8b498b39898a765a793a75497a974a674a37497648743)) = box11132_4_gram21_run0 := by decide +kernel

private theorem box11132_4_gram21_run : box11132_4_gram20_left.bind (run row11132Orientation.signs 19 0x82b58543b24382435362543284b953a8b498b39898a765a793a75497a974a674a37497648743) = box11132_4_gram21_run0 :=
  box11132_4_gram21_run0_eq

def box11132_4_gram21 : Tree 12 := .close 19 0x82b58543b24382435362543284b953a8b498b39898a765a793a75497a974a674a37497648743
private theorem box11132_4_gram21_checked : box11132_4_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box11132_4_gram21_run (by decide +kernel)

private def box11132_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram20_right.bind (run row11132Orientation.signs 13 0x82b992b882b5b243824384b985a9b498b39898a793a7a9749764))).map Grid.toRows)
private def box11132_4_gram22_run0 : Option (Grid 12) := box11132_4_gram22_run0Rows.map Grid.ofRows
private theorem box11132_4_gram22_run0_eq : (box11132_4_gram20_right.bind (run row11132Orientation.signs 13 0x82b992b882b5b243824384b985a9b498b39898a793a7a9749764)) = box11132_4_gram22_run0 := by decide +kernel

private theorem box11132_4_gram22_run : box11132_4_gram20_right.bind (run row11132Orientation.signs 13 0x82b992b882b5b243824384b985a9b498b39898a793a7a9749764) = box11132_4_gram22_run0 :=
  box11132_4_gram22_run0_eq

def box11132_4_gram22 : Tree 12 := .close 13 0x82b992b882b5b243824384b985a9b498b39898a793a7a9749764
private theorem box11132_4_gram22_checked : box11132_4_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram22_run (by decide +kernel)

def box11132_4_gram20 : Tree 12 := .split 12 0x5362a38463849243324084b985a998a786a7936487434031 4 7 (-155045962225362) box11132_4_gram21 box11132_4_gram22
private theorem box11132_4_gram20_checked : box11132_4_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box11132_4_gram20_run box11132_4_gram20_left_eq box11132_4_gram20_right_eq box11132_4_gram21_checked box11132_4_gram22_checked

def box11132_4_gram16 : Tree 12 := .split 4 0xa964a67493749764 3 4 (31397527970426) box11132_4_gram17 box11132_4_gram20
private theorem box11132_4_gram16_checked : box11132_4_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box11132_4_gram16_run box11132_4_gram16_left_eq box11132_4_gram16_right_eq box11132_4_gram17_checked box11132_4_gram20_checked

private def box11132_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram15_right.bind (run row11132Orientation.signs 5 0x82a5a296a964a6749764))).map Grid.toRows)
private def box11132_4_gram23_run0 : Option (Grid 12) := box11132_4_gram23_run0Rows.map Grid.ofRows
private theorem box11132_4_gram23_run0_eq : (box11132_4_gram15_right.bind (run row11132Orientation.signs 5 0x82a5a296a964a6749764)) = box11132_4_gram23_run0 := by decide +kernel

private theorem box11132_4_gram23_run : box11132_4_gram15_right.bind (run row11132Orientation.signs 5 0x82a5a296a964a6749764) = box11132_4_gram23_run0 :=
  box11132_4_gram23_run0_eq

private def box11132_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram23_run0 0 0 3 4 (31397527970426) false).map Grid.toRows)
private def box11132_4_gram23_left : Option (Grid 12) := box11132_4_gram23_leftRows.map Grid.ofRows
private theorem box11132_4_gram23_left_eq : splitChild? row11132Orientation.signs box11132_4_gram23_run0 0 0 3 4 (31397527970426) false = box11132_4_gram23_left := by decide +kernel

private def box11132_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram23_run0 0 0 3 4 (31397527970426) true).map Grid.toRows)
private def box11132_4_gram23_right : Option (Grid 12) := box11132_4_gram23_rightRows.map Grid.ofRows
private theorem box11132_4_gram23_right_eq : splitChild? row11132Orientation.signs box11132_4_gram23_run0 0 0 3 4 (31397527970426) true = box11132_4_gram23_right := by decide +kernel

private def box11132_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram23_left.bind (run row11132Orientation.signs 6 0x4376637463a7a38787436341))).map Grid.toRows)
private def box11132_4_gram24_run0 : Option (Grid 12) := box11132_4_gram24_run0Rows.map Grid.ofRows
private theorem box11132_4_gram24_run0_eq : (box11132_4_gram23_left.bind (run row11132Orientation.signs 6 0x4376637463a7a38787436341)) = box11132_4_gram24_run0 := by decide +kernel

private theorem box11132_4_gram24_run : box11132_4_gram23_left.bind (run row11132Orientation.signs 6 0x4376637463a7a38787436341) = box11132_4_gram24_run0 :=
  box11132_4_gram24_run0_eq

def box11132_4_gram24 : Tree 12 := .close 6 0x4376637463a7a38787436341
private theorem box11132_4_gram24_checked : box11132_4_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box11132_4_gram24_run (by decide +kernel)

private def box11132_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram23_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031))).map Grid.toRows)
private def box11132_4_gram25_run0 : Option (Grid 12) := box11132_4_gram25_run0Rows.map Grid.ofRows
private theorem box11132_4_gram25_run0_eq : (box11132_4_gram23_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031)) = box11132_4_gram25_run0 := by decide +kernel

private theorem box11132_4_gram25_run : box11132_4_gram23_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031) = box11132_4_gram25_run0 :=
  box11132_4_gram25_run0_eq

def box11132_4_gram25 : Tree 12 := .close 8 0x84b9b482824084b998a7874380434031
private theorem box11132_4_gram25_checked : box11132_4_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram25_run (by decide +kernel)

def box11132_4_gram23 : Tree 12 := .split 5 0x82a5a296a964a6749764 3 4 (31397527970426) box11132_4_gram24 box11132_4_gram25
private theorem box11132_4_gram23_checked : box11132_4_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box11132_4_gram23_run box11132_4_gram23_left_eq box11132_4_gram23_right_eq box11132_4_gram24_checked box11132_4_gram25_checked

def box11132_4_gram15 : Tree 12 := .split 0 0x0 4 7 (-144928142135799) box11132_4_gram16 box11132_4_gram23
private theorem box11132_4_gram15_checked : box11132_4_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box11132_4_gram15_run box11132_4_gram15_left_eq box11132_4_gram15_right_eq box11132_4_gram16_checked box11132_4_gram23_checked

private def box11132_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram14_right.bind (run row11132Orientation.signs 2 0x87434031))).map Grid.toRows)
private def box11132_4_gram26_run0 : Option (Grid 12) := box11132_4_gram26_run0Rows.map Grid.ofRows
private theorem box11132_4_gram26_run0_eq : (box11132_4_gram14_right.bind (run row11132Orientation.signs 2 0x87434031)) = box11132_4_gram26_run0 := by decide +kernel

private theorem box11132_4_gram26_run : box11132_4_gram14_right.bind (run row11132Orientation.signs 2 0x87434031) = box11132_4_gram26_run0 :=
  box11132_4_gram26_run0_eq

private def box11132_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram26_run0 0 0 4 7 (-144928142135799) false).map Grid.toRows)
private def box11132_4_gram26_left : Option (Grid 12) := box11132_4_gram26_leftRows.map Grid.ofRows
private theorem box11132_4_gram26_left_eq : splitChild? row11132Orientation.signs box11132_4_gram26_run0 0 0 4 7 (-144928142135799) false = box11132_4_gram26_left := by decide +kernel

private def box11132_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram26_run0 0 0 4 7 (-144928142135799) true).map Grid.toRows)
private def box11132_4_gram26_right : Option (Grid 12) := box11132_4_gram26_rightRows.map Grid.ofRows
private theorem box11132_4_gram26_right_eq : splitChild? row11132Orientation.signs box11132_4_gram26_run0 0 0 4 7 (-144928142135799) true = box11132_4_gram26_right := by decide +kernel

private def box11132_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram26_left.bind (run row11132Orientation.signs 9 0x82a584b985a998a7a296a964a67497648743))).map Grid.toRows)
private def box11132_4_gram27_run0 : Option (Grid 12) := box11132_4_gram27_run0Rows.map Grid.ofRows
private theorem box11132_4_gram27_run0_eq : (box11132_4_gram26_left.bind (run row11132Orientation.signs 9 0x82a584b985a998a7a296a964a67497648743)) = box11132_4_gram27_run0 := by decide +kernel

private theorem box11132_4_gram27_run : box11132_4_gram26_left.bind (run row11132Orientation.signs 9 0x82a584b985a998a7a296a964a67497648743) = box11132_4_gram27_run0 :=
  box11132_4_gram27_run0_eq

private def box11132_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram27_run0 0 0 3 4 (58382704055458) false).map Grid.toRows)
private def box11132_4_gram27_left : Option (Grid 12) := box11132_4_gram27_leftRows.map Grid.ofRows
private theorem box11132_4_gram27_left_eq : splitChild? row11132Orientation.signs box11132_4_gram27_run0 0 0 3 4 (58382704055458) false = box11132_4_gram27_left := by decide +kernel

private def box11132_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram27_run0 0 0 3 4 (58382704055458) true).map Grid.toRows)
private def box11132_4_gram27_right : Option (Grid 12) := box11132_4_gram27_rightRows.map Grid.ofRows
private theorem box11132_4_gram27_right_eq : splitChild? row11132Orientation.signs box11132_4_gram27_run0 0 0 3 4 (58382704055458) true = box11132_4_gram27_right := by decide +kernel

private def box11132_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram27_left.bind (run row11132Orientation.signs 6 0x84b9b4828240b25480434031))).map Grid.toRows)
private def box11132_4_gram28_run0 : Option (Grid 12) := box11132_4_gram28_run0Rows.map Grid.ofRows
private theorem box11132_4_gram28_run0_eq : (box11132_4_gram27_left.bind (run row11132Orientation.signs 6 0x84b9b4828240b25480434031)) = box11132_4_gram28_run0 := by decide +kernel

private theorem box11132_4_gram28_run : box11132_4_gram27_left.bind (run row11132Orientation.signs 6 0x84b9b4828240b25480434031) = box11132_4_gram28_run0 :=
  box11132_4_gram28_run0_eq

def box11132_4_gram28 : Tree 12 := .close 6 0x84b9b4828240b25480434031
private theorem box11132_4_gram28_checked : box11132_4_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box11132_4_gram28_run (by decide +kernel)

private def box11132_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram27_right.bind (run row11132Orientation.signs 24 0x82a5a2748573a25372435362653282403240743084b965a853a898a786a763a76394a374937487437043536240313240))).map Grid.toRows)
private def box11132_4_gram29_run0 : Option (Grid 12) := box11132_4_gram29_run0Rows.map Grid.ofRows
private theorem box11132_4_gram29_run0_eq : (box11132_4_gram27_right.bind (run row11132Orientation.signs 24 0x82a5a2748573a25372435362653282403240743084b965a853a898a786a763a76394a374937487437043536240313240)) = box11132_4_gram29_run0 := by decide +kernel

private theorem box11132_4_gram29_run : box11132_4_gram27_right.bind (run row11132Orientation.signs 24 0x82a5a2748573a25372435362653282403240743084b965a853a898a786a763a76394a374937487437043536240313240) = box11132_4_gram29_run0 :=
  box11132_4_gram29_run0_eq

def box11132_4_gram29 : Tree 12 := .close 24 0x82a5a2748573a25372435362653282403240743084b965a853a898a786a763a76394a374937487437043536240313240
private theorem box11132_4_gram29_checked : box11132_4_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram29_run (by decide +kernel)

def box11132_4_gram27 : Tree 12 := .split 9 0x82a584b985a998a7a296a964a67497648743 3 4 (58382704055458) box11132_4_gram28 box11132_4_gram29
private theorem box11132_4_gram27_checked : box11132_4_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box11132_4_gram27_run box11132_4_gram27_left_eq box11132_4_gram27_right_eq box11132_4_gram28_checked box11132_4_gram29_checked

private def box11132_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram26_right.bind (run row11132Orientation.signs 11 0x84b9b482824082a5804384b998a7a296a964a6749764))).map Grid.toRows)
private def box11132_4_gram30_run0 : Option (Grid 12) := box11132_4_gram30_run0Rows.map Grid.ofRows
private theorem box11132_4_gram30_run0_eq : (box11132_4_gram26_right.bind (run row11132Orientation.signs 11 0x84b9b482824082a5804384b998a7a296a964a6749764)) = box11132_4_gram30_run0 := by decide +kernel

private theorem box11132_4_gram30_run : box11132_4_gram26_right.bind (run row11132Orientation.signs 11 0x84b9b482824082a5804384b998a7a296a964a6749764) = box11132_4_gram30_run0 :=
  box11132_4_gram30_run0_eq

def box11132_4_gram30 : Tree 12 := .close 11 0x84b9b482824082a5804384b998a7a296a964a6749764
private theorem box11132_4_gram30_checked : box11132_4_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram30_run (by decide +kernel)

def box11132_4_gram26 : Tree 12 := .split 2 0x87434031 4 7 (-144928142135799) box11132_4_gram27 box11132_4_gram30
private theorem box11132_4_gram26_checked : box11132_4_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box11132_4_gram26_run box11132_4_gram26_left_eq box11132_4_gram26_right_eq box11132_4_gram27_checked box11132_4_gram30_checked

def box11132_4_gram14 : Tree 12 := .split 0 0x0 3 4 (44890116012942) box11132_4_gram15 box11132_4_gram26
private theorem box11132_4_gram14_checked : box11132_4_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_4_gram14_run box11132_4_gram14_left_eq box11132_4_gram14_right_eq box11132_4_gram15_checked box11132_4_gram26_checked

def box11132_4_gram2 : Tree 12 := .split 0 0x0 4 7 (-165163782314925) box11132_4_gram3 box11132_4_gram14
private theorem box11132_4_gram2_checked : box11132_4_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_4_gram2_run box11132_4_gram2_left_eq box11132_4_gram2_right_eq box11132_4_gram3_checked box11132_4_gram14_checked

private def box11132_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram1_right.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_4_gram31_run0 : Option (Grid 12) := box11132_4_gram31_run0Rows.map Grid.ofRows
private theorem box11132_4_gram31_run0_eq : (box11132_4_gram1_right.bind (run row11132Orientation.signs 1 0x8743)) = box11132_4_gram31_run0 := by decide +kernel

private theorem box11132_4_gram31_run : box11132_4_gram1_right.bind (run row11132Orientation.signs 1 0x8743) = box11132_4_gram31_run0 :=
  box11132_4_gram31_run0_eq

private def box11132_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram31_run0 0 0 3 4 (91249199962534) false).map Grid.toRows)
private def box11132_4_gram31_left : Option (Grid 12) := box11132_4_gram31_leftRows.map Grid.ofRows
private theorem box11132_4_gram31_left_eq : splitChild? row11132Orientation.signs box11132_4_gram31_run0 0 0 3 4 (91249199962534) false = box11132_4_gram31_left := by decide +kernel

private def box11132_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram31_run0 0 0 3 4 (91249199962534) true).map Grid.toRows)
private def box11132_4_gram31_right : Option (Grid 12) := box11132_4_gram31_rightRows.map Grid.ofRows
private theorem box11132_4_gram31_right_eq : splitChild? row11132Orientation.signs box11132_4_gram31_run0 0 0 3 4 (91249199962534) true = box11132_4_gram31_right := by decide +kernel

private def box11132_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram31_left.bind (run row11132Orientation.signs 10 0x84b998a7a9642143a67497643240743070434031))).map Grid.toRows)
private def box11132_4_gram32_run0 : Option (Grid 12) := box11132_4_gram32_run0Rows.map Grid.ofRows
private theorem box11132_4_gram32_run0_eq : (box11132_4_gram31_left.bind (run row11132Orientation.signs 10 0x84b998a7a9642143a67497643240743070434031)) = box11132_4_gram32_run0 := by decide +kernel

private theorem box11132_4_gram32_run : box11132_4_gram31_left.bind (run row11132Orientation.signs 10 0x84b998a7a9642143a67497643240743070434031) = box11132_4_gram32_run0 :=
  box11132_4_gram32_run0_eq

private def box11132_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram32_run0 0 0 4 7 (-140317605882854) false).map Grid.toRows)
private def box11132_4_gram32_left : Option (Grid 12) := box11132_4_gram32_leftRows.map Grid.ofRows
private theorem box11132_4_gram32_left_eq : splitChild? row11132Orientation.signs box11132_4_gram32_run0 0 0 4 7 (-140317605882854) false = box11132_4_gram32_left := by decide +kernel

private def box11132_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram32_run0 0 0 4 7 (-140317605882854) true).map Grid.toRows)
private def box11132_4_gram32_right : Option (Grid 12) := box11132_4_gram32_rightRows.map Grid.ofRows
private theorem box11132_4_gram32_right_eq : splitChild? row11132Orientation.signs box11132_4_gram32_run0 0 0 4 7 (-140317605882854) true = box11132_4_gram32_right := by decide +kernel

private def box11132_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram32_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_4_gram33_run0 : Option (Grid 12) := box11132_4_gram33_run0Rows.map Grid.ofRows
private theorem box11132_4_gram33_run0_eq : (box11132_4_gram32_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_4_gram33_run0 := by decide +kernel

private theorem box11132_4_gram33_run : box11132_4_gram32_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_4_gram33_run0 :=
  box11132_4_gram33_run0_eq

def box11132_4_gram33 : Tree 12 := .close 1 0x7043
private theorem box11132_4_gram33_checked : box11132_4_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box11132_4_gram33_run (by decide +kernel)

private def box11132_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram32_right.bind (run row11132Orientation.signs 25 0x81b991b8b186b694b194b1849184618498648143b482824084b9b49898a786a782a5a974a674a2749764b254726142312130))).map Grid.toRows)
private def box11132_4_gram34_run0 : Option (Grid 12) := box11132_4_gram34_run0Rows.map Grid.ofRows
private theorem box11132_4_gram34_run0_eq : (box11132_4_gram32_right.bind (run row11132Orientation.signs 25 0x81b991b8b186b694b194b1849184618498648143b482824084b9b49898a786a782a5a974a674a2749764b254726142312130)) = box11132_4_gram34_run0 := by decide +kernel

private theorem box11132_4_gram34_run : box11132_4_gram32_right.bind (run row11132Orientation.signs 25 0x81b991b8b186b694b194b1849184618498648143b482824084b9b49898a786a782a5a974a674a2749764b254726142312130) = box11132_4_gram34_run0 :=
  box11132_4_gram34_run0_eq

def box11132_4_gram34 : Tree 12 := .close 25 0x81b991b8b186b694b194b1849184618498648143b482824084b9b49898a786a782a5a974a674a2749764b254726142312130
private theorem box11132_4_gram34_checked : box11132_4_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram34_run (by decide +kernel)

def box11132_4_gram32 : Tree 12 := .split 10 0x84b998a7a9642143a67497643240743070434031 4 7 (-140317605882854) box11132_4_gram33 box11132_4_gram34
private theorem box11132_4_gram32_checked : box11132_4_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box11132_4_gram32_run box11132_4_gram32_left_eq box11132_4_gram32_right_eq box11132_4_gram33_checked box11132_4_gram34_checked

private def box11132_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram31_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_4_gram35_run0 : Option (Grid 12) := box11132_4_gram35_run0Rows.map Grid.ofRows
private theorem box11132_4_gram35_run0_eq : (box11132_4_gram31_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_4_gram35_run0 := by decide +kernel

private theorem box11132_4_gram35_run : box11132_4_gram31_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_4_gram35_run0 :=
  box11132_4_gram35_run0_eq

def box11132_4_gram35 : Tree 12 := .close 1 0x7043
private theorem box11132_4_gram35_checked : box11132_4_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram35_run (by decide +kernel)

def box11132_4_gram31 : Tree 12 := .split 1 0x8743 3 4 (91249199962534) box11132_4_gram32 box11132_4_gram35
private theorem box11132_4_gram31_checked : box11132_4_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11132_4_gram31_run box11132_4_gram31_left_eq box11132_4_gram31_right_eq box11132_4_gram32_checked box11132_4_gram35_checked

def box11132_4_gram1 : Tree 12 := .split 0 0x0 3 4 (71875292097975) box11132_4_gram2 box11132_4_gram31
private theorem box11132_4_gram1_checked : box11132_4_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_4_gram1_run box11132_4_gram1_left_eq box11132_4_gram1_right_eq box11132_4_gram2_checked box11132_4_gram31_checked

private def box11132_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram0_right.bind (run row11132Orientation.signs 3 0x547665a4a674))).map Grid.toRows)
private def box11132_4_gram36_run0 : Option (Grid 12) := box11132_4_gram36_run0Rows.map Grid.ofRows
private theorem box11132_4_gram36_run0_eq : (box11132_4_gram0_right.bind (run row11132Orientation.signs 3 0x547665a4a674)) = box11132_4_gram36_run0 := by decide +kernel

private theorem box11132_4_gram36_run : box11132_4_gram0_right.bind (run row11132Orientation.signs 3 0x547665a4a674) = box11132_4_gram36_run0 :=
  box11132_4_gram36_run0_eq

private def box11132_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram36_run0 0 0 3 4 (77689272699027) false).map Grid.toRows)
private def box11132_4_gram36_left : Option (Grid 12) := box11132_4_gram36_leftRows.map Grid.ofRows
private theorem box11132_4_gram36_left_eq : splitChild? row11132Orientation.signs box11132_4_gram36_run0 0 0 3 4 (77689272699027) false = box11132_4_gram36_left := by decide +kernel

private def box11132_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram36_run0 0 0 3 4 (77689272699027) true).map Grid.toRows)
private def box11132_4_gram36_right : Option (Grid 12) := box11132_4_gram36_rightRows.map Grid.ofRows
private theorem box11132_4_gram36_right_eq : splitChild? row11132Orientation.signs box11132_4_gram36_run0 0 0 3 4 (77689272699027) true = box11132_4_gram36_right := by decide +kernel

private theorem box11132_4_gram37_run : box11132_4_gram36_left.bind (run row11132Orientation.signs 0 0x0) = box11132_4_gram36_left :=
  run_from_zero row11132Orientation.signs 0 box11132_4_gram36_left

private def box11132_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram36_left 0 0 4 7 (-84221221598421) false).map Grid.toRows)
private def box11132_4_gram37_left : Option (Grid 12) := box11132_4_gram37_leftRows.map Grid.ofRows
private theorem box11132_4_gram37_left_eq : splitChild? row11132Orientation.signs box11132_4_gram36_left 0 0 4 7 (-84221221598421) false = box11132_4_gram37_left := by decide +kernel

private def box11132_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram36_left 0 0 4 7 (-84221221598421) true).map Grid.toRows)
private def box11132_4_gram37_right : Option (Grid 12) := box11132_4_gram37_rightRows.map Grid.ofRows
private theorem box11132_4_gram37_right_eq : splitChild? row11132Orientation.signs box11132_4_gram36_left 0 0 4 7 (-84221221598421) true = box11132_4_gram37_right := by decide +kernel

private def box11132_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram37_left.bind (run row11132Orientation.signs 4 0x82a5a6748574a274))).map Grid.toRows)
private def box11132_4_gram38_run0 : Option (Grid 12) := box11132_4_gram38_run0Rows.map Grid.ofRows
private theorem box11132_4_gram38_run0_eq : (box11132_4_gram37_left.bind (run row11132Orientation.signs 4 0x82a5a6748574a274)) = box11132_4_gram38_run0 := by decide +kernel

private theorem box11132_4_gram38_run : box11132_4_gram37_left.bind (run row11132Orientation.signs 4 0x82a5a6748574a274) = box11132_4_gram38_run0 :=
  box11132_4_gram38_run0_eq

private def box11132_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram38_run0 0 0 3 4 (47797106313468) false).map Grid.toRows)
private def box11132_4_gram38_left : Option (Grid 12) := box11132_4_gram38_leftRows.map Grid.ofRows
private theorem box11132_4_gram38_left_eq : splitChild? row11132Orientation.signs box11132_4_gram38_run0 0 0 3 4 (47797106313468) false = box11132_4_gram38_left := by decide +kernel

private def box11132_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram38_run0 0 0 3 4 (47797106313468) true).map Grid.toRows)
private def box11132_4_gram38_right : Option (Grid 12) := box11132_4_gram38_rightRows.map Grid.ofRows
private theorem box11132_4_gram38_right_eq : splitChild? row11132Orientation.signs box11132_4_gram38_run0 0 0 3 4 (47797106313468) true = box11132_4_gram38_right := by decide +kernel

private def box11132_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram38_left.bind (run row11132Orientation.signs 31 0x312032a8a387217682b58574724354a2874272612180213082103210a276217682b58574b254724332402140548772848274817387438243814380434031))).map Grid.toRows)
private def box11132_4_gram39_run0 : Option (Grid 12) := box11132_4_gram39_run0Rows.map Grid.ofRows
private theorem box11132_4_gram39_run0_eq : (box11132_4_gram38_left.bind (run row11132Orientation.signs 31 0x312032a8a387217682b58574724354a2874272612180213082103210a276217682b58574b254724332402140548772848274817387438243814380434031)) = box11132_4_gram39_run0 := by decide +kernel

private theorem box11132_4_gram39_run : box11132_4_gram38_left.bind (run row11132Orientation.signs 31 0x312032a8a387217682b58574724354a2874272612180213082103210a276217682b58574b254724332402140548772848274817387438243814380434031) = box11132_4_gram39_run0 :=
  box11132_4_gram39_run0_eq

def box11132_4_gram39 : Tree 12 := .close 31 0x312032a8a387217682b58574724354a2874272612180213082103210a276217682b58574b254724332402140548772848274817387438243814380434031
private theorem box11132_4_gram39_checked : box11132_4_gram39.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box11132_4_gram39_run (by decide +kernel)

private def box11132_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram38_right.bind (run row11132Orientation.signs 3 0x708487434031))).map Grid.toRows)
private def box11132_4_gram40_run0 : Option (Grid 12) := box11132_4_gram40_run0Rows.map Grid.ofRows
private theorem box11132_4_gram40_run0_eq : (box11132_4_gram38_right.bind (run row11132Orientation.signs 3 0x708487434031)) = box11132_4_gram40_run0 := by decide +kernel

private theorem box11132_4_gram40_run : box11132_4_gram38_right.bind (run row11132Orientation.signs 3 0x708487434031) = box11132_4_gram40_run0 :=
  box11132_4_gram40_run0_eq

private def box11132_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram40_run0 0 0 4 7 (-104456861777547) false).map Grid.toRows)
private def box11132_4_gram40_left : Option (Grid 12) := box11132_4_gram40_leftRows.map Grid.ofRows
private theorem box11132_4_gram40_left_eq : splitChild? row11132Orientation.signs box11132_4_gram40_run0 0 0 4 7 (-104456861777547) false = box11132_4_gram40_left := by decide +kernel

private def box11132_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram40_run0 0 0 4 7 (-104456861777547) true).map Grid.toRows)
private def box11132_4_gram40_right : Option (Grid 12) := box11132_4_gram40_rightRows.map Grid.ofRows
private theorem box11132_4_gram40_right_eq : splitChild? row11132Orientation.signs box11132_4_gram40_run0 0 0 4 7 (-104456861777547) true = box11132_4_gram40_right := by decide +kernel

private def box11132_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram40_left.bind (run row11132Orientation.signs 12 0x84b9b482824084b998a782a5a964a674a274976472648740))).map Grid.toRows)
private def box11132_4_gram41_run0 : Option (Grid 12) := box11132_4_gram41_run0Rows.map Grid.ofRows
private theorem box11132_4_gram41_run0_eq : (box11132_4_gram40_left.bind (run row11132Orientation.signs 12 0x84b9b482824084b998a782a5a964a674a274976472648740)) = box11132_4_gram41_run0 := by decide +kernel

private theorem box11132_4_gram41_run : box11132_4_gram40_left.bind (run row11132Orientation.signs 12 0x84b9b482824084b998a782a5a964a674a274976472648740) = box11132_4_gram41_run0 :=
  box11132_4_gram41_run0_eq

def box11132_4_gram41 : Tree 12 := .close 12 0x84b9b482824084b998a782a5a964a674a274976472648740
private theorem box11132_4_gram41_checked : box11132_4_gram41.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box11132_4_gram41_run (by decide +kernel)

private def box11132_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram40_right.bind (run row11132Orientation.signs 2 0x40737043))).map Grid.toRows)
private def box11132_4_gram42_run0 : Option (Grid 12) := box11132_4_gram42_run0Rows.map Grid.ofRows
private theorem box11132_4_gram42_run0_eq : (box11132_4_gram40_right.bind (run row11132Orientation.signs 2 0x40737043)) = box11132_4_gram42_run0 := by decide +kernel

private theorem box11132_4_gram42_run : box11132_4_gram40_right.bind (run row11132Orientation.signs 2 0x40737043) = box11132_4_gram42_run0 :=
  box11132_4_gram42_run0_eq

def box11132_4_gram42 : Tree 12 := .close 2 0x40737043
private theorem box11132_4_gram42_checked : box11132_4_gram42.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram42_run (by decide +kernel)

def box11132_4_gram40 : Tree 12 := .split 3 0x708487434031 4 7 (-104456861777547) box11132_4_gram41 box11132_4_gram42
private theorem box11132_4_gram40_checked : box11132_4_gram40.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram38_right = true :=
  Tree.checkToFrom_split_eq box11132_4_gram40_run box11132_4_gram40_left_eq box11132_4_gram40_right_eq box11132_4_gram41_checked box11132_4_gram42_checked

def box11132_4_gram38 : Tree 12 := .split 4 0x82a5a6748574a274 3 4 (47797106313468) box11132_4_gram39 box11132_4_gram40
private theorem box11132_4_gram38_checked : box11132_4_gram38.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box11132_4_gram38_run box11132_4_gram38_left_eq box11132_4_gram38_right_eq box11132_4_gram39_checked box11132_4_gram40_checked

private def box11132_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram37_right.bind (run row11132Orientation.signs 12 0x71a881a7a19797a471949184a97498749174817487548743))).map Grid.toRows)
private def box11132_4_gram43_run0 : Option (Grid 12) := box11132_4_gram43_run0Rows.map Grid.ofRows
private theorem box11132_4_gram43_run0_eq : (box11132_4_gram37_right.bind (run row11132Orientation.signs 12 0x71a881a7a19797a471949184a97498749174817487548743)) = box11132_4_gram43_run0 := by decide +kernel

private theorem box11132_4_gram43_run : box11132_4_gram37_right.bind (run row11132Orientation.signs 12 0x71a881a7a19797a471949184a97498749174817487548743) = box11132_4_gram43_run0 :=
  box11132_4_gram43_run0_eq

def box11132_4_gram43 : Tree 12 := .close 12 0x71a881a7a19797a471949184a97498749174817487548743
private theorem box11132_4_gram43_checked : box11132_4_gram43.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram43_run (by decide +kernel)

def box11132_4_gram37 : Tree 12 := .split 0 0x0 4 7 (-84221221598421) box11132_4_gram38 box11132_4_gram43
private theorem box11132_4_gram37_checked : box11132_4_gram37.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box11132_4_gram37_run box11132_4_gram37_left_eq box11132_4_gram37_right_eq box11132_4_gram38_checked box11132_4_gram43_checked

private def box11132_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram36_right.bind (run row11132Orientation.signs 20 0x40313240431070849274a0427261423140318740213043102143a043804340313240431084314031))).map Grid.toRows)
private def box11132_4_gram44_run0 : Option (Grid 12) := box11132_4_gram44_run0Rows.map Grid.ofRows
private theorem box11132_4_gram44_run0_eq : (box11132_4_gram36_right.bind (run row11132Orientation.signs 20 0x40313240431070849274a0427261423140318740213043102143a043804340313240431084314031)) = box11132_4_gram44_run0 := by decide +kernel

private theorem box11132_4_gram44_run : box11132_4_gram36_right.bind (run row11132Orientation.signs 20 0x40313240431070849274a0427261423140318740213043102143a043804340313240431084314031) = box11132_4_gram44_run0 :=
  box11132_4_gram44_run0_eq

private def box11132_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram44_run0 0 0 4 7 (-90939477673833) false).map Grid.toRows)
private def box11132_4_gram44_left : Option (Grid 12) := box11132_4_gram44_leftRows.map Grid.ofRows
private theorem box11132_4_gram44_left_eq : splitChild? row11132Orientation.signs box11132_4_gram44_run0 0 0 4 7 (-90939477673833) false = box11132_4_gram44_left := by decide +kernel

private def box11132_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram44_run0 0 0 4 7 (-90939477673833) true).map Grid.toRows)
private def box11132_4_gram44_right : Option (Grid 12) := box11132_4_gram44_rightRows.map Grid.ofRows
private theorem box11132_4_gram44_right_eq : splitChild? row11132Orientation.signs box11132_4_gram44_run0 0 0 4 7 (-90939477673833) true = box11132_4_gram44_right := by decide +kernel

private def box11132_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram44_left.bind (run row11132Orientation.signs 32 0x814353629062506263424231213084b995b898a760a49264726487408540324084b998a7a097906250624231213060a49840874032404310a09790745074a9647083804390624231403187402130431054a760a4a67497649264804342314031324021304310))).map Grid.toRows)
private def box11132_4_gram45_run0 : Option (Grid 12) := box11132_4_gram45_run0Rows.map Grid.ofRows
private theorem box11132_4_gram45_run0_eq : (box11132_4_gram44_left.bind (run row11132Orientation.signs 32 0x814353629062506263424231213084b995b898a760a49264726487408540324084b998a7a097906250624231213060a49840874032404310a09790745074a9647083804390624231403187402130431054a760a4a67497649264804342314031324021304310)) = box11132_4_gram45_run0 := by decide +kernel

private def box11132_4_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram45_run0.bind (run row11132Orientation.signs 19 0x814353629062506263424231213084b995b898a760a49264726487408540324084b998a7a097))).map Grid.toRows)
private def box11132_4_gram45_run32 : Option (Grid 12) := box11132_4_gram45_run32Rows.map Grid.ofRows
private theorem box11132_4_gram45_run32_eq : (box11132_4_gram45_run0.bind (run row11132Orientation.signs 19 0x814353629062506263424231213084b995b898a760a49264726487408540324084b998a7a097)) = box11132_4_gram45_run32 := by decide +kernel

private theorem box11132_4_gram45_run : box11132_4_gram44_left.bind (run row11132Orientation.signs 51 0x814353629062506263424231213084b995b898a760a49264726487408540324084b998a7a097906250624231213060a49840874032404310a09790745074a9647083804390624231403187402130431054a760a4a67497649264804342314031324021304310) = box11132_4_gram45_run32 :=
  run_from_eq row11132Orientation.signs 32 19 0x814353629062506263424231213084b995b898a760a49264726487408540324084b998a7a097906250624231213060a49840874032404310a09790745074a9647083804390624231403187402130431054a760a4a67497649264804342314031324021304310 box11132_4_gram45_run0_eq (box11132_4_gram45_run32_eq)

private def box11132_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram45_run32 0 0 4 7 (-107815989815253) false).map Grid.toRows)
private def box11132_4_gram45_left : Option (Grid 12) := box11132_4_gram45_leftRows.map Grid.ofRows
private theorem box11132_4_gram45_left_eq : splitChild? row11132Orientation.signs box11132_4_gram45_run32 0 0 4 7 (-107815989815253) false = box11132_4_gram45_left := by decide +kernel

private def box11132_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_4_gram45_run32 0 0 4 7 (-107815989815253) true).map Grid.toRows)
private def box11132_4_gram45_right : Option (Grid 12) := box11132_4_gram45_rightRows.map Grid.ofRows
private theorem box11132_4_gram45_right_eq : splitChild? row11132Orientation.signs box11132_4_gram45_run32 0 0 4 7 (-107815989815253) true = box11132_4_gram45_right := by decide +kernel

private def box11132_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram45_left.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a782a5a2749764))).map Grid.toRows)
private def box11132_4_gram46_run0 : Option (Grid 12) := box11132_4_gram46_run0Rows.map Grid.ofRows
private theorem box11132_4_gram46_run0_eq : (box11132_4_gram45_left.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a782a5a2749764)) = box11132_4_gram46_run0 := by decide +kernel

private theorem box11132_4_gram46_run : box11132_4_gram45_left.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a782a5a2749764) = box11132_4_gram46_run0 :=
  box11132_4_gram46_run0_eq

def box11132_4_gram46 : Tree 12 := .close 8 0x84b9b482824084b998a782a5a2749764
private theorem box11132_4_gram46_checked : box11132_4_gram46.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram45_left = true :=
  Tree.checkToFrom_close_eq box11132_4_gram46_run (by decide +kernel)

private def box11132_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram45_right.bind (run row11132Orientation.signs 32 0x519751b6b18686b561a4b694b194a1848574a174817454a2b4829572653284719261874153408240324084b9b49898a786a754a7a1975097a276427682a571847084a674a2749174907497647264b2545472724187407240))).map Grid.toRows)
private def box11132_4_gram47_run0 : Option (Grid 12) := box11132_4_gram47_run0Rows.map Grid.ofRows
private theorem box11132_4_gram47_run0_eq : (box11132_4_gram45_right.bind (run row11132Orientation.signs 32 0x519751b6b18686b561a4b694b194a1848574a174817454a2b4829572653284719261874153408240324084b9b49898a786a754a7a1975097a276427682a571847084a674a2749174907497647264b2545472724187407240)) = box11132_4_gram47_run0 := by decide +kernel

private def box11132_4_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram47_run0.bind (run row11132Orientation.signs 12 0x519751b6b18686b561a4b694b194a1848574a174817454a2))).map Grid.toRows)
private def box11132_4_gram47_run32 : Option (Grid 12) := box11132_4_gram47_run32Rows.map Grid.ofRows
private theorem box11132_4_gram47_run32_eq : (box11132_4_gram47_run0.bind (run row11132Orientation.signs 12 0x519751b6b18686b561a4b694b194a1848574a174817454a2)) = box11132_4_gram47_run32 := by decide +kernel

private theorem box11132_4_gram47_run : box11132_4_gram45_right.bind (run row11132Orientation.signs 44 0x519751b6b18686b561a4b694b194a1848574a174817454a2b4829572653284719261874153408240324084b9b49898a786a754a7a1975097a276427682a571847084a674a2749174907497647264b2545472724187407240) = box11132_4_gram47_run32 :=
  run_from_eq row11132Orientation.signs 32 12 0x519751b6b18686b561a4b694b194a1848574a174817454a2b4829572653284719261874153408240324084b9b49898a786a754a7a1975097a276427682a571847084a674a2749174907497647264b2545472724187407240 box11132_4_gram47_run0_eq (box11132_4_gram47_run32_eq)

def box11132_4_gram47 : Tree 12 := .close 44 0x519751b6b18686b561a4b694b194a1848574a174817454a2b4829572653284719261874153408240324084b9b49898a786a754a7a1975097a276427682a571847084a674a2749174907497647264b2545472724187407240
private theorem box11132_4_gram47_checked : box11132_4_gram47.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram47_run (by decide +kernel)

def box11132_4_gram45 : Tree 12 := .split 51 0x814353629062506263424231213084b995b898a760a49264726487408540324084b998a7a097906250624231213060a49840874032404310a09790745074a9647083804390624231403187402130431054a760a4a67497649264804342314031324021304310 4 7 (-107815989815253) box11132_4_gram46 box11132_4_gram47
private theorem box11132_4_gram45_checked : box11132_4_gram45.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram44_left = true :=
  Tree.checkToFrom_split_eq box11132_4_gram45_run box11132_4_gram45_left_eq box11132_4_gram45_right_eq box11132_4_gram46_checked box11132_4_gram47_checked

private def box11132_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_4_gram44_right.bind (run row11132Orientation.signs 4 0x7462724172402130))).map Grid.toRows)
private def box11132_4_gram48_run0 : Option (Grid 12) := box11132_4_gram48_run0Rows.map Grid.ofRows
private theorem box11132_4_gram48_run0_eq : (box11132_4_gram44_right.bind (run row11132Orientation.signs 4 0x7462724172402130)) = box11132_4_gram48_run0 := by decide +kernel

private theorem box11132_4_gram48_run : box11132_4_gram44_right.bind (run row11132Orientation.signs 4 0x7462724172402130) = box11132_4_gram48_run0 :=
  box11132_4_gram48_run0_eq

def box11132_4_gram48 : Tree 12 := .close 4 0x7462724172402130
private theorem box11132_4_gram48_checked : box11132_4_gram48.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box11132_4_gram48_run (by decide +kernel)

def box11132_4_gram44 : Tree 12 := .split 20 0x40313240431070849274a0427261423140318740213043102143a043804340313240431084314031 4 7 (-90939477673833) box11132_4_gram45 box11132_4_gram48
private theorem box11132_4_gram44_checked : box11132_4_gram44.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box11132_4_gram44_run box11132_4_gram44_left_eq box11132_4_gram44_right_eq box11132_4_gram45_checked box11132_4_gram48_checked

def box11132_4_gram36 : Tree 12 := .split 3 0x547665a4a674 3 4 (77689272699027) box11132_4_gram37 box11132_4_gram44
private theorem box11132_4_gram36_checked : box11132_4_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_4_gram36_run box11132_4_gram36_left_eq box11132_4_gram36_right_eq box11132_4_gram37_checked box11132_4_gram44_checked

def box11132_4_gram0 : Tree 12 := .split 5 0x3210438174a982a4b384 4 7 (-124692501956673) box11132_4_gram1 box11132_4_gram36
private theorem box11132_4_gram0_checked : box11132_4_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_4_start = true :=
  Tree.checkToFrom_split_eq box11132_4_gram0_run box11132_4_gram0_left_eq box11132_4_gram0_right_eq box11132_4_gram1_checked box11132_4_gram36_checked

def box11132_4 : CoherenceTree 12 := .box box11132_4_gram0

theorem box11132_4_checked : box11132_4.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11132_4_gram0)
    box11132_4_start_eq box11132_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
