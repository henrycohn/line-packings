module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27873 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27873_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27873Pattern row27873Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27873_1_start : Option (Grid 12) := box27873_1_startRows.map Grid.ofRows
private theorem box27873_1_start_eq : (some (angleStart row27873Pattern row27873Cuts (204157319045446, 204526754952379))) = box27873_1_start := by decide +kernel

private def box27873_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_start.bind (run row27873Orientation.signs 11 0x21303210213032102130321084b77094a04121303210))).map Grid.toRows)
private def box27873_1_gram0_run0 : Option (Grid 12) := box27873_1_gram0_run0Rows.map Grid.ofRows
private theorem box27873_1_gram0_run0_eq : (box27873_1_start.bind (run row27873Orientation.signs 11 0x21303210213032102130321084b77094a04121303210)) = box27873_1_gram0_run0 := by decide +kernel

private theorem box27873_1_gram0_run : box27873_1_start.bind (run row27873Orientation.signs 11 0x21303210213032102130321084b77094a04121303210) = box27873_1_gram0_run0 :=
  box27873_1_gram0_run0_eq

private def box27873_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram0_run0 0 0 3 4 (127802624804509) false).map Grid.toRows)
private def box27873_1_gram0_left : Option (Grid 12) := box27873_1_gram0_leftRows.map Grid.ofRows
private theorem box27873_1_gram0_left_eq : splitChild? row27873Orientation.signs box27873_1_gram0_run0 0 0 3 4 (127802624804509) false = box27873_1_gram0_left := by decide +kernel

private def box27873_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram0_run0 0 0 3 4 (127802624804509) true).map Grid.toRows)
private def box27873_1_gram0_right : Option (Grid 12) := box27873_1_gram0_rightRows.map Grid.ofRows
private theorem box27873_1_gram0_right_eq : splitChild? row27873Orientation.signs box27873_1_gram0_run0 0 0 3 4 (127802624804509) true = box27873_1_gram0_right := by decide +kernel

private def box27873_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram0_left.bind (run row27873Orientation.signs 6 0x54b143517594b18454b15431))).map Grid.toRows)
private def box27873_1_gram1_run0 : Option (Grid 12) := box27873_1_gram1_run0Rows.map Grid.ofRows
private theorem box27873_1_gram1_run0_eq : (box27873_1_gram0_left.bind (run row27873Orientation.signs 6 0x54b143517594b18454b15431)) = box27873_1_gram1_run0 := by decide +kernel

private theorem box27873_1_gram1_run : box27873_1_gram0_left.bind (run row27873Orientation.signs 6 0x54b143517594b18454b15431) = box27873_1_gram1_run0 :=
  box27873_1_gram1_run0_eq

private def box27873_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram1_run0 0 0 1 7 (-79284455313197) false).map Grid.toRows)
private def box27873_1_gram1_left : Option (Grid 12) := box27873_1_gram1_leftRows.map Grid.ofRows
private theorem box27873_1_gram1_left_eq : splitChild? row27873Orientation.signs box27873_1_gram1_run0 0 0 1 7 (-79284455313197) false = box27873_1_gram1_left := by decide +kernel

private def box27873_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram1_run0 0 0 1 7 (-79284455313197) true).map Grid.toRows)
private def box27873_1_gram1_right : Option (Grid 12) := box27873_1_gram1_rightRows.map Grid.ofRows
private theorem box27873_1_gram1_right_eq : splitChild? row27873Orientation.signs box27873_1_gram1_run0 0 0 1 7 (-79284455313197) true = box27873_1_gram1_right := by decide +kernel

private theorem box27873_1_gram2_run : box27873_1_gram1_left.bind (run row27873Orientation.signs 0 0x0) = box27873_1_gram1_left :=
  run_from_zero row27873Orientation.signs 0 box27873_1_gram1_left

private def box27873_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram1_left 0 0 3 4 (89440647920526) false).map Grid.toRows)
private def box27873_1_gram2_left : Option (Grid 12) := box27873_1_gram2_leftRows.map Grid.ofRows
private theorem box27873_1_gram2_left_eq : splitChild? row27873Orientation.signs box27873_1_gram1_left 0 0 3 4 (89440647920526) false = box27873_1_gram2_left := by decide +kernel

private def box27873_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram1_left 0 0 3 4 (89440647920526) true).map Grid.toRows)
private def box27873_1_gram2_right : Option (Grid 12) := box27873_1_gram2_rightRows.map Grid.ofRows
private theorem box27873_1_gram2_right_eq : splitChild? row27873Orientation.signs box27873_1_gram1_left 0 0 3 4 (89440647920526) true = box27873_1_gram2_right := by decide +kernel

private def box27873_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram2_left.bind (run row27873Orientation.signs 23 0xa0626052503152a6a253a54354b152a6b193a253a54354b1b394a394b194a0945274914350437541534154314031))).map Grid.toRows)
private def box27873_1_gram3_run0 : Option (Grid 12) := box27873_1_gram3_run0Rows.map Grid.ofRows
private theorem box27873_1_gram3_run0_eq : (box27873_1_gram2_left.bind (run row27873Orientation.signs 23 0xa0626052503152a6a253a54354b152a6b193a253a54354b1b394a394b194a0945274914350437541534154314031)) = box27873_1_gram3_run0 := by decide +kernel

private theorem box27873_1_gram3_run : box27873_1_gram2_left.bind (run row27873Orientation.signs 23 0xa0626052503152a6a253a54354b152a6b193a253a54354b1b394a394b194a0945274914350437541534154314031) = box27873_1_gram3_run0 :=
  box27873_1_gram3_run0_eq

def box27873_1_gram3 : Tree 12 := .close 23 0xa0626052503152a6a253a54354b152a6b193a253a54354b1b394a394b194a0945274914350437541534154314031
private theorem box27873_1_gram3_checked : box27873_1_gram3.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27873_1_gram3_run (by decide +kernel)

private theorem box27873_1_gram4_run : box27873_1_gram2_right.bind (run row27873Orientation.signs 0 0x0) = box27873_1_gram2_right :=
  run_from_zero row27873Orientation.signs 0 box27873_1_gram2_right

private def box27873_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram2_right 0 0 1 7 (-109184897595768) false).map Grid.toRows)
private def box27873_1_gram4_left : Option (Grid 12) := box27873_1_gram4_leftRows.map Grid.ofRows
private theorem box27873_1_gram4_left_eq : splitChild? row27873Orientation.signs box27873_1_gram2_right 0 0 1 7 (-109184897595768) false = box27873_1_gram4_left := by decide +kernel

private def box27873_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram2_right 0 0 1 7 (-109184897595768) true).map Grid.toRows)
private def box27873_1_gram4_right : Option (Grid 12) := box27873_1_gram4_rightRows.map Grid.ofRows
private theorem box27873_1_gram4_right_eq : splitChild? row27873Orientation.signs box27873_1_gram2_right 0 0 1 7 (-109184897595768) true = box27873_1_gram4_right := by decide +kernel

private def box27873_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram4_left.bind (run row27873Orientation.signs 1 0x7184))).map Grid.toRows)
private def box27873_1_gram5_run0 : Option (Grid 12) := box27873_1_gram5_run0Rows.map Grid.ofRows
private theorem box27873_1_gram5_run0_eq : (box27873_1_gram4_left.bind (run row27873Orientation.signs 1 0x7184)) = box27873_1_gram5_run0 := by decide +kernel

private theorem box27873_1_gram5_run : box27873_1_gram4_left.bind (run row27873Orientation.signs 1 0x7184) = box27873_1_gram5_run0 :=
  box27873_1_gram5_run0_eq

private def box27873_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram5_run0 0 0 3 4 (108621636362517) false).map Grid.toRows)
private def box27873_1_gram5_left : Option (Grid 12) := box27873_1_gram5_leftRows.map Grid.ofRows
private theorem box27873_1_gram5_left_eq : splitChild? row27873Orientation.signs box27873_1_gram5_run0 0 0 3 4 (108621636362517) false = box27873_1_gram5_left := by decide +kernel

private def box27873_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram5_run0 0 0 3 4 (108621636362517) true).map Grid.toRows)
private def box27873_1_gram5_right : Option (Grid 12) := box27873_1_gram5_rightRows.map Grid.ofRows
private theorem box27873_1_gram5_right_eq : splitChild? row27873Orientation.signs box27873_1_gram5_run0 0 0 3 4 (108621636362517) true = box27873_1_gram5_right := by decide +kernel

private def box27873_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram5_left.bind (run row27873Orientation.signs 18 0xa062a231213032106097a394a09421737653904332717541734153417041543140316320))).map Grid.toRows)
private def box27873_1_gram6_run0 : Option (Grid 12) := box27873_1_gram6_run0Rows.map Grid.ofRows
private theorem box27873_1_gram6_run0_eq : (box27873_1_gram5_left.bind (run row27873Orientation.signs 18 0xa062a231213032106097a394a09421737653904332717541734153417041543140316320)) = box27873_1_gram6_run0 := by decide +kernel

private theorem box27873_1_gram6_run : box27873_1_gram5_left.bind (run row27873Orientation.signs 18 0xa062a231213032106097a394a09421737653904332717541734153417041543140316320) = box27873_1_gram6_run0 :=
  box27873_1_gram6_run0_eq

def box27873_1_gram6 : Tree 12 := .close 18 0xa062a231213032106097a394a09421737653904332717541734153417041543140316320
private theorem box27873_1_gram6_checked : box27873_1_gram6.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box27873_1_gram6_run (by decide +kernel)

private def box27873_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram5_right.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341))).map Grid.toRows)
private def box27873_1_gram7_run0 : Option (Grid 12) := box27873_1_gram7_run0Rows.map Grid.ofRows
private theorem box27873_1_gram7_run0_eq : (box27873_1_gram5_right.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341)) = box27873_1_gram7_run0 := by decide +kernel

private theorem box27873_1_gram7_run : box27873_1_gram5_right.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341) = box27873_1_gram7_run0 :=
  box27873_1_gram7_run0_eq

def box27873_1_gram7 : Tree 12 := .close 10 0xa06260a1a231a0312130a394a194914332717341
private theorem box27873_1_gram7_checked : box27873_1_gram7.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box27873_1_gram7_run (by decide +kernel)

def box27873_1_gram5 : Tree 12 := .split 1 0x7184 3 4 (108621636362517) box27873_1_gram6 box27873_1_gram7
private theorem box27873_1_gram5_checked : box27873_1_gram5.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27873_1_gram5_run box27873_1_gram5_left_eq box27873_1_gram5_right_eq box27873_1_gram6_checked box27873_1_gram7_checked

private def box27873_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram4_right.bind (run row27873Orientation.signs 4 0x534154b1b1848471))).map Grid.toRows)
private def box27873_1_gram8_run0 : Option (Grid 12) := box27873_1_gram8_run0Rows.map Grid.ofRows
private theorem box27873_1_gram8_run0_eq : (box27873_1_gram4_right.bind (run row27873Orientation.signs 4 0x534154b1b1848471)) = box27873_1_gram8_run0 := by decide +kernel

private theorem box27873_1_gram8_run : box27873_1_gram4_right.bind (run row27873Orientation.signs 4 0x534154b1b1848471) = box27873_1_gram8_run0 :=
  box27873_1_gram8_run0_eq

private def box27873_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram8_run0 0 0 3 4 (108621636362517) false).map Grid.toRows)
private def box27873_1_gram8_left : Option (Grid 12) := box27873_1_gram8_leftRows.map Grid.ofRows
private theorem box27873_1_gram8_left_eq : splitChild? row27873Orientation.signs box27873_1_gram8_run0 0 0 3 4 (108621636362517) false = box27873_1_gram8_left := by decide +kernel

private def box27873_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram8_run0 0 0 3 4 (108621636362517) true).map Grid.toRows)
private def box27873_1_gram8_right : Option (Grid 12) := box27873_1_gram8_rightRows.map Grid.ofRows
private theorem box27873_1_gram8_right_eq : splitChild? row27873Orientation.signs box27873_1_gram8_run0 0 0 3 4 (108621636362517) true = box27873_1_gram8_right := by decide +kernel

private def box27873_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram8_left.bind (run row27873Orientation.signs 16 0xa062605252a052a6a543a06260a1a531a231a0315031a394a194914350435341))).map Grid.toRows)
private def box27873_1_gram9_run0 : Option (Grid 12) := box27873_1_gram9_run0Rows.map Grid.ofRows
private theorem box27873_1_gram9_run0_eq : (box27873_1_gram8_left.bind (run row27873Orientation.signs 16 0xa062605252a052a6a543a06260a1a531a231a0315031a394a194914350435341)) = box27873_1_gram9_run0 := by decide +kernel

private theorem box27873_1_gram9_run : box27873_1_gram8_left.bind (run row27873Orientation.signs 16 0xa062605252a052a6a543a06260a1a531a231a0315031a394a194914350435341) = box27873_1_gram9_run0 :=
  box27873_1_gram9_run0_eq

def box27873_1_gram9 : Tree 12 := .close 16 0xa062605252a052a6a543a06260a1a531a231a0315031a394a194914350435341
private theorem box27873_1_gram9_checked : box27873_1_gram9.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27873_1_gram9_run (by decide +kernel)

private def box27873_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram8_right.bind (run row27873Orientation.signs 17 0xa06260a1a031a130a062a25352a6a25352a6a54360a1a531a231a031a394a1949143))).map Grid.toRows)
private def box27873_1_gram10_run0 : Option (Grid 12) := box27873_1_gram10_run0Rows.map Grid.ofRows
private theorem box27873_1_gram10_run0_eq : (box27873_1_gram8_right.bind (run row27873Orientation.signs 17 0xa06260a1a031a130a062a25352a6a25352a6a54360a1a531a231a031a394a1949143)) = box27873_1_gram10_run0 := by decide +kernel

private theorem box27873_1_gram10_run : box27873_1_gram8_right.bind (run row27873Orientation.signs 17 0xa06260a1a031a130a062a25352a6a25352a6a54360a1a531a231a031a394a1949143) = box27873_1_gram10_run0 :=
  box27873_1_gram10_run0_eq

def box27873_1_gram10 : Tree 12 := .close 17 0xa06260a1a031a130a062a25352a6a25352a6a54360a1a531a231a031a394a1949143
private theorem box27873_1_gram10_checked : box27873_1_gram10.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box27873_1_gram10_run (by decide +kernel)

def box27873_1_gram8 : Tree 12 := .split 4 0x534154b1b1848471 3 4 (108621636362517) box27873_1_gram9 box27873_1_gram10
private theorem box27873_1_gram8_checked : box27873_1_gram8.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27873_1_gram8_run box27873_1_gram8_left_eq box27873_1_gram8_right_eq box27873_1_gram9_checked box27873_1_gram10_checked

def box27873_1_gram4 : Tree 12 := .split 0 0x0 1 7 (-109184897595768) box27873_1_gram5 box27873_1_gram8
private theorem box27873_1_gram4_checked : box27873_1_gram4.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27873_1_gram4_run box27873_1_gram4_left_eq box27873_1_gram4_right_eq box27873_1_gram5_checked box27873_1_gram8_checked

def box27873_1_gram2 : Tree 12 := .split 0 0x0 3 4 (89440647920526) box27873_1_gram3 box27873_1_gram4
private theorem box27873_1_gram2_checked : box27873_1_gram2.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27873_1_gram2_run box27873_1_gram2_left_eq box27873_1_gram2_right_eq box27873_1_gram3_checked box27873_1_gram4_checked

private theorem box27873_1_gram11_run : box27873_1_gram1_right.bind (run row27873Orientation.signs 0 0x0) = box27873_1_gram1_right :=
  run_from_zero row27873Orientation.signs 0 box27873_1_gram1_right

private def box27873_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram1_right 0 0 3 4 (89440647920526) false).map Grid.toRows)
private def box27873_1_gram11_left : Option (Grid 12) := box27873_1_gram11_leftRows.map Grid.ofRows
private theorem box27873_1_gram11_left_eq : splitChild? row27873Orientation.signs box27873_1_gram1_right 0 0 3 4 (89440647920526) false = box27873_1_gram11_left := by decide +kernel

private def box27873_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram1_right 0 0 3 4 (89440647920526) true).map Grid.toRows)
private def box27873_1_gram11_right : Option (Grid 12) := box27873_1_gram11_rightRows.map Grid.ofRows
private theorem box27873_1_gram11_right_eq : splitChild? row27873Orientation.signs box27873_1_gram1_right 0 0 3 4 (89440647920526) true = box27873_1_gram11_right := by decide +kernel

private def box27873_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram11_left.bind (run row27873Orientation.signs 24 0xa0626052503152a6a094a253a5435341521052a6a394a253a54354b14051a23150314395a394b1949143504353415431))).map Grid.toRows)
private def box27873_1_gram12_run0 : Option (Grid 12) := box27873_1_gram12_run0Rows.map Grid.ofRows
private theorem box27873_1_gram12_run0_eq : (box27873_1_gram11_left.bind (run row27873Orientation.signs 24 0xa0626052503152a6a094a253a5435341521052a6a394a253a54354b14051a23150314395a394b1949143504353415431)) = box27873_1_gram12_run0 := by decide +kernel

private theorem box27873_1_gram12_run : box27873_1_gram11_left.bind (run row27873Orientation.signs 24 0xa0626052503152a6a094a253a5435341521052a6a394a253a54354b14051a23150314395a394b1949143504353415431) = box27873_1_gram12_run0 :=
  box27873_1_gram12_run0_eq

def box27873_1_gram12 : Tree 12 := .close 24 0xa0626052503152a6a094a253a5435341521052a6a394a253a54354b14051a23150314395a394b1949143504353415431
private theorem box27873_1_gram12_checked : box27873_1_gram12.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box27873_1_gram12_run (by decide +kernel)

private def box27873_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram11_right.bind (run row27873Orientation.signs 6 0xa231a394a194914350434031))).map Grid.toRows)
private def box27873_1_gram13_run0 : Option (Grid 12) := box27873_1_gram13_run0Rows.map Grid.ofRows
private theorem box27873_1_gram13_run0_eq : (box27873_1_gram11_right.bind (run row27873Orientation.signs 6 0xa231a394a194914350434031)) = box27873_1_gram13_run0 := by decide +kernel

private theorem box27873_1_gram13_run : box27873_1_gram11_right.bind (run row27873Orientation.signs 6 0xa231a394a194914350434031) = box27873_1_gram13_run0 :=
  box27873_1_gram13_run0_eq

private def box27873_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram13_run0 0 0 1 7 (-49384013030626) false).map Grid.toRows)
private def box27873_1_gram13_left : Option (Grid 12) := box27873_1_gram13_leftRows.map Grid.ofRows
private theorem box27873_1_gram13_left_eq : splitChild? row27873Orientation.signs box27873_1_gram13_run0 0 0 1 7 (-49384013030626) false = box27873_1_gram13_left := by decide +kernel

private def box27873_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram13_run0 0 0 1 7 (-49384013030626) true).map Grid.toRows)
private def box27873_1_gram13_right : Option (Grid 12) := box27873_1_gram13_rightRows.map Grid.ofRows
private theorem box27873_1_gram13_right_eq : splitChild? row27873Orientation.signs box27873_1_gram13_run0 0 0 1 7 (-49384013030626) true = box27873_1_gram13_right := by decide +kernel

private theorem box27873_1_gram14_run : box27873_1_gram13_left.bind (run row27873Orientation.signs 0 0x0) = box27873_1_gram13_left :=
  run_from_zero row27873Orientation.signs 0 box27873_1_gram13_left

private def box27873_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram13_left 0 0 3 4 (108621636362517) false).map Grid.toRows)
private def box27873_1_gram14_left : Option (Grid 12) := box27873_1_gram14_leftRows.map Grid.ofRows
private theorem box27873_1_gram14_left_eq : splitChild? row27873Orientation.signs box27873_1_gram13_left 0 0 3 4 (108621636362517) false = box27873_1_gram14_left := by decide +kernel

private def box27873_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram13_left 0 0 3 4 (108621636362517) true).map Grid.toRows)
private def box27873_1_gram14_right : Option (Grid 12) := box27873_1_gram14_rightRows.map Grid.ofRows
private theorem box27873_1_gram14_right_eq : splitChild? row27873Orientation.signs box27873_1_gram13_left 0 0 3 4 (108621636362517) true = box27873_1_gram14_right := by decide +kernel

private def box27873_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram14_left.bind (run row27873Orientation.signs 17 0xa062605252a052a6a543a06254b160a1a531a231a0315031b1a9a394a19491435341))).map Grid.toRows)
private def box27873_1_gram15_run0 : Option (Grid 12) := box27873_1_gram15_run0Rows.map Grid.ofRows
private theorem box27873_1_gram15_run0_eq : (box27873_1_gram14_left.bind (run row27873Orientation.signs 17 0xa062605252a052a6a543a06254b160a1a531a231a0315031b1a9a394a19491435341)) = box27873_1_gram15_run0 := by decide +kernel

private theorem box27873_1_gram15_run : box27873_1_gram14_left.bind (run row27873Orientation.signs 17 0xa062605252a052a6a543a06254b160a1a531a231a0315031b1a9a394a19491435341) = box27873_1_gram15_run0 :=
  box27873_1_gram15_run0_eq

def box27873_1_gram15 : Tree 12 := .close 17 0xa062605252a052a6a543a06254b160a1a531a231a0315031b1a9a394a19491435341
private theorem box27873_1_gram15_checked : box27873_1_gram15.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27873_1_gram15_run (by decide +kernel)

private def box27873_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram14_right.bind (run row27873Orientation.signs 9 0xa0727091a741a031a394a194709491439043))).map Grid.toRows)
private def box27873_1_gram16_run0 : Option (Grid 12) := box27873_1_gram16_run0Rows.map Grid.ofRows
private theorem box27873_1_gram16_run0_eq : (box27873_1_gram14_right.bind (run row27873Orientation.signs 9 0xa0727091a741a031a394a194709491439043)) = box27873_1_gram16_run0 := by decide +kernel

private theorem box27873_1_gram16_run : box27873_1_gram14_right.bind (run row27873Orientation.signs 9 0xa0727091a741a031a394a194709491439043) = box27873_1_gram16_run0 :=
  box27873_1_gram16_run0_eq

def box27873_1_gram16 : Tree 12 := .close 9 0xa0727091a741a031a394a194709491439043
private theorem box27873_1_gram16_checked : box27873_1_gram16.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27873_1_gram16_run (by decide +kernel)

def box27873_1_gram14 : Tree 12 := .split 0 0x0 3 4 (108621636362517) box27873_1_gram15 box27873_1_gram16
private theorem box27873_1_gram14_checked : box27873_1_gram14.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box27873_1_gram14_run box27873_1_gram14_left_eq box27873_1_gram14_right_eq box27873_1_gram15_checked box27873_1_gram16_checked

private def box27873_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram13_right.bind (run row27873Orientation.signs 7 0x431040a990a4a0727051a7417541))).map Grid.toRows)
private def box27873_1_gram17_run0 : Option (Grid 12) := box27873_1_gram17_run0Rows.map Grid.ofRows
private theorem box27873_1_gram17_run0_eq : (box27873_1_gram13_right.bind (run row27873Orientation.signs 7 0x431040a990a4a0727051a7417541)) = box27873_1_gram17_run0 := by decide +kernel

private theorem box27873_1_gram17_run : box27873_1_gram13_right.bind (run row27873Orientation.signs 7 0x431040a990a4a0727051a7417541) = box27873_1_gram17_run0 :=
  box27873_1_gram17_run0_eq

def box27873_1_gram17 : Tree 12 := .close 7 0x431040a990a4a0727051a7417541
private theorem box27873_1_gram17_checked : box27873_1_gram17.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box27873_1_gram17_run (by decide +kernel)

def box27873_1_gram13 : Tree 12 := .split 6 0xa231a394a194914350434031 1 7 (-49384013030626) box27873_1_gram14 box27873_1_gram17
private theorem box27873_1_gram13_checked : box27873_1_gram13.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box27873_1_gram13_run box27873_1_gram13_left_eq box27873_1_gram13_right_eq box27873_1_gram14_checked box27873_1_gram17_checked

def box27873_1_gram11 : Tree 12 := .split 0 0x0 3 4 (89440647920526) box27873_1_gram12 box27873_1_gram13
private theorem box27873_1_gram11_checked : box27873_1_gram11.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27873_1_gram11_run box27873_1_gram11_left_eq box27873_1_gram11_right_eq box27873_1_gram12_checked box27873_1_gram13_checked

def box27873_1_gram1 : Tree 12 := .split 6 0x54b143517594b18454b15431 1 7 (-79284455313197) box27873_1_gram2 box27873_1_gram11
private theorem box27873_1_gram1_checked : box27873_1_gram1.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27873_1_gram1_run box27873_1_gram1_left_eq box27873_1_gram1_right_eq box27873_1_gram2_checked box27873_1_gram11_checked

private def box27873_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram0_right.bind (run row27873Orientation.signs 2 0x70944031))).map Grid.toRows)
private def box27873_1_gram18_run0 : Option (Grid 12) := box27873_1_gram18_run0Rows.map Grid.ofRows
private theorem box27873_1_gram18_run0_eq : (box27873_1_gram0_right.bind (run row27873Orientation.signs 2 0x70944031)) = box27873_1_gram18_run0 := by decide +kernel

private theorem box27873_1_gram18_run : box27873_1_gram0_right.bind (run row27873Orientation.signs 2 0x70944031) = box27873_1_gram18_run0 :=
  box27873_1_gram18_run0_eq

private def box27873_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram18_run0 0 0 1 7 (-78861426920899) false).map Grid.toRows)
private def box27873_1_gram18_left : Option (Grid 12) := box27873_1_gram18_leftRows.map Grid.ofRows
private theorem box27873_1_gram18_left_eq : splitChild? row27873Orientation.signs box27873_1_gram18_run0 0 0 1 7 (-78861426920899) false = box27873_1_gram18_left := by decide +kernel

private def box27873_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram18_run0 0 0 1 7 (-78861426920899) true).map Grid.toRows)
private def box27873_1_gram18_right : Option (Grid 12) := box27873_1_gram18_rightRows.map Grid.ofRows
private theorem box27873_1_gram18_right_eq : splitChild? row27873Orientation.signs box27873_1_gram18_run0 0 0 1 7 (-78861426920899) true = box27873_1_gram18_right := by decide +kernel

private theorem box27873_1_gram19_run : box27873_1_gram18_left.bind (run row27873Orientation.signs 0 0x0) = box27873_1_gram18_left :=
  run_from_zero row27873Orientation.signs 0 box27873_1_gram18_left

private def box27873_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram18_left 0 0 3 4 (166164689878444) false).map Grid.toRows)
private def box27873_1_gram19_left : Option (Grid 12) := box27873_1_gram19_leftRows.map Grid.ofRows
private theorem box27873_1_gram19_left_eq : splitChild? row27873Orientation.signs box27873_1_gram18_left 0 0 3 4 (166164689878444) false = box27873_1_gram19_left := by decide +kernel

private def box27873_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram18_left 0 0 3 4 (166164689878444) true).map Grid.toRows)
private def box27873_1_gram19_right : Option (Grid 12) := box27873_1_gram19_rightRows.map Grid.ofRows
private theorem box27873_1_gram19_right_eq : splitChild? row27873Orientation.signs box27873_1_gram18_left 0 0 3 4 (166164689878444) true = box27873_1_gram19_right := by decide +kernel

private def box27873_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram19_left.bind (run row27873Orientation.signs 1 0xa394))).map Grid.toRows)
private def box27873_1_gram20_run0 : Option (Grid 12) := box27873_1_gram20_run0Rows.map Grid.ofRows
private theorem box27873_1_gram20_run0_eq : (box27873_1_gram19_left.bind (run row27873Orientation.signs 1 0xa394)) = box27873_1_gram20_run0 := by decide +kernel

private theorem box27873_1_gram20_run : box27873_1_gram19_left.bind (run row27873Orientation.signs 1 0xa394) = box27873_1_gram20_run0 :=
  box27873_1_gram20_run0_eq

private def box27873_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram20_run0 0 0 1 7 (-108422202376406) false).map Grid.toRows)
private def box27873_1_gram20_left : Option (Grid 12) := box27873_1_gram20_leftRows.map Grid.ofRows
private theorem box27873_1_gram20_left_eq : splitChild? row27873Orientation.signs box27873_1_gram20_run0 0 0 1 7 (-108422202376406) false = box27873_1_gram20_left := by decide +kernel

private def box27873_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram20_run0 0 0 1 7 (-108422202376406) true).map Grid.toRows)
private def box27873_1_gram20_right : Option (Grid 12) := box27873_1_gram20_rightRows.map Grid.ofRows
private theorem box27873_1_gram20_right_eq : splitChild? row27873Orientation.signs box27873_1_gram20_run0 0 0 1 7 (-108422202376406) true = box27873_1_gram20_right := by decide +kernel

private def box27873_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram20_left.bind (run row27873Orientation.signs 11 0x71848471a23132102187718484717184847171848174))).map Grid.toRows)
private def box27873_1_gram21_run0 : Option (Grid 12) := box27873_1_gram21_run0Rows.map Grid.ofRows
private theorem box27873_1_gram21_run0_eq : (box27873_1_gram20_left.bind (run row27873Orientation.signs 11 0x71848471a23132102187718484717184847171848174)) = box27873_1_gram21_run0 := by decide +kernel

private theorem box27873_1_gram21_run : box27873_1_gram20_left.bind (run row27873Orientation.signs 11 0x71848471a23132102187718484717184847171848174) = box27873_1_gram21_run0 :=
  box27873_1_gram21_run0_eq

private def box27873_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram21_run0 0 0 3 4 (146983657341476) false).map Grid.toRows)
private def box27873_1_gram21_left : Option (Grid 12) := box27873_1_gram21_leftRows.map Grid.ofRows
private theorem box27873_1_gram21_left_eq : splitChild? row27873Orientation.signs box27873_1_gram21_run0 0 0 3 4 (146983657341476) false = box27873_1_gram21_left := by decide +kernel

private def box27873_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram21_run0 0 0 3 4 (146983657341476) true).map Grid.toRows)
private def box27873_1_gram21_right : Option (Grid 12) := box27873_1_gram21_rightRows.map Grid.ofRows
private theorem box27873_1_gram21_right_eq : splitChild? row27873Orientation.signs box27873_1_gram21_run0 0 0 3 4 (146983657341476) true = box27873_1_gram21_right := by decide +kernel

private def box27873_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram21_left.bind (run row27873Orientation.signs 12 0x913090a4a06260a1a231a031a394a1942173914373414031))).map Grid.toRows)
private def box27873_1_gram22_run0 : Option (Grid 12) := box27873_1_gram22_run0Rows.map Grid.ofRows
private theorem box27873_1_gram22_run0_eq : (box27873_1_gram21_left.bind (run row27873Orientation.signs 12 0x913090a4a06260a1a231a031a394a1942173914373414031)) = box27873_1_gram22_run0 := by decide +kernel

private theorem box27873_1_gram22_run : box27873_1_gram21_left.bind (run row27873Orientation.signs 12 0x913090a4a06260a1a231a031a394a1942173914373414031) = box27873_1_gram22_run0 :=
  box27873_1_gram22_run0_eq

def box27873_1_gram22 : Tree 12 := .close 12 0x913090a4a06260a1a231a031a394a1942173914373414031
private theorem box27873_1_gram22_checked : box27873_1_gram22.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27873_1_gram22_run (by decide +kernel)

private def box27873_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram21_right.bind (run row27873Orientation.signs 21 0x9431913090a4a072a740a273a072a740a072a094a273a79191403210a394217391439043734170414031))).map Grid.toRows)
private def box27873_1_gram23_run0 : Option (Grid 12) := box27873_1_gram23_run0Rows.map Grid.ofRows
private theorem box27873_1_gram23_run0_eq : (box27873_1_gram21_right.bind (run row27873Orientation.signs 21 0x9431913090a4a072a740a273a072a740a072a094a273a79191403210a394217391439043734170414031)) = box27873_1_gram23_run0 := by decide +kernel

private theorem box27873_1_gram23_run : box27873_1_gram21_right.bind (run row27873Orientation.signs 21 0x9431913090a4a072a740a273a072a740a072a094a273a79191403210a394217391439043734170414031) = box27873_1_gram23_run0 :=
  box27873_1_gram23_run0_eq

def box27873_1_gram23 : Tree 12 := .close 21 0x9431913090a4a072a740a273a072a740a072a094a273a79191403210a394217391439043734170414031
private theorem box27873_1_gram23_checked : box27873_1_gram23.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27873_1_gram23_run (by decide +kernel)

def box27873_1_gram21 : Tree 12 := .split 11 0x71848471a23132102187718484717184847171848174 3 4 (146983657341476) box27873_1_gram22 box27873_1_gram23
private theorem box27873_1_gram21_checked : box27873_1_gram21.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box27873_1_gram21_run box27873_1_gram21_left_eq box27873_1_gram21_right_eq box27873_1_gram22_checked box27873_1_gram23_checked

private theorem box27873_1_gram24_run : box27873_1_gram20_right.bind (run row27873Orientation.signs 0 0x0) = box27873_1_gram20_right :=
  run_from_zero row27873Orientation.signs 0 box27873_1_gram20_right

private def box27873_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram20_right 0 0 3 4 (146983657341476) false).map Grid.toRows)
private def box27873_1_gram24_left : Option (Grid 12) := box27873_1_gram24_leftRows.map Grid.ofRows
private theorem box27873_1_gram24_left_eq : splitChild? row27873Orientation.signs box27873_1_gram20_right 0 0 3 4 (146983657341476) false = box27873_1_gram24_left := by decide +kernel

private def box27873_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram20_right 0 0 3 4 (146983657341476) true).map Grid.toRows)
private def box27873_1_gram24_right : Option (Grid 12) := box27873_1_gram24_rightRows.map Grid.ofRows
private theorem box27873_1_gram24_right_eq : splitChild? row27873Orientation.signs box27873_1_gram20_right 0 0 3 4 (146983657341476) true = box27873_1_gram24_right := by decide +kernel

private def box27873_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram24_left.bind (run row27873Orientation.signs 7 0x60a1a231a031a394a19491434031))).map Grid.toRows)
private def box27873_1_gram25_run0 : Option (Grid 12) := box27873_1_gram25_run0Rows.map Grid.ofRows
private theorem box27873_1_gram25_run0_eq : (box27873_1_gram24_left.bind (run row27873Orientation.signs 7 0x60a1a231a031a394a19491434031)) = box27873_1_gram25_run0 := by decide +kernel

private theorem box27873_1_gram25_run : box27873_1_gram24_left.bind (run row27873Orientation.signs 7 0x60a1a231a031a394a19491434031) = box27873_1_gram25_run0 :=
  box27873_1_gram25_run0_eq

private def box27873_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram25_run0 0 0 1 7 (-93641814648653) false).map Grid.toRows)
private def box27873_1_gram25_left : Option (Grid 12) := box27873_1_gram25_leftRows.map Grid.ofRows
private theorem box27873_1_gram25_left_eq : splitChild? row27873Orientation.signs box27873_1_gram25_run0 0 0 1 7 (-93641814648653) false = box27873_1_gram25_left := by decide +kernel

private def box27873_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram25_run0 0 0 1 7 (-93641814648653) true).map Grid.toRows)
private def box27873_1_gram25_right : Option (Grid 12) := box27873_1_gram25_rightRows.map Grid.ofRows
private theorem box27873_1_gram25_right_eq : splitChild? row27873Orientation.signs box27873_1_gram25_run0 0 0 1 7 (-93641814648653) true = box27873_1_gram25_right := by decide +kernel

private def box27873_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram25_left.bind (run row27873Orientation.signs 6 0x913090a4a062a273a7417341))).map Grid.toRows)
private def box27873_1_gram26_run0 : Option (Grid 12) := box27873_1_gram26_run0Rows.map Grid.ofRows
private theorem box27873_1_gram26_run0_eq : (box27873_1_gram25_left.bind (run row27873Orientation.signs 6 0x913090a4a062a273a7417341)) = box27873_1_gram26_run0 := by decide +kernel

private theorem box27873_1_gram26_run : box27873_1_gram25_left.bind (run row27873Orientation.signs 6 0x913090a4a062a273a7417341) = box27873_1_gram26_run0 :=
  box27873_1_gram26_run0_eq

def box27873_1_gram26 : Tree 12 := .close 6 0x913090a4a062a273a7417341
private theorem box27873_1_gram26_checked : box27873_1_gram26.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box27873_1_gram26_run (by decide +kernel)

private def box27873_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram25_right.bind (run row27873Orientation.signs 3 0xa0727091a741))).map Grid.toRows)
private def box27873_1_gram27_run0 : Option (Grid 12) := box27873_1_gram27_run0Rows.map Grid.ofRows
private theorem box27873_1_gram27_run0_eq : (box27873_1_gram25_right.bind (run row27873Orientation.signs 3 0xa0727091a741)) = box27873_1_gram27_run0 := by decide +kernel

private theorem box27873_1_gram27_run : box27873_1_gram25_right.bind (run row27873Orientation.signs 3 0xa0727091a741) = box27873_1_gram27_run0 :=
  box27873_1_gram27_run0_eq

def box27873_1_gram27 : Tree 12 := .close 3 0xa0727091a741
private theorem box27873_1_gram27_checked : box27873_1_gram27.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box27873_1_gram27_run (by decide +kernel)

def box27873_1_gram25 : Tree 12 := .split 7 0x60a1a231a031a394a19491434031 1 7 (-93641814648653) box27873_1_gram26 box27873_1_gram27
private theorem box27873_1_gram25_checked : box27873_1_gram25.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box27873_1_gram25_run box27873_1_gram25_left_eq box27873_1_gram25_right_eq box27873_1_gram26_checked box27873_1_gram27_checked

private def box27873_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram24_right.bind (run row27873Orientation.signs 10 0xa072a7917041a2317031a0949143904373414031))).map Grid.toRows)
private def box27873_1_gram28_run0 : Option (Grid 12) := box27873_1_gram28_run0Rows.map Grid.ofRows
private theorem box27873_1_gram28_run0_eq : (box27873_1_gram24_right.bind (run row27873Orientation.signs 10 0xa072a7917041a2317031a0949143904373414031)) = box27873_1_gram28_run0 := by decide +kernel

private theorem box27873_1_gram28_run : box27873_1_gram24_right.bind (run row27873Orientation.signs 10 0xa072a7917041a2317031a0949143904373414031) = box27873_1_gram28_run0 :=
  box27873_1_gram28_run0_eq

def box27873_1_gram28 : Tree 12 := .close 10 0xa072a7917041a2317031a0949143904373414031
private theorem box27873_1_gram28_checked : box27873_1_gram28.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box27873_1_gram28_run (by decide +kernel)

def box27873_1_gram24 : Tree 12 := .split 0 0x0 3 4 (146983657341476) box27873_1_gram25 box27873_1_gram28
private theorem box27873_1_gram24_checked : box27873_1_gram24.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box27873_1_gram24_run box27873_1_gram24_left_eq box27873_1_gram24_right_eq box27873_1_gram25_checked box27873_1_gram28_checked

def box27873_1_gram20 : Tree 12 := .split 1 0xa394 1 7 (-108422202376406) box27873_1_gram21 box27873_1_gram24
private theorem box27873_1_gram20_checked : box27873_1_gram20.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box27873_1_gram20_run box27873_1_gram20_left_eq box27873_1_gram20_right_eq box27873_1_gram21_checked box27873_1_gram24_checked

private def box27873_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram19_right.bind (run row27873Orientation.signs 2 0xa8439143))).map Grid.toRows)
private def box27873_1_gram29_run0 : Option (Grid 12) := box27873_1_gram29_run0Rows.map Grid.ofRows
private theorem box27873_1_gram29_run0_eq : (box27873_1_gram19_right.bind (run row27873Orientation.signs 2 0xa8439143)) = box27873_1_gram29_run0 := by decide +kernel

private theorem box27873_1_gram29_run : box27873_1_gram19_right.bind (run row27873Orientation.signs 2 0xa8439143) = box27873_1_gram29_run0 :=
  box27873_1_gram29_run0_eq

private def box27873_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram29_run0 0 0 1 7 (-106838978160555) false).map Grid.toRows)
private def box27873_1_gram29_left : Option (Grid 12) := box27873_1_gram29_leftRows.map Grid.ofRows
private theorem box27873_1_gram29_left_eq : splitChild? row27873Orientation.signs box27873_1_gram29_run0 0 0 1 7 (-106838978160555) false = box27873_1_gram29_left := by decide +kernel

private def box27873_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram29_run0 0 0 1 7 (-106838978160555) true).map Grid.toRows)
private def box27873_1_gram29_right : Option (Grid 12) := box27873_1_gram29_rightRows.map Grid.ofRows
private theorem box27873_1_gram29_right_eq : splitChild? row27873Orientation.signs box27873_1_gram29_run0 0 0 1 7 (-106838978160555) true = box27873_1_gram29_right := by decide +kernel

private def box27873_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram29_left.bind (run row27873Orientation.signs 13 0xa273a7434381a281734132107184a87481748473217382717341))).map Grid.toRows)
private def box27873_1_gram30_run0 : Option (Grid 12) := box27873_1_gram30_run0Rows.map Grid.ofRows
private theorem box27873_1_gram30_run0_eq : (box27873_1_gram29_left.bind (run row27873Orientation.signs 13 0xa273a7434381a281734132107184a87481748473217382717341)) = box27873_1_gram30_run0 := by decide +kernel

private theorem box27873_1_gram30_run : box27873_1_gram29_left.bind (run row27873Orientation.signs 13 0xa273a7434381a281734132107184a87481748473217382717341) = box27873_1_gram30_run0 :=
  box27873_1_gram30_run0_eq

private def box27873_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram30_run0 0 0 3 4 (183651477276872) false).map Grid.toRows)
private def box27873_1_gram30_left : Option (Grid 12) := box27873_1_gram30_leftRows.map Grid.ofRows
private theorem box27873_1_gram30_left_eq : splitChild? row27873Orientation.signs box27873_1_gram30_run0 0 0 3 4 (183651477276872) false = box27873_1_gram30_left := by decide +kernel

private def box27873_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram30_run0 0 0 3 4 (183651477276872) true).map Grid.toRows)
private def box27873_1_gram30_right : Option (Grid 12) := box27873_1_gram30_rightRows.map Grid.ofRows
private theorem box27873_1_gram30_right_eq : splitChild? row27873Orientation.signs box27873_1_gram30_run0 0 0 3 4 (183651477276872) true = box27873_1_gram30_right := by decide +kernel

private def box27873_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram30_left.bind (run row27873Orientation.signs 7 0x913090a491439043a07270414031))).map Grid.toRows)
private def box27873_1_gram31_run0 : Option (Grid 12) := box27873_1_gram31_run0Rows.map Grid.ofRows
private theorem box27873_1_gram31_run0_eq : (box27873_1_gram30_left.bind (run row27873Orientation.signs 7 0x913090a491439043a07270414031)) = box27873_1_gram31_run0 := by decide +kernel

private theorem box27873_1_gram31_run : box27873_1_gram30_left.bind (run row27873Orientation.signs 7 0x913090a491439043a07270414031) = box27873_1_gram31_run0 :=
  box27873_1_gram31_run0_eq

def box27873_1_gram31 : Tree 12 := .close 7 0x913090a491439043a07270414031
private theorem box27873_1_gram31_checked : box27873_1_gram31.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box27873_1_gram31_run (by decide +kernel)

private def box27873_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram30_right.bind (run row27873Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27873_1_gram32_run0 : Option (Grid 12) := box27873_1_gram32_run0Rows.map Grid.ofRows
private theorem box27873_1_gram32_run0_eq : (box27873_1_gram30_right.bind (run row27873Orientation.signs 1 0x7043)) = box27873_1_gram32_run0 := by decide +kernel

private theorem box27873_1_gram32_run : box27873_1_gram30_right.bind (run row27873Orientation.signs 1 0x7043) = box27873_1_gram32_run0 :=
  box27873_1_gram32_run0_eq

def box27873_1_gram32 : Tree 12 := .close 1 0x7043
private theorem box27873_1_gram32_checked : box27873_1_gram32.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box27873_1_gram32_run (by decide +kernel)

def box27873_1_gram30 : Tree 12 := .split 13 0xa273a7434381a281734132107184a87481748473217382717341 3 4 (183651477276872) box27873_1_gram31 box27873_1_gram32
private theorem box27873_1_gram30_checked : box27873_1_gram30.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box27873_1_gram30_run box27873_1_gram30_left_eq box27873_1_gram30_right_eq box27873_1_gram31_checked box27873_1_gram32_checked

private def box27873_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram29_right.bind (run row27873Orientation.signs 11 0xa072a281a731a0317031a194a8749174849398717341))).map Grid.toRows)
private def box27873_1_gram33_run0 : Option (Grid 12) := box27873_1_gram33_run0Rows.map Grid.ofRows
private theorem box27873_1_gram33_run0_eq : (box27873_1_gram29_right.bind (run row27873Orientation.signs 11 0xa072a281a731a0317031a194a8749174849398717341)) = box27873_1_gram33_run0 := by decide +kernel

private theorem box27873_1_gram33_run : box27873_1_gram29_right.bind (run row27873Orientation.signs 11 0xa072a281a731a0317031a194a8749174849398717341) = box27873_1_gram33_run0 :=
  box27873_1_gram33_run0_eq

def box27873_1_gram33 : Tree 12 := .close 11 0xa072a281a731a0317031a194a8749174849398717341
private theorem box27873_1_gram33_checked : box27873_1_gram33.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box27873_1_gram33_run (by decide +kernel)

def box27873_1_gram29 : Tree 12 := .split 2 0xa8439143 1 7 (-106838978160555) box27873_1_gram30 box27873_1_gram33
private theorem box27873_1_gram29_checked : box27873_1_gram29.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box27873_1_gram29_run box27873_1_gram29_left_eq box27873_1_gram29_right_eq box27873_1_gram30_checked box27873_1_gram33_checked

def box27873_1_gram19 : Tree 12 := .split 0 0x0 3 4 (166164689878444) box27873_1_gram20 box27873_1_gram29
private theorem box27873_1_gram19_checked : box27873_1_gram19.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box27873_1_gram19_run box27873_1_gram19_left_eq box27873_1_gram19_right_eq box27873_1_gram20_checked box27873_1_gram29_checked

private def box27873_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram18_right.bind (run row27873Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27873_1_gram34_run0 : Option (Grid 12) := box27873_1_gram34_run0Rows.map Grid.ofRows
private theorem box27873_1_gram34_run0_eq : (box27873_1_gram18_right.bind (run row27873Orientation.signs 1 0x9174)) = box27873_1_gram34_run0 := by decide +kernel

private theorem box27873_1_gram34_run : box27873_1_gram18_right.bind (run row27873Orientation.signs 1 0x9174) = box27873_1_gram34_run0 :=
  box27873_1_gram34_run0_eq

private def box27873_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram34_run0 0 0 3 4 (166164689878444) false).map Grid.toRows)
private def box27873_1_gram34_left : Option (Grid 12) := box27873_1_gram34_leftRows.map Grid.ofRows
private theorem box27873_1_gram34_left_eq : splitChild? row27873Orientation.signs box27873_1_gram34_run0 0 0 3 4 (166164689878444) false = box27873_1_gram34_left := by decide +kernel

private def box27873_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_1_gram34_run0 0 0 3 4 (166164689878444) true).map Grid.toRows)
private def box27873_1_gram34_right : Option (Grid 12) := box27873_1_gram34_rightRows.map Grid.ofRows
private theorem box27873_1_gram34_right_eq : splitChild? row27873Orientation.signs box27873_1_gram34_run0 0 0 3 4 (166164689878444) true = box27873_1_gram34_right := by decide +kernel

private def box27873_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram34_left.bind (run row27873Orientation.signs 15 0xa072709190a47094a0727091a741a231a0319031a394a194719491434031))).map Grid.toRows)
private def box27873_1_gram35_run0 : Option (Grid 12) := box27873_1_gram35_run0Rows.map Grid.ofRows
private theorem box27873_1_gram35_run0_eq : (box27873_1_gram34_left.bind (run row27873Orientation.signs 15 0xa072709190a47094a0727091a741a231a0319031a394a194719491434031)) = box27873_1_gram35_run0 := by decide +kernel

private theorem box27873_1_gram35_run : box27873_1_gram34_left.bind (run row27873Orientation.signs 15 0xa072709190a47094a0727091a741a231a0319031a394a194719491434031) = box27873_1_gram35_run0 :=
  box27873_1_gram35_run0_eq

def box27873_1_gram35 : Tree 12 := .close 15 0xa072709190a47094a0727091a741a231a0319031a394a194719491434031
private theorem box27873_1_gram35_checked : box27873_1_gram35.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box27873_1_gram35_run (by decide +kernel)

private def box27873_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_1_gram34_right.bind (run row27873Orientation.signs 2 0x41939143))).map Grid.toRows)
private def box27873_1_gram36_run0 : Option (Grid 12) := box27873_1_gram36_run0Rows.map Grid.ofRows
private theorem box27873_1_gram36_run0_eq : (box27873_1_gram34_right.bind (run row27873Orientation.signs 2 0x41939143)) = box27873_1_gram36_run0 := by decide +kernel

private theorem box27873_1_gram36_run : box27873_1_gram34_right.bind (run row27873Orientation.signs 2 0x41939143) = box27873_1_gram36_run0 :=
  box27873_1_gram36_run0_eq

def box27873_1_gram36 : Tree 12 := .close 2 0x41939143
private theorem box27873_1_gram36_checked : box27873_1_gram36.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box27873_1_gram36_run (by decide +kernel)

def box27873_1_gram34 : Tree 12 := .split 1 0x9174 3 4 (166164689878444) box27873_1_gram35 box27873_1_gram36
private theorem box27873_1_gram34_checked : box27873_1_gram34.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box27873_1_gram34_run box27873_1_gram34_left_eq box27873_1_gram34_right_eq box27873_1_gram35_checked box27873_1_gram36_checked

def box27873_1_gram18 : Tree 12 := .split 2 0x70944031 1 7 (-78861426920899) box27873_1_gram19 box27873_1_gram34
private theorem box27873_1_gram18_checked : box27873_1_gram18.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27873_1_gram18_run box27873_1_gram18_left_eq box27873_1_gram18_right_eq box27873_1_gram19_checked box27873_1_gram34_checked

def box27873_1_gram0 : Tree 12 := .split 11 0x21303210213032102130321084b77094a04121303210 3 4 (127802624804509) box27873_1_gram1 box27873_1_gram18
private theorem box27873_1_gram0_checked : box27873_1_gram0.checkToFrom row27873Orientation.signs (fun _ => false) box27873_1_start = true :=
  Tree.checkToFrom_split_eq box27873_1_gram0_run box27873_1_gram0_left_eq box27873_1_gram0_right_eq box27873_1_gram1_checked box27873_1_gram18_checked

def box27873_1 : CoherenceTree 12 := .box box27873_1_gram0

theorem box27873_1_checked : box27873_1.withAngles row27873Pattern row27873Orientation.signs row27873Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27873Pattern) (s := row27873Orientation.signs) (cuts := row27873Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27873_1_gram0)
    box27873_1_start_eq box27873_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
