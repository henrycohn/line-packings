module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17501 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17501_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17501Pattern row17501Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box17501_3_start : Option (Grid 12) := box17501_3_startRows.map Grid.ofRows
private theorem box17501_3_start_eq : (some (angleStart row17501Pattern row17501Cuts (204896190859312, 205265626766245))) = box17501_3_start := by decide +kernel

private def box17501_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_start.bind (run row17501Orientation.signs 4 0x709597a542654031))).map Grid.toRows)
private def box17501_3_gram0_run0 : Option (Grid 12) := box17501_3_gram0_run0Rows.map Grid.ofRows
private theorem box17501_3_gram0_run0_eq : (box17501_3_start.bind (run row17501Orientation.signs 4 0x709597a542654031)) = box17501_3_gram0_run0 := by decide +kernel

private theorem box17501_3_gram0_run : box17501_3_start.bind (run row17501Orientation.signs 4 0x709597a542654031) = box17501_3_gram0_run0 :=
  box17501_3_gram0_run0_eq

private def box17501_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram0_run0 0 0 3 6 (-111046945961444) false).map Grid.toRows)
private def box17501_3_gram0_left : Option (Grid 12) := box17501_3_gram0_leftRows.map Grid.ofRows
private theorem box17501_3_gram0_left_eq : splitChild? row17501Orientation.signs box17501_3_gram0_run0 0 0 3 6 (-111046945961444) false = box17501_3_gram0_left := by decide +kernel

private def box17501_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram0_run0 0 0 3 6 (-111046945961444) true).map Grid.toRows)
private def box17501_3_gram0_right : Option (Grid 12) := box17501_3_gram0_rightRows.map Grid.ofRows
private theorem box17501_3_gram0_right_eq : splitChild? row17501Orientation.signs box17501_3_gram0_run0 0 0 3 6 (-111046945961444) true = box17501_3_gram0_right := by decide +kernel

private def box17501_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram0_left.bind (run row17501Orientation.signs 1 0x3260))).map Grid.toRows)
private def box17501_3_gram1_run0 : Option (Grid 12) := box17501_3_gram1_run0Rows.map Grid.ofRows
private theorem box17501_3_gram1_run0_eq : (box17501_3_gram0_left.bind (run row17501Orientation.signs 1 0x3260)) = box17501_3_gram1_run0 := by decide +kernel

private theorem box17501_3_gram1_run : box17501_3_gram0_left.bind (run row17501Orientation.signs 1 0x3260) = box17501_3_gram1_run0 :=
  box17501_3_gram1_run0_eq

private def box17501_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram1_run0 0 0 2 3 (77820545077853) false).map Grid.toRows)
private def box17501_3_gram1_left : Option (Grid 12) := box17501_3_gram1_leftRows.map Grid.ofRows
private theorem box17501_3_gram1_left_eq : splitChild? row17501Orientation.signs box17501_3_gram1_run0 0 0 2 3 (77820545077853) false = box17501_3_gram1_left := by decide +kernel

private def box17501_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram1_run0 0 0 2 3 (77820545077853) true).map Grid.toRows)
private def box17501_3_gram1_right : Option (Grid 12) := box17501_3_gram1_rightRows.map Grid.ofRows
private theorem box17501_3_gram1_right_eq : splitChild? row17501Orientation.signs box17501_3_gram1_run0 0 0 2 3 (77820545077853) true = box17501_3_gram1_right := by decide +kernel

private theorem box17501_3_gram2_run : box17501_3_gram1_left.bind (run row17501Orientation.signs 0 0x0) = box17501_3_gram1_left :=
  run_from_zero row17501Orientation.signs 0 box17501_3_gram1_left

private def box17501_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram1_left 0 0 3 6 (-158156286363845) false).map Grid.toRows)
private def box17501_3_gram2_left : Option (Grid 12) := box17501_3_gram2_leftRows.map Grid.ofRows
private theorem box17501_3_gram2_left_eq : splitChild? row17501Orientation.signs box17501_3_gram1_left 0 0 3 6 (-158156286363845) false = box17501_3_gram2_left := by decide +kernel

private def box17501_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram1_left 0 0 3 6 (-158156286363845) true).map Grid.toRows)
private def box17501_3_gram2_right : Option (Grid 12) := box17501_3_gram2_rightRows.map Grid.ofRows
private theorem box17501_3_gram2_right_eq : splitChild? row17501Orientation.signs box17501_3_gram1_left 0 0 3 6 (-158156286363845) true = box17501_3_gram2_right := by decide +kernel

private theorem box17501_3_gram3_run : box17501_3_gram2_left.bind (run row17501Orientation.signs 0 0x0) = box17501_3_gram2_left :=
  run_from_zero row17501Orientation.signs 0 box17501_3_gram2_left

private def box17501_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram2_left 0 0 2 3 (47324405117247) false).map Grid.toRows)
private def box17501_3_gram3_left : Option (Grid 12) := box17501_3_gram3_leftRows.map Grid.ofRows
private theorem box17501_3_gram3_left_eq : splitChild? row17501Orientation.signs box17501_3_gram2_left 0 0 2 3 (47324405117247) false = box17501_3_gram3_left := by decide +kernel

private def box17501_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram2_left 0 0 2 3 (47324405117247) true).map Grid.toRows)
private def box17501_3_gram3_right : Option (Grid 12) := box17501_3_gram3_rightRows.map Grid.ofRows
private theorem box17501_3_gram3_right_eq : splitChild? row17501Orientation.signs box17501_3_gram2_left 0 0 2 3 (47324405117247) true = box17501_3_gram3_right := by decide +kernel

private def box17501_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram3_left.bind (run row17501Orientation.signs 4 0x5362813221307320))).map Grid.toRows)
private def box17501_3_gram4_run0 : Option (Grid 12) := box17501_3_gram4_run0Rows.map Grid.ofRows
private theorem box17501_3_gram4_run0_eq : (box17501_3_gram3_left.bind (run row17501Orientation.signs 4 0x5362813221307320)) = box17501_3_gram4_run0 := by decide +kernel

private theorem box17501_3_gram4_run : box17501_3_gram3_left.bind (run row17501Orientation.signs 4 0x5362813221307320) = box17501_3_gram4_run0 :=
  box17501_3_gram4_run0_eq

private def box17501_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram4_run0 0 0 3 6 (-181710956565045) false).map Grid.toRows)
private def box17501_3_gram4_left : Option (Grid 12) := box17501_3_gram4_leftRows.map Grid.ofRows
private theorem box17501_3_gram4_left_eq : splitChild? row17501Orientation.signs box17501_3_gram4_run0 0 0 3 6 (-181710956565045) false = box17501_3_gram4_left := by decide +kernel

private def box17501_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram4_run0 0 0 3 6 (-181710956565045) true).map Grid.toRows)
private def box17501_3_gram4_right : Option (Grid 12) := box17501_3_gram4_rightRows.map Grid.ofRows
private theorem box17501_3_gram4_right_eq : splitChild? row17501Orientation.signs box17501_3_gram4_run0 0 0 3 6 (-181710956565045) true = box17501_3_gram4_right := by decide +kernel

private def box17501_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram4_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_3_gram5_run0 : Option (Grid 12) := box17501_3_gram5_run0Rows.map Grid.ofRows
private theorem box17501_3_gram5_run0_eq : (box17501_3_gram4_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_3_gram5_run0 := by decide +kernel

private theorem box17501_3_gram5_run : box17501_3_gram4_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_3_gram5_run0 :=
  box17501_3_gram5_run0_eq

def box17501_3_gram5 : Tree 12 := .close 1 0x6130
private theorem box17501_3_gram5_checked : box17501_3_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box17501_3_gram5_run (by decide +kernel)

private def box17501_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram4_right.bind (run row17501Orientation.signs 15 0x739553868532b28753868795853253868532538691828596809392839863))).map Grid.toRows)
private def box17501_3_gram6_run0 : Option (Grid 12) := box17501_3_gram6_run0Rows.map Grid.ofRows
private theorem box17501_3_gram6_run0_eq : (box17501_3_gram4_right.bind (run row17501Orientation.signs 15 0x739553868532b28753868795853253868532538691828596809392839863)) = box17501_3_gram6_run0 := by decide +kernel

private theorem box17501_3_gram6_run : box17501_3_gram4_right.bind (run row17501Orientation.signs 15 0x739553868532b28753868795853253868532538691828596809392839863) = box17501_3_gram6_run0 :=
  box17501_3_gram6_run0_eq

private def box17501_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram6_run0 0 0 2 3 (32076335136944) false).map Grid.toRows)
private def box17501_3_gram6_left : Option (Grid 12) := box17501_3_gram6_leftRows.map Grid.ofRows
private theorem box17501_3_gram6_left_eq : splitChild? row17501Orientation.signs box17501_3_gram6_run0 0 0 2 3 (32076335136944) false = box17501_3_gram6_left := by decide +kernel

private def box17501_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram6_run0 0 0 2 3 (32076335136944) true).map Grid.toRows)
private def box17501_3_gram6_right : Option (Grid 12) := box17501_3_gram6_rightRows.map Grid.ofRows
private theorem box17501_3_gram6_right_eq : splitChild? row17501Orientation.signs box17501_3_gram6_run0 0 0 2 3 (32076335136944) true = box17501_3_gram6_right := by decide +kernel

private def box17501_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram6_left.bind (run row17501Orientation.signs 20 0xa273a253738287b1712082b75386a395b28387b2b372536287328532813271327032b28121307320))).map Grid.toRows)
private def box17501_3_gram7_run0 : Option (Grid 12) := box17501_3_gram7_run0Rows.map Grid.ofRows
private theorem box17501_3_gram7_run0_eq : (box17501_3_gram6_left.bind (run row17501Orientation.signs 20 0xa273a253738287b1712082b75386a395b28387b2b372536287328532813271327032b28121307320)) = box17501_3_gram7_run0 := by decide +kernel

private theorem box17501_3_gram7_run : box17501_3_gram6_left.bind (run row17501Orientation.signs 20 0xa273a253738287b1712082b75386a395b28387b2b372536287328532813271327032b28121307320) = box17501_3_gram7_run0 :=
  box17501_3_gram7_run0_eq

def box17501_3_gram7 : Tree 12 := .close 20 0xa273a253738287b1712082b75386a395b28387b2b372536287328532813271327032b28121307320
private theorem box17501_3_gram7_checked : box17501_3_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box17501_3_gram7_run (by decide +kernel)

private def box17501_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram6_right.bind (run row17501Orientation.signs 14 0xb186b6936193b983b683b382b97281326132b2819231b32182302130))).map Grid.toRows)
private def box17501_3_gram8_run0 : Option (Grid 12) := box17501_3_gram8_run0Rows.map Grid.ofRows
private theorem box17501_3_gram8_run0_eq : (box17501_3_gram6_right.bind (run row17501Orientation.signs 14 0xb186b6936193b983b683b382b97281326132b2819231b32182302130)) = box17501_3_gram8_run0 := by decide +kernel

private theorem box17501_3_gram8_run : box17501_3_gram6_right.bind (run row17501Orientation.signs 14 0xb186b6936193b983b683b382b97281326132b2819231b32182302130) = box17501_3_gram8_run0 :=
  box17501_3_gram8_run0_eq

def box17501_3_gram8 : Tree 12 := .close 14 0xb186b6936193b983b683b382b97281326132b2819231b32182302130
private theorem box17501_3_gram8_checked : box17501_3_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box17501_3_gram8_run (by decide +kernel)

def box17501_3_gram6 : Tree 12 := .split 15 0x739553868532b28753868795853253868532538691828596809392839863 2 3 (32076335136944) box17501_3_gram7 box17501_3_gram8
private theorem box17501_3_gram6_checked : box17501_3_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box17501_3_gram6_run box17501_3_gram6_left_eq box17501_3_gram6_right_eq box17501_3_gram7_checked box17501_3_gram8_checked

def box17501_3_gram4 : Tree 12 := .split 4 0x5362813221307320 3 6 (-181710956565045) box17501_3_gram5 box17501_3_gram6
private theorem box17501_3_gram4_checked : box17501_3_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box17501_3_gram4_run box17501_3_gram4_left_eq box17501_3_gram4_right_eq box17501_3_gram5_checked box17501_3_gram6_checked

private def box17501_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram3_right.bind (run row17501Orientation.signs 1 0x6032))).map Grid.toRows)
private def box17501_3_gram9_run0 : Option (Grid 12) := box17501_3_gram9_run0Rows.map Grid.ofRows
private theorem box17501_3_gram9_run0_eq : (box17501_3_gram3_right.bind (run row17501Orientation.signs 1 0x6032)) = box17501_3_gram9_run0 := by decide +kernel

private theorem box17501_3_gram9_run : box17501_3_gram3_right.bind (run row17501Orientation.signs 1 0x6032) = box17501_3_gram9_run0 :=
  box17501_3_gram9_run0_eq

def box17501_3_gram9 : Tree 12 := .close 1 0x6032
private theorem box17501_3_gram9_checked : box17501_3_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box17501_3_gram9_run (by decide +kernel)

def box17501_3_gram3 : Tree 12 := .split 0 0x0 2 3 (47324405117247) box17501_3_gram4 box17501_3_gram9
private theorem box17501_3_gram3_checked : box17501_3_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box17501_3_gram3_run box17501_3_gram3_left_eq box17501_3_gram3_right_eq box17501_3_gram4_checked box17501_3_gram9_checked

private theorem box17501_3_gram10_run : box17501_3_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_3_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_3_gram2_right

private def box17501_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram2_right 0 0 2 3 (47324405117247) false).map Grid.toRows)
private def box17501_3_gram10_left : Option (Grid 12) := box17501_3_gram10_leftRows.map Grid.ofRows
private theorem box17501_3_gram10_left_eq : splitChild? row17501Orientation.signs box17501_3_gram2_right 0 0 2 3 (47324405117247) false = box17501_3_gram10_left := by decide +kernel

private def box17501_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram2_right 0 0 2 3 (47324405117247) true).map Grid.toRows)
private def box17501_3_gram10_right : Option (Grid 12) := box17501_3_gram10_rightRows.map Grid.ofRows
private theorem box17501_3_gram10_right_eq : splitChild? row17501Orientation.signs box17501_3_gram2_right 0 0 2 3 (47324405117247) true = box17501_3_gram10_right := by decide +kernel

private def box17501_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram10_left.bind (run row17501Orientation.signs 4 0xb287213073205320))).map Grid.toRows)
private def box17501_3_gram11_run0 : Option (Grid 12) := box17501_3_gram11_run0Rows.map Grid.ofRows
private theorem box17501_3_gram11_run0_eq : (box17501_3_gram10_left.bind (run row17501Orientation.signs 4 0xb287213073205320)) = box17501_3_gram11_run0 := by decide +kernel

private theorem box17501_3_gram11_run : box17501_3_gram10_left.bind (run row17501Orientation.signs 4 0xb287213073205320) = box17501_3_gram11_run0 :=
  box17501_3_gram11_run0_eq

private def box17501_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram11_run0 0 0 3 6 (-134601616162645) false).map Grid.toRows)
private def box17501_3_gram11_left : Option (Grid 12) := box17501_3_gram11_leftRows.map Grid.ofRows
private theorem box17501_3_gram11_left_eq : splitChild? row17501Orientation.signs box17501_3_gram11_run0 0 0 3 6 (-134601616162645) false = box17501_3_gram11_left := by decide +kernel

private def box17501_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram11_run0 0 0 3 6 (-134601616162645) true).map Grid.toRows)
private def box17501_3_gram11_right : Option (Grid 12) := box17501_3_gram11_rightRows.map Grid.ofRows
private theorem box17501_3_gram11_right_eq : splitChild? row17501Orientation.signs box17501_3_gram11_run0 0 0 3 6 (-134601616162645) true = box17501_3_gram11_right := by decide +kernel

private def box17501_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram11_left.bind (run row17501Orientation.signs 6 0x739553868596928398635362))).map Grid.toRows)
private def box17501_3_gram12_run0 : Option (Grid 12) := box17501_3_gram12_run0Rows.map Grid.ofRows
private theorem box17501_3_gram12_run0_eq : (box17501_3_gram11_left.bind (run row17501Orientation.signs 6 0x739553868596928398635362)) = box17501_3_gram12_run0 := by decide +kernel

private theorem box17501_3_gram12_run : box17501_3_gram11_left.bind (run row17501Orientation.signs 6 0x739553868596928398635362) = box17501_3_gram12_run0 :=
  box17501_3_gram12_run0_eq

private def box17501_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram12_run0 0 0 2 3 (32076335136944) false).map Grid.toRows)
private def box17501_3_gram12_left : Option (Grid 12) := box17501_3_gram12_leftRows.map Grid.ofRows
private theorem box17501_3_gram12_left_eq : splitChild? row17501Orientation.signs box17501_3_gram12_run0 0 0 2 3 (32076335136944) false = box17501_3_gram12_left := by decide +kernel

private def box17501_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram12_run0 0 0 2 3 (32076335136944) true).map Grid.toRows)
private def box17501_3_gram12_right : Option (Grid 12) := box17501_3_gram12_rightRows.map Grid.ofRows
private theorem box17501_3_gram12_right_eq : splitChild? row17501Orientation.signs box17501_3_gram12_run0 0 0 2 3 (32076335136944) true = box17501_3_gram12_right := by decide +kernel

private def box17501_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram12_left.bind (run row17501Orientation.signs 17 0x98758793859398737382873287b17120739587b25362813271327032b28121307320))).map Grid.toRows)
private def box17501_3_gram13_run0 : Option (Grid 12) := box17501_3_gram13_run0Rows.map Grid.ofRows
private theorem box17501_3_gram13_run0_eq : (box17501_3_gram12_left.bind (run row17501Orientation.signs 17 0x98758793859398737382873287b17120739587b25362813271327032b28121307320)) = box17501_3_gram13_run0 := by decide +kernel

private theorem box17501_3_gram13_run : box17501_3_gram12_left.bind (run row17501Orientation.signs 17 0x98758793859398737382873287b17120739587b25362813271327032b28121307320) = box17501_3_gram13_run0 :=
  box17501_3_gram13_run0_eq

def box17501_3_gram13 : Tree 12 := .close 17 0x98758793859398737382873287b17120739587b25362813271327032b28121307320
private theorem box17501_3_gram13_checked : box17501_3_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box17501_3_gram13_run (by decide +kernel)

private def box17501_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram12_right.bind (run row17501Orientation.signs 18 0xb972976276b1b981b681b2818261923171206193b98392839182813271326132b3212130))).map Grid.toRows)
private def box17501_3_gram14_run0 : Option (Grid 12) := box17501_3_gram14_run0Rows.map Grid.ofRows
private theorem box17501_3_gram14_run0_eq : (box17501_3_gram12_right.bind (run row17501Orientation.signs 18 0xb972976276b1b981b681b2818261923171206193b98392839182813271326132b3212130)) = box17501_3_gram14_run0 := by decide +kernel

private theorem box17501_3_gram14_run : box17501_3_gram12_right.bind (run row17501Orientation.signs 18 0xb972976276b1b981b681b2818261923171206193b98392839182813271326132b3212130) = box17501_3_gram14_run0 :=
  box17501_3_gram14_run0_eq

def box17501_3_gram14 : Tree 12 := .close 18 0xb972976276b1b981b681b2818261923171206193b98392839182813271326132b3212130
private theorem box17501_3_gram14_checked : box17501_3_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box17501_3_gram14_run (by decide +kernel)

def box17501_3_gram12 : Tree 12 := .split 6 0x739553868596928398635362 2 3 (32076335136944) box17501_3_gram13 box17501_3_gram14
private theorem box17501_3_gram12_checked : box17501_3_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box17501_3_gram12_run box17501_3_gram12_left_eq box17501_3_gram12_right_eq box17501_3_gram13_checked box17501_3_gram14_checked

private def box17501_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram11_right.bind (run row17501Orientation.signs 32 0x62a5a265a693a652a352a2b7ba95b983b972b372b532b3827382b287829673959283a25387b2b281b287829673a5a395928387b253628132b281b28782965386926387b28132b2818596829692839863))).map Grid.toRows)
private def box17501_3_gram15_run0 : Option (Grid 12) := box17501_3_gram15_run0Rows.map Grid.ofRows
private theorem box17501_3_gram15_run0_eq : (box17501_3_gram11_right.bind (run row17501Orientation.signs 32 0x62a5a265a693a652a352a2b7ba95b983b972b372b532b3827382b287829673959283a25387b2b281b287829673a5a395928387b253628132b281b28782965386926387b28132b2818596829692839863)) = box17501_3_gram15_run0 := by decide +kernel

private def box17501_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram15_run0.bind (run row17501Orientation.signs 8 0x62a5a265a693a652a352a2b7ba95b983))).map Grid.toRows)
private def box17501_3_gram15_run32 : Option (Grid 12) := box17501_3_gram15_run32Rows.map Grid.ofRows
private theorem box17501_3_gram15_run32_eq : (box17501_3_gram15_run0.bind (run row17501Orientation.signs 8 0x62a5a265a693a652a352a2b7ba95b983)) = box17501_3_gram15_run32 := by decide +kernel

private theorem box17501_3_gram15_run : box17501_3_gram11_right.bind (run row17501Orientation.signs 40 0x62a5a265a693a652a352a2b7ba95b983b972b372b532b3827382b287829673959283a25387b2b281b287829673a5a395928387b253628132b281b28782965386926387b28132b2818596829692839863) = box17501_3_gram15_run32 :=
  run_from_eq row17501Orientation.signs 32 8 0x62a5a265a693a652a352a2b7ba95b983b972b372b532b3827382b287829673959283a25387b2b281b287829673a5a395928387b253628132b281b28782965386926387b28132b2818596829692839863 box17501_3_gram15_run0_eq (box17501_3_gram15_run32_eq)

def box17501_3_gram15 : Tree 12 := .close 40 0x62a5a265a693a652a352a2b7ba95b983b972b372b532b3827382b287829673959283a25387b2b281b287829673a5a395928387b253628132b281b28782965386926387b28132b2818596829692839863
private theorem box17501_3_gram15_checked : box17501_3_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box17501_3_gram15_run (by decide +kernel)

def box17501_3_gram11 : Tree 12 := .split 4 0xb287213073205320 3 6 (-134601616162645) box17501_3_gram12 box17501_3_gram15
private theorem box17501_3_gram11_checked : box17501_3_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box17501_3_gram11_run box17501_3_gram11_left_eq box17501_3_gram11_right_eq box17501_3_gram12_checked box17501_3_gram15_checked

private def box17501_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130))).map Grid.toRows)
private def box17501_3_gram16_run0 : Option (Grid 12) := box17501_3_gram16_run0Rows.map Grid.ofRows
private theorem box17501_3_gram16_run0_eq : (box17501_3_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130)) = box17501_3_gram16_run0 := by decide +kernel

private theorem box17501_3_gram16_run : box17501_3_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130) = box17501_3_gram16_run0 :=
  box17501_3_gram16_run0_eq

def box17501_3_gram16 : Tree 12 := .close 6 0x304140212130324143212130
private theorem box17501_3_gram16_checked : box17501_3_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box17501_3_gram16_run (by decide +kernel)

def box17501_3_gram10 : Tree 12 := .split 0 0x0 2 3 (47324405117247) box17501_3_gram11 box17501_3_gram16
private theorem box17501_3_gram10_checked : box17501_3_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_3_gram10_run box17501_3_gram10_left_eq box17501_3_gram10_right_eq box17501_3_gram11_checked box17501_3_gram16_checked

def box17501_3_gram2 : Tree 12 := .split 0 0x0 3 6 (-158156286363845) box17501_3_gram3 box17501_3_gram10
private theorem box17501_3_gram2_checked : box17501_3_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_3_gram2_run box17501_3_gram2_left_eq box17501_3_gram2_right_eq box17501_3_gram3_checked box17501_3_gram10_checked

private def box17501_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320))).map Grid.toRows)
private def box17501_3_gram17_run0 : Option (Grid 12) := box17501_3_gram17_run0Rows.map Grid.ofRows
private theorem box17501_3_gram17_run0_eq : (box17501_3_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320)) = box17501_3_gram17_run0 := by decide +kernel

private theorem box17501_3_gram17_run : box17501_3_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320) = box17501_3_gram17_run0 :=
  box17501_3_gram17_run0_eq

def box17501_3_gram17 : Tree 12 := .close 4 0x3241432121304320
private theorem box17501_3_gram17_checked : box17501_3_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_3_gram17_run (by decide +kernel)

def box17501_3_gram1 : Tree 12 := .split 1 0x3260 2 3 (77820545077853) box17501_3_gram2 box17501_3_gram17
private theorem box17501_3_gram1_checked : box17501_3_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_3_gram1_run box17501_3_gram1_left_eq box17501_3_gram1_right_eq box17501_3_gram2_checked box17501_3_gram17_checked

private def box17501_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram0_right.bind (run row17501Orientation.signs 4 0x5396809661839863))).map Grid.toRows)
private def box17501_3_gram18_run0 : Option (Grid 12) := box17501_3_gram18_run0Rows.map Grid.ofRows
private theorem box17501_3_gram18_run0_eq : (box17501_3_gram0_right.bind (run row17501Orientation.signs 4 0x5396809661839863)) = box17501_3_gram18_run0 := by decide +kernel

private theorem box17501_3_gram18_run : box17501_3_gram0_right.bind (run row17501Orientation.signs 4 0x5396809661839863) = box17501_3_gram18_run0 :=
  box17501_3_gram18_run0_eq

private def box17501_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram18_run0 0 0 2 3 (76027755593212) false).map Grid.toRows)
private def box17501_3_gram18_left : Option (Grid 12) := box17501_3_gram18_leftRows.map Grid.ofRows
private theorem box17501_3_gram18_left_eq : splitChild? row17501Orientation.signs box17501_3_gram18_run0 0 0 2 3 (76027755593212) false = box17501_3_gram18_left := by decide +kernel

private def box17501_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram18_run0 0 0 2 3 (76027755593212) true).map Grid.toRows)
private def box17501_3_gram18_right : Option (Grid 12) := box17501_3_gram18_rightRows.map Grid.ofRows
private theorem box17501_3_gram18_right_eq : splitChild? row17501Orientation.signs box17501_3_gram18_run0 0 0 2 3 (76027755593212) true = box17501_3_gram18_right := by decide +kernel

private def box17501_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram18_left.bind (run row17501Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box17501_3_gram19_run0 : Option (Grid 12) := box17501_3_gram19_run0Rows.map Grid.ofRows
private theorem box17501_3_gram19_run0_eq : (box17501_3_gram18_left.bind (run row17501Orientation.signs 2 0x61202130)) = box17501_3_gram19_run0 := by decide +kernel

private theorem box17501_3_gram19_run : box17501_3_gram18_left.bind (run row17501Orientation.signs 2 0x61202130) = box17501_3_gram19_run0 :=
  box17501_3_gram19_run0_eq

private def box17501_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram19_run0 0 0 3 6 (-63937605559043) false).map Grid.toRows)
private def box17501_3_gram19_left : Option (Grid 12) := box17501_3_gram19_leftRows.map Grid.ofRows
private theorem box17501_3_gram19_left_eq : splitChild? row17501Orientation.signs box17501_3_gram19_run0 0 0 3 6 (-63937605559043) false = box17501_3_gram19_left := by decide +kernel

private def box17501_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram19_run0 0 0 3 6 (-63937605559043) true).map Grid.toRows)
private def box17501_3_gram19_right : Option (Grid 12) := box17501_3_gram19_rightRows.map Grid.ofRows
private theorem box17501_3_gram19_right_eq : splitChild? row17501Orientation.signs box17501_3_gram19_run0 0 0 3 6 (-63937605559043) true = box17501_3_gram19_right := by decide +kernel

private theorem box17501_3_gram20_run : box17501_3_gram19_left.bind (run row17501Orientation.signs 0 0x0) = box17501_3_gram19_left :=
  run_from_zero row17501Orientation.signs 0 box17501_3_gram19_left

private def box17501_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram19_left 0 0 2 3 (46428010374927) false).map Grid.toRows)
private def box17501_3_gram20_left : Option (Grid 12) := box17501_3_gram20_leftRows.map Grid.ofRows
private theorem box17501_3_gram20_left_eq : splitChild? row17501Orientation.signs box17501_3_gram19_left 0 0 2 3 (46428010374927) false = box17501_3_gram20_left := by decide +kernel

private def box17501_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_3_gram19_left 0 0 2 3 (46428010374927) true).map Grid.toRows)
private def box17501_3_gram20_right : Option (Grid 12) := box17501_3_gram20_rightRows.map Grid.ofRows
private theorem box17501_3_gram20_right_eq : splitChild? row17501Orientation.signs box17501_3_gram19_left 0 0 2 3 (46428010374927) true = box17501_3_gram20_right := by decide +kernel

private def box17501_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram20_left.bind (run row17501Orientation.signs 22 0x6152216061306183605250318130513080636052503180965132986351826352853250325362803221305320))).map Grid.toRows)
private def box17501_3_gram21_run0 : Option (Grid 12) := box17501_3_gram21_run0Rows.map Grid.ofRows
private theorem box17501_3_gram21_run0_eq : (box17501_3_gram20_left.bind (run row17501Orientation.signs 22 0x6152216061306183605250318130513080636052503180965132986351826352853250325362803221305320)) = box17501_3_gram21_run0 := by decide +kernel

private theorem box17501_3_gram21_run : box17501_3_gram20_left.bind (run row17501Orientation.signs 22 0x6152216061306183605250318130513080636052503180965132986351826352853250325362803221305320) = box17501_3_gram21_run0 :=
  box17501_3_gram21_run0_eq

def box17501_3_gram21 : Tree 12 := .close 22 0x6152216061306183605250318130513080636052503180965132986351826352853250325362803221305320
private theorem box17501_3_gram21_checked : box17501_3_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box17501_3_gram21_run (by decide +kernel)

private def box17501_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram20_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_3_gram22_run0 : Option (Grid 12) := box17501_3_gram22_run0Rows.map Grid.ofRows
private theorem box17501_3_gram22_run0_eq : (box17501_3_gram20_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_3_gram22_run0 := by decide +kernel

private theorem box17501_3_gram22_run : box17501_3_gram20_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_3_gram22_run0 :=
  box17501_3_gram22_run0_eq

def box17501_3_gram22 : Tree 12 := .close 1 0x8230
private theorem box17501_3_gram22_checked : box17501_3_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box17501_3_gram22_run (by decide +kernel)

def box17501_3_gram20 : Tree 12 := .split 0 0x0 2 3 (46428010374927) box17501_3_gram21 box17501_3_gram22
private theorem box17501_3_gram20_checked : box17501_3_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box17501_3_gram20_run box17501_3_gram20_left_eq box17501_3_gram20_right_eq box17501_3_gram21_checked box17501_3_gram22_checked

private def box17501_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram19_right.bind (run row17501Orientation.signs 2 0x60316130))).map Grid.toRows)
private def box17501_3_gram23_run0 : Option (Grid 12) := box17501_3_gram23_run0Rows.map Grid.ofRows
private theorem box17501_3_gram23_run0_eq : (box17501_3_gram19_right.bind (run row17501Orientation.signs 2 0x60316130)) = box17501_3_gram23_run0 := by decide +kernel

private theorem box17501_3_gram23_run : box17501_3_gram19_right.bind (run row17501Orientation.signs 2 0x60316130) = box17501_3_gram23_run0 :=
  box17501_3_gram23_run0_eq

def box17501_3_gram23 : Tree 12 := .close 2 0x60316130
private theorem box17501_3_gram23_checked : box17501_3_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box17501_3_gram23_run (by decide +kernel)

def box17501_3_gram19 : Tree 12 := .split 2 0x61202130 3 6 (-63937605559043) box17501_3_gram20 box17501_3_gram23
private theorem box17501_3_gram19_checked : box17501_3_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box17501_3_gram19_run box17501_3_gram19_left_eq box17501_3_gram19_right_eq box17501_3_gram20_checked box17501_3_gram23_checked

private def box17501_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_3_gram18_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_3_gram24_run0 : Option (Grid 12) := box17501_3_gram24_run0Rows.map Grid.ofRows
private theorem box17501_3_gram24_run0_eq : (box17501_3_gram18_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_3_gram24_run0 := by decide +kernel

private theorem box17501_3_gram24_run : box17501_3_gram18_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_3_gram24_run0 :=
  box17501_3_gram24_run0_eq

def box17501_3_gram24 : Tree 12 := .close 1 0x8230
private theorem box17501_3_gram24_checked : box17501_3_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box17501_3_gram24_run (by decide +kernel)

def box17501_3_gram18 : Tree 12 := .split 4 0x5396809661839863 2 3 (76027755593212) box17501_3_gram19 box17501_3_gram24
private theorem box17501_3_gram18_checked : box17501_3_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_3_gram18_run box17501_3_gram18_left_eq box17501_3_gram18_right_eq box17501_3_gram19_checked box17501_3_gram24_checked

def box17501_3_gram0 : Tree 12 := .split 4 0x709597a542654031 3 6 (-111046945961444) box17501_3_gram1 box17501_3_gram18
private theorem box17501_3_gram0_checked : box17501_3_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_3_start = true :=
  Tree.checkToFrom_split_eq box17501_3_gram0_run box17501_3_gram0_left_eq box17501_3_gram0_right_eq box17501_3_gram1_checked box17501_3_gram18_checked

def box17501_3 : CoherenceTree 12 := .box box17501_3_gram0

theorem box17501_3_checked : box17501_3.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box17501_3_gram0)
    box17501_3_start_eq box17501_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
