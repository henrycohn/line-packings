module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21513 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21513_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21513Pattern row21513Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box21513_3_start : Option (Grid 12) := box21513_3_startRows.map Grid.ofRows
private theorem box21513_3_start_eq : (some (angleStart row21513Pattern row21513Cuts (204896190859312, 205265626766245))) = box21513_3_start := by decide +kernel

private def box21513_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_start.bind (run row21513Orientation.signs 14 0x21535432423121303210215342302130321021538531328021303210))).map Grid.toRows)
private def box21513_3_gram0_run0 : Option (Grid 12) := box21513_3_gram0_run0Rows.map Grid.ofRows
private theorem box21513_3_gram0_run0_eq : (box21513_3_start.bind (run row21513Orientation.signs 14 0x21535432423121303210215342302130321021538531328021303210)) = box21513_3_gram0_run0 := by decide +kernel

private theorem box21513_3_gram0_run : box21513_3_start.bind (run row21513Orientation.signs 14 0x21535432423121303210215342302130321021538531328021303210) = box21513_3_gram0_run0 :=
  box21513_3_gram0_run0_eq

private def box21513_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram0_run0 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box21513_3_gram0_left : Option (Grid 12) := box21513_3_gram0_leftRows.map Grid.ofRows
private theorem box21513_3_gram0_left_eq : splitChild? row21513Orientation.signs box21513_3_gram0_run0 0 0 4 7 (-111046945961444) false = box21513_3_gram0_left := by decide +kernel

private def box21513_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram0_run0 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box21513_3_gram0_right : Option (Grid 12) := box21513_3_gram0_rightRows.map Grid.ofRows
private theorem box21513_3_gram0_right_eq : splitChild? row21513Orientation.signs box21513_3_gram0_run0 0 0 4 7 (-111046945961444) true = box21513_3_gram0_right := by decide +kernel

private def box21513_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram0_left.bind (run row21513Orientation.signs 17 0x42102130541032102153502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21513_3_gram1_run0 : Option (Grid 12) := box21513_3_gram1_run0Rows.map Grid.ofRows
private theorem box21513_3_gram1_run0_eq : (box21513_3_gram0_left.bind (run row21513Orientation.signs 17 0x42102130541032102153502121303210215321303210215321303210215321303210)) = box21513_3_gram1_run0 := by decide +kernel

private theorem box21513_3_gram1_run : box21513_3_gram0_left.bind (run row21513Orientation.signs 17 0x42102130541032102153502121303210215321303210215321303210215321303210) = box21513_3_gram1_run0 :=
  box21513_3_gram1_run0_eq

private def box21513_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram1_run0 0 0 0 7 (118931643924245) false).map Grid.toRows)
private def box21513_3_gram1_left : Option (Grid 12) := box21513_3_gram1_leftRows.map Grid.ofRows
private theorem box21513_3_gram1_left_eq : splitChild? row21513Orientation.signs box21513_3_gram1_run0 0 0 0 7 (118931643924245) false = box21513_3_gram1_left := by decide +kernel

private def box21513_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram1_run0 0 0 0 7 (118931643924245) true).map Grid.toRows)
private def box21513_3_gram1_right : Option (Grid 12) := box21513_3_gram1_rightRows.map Grid.ofRows
private theorem box21513_3_gram1_right_eq : splitChild? row21513Orientation.signs box21513_3_gram1_run0 0 0 0 7 (118931643924245) true = box21513_3_gram1_right := by decide +kernel

private theorem box21513_3_gram2_run : box21513_3_gram1_left.bind (run row21513Orientation.signs 0 0x0) = box21513_3_gram1_left :=
  run_from_zero row21513Orientation.signs 0 box21513_3_gram1_left

private def box21513_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram1_left 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box21513_3_gram2_left : Option (Grid 12) := box21513_3_gram2_leftRows.map Grid.ofRows
private theorem box21513_3_gram2_left_eq : splitChild? row21513Orientation.signs box21513_3_gram1_left 0 0 4 7 (-158156286363845) false = box21513_3_gram2_left := by decide +kernel

private def box21513_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram1_left 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box21513_3_gram2_right : Option (Grid 12) := box21513_3_gram2_rightRows.map Grid.ofRows
private theorem box21513_3_gram2_right_eq : splitChild? row21513Orientation.signs box21513_3_gram1_left 0 0 4 7 (-158156286363845) true = box21513_3_gram2_right := by decide +kernel

private def box21513_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram2_left.bind (run row21513Orientation.signs 2 0x71947054))).map Grid.toRows)
private def box21513_3_gram3_run0 : Option (Grid 12) := box21513_3_gram3_run0Rows.map Grid.ofRows
private theorem box21513_3_gram3_run0_eq : (box21513_3_gram2_left.bind (run row21513Orientation.signs 2 0x71947054)) = box21513_3_gram3_run0 := by decide +kernel

private theorem box21513_3_gram3_run : box21513_3_gram2_left.bind (run row21513Orientation.signs 2 0x71947054) = box21513_3_gram3_run0 :=
  box21513_3_gram3_run0_eq

private def box21513_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram3_run0 0 0 0 7 (76381953410098) false).map Grid.toRows)
private def box21513_3_gram3_left : Option (Grid 12) := box21513_3_gram3_leftRows.map Grid.ofRows
private theorem box21513_3_gram3_left_eq : splitChild? row21513Orientation.signs box21513_3_gram3_run0 0 0 0 7 (76381953410098) false = box21513_3_gram3_left := by decide +kernel

private def box21513_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram3_run0 0 0 0 7 (76381953410098) true).map Grid.toRows)
private def box21513_3_gram3_right : Option (Grid 12) := box21513_3_gram3_rightRows.map Grid.ofRows
private theorem box21513_3_gram3_right_eq : splitChild? row21513Orientation.signs box21513_3_gram3_run0 0 0 0 7 (76381953410098) true = box21513_3_gram3_right := by decide +kernel

private def box21513_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram3_left.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_3_gram4_run0 : Option (Grid 12) := box21513_3_gram4_run0Rows.map Grid.ofRows
private theorem box21513_3_gram4_run0_eq : (box21513_3_gram3_left.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_3_gram4_run0 := by decide +kernel

private theorem box21513_3_gram4_run : box21513_3_gram3_left.bind (run row21513Orientation.signs 2 0x50415470) = box21513_3_gram4_run0 :=
  box21513_3_gram4_run0_eq

def box21513_3_gram4 : Tree 12 := .close 2 0x50415470
private theorem box21513_3_gram4_checked : box21513_3_gram4.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box21513_3_gram4_run (by decide +kernel)

private theorem box21513_3_gram5_run : box21513_3_gram3_right.bind (run row21513Orientation.signs 0 0x0) = box21513_3_gram3_right :=
  run_from_zero row21513Orientation.signs 0 box21513_3_gram3_right

private def box21513_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram3_right 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box21513_3_gram5_left : Option (Grid 12) := box21513_3_gram5_leftRows.map Grid.ofRows
private theorem box21513_3_gram5_left_eq : splitChild? row21513Orientation.signs box21513_3_gram3_right 0 0 4 7 (-181710956565045) false = box21513_3_gram5_left := by decide +kernel

private def box21513_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram3_right 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box21513_3_gram5_right : Option (Grid 12) := box21513_3_gram5_rightRows.map Grid.ofRows
private theorem box21513_3_gram5_right_eq : splitChild? row21513Orientation.signs box21513_3_gram3_right 0 0 4 7 (-181710956565045) true = box21513_3_gram5_right := by decide +kernel

private def box21513_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram5_left.bind (run row21513Orientation.signs 18 0x109390439372907270429281934190414231324042979174928173417194917473407140))).map Grid.toRows)
private def box21513_3_gram6_run0 : Option (Grid 12) := box21513_3_gram6_run0Rows.map Grid.ofRows
private theorem box21513_3_gram6_run0_eq : (box21513_3_gram5_left.bind (run row21513Orientation.signs 18 0x109390439372907270429281934190414231324042979174928173417194917473407140)) = box21513_3_gram6_run0 := by decide +kernel

private theorem box21513_3_gram6_run : box21513_3_gram5_left.bind (run row21513Orientation.signs 18 0x109390439372907270429281934190414231324042979174928173417194917473407140) = box21513_3_gram6_run0 :=
  box21513_3_gram6_run0_eq

def box21513_3_gram6 : Tree 12 := .close 18 0x109390439372907270429281934190414231324042979174928173417194917473407140
private theorem box21513_3_gram6_checked : box21513_3_gram6.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box21513_3_gram6_run (by decide +kernel)

private def box21513_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram5_right.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_3_gram7_run0 : Option (Grid 12) := box21513_3_gram7_run0Rows.map Grid.ofRows
private theorem box21513_3_gram7_run0_eq : (box21513_3_gram5_right.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_3_gram7_run0 := by decide +kernel

private theorem box21513_3_gram7_run : box21513_3_gram5_right.bind (run row21513Orientation.signs 2 0x50415470) = box21513_3_gram7_run0 :=
  box21513_3_gram7_run0_eq

def box21513_3_gram7 : Tree 12 := .close 2 0x50415470
private theorem box21513_3_gram7_checked : box21513_3_gram7.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box21513_3_gram7_run (by decide +kernel)

def box21513_3_gram5 : Tree 12 := .split 0 0x0 4 7 (-181710956565045) box21513_3_gram6 box21513_3_gram7
private theorem box21513_3_gram5_checked : box21513_3_gram5.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box21513_3_gram5_run box21513_3_gram5_left_eq box21513_3_gram5_right_eq box21513_3_gram6_checked box21513_3_gram7_checked

def box21513_3_gram3 : Tree 12 := .split 2 0x71947054 0 7 (76381953410098) box21513_3_gram4 box21513_3_gram5
private theorem box21513_3_gram3_checked : box21513_3_gram3.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box21513_3_gram3_run box21513_3_gram3_left_eq box21513_3_gram3_right_eq box21513_3_gram4_checked box21513_3_gram5_checked

private def box21513_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram2_right.bind (run row21513Orientation.signs 1 0x7540))).map Grid.toRows)
private def box21513_3_gram8_run0 : Option (Grid 12) := box21513_3_gram8_run0Rows.map Grid.ofRows
private theorem box21513_3_gram8_run0_eq : (box21513_3_gram2_right.bind (run row21513Orientation.signs 1 0x7540)) = box21513_3_gram8_run0 := by decide +kernel

private theorem box21513_3_gram8_run : box21513_3_gram2_right.bind (run row21513Orientation.signs 1 0x7540) = box21513_3_gram8_run0 :=
  box21513_3_gram8_run0_eq

def box21513_3_gram8 : Tree 12 := .close 1 0x7540
private theorem box21513_3_gram8_checked : box21513_3_gram8.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box21513_3_gram8_run (by decide +kernel)

def box21513_3_gram2 : Tree 12 := .split 0 0x0 4 7 (-158156286363845) box21513_3_gram3 box21513_3_gram8
private theorem box21513_3_gram2_checked : box21513_3_gram2.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box21513_3_gram2_run box21513_3_gram2_left_eq box21513_3_gram2_right_eq box21513_3_gram3_checked box21513_3_gram8_checked

private theorem box21513_3_gram9_run : box21513_3_gram1_right.bind (run row21513Orientation.signs 0 0x0) = box21513_3_gram1_right :=
  run_from_zero row21513Orientation.signs 0 box21513_3_gram1_right

private def box21513_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram1_right 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box21513_3_gram9_left : Option (Grid 12) := box21513_3_gram9_leftRows.map Grid.ofRows
private theorem box21513_3_gram9_left_eq : splitChild? row21513Orientation.signs box21513_3_gram1_right 0 0 4 7 (-158156286363845) false = box21513_3_gram9_left := by decide +kernel

private def box21513_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram1_right 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box21513_3_gram9_right : Option (Grid 12) := box21513_3_gram9_rightRows.map Grid.ofRows
private theorem box21513_3_gram9_right_eq : splitChild? row21513Orientation.signs box21513_3_gram1_right 0 0 4 7 (-158156286363845) true = box21513_3_gram9_right := by decide +kernel

private def box21513_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram9_left.bind (run row21513Orientation.signs 15 0x402121304210321042979281214021302143324042979281917471947140))).map Grid.toRows)
private def box21513_3_gram10_run0 : Option (Grid 12) := box21513_3_gram10_run0Rows.map Grid.ofRows
private theorem box21513_3_gram10_run0_eq : (box21513_3_gram9_left.bind (run row21513Orientation.signs 15 0x402121304210321042979281214021302143324042979281917471947140)) = box21513_3_gram10_run0 := by decide +kernel

private theorem box21513_3_gram10_run : box21513_3_gram9_left.bind (run row21513Orientation.signs 15 0x402121304210321042979281214021302143324042979281917471947140) = box21513_3_gram10_run0 :=
  box21513_3_gram10_run0_eq

def box21513_3_gram10 : Tree 12 := .close 15 0x402121304210321042979281214021302143324042979281917471947140
private theorem box21513_3_gram10_checked : box21513_3_gram10.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box21513_3_gram10_run (by decide +kernel)

private theorem box21513_3_gram11_run : box21513_3_gram9_right.bind (run row21513Orientation.signs 0 0x0) = box21513_3_gram9_right :=
  run_from_zero row21513Orientation.signs 0 box21513_3_gram9_right

private def box21513_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram9_right 0 0 0 7 (162098635345245) false).map Grid.toRows)
private def box21513_3_gram11_left : Option (Grid 12) := box21513_3_gram11_leftRows.map Grid.ofRows
private theorem box21513_3_gram11_left_eq : splitChild? row21513Orientation.signs box21513_3_gram9_right 0 0 0 7 (162098635345245) false = box21513_3_gram11_left := by decide +kernel

private def box21513_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram9_right 0 0 0 7 (162098635345245) true).map Grid.toRows)
private def box21513_3_gram11_right : Option (Grid 12) := box21513_3_gram11_rightRows.map Grid.ofRows
private theorem box21513_3_gram11_right_eq : splitChild? row21513Orientation.signs box21513_3_gram9_right 0 0 0 7 (162098635345245) true = box21513_3_gram11_right := by decide +kernel

private def box21513_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram11_left.bind (run row21513Orientation.signs 6 0x742042979281917471407120))).map Grid.toRows)
private def box21513_3_gram12_run0 : Option (Grid 12) := box21513_3_gram12_run0Rows.map Grid.ofRows
private theorem box21513_3_gram12_run0_eq : (box21513_3_gram11_left.bind (run row21513Orientation.signs 6 0x742042979281917471407120)) = box21513_3_gram12_run0 := by decide +kernel

private theorem box21513_3_gram12_run : box21513_3_gram11_left.bind (run row21513Orientation.signs 6 0x742042979281917471407120) = box21513_3_gram12_run0 :=
  box21513_3_gram12_run0_eq

def box21513_3_gram12 : Tree 12 := .close 6 0x742042979281917471407120
private theorem box21513_3_gram12_checked : box21513_3_gram12.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box21513_3_gram12_run (by decide +kernel)

private def box21513_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram11_right.bind (run row21513Orientation.signs 21 0x429792767694648363528432423153213240214021304210321021436582853232404297928191747140))).map Grid.toRows)
private def box21513_3_gram13_run0 : Option (Grid 12) := box21513_3_gram13_run0Rows.map Grid.ofRows
private theorem box21513_3_gram13_run0_eq : (box21513_3_gram11_right.bind (run row21513Orientation.signs 21 0x429792767694648363528432423153213240214021304210321021436582853232404297928191747140)) = box21513_3_gram13_run0 := by decide +kernel

private theorem box21513_3_gram13_run : box21513_3_gram11_right.bind (run row21513Orientation.signs 21 0x429792767694648363528432423153213240214021304210321021436582853232404297928191747140) = box21513_3_gram13_run0 :=
  box21513_3_gram13_run0_eq

def box21513_3_gram13 : Tree 12 := .close 21 0x429792767694648363528432423153213240214021304210321021436582853232404297928191747140
private theorem box21513_3_gram13_checked : box21513_3_gram13.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box21513_3_gram13_run (by decide +kernel)

def box21513_3_gram11 : Tree 12 := .split 0 0x0 0 7 (162098635345245) box21513_3_gram12 box21513_3_gram13
private theorem box21513_3_gram11_checked : box21513_3_gram11.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box21513_3_gram11_run box21513_3_gram11_left_eq box21513_3_gram11_right_eq box21513_3_gram12_checked box21513_3_gram13_checked

def box21513_3_gram9 : Tree 12 := .split 0 0x0 4 7 (-158156286363845) box21513_3_gram10 box21513_3_gram11
private theorem box21513_3_gram9_checked : box21513_3_gram9.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box21513_3_gram9_run box21513_3_gram9_left_eq box21513_3_gram9_right_eq box21513_3_gram10_checked box21513_3_gram11_checked

def box21513_3_gram1 : Tree 12 := .split 17 0x42102130541032102153502121303210215321303210215321303210215321303210 0 7 (118931643924245) box21513_3_gram2 box21513_3_gram9
private theorem box21513_3_gram1_checked : box21513_3_gram1.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box21513_3_gram1_run box21513_3_gram1_left_eq box21513_3_gram1_right_eq box21513_3_gram2_checked box21513_3_gram9_checked

private def box21513_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram0_right.bind (run row21513Orientation.signs 16 0x7054712054104210502121303210705421532130541032102153502121303210))).map Grid.toRows)
private def box21513_3_gram14_run0 : Option (Grid 12) := box21513_3_gram14_run0Rows.map Grid.ofRows
private theorem box21513_3_gram14_run0_eq : (box21513_3_gram0_right.bind (run row21513Orientation.signs 16 0x7054712054104210502121303210705421532130541032102153502121303210)) = box21513_3_gram14_run0 := by decide +kernel

private theorem box21513_3_gram14_run : box21513_3_gram0_right.bind (run row21513Orientation.signs 16 0x7054712054104210502121303210705421532130541032102153502121303210) = box21513_3_gram14_run0 :=
  box21513_3_gram14_run0_eq

private def box21513_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram14_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box21513_3_gram14_left : Option (Grid 12) := box21513_3_gram14_leftRows.map Grid.ofRows
private theorem box21513_3_gram14_left_eq : splitChild? row21513Orientation.signs box21513_3_gram14_run0 0 0 4 7 (-63937605559043) false = box21513_3_gram14_left := by decide +kernel

private def box21513_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram14_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box21513_3_gram14_right : Option (Grid 12) := box21513_3_gram14_rightRows.map Grid.ofRows
private theorem box21513_3_gram14_right_eq : splitChild? row21513Orientation.signs box21513_3_gram14_run0 0 0 4 7 (-63937605559043) true = box21513_3_gram14_right := by decide +kernel

private def box21513_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram14_left.bind (run row21513Orientation.signs 29 0x74204210429721439281324021307420421042979174215392813240714021307420712042104297917421539281324071404297917470547140))).map Grid.toRows)
private def box21513_3_gram15_run0 : Option (Grid 12) := box21513_3_gram15_run0Rows.map Grid.ofRows
private theorem box21513_3_gram15_run0_eq : (box21513_3_gram14_left.bind (run row21513Orientation.signs 29 0x74204210429721439281324021307420421042979174215392813240714021307420712042104297917421539281324071404297917470547140)) = box21513_3_gram15_run0 := by decide +kernel

private theorem box21513_3_gram15_run : box21513_3_gram14_left.bind (run row21513Orientation.signs 29 0x74204210429721439281324021307420421042979174215392813240714021307420712042104297917421539281324071404297917470547140) = box21513_3_gram15_run0 :=
  box21513_3_gram15_run0_eq

def box21513_3_gram15 : Tree 12 := .close 29 0x74204210429721439281324021307420421042979174215392813240714021307420712042104297917421539281324071404297917470547140
private theorem box21513_3_gram15_checked : box21513_3_gram15.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box21513_3_gram15_run (by decide +kernel)

private def box21513_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram14_right.bind (run row21513Orientation.signs 5 0x70546152654042975074))).map Grid.toRows)
private def box21513_3_gram16_run0 : Option (Grid 12) := box21513_3_gram16_run0Rows.map Grid.ofRows
private theorem box21513_3_gram16_run0_eq : (box21513_3_gram14_right.bind (run row21513Orientation.signs 5 0x70546152654042975074)) = box21513_3_gram16_run0 := by decide +kernel

private theorem box21513_3_gram16_run : box21513_3_gram14_right.bind (run row21513Orientation.signs 5 0x70546152654042975074) = box21513_3_gram16_run0 :=
  box21513_3_gram16_run0_eq

private def box21513_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram16_run0 0 0 0 7 (181437467042412) false).map Grid.toRows)
private def box21513_3_gram16_left : Option (Grid 12) := box21513_3_gram16_leftRows.map Grid.ofRows
private theorem box21513_3_gram16_left_eq : splitChild? row21513Orientation.signs box21513_3_gram16_run0 0 0 0 7 (181437467042412) false = box21513_3_gram16_left := by decide +kernel

private def box21513_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_3_gram16_run0 0 0 0 7 (181437467042412) true).map Grid.toRows)
private def box21513_3_gram16_right : Option (Grid 12) := box21513_3_gram16_rightRows.map Grid.ofRows
private theorem box21513_3_gram16_right_eq : splitChild? row21513Orientation.signs box21513_3_gram16_run0 0 0 0 7 (181437467042412) true = box21513_3_gram16_right := by decide +kernel

private def box21513_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram16_left.bind (run row21513Orientation.signs 2 0x75407420))).map Grid.toRows)
private def box21513_3_gram17_run0 : Option (Grid 12) := box21513_3_gram17_run0Rows.map Grid.ofRows
private theorem box21513_3_gram17_run0_eq : (box21513_3_gram16_left.bind (run row21513Orientation.signs 2 0x75407420)) = box21513_3_gram17_run0 := by decide +kernel

private theorem box21513_3_gram17_run : box21513_3_gram16_left.bind (run row21513Orientation.signs 2 0x75407420) = box21513_3_gram17_run0 :=
  box21513_3_gram17_run0_eq

def box21513_3_gram17 : Tree 12 := .close 2 0x75407420
private theorem box21513_3_gram17_checked : box21513_3_gram17.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box21513_3_gram17_run (by decide +kernel)

private def box21513_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_3_gram16_right.bind (run row21513Orientation.signs 9 0x429664759274764276818721427071407420))).map Grid.toRows)
private def box21513_3_gram18_run0 : Option (Grid 12) := box21513_3_gram18_run0Rows.map Grid.ofRows
private theorem box21513_3_gram18_run0_eq : (box21513_3_gram16_right.bind (run row21513Orientation.signs 9 0x429664759274764276818721427071407420)) = box21513_3_gram18_run0 := by decide +kernel

private theorem box21513_3_gram18_run : box21513_3_gram16_right.bind (run row21513Orientation.signs 9 0x429664759274764276818721427071407420) = box21513_3_gram18_run0 :=
  box21513_3_gram18_run0_eq

def box21513_3_gram18 : Tree 12 := .close 9 0x429664759274764276818721427071407420
private theorem box21513_3_gram18_checked : box21513_3_gram18.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box21513_3_gram18_run (by decide +kernel)

def box21513_3_gram16 : Tree 12 := .split 5 0x70546152654042975074 0 7 (181437467042412) box21513_3_gram17 box21513_3_gram18
private theorem box21513_3_gram16_checked : box21513_3_gram16.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box21513_3_gram16_run box21513_3_gram16_left_eq box21513_3_gram16_right_eq box21513_3_gram17_checked box21513_3_gram18_checked

def box21513_3_gram14 : Tree 12 := .split 16 0x7054712054104210502121303210705421532130541032102153502121303210 4 7 (-63937605559043) box21513_3_gram15 box21513_3_gram16
private theorem box21513_3_gram14_checked : box21513_3_gram14.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21513_3_gram14_run box21513_3_gram14_left_eq box21513_3_gram14_right_eq box21513_3_gram15_checked box21513_3_gram16_checked

def box21513_3_gram0 : Tree 12 := .split 14 0x21535432423121303210215342302130321021538531328021303210 4 7 (-111046945961444) box21513_3_gram1 box21513_3_gram14
private theorem box21513_3_gram0_checked : box21513_3_gram0.checkToFrom row21513Orientation.signs (fun _ => false) box21513_3_start = true :=
  Tree.checkToFrom_split_eq box21513_3_gram0_run box21513_3_gram0_left_eq box21513_3_gram0_right_eq box21513_3_gram1_checked box21513_3_gram14_checked

def box21513_3 : CoherenceTree 12 := .box box21513_3_gram0

theorem box21513_3_checked : box21513_3.withAngles row21513Pattern row21513Orientation.signs row21513Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21513Pattern) (s := row21513Orientation.signs) (cuts := row21513Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box21513_3_gram0)
    box21513_3_start_eq box21513_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
