module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21513 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21513_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21513Pattern row21513Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box21513_0_start : Option (Grid 12) := box21513_0_startRows.map Grid.ofRows
private theorem box21513_0_start_eq : (some (angleStart row21513Pattern row21513Cuts (203787883138514, 204157319045446))) = box21513_0_start := by decide +kernel

private def box21513_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_0_start.bind (run row21513Orientation.signs 12 0x423154302130321050214230213032102153328021303210))).map Grid.toRows)
private def box21513_0_gram0_run0 : Option (Grid 12) := box21513_0_gram0_run0Rows.map Grid.ofRows
private theorem box21513_0_gram0_run0_eq : (box21513_0_start.bind (run row21513Orientation.signs 12 0x423154302130321050214230213032102153328021303210)) = box21513_0_gram0_run0 := by decide +kernel

private theorem box21513_0_gram0_run : box21513_0_start.bind (run row21513Orientation.signs 12 0x423154302130321050214230213032102153328021303210) = box21513_0_gram0_run0 :=
  box21513_0_gram0_run0_eq

private def box21513_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram0_run0 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box21513_0_gram0_left : Option (Grid 12) := box21513_0_gram0_leftRows.map Grid.ofRows
private theorem box21513_0_gram0_left_eq : splitChild? row21513Orientation.signs box21513_0_gram0_run0 0 0 4 7 (-108883598559678) false = box21513_0_gram0_left := by decide +kernel

private def box21513_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram0_run0 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box21513_0_gram0_right : Option (Grid 12) := box21513_0_gram0_rightRows.map Grid.ofRows
private theorem box21513_0_gram0_right_eq : splitChild? row21513Orientation.signs box21513_0_gram0_run0 0 0 4 7 (-108883598559678) true = box21513_0_gram0_right := by decide +kernel

private def box21513_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_0_gram0_left.bind (run row21513Orientation.signs 12 0x421021303210215321305410321021535021213032102153))).map Grid.toRows)
private def box21513_0_gram1_run0 : Option (Grid 12) := box21513_0_gram1_run0Rows.map Grid.ofRows
private theorem box21513_0_gram1_run0_eq : (box21513_0_gram0_left.bind (run row21513Orientation.signs 12 0x421021303210215321305410321021535021213032102153)) = box21513_0_gram1_run0 := by decide +kernel

private theorem box21513_0_gram1_run : box21513_0_gram0_left.bind (run row21513Orientation.signs 12 0x421021303210215321305410321021535021213032102153) = box21513_0_gram1_run0 :=
  box21513_0_gram1_run0_eq

private def box21513_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram1_run0 0 0 0 7 (122264589138865) false).map Grid.toRows)
private def box21513_0_gram1_left : Option (Grid 12) := box21513_0_gram1_leftRows.map Grid.ofRows
private theorem box21513_0_gram1_left_eq : splitChild? row21513Orientation.signs box21513_0_gram1_run0 0 0 0 7 (122264589138865) false = box21513_0_gram1_left := by decide +kernel

private def box21513_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram1_run0 0 0 0 7 (122264589138865) true).map Grid.toRows)
private def box21513_0_gram1_right : Option (Grid 12) := box21513_0_gram1_rightRows.map Grid.ofRows
private theorem box21513_0_gram1_right_eq : splitChild? row21513Orientation.signs box21513_0_gram1_run0 0 0 0 7 (122264589138865) true = box21513_0_gram1_right := by decide +kernel

private theorem box21513_0_gram2_run : box21513_0_gram1_left.bind (run row21513Orientation.signs 0 0x0) = box21513_0_gram1_left :=
  run_from_zero row21513Orientation.signs 0 box21513_0_gram1_left

private def box21513_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram1_left 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box21513_0_gram2_left : Option (Grid 12) := box21513_0_gram2_leftRows.map Grid.ofRows
private theorem box21513_0_gram2_left_eq : splitChild? row21513Orientation.signs box21513_0_gram1_left 0 0 4 7 (-156520458802562) false = box21513_0_gram2_left := by decide +kernel

private def box21513_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram1_left 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box21513_0_gram2_right : Option (Grid 12) := box21513_0_gram2_rightRows.map Grid.ofRows
private theorem box21513_0_gram2_right_eq : splitChild? row21513Orientation.signs box21513_0_gram1_left 0 0 4 7 (-156520458802562) true = box21513_0_gram2_right := by decide +kernel

private def box21513_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_0_gram2_left.bind (run row21513Orientation.signs 2 0x71947054))).map Grid.toRows)
private def box21513_0_gram3_run0 : Option (Grid 12) := box21513_0_gram3_run0Rows.map Grid.ofRows
private theorem box21513_0_gram3_run0_eq : (box21513_0_gram2_left.bind (run row21513Orientation.signs 2 0x71947054)) = box21513_0_gram3_run0 := by decide +kernel

private theorem box21513_0_gram3_run : box21513_0_gram2_left.bind (run row21513Orientation.signs 2 0x71947054) = box21513_0_gram3_run0 :=
  box21513_0_gram3_run0_eq

private def box21513_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram3_run0 0 0 0 7 (81857048852402) false).map Grid.toRows)
private def box21513_0_gram3_left : Option (Grid 12) := box21513_0_gram3_leftRows.map Grid.ofRows
private theorem box21513_0_gram3_left_eq : splitChild? row21513Orientation.signs box21513_0_gram3_run0 0 0 0 7 (81857048852402) false = box21513_0_gram3_left := by decide +kernel

private def box21513_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram3_run0 0 0 0 7 (81857048852402) true).map Grid.toRows)
private def box21513_0_gram3_right : Option (Grid 12) := box21513_0_gram3_rightRows.map Grid.ofRows
private theorem box21513_0_gram3_right_eq : splitChild? row21513Orientation.signs box21513_0_gram3_run0 0 0 0 7 (81857048852402) true = box21513_0_gram3_right := by decide +kernel

private def box21513_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_0_gram3_left.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_0_gram4_run0 : Option (Grid 12) := box21513_0_gram4_run0Rows.map Grid.ofRows
private theorem box21513_0_gram4_run0_eq : (box21513_0_gram3_left.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_0_gram4_run0 := by decide +kernel

private theorem box21513_0_gram4_run : box21513_0_gram3_left.bind (run row21513Orientation.signs 2 0x50415470) = box21513_0_gram4_run0 :=
  box21513_0_gram4_run0_eq

def box21513_0_gram4 : Tree 12 := .close 2 0x50415470
private theorem box21513_0_gram4_checked : box21513_0_gram4.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box21513_0_gram4_run (by decide +kernel)

private def box21513_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_0_gram3_right.bind (run row21513Orientation.signs 22 0x2140213032104297928121402130742042104297214381329281324021304210214332404297928191747140))).map Grid.toRows)
private def box21513_0_gram5_run0 : Option (Grid 12) := box21513_0_gram5_run0Rows.map Grid.ofRows
private theorem box21513_0_gram5_run0_eq : (box21513_0_gram3_right.bind (run row21513Orientation.signs 22 0x2140213032104297928121402130742042104297214381329281324021304210214332404297928191747140)) = box21513_0_gram5_run0 := by decide +kernel

private theorem box21513_0_gram5_run : box21513_0_gram3_right.bind (run row21513Orientation.signs 22 0x2140213032104297928121402130742042104297214381329281324021304210214332404297928191747140) = box21513_0_gram5_run0 :=
  box21513_0_gram5_run0_eq

def box21513_0_gram5 : Tree 12 := .close 22 0x2140213032104297928121402130742042104297214381329281324021304210214332404297928191747140
private theorem box21513_0_gram5_checked : box21513_0_gram5.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box21513_0_gram5_run (by decide +kernel)

def box21513_0_gram3 : Tree 12 := .split 2 0x71947054 0 7 (81857048852402) box21513_0_gram4 box21513_0_gram5
private theorem box21513_0_gram3_checked : box21513_0_gram3.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box21513_0_gram3_run box21513_0_gram3_left_eq box21513_0_gram3_right_eq box21513_0_gram4_checked box21513_0_gram5_checked

private def box21513_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_0_gram2_right.bind (run row21513Orientation.signs 1 0x7540))).map Grid.toRows)
private def box21513_0_gram6_run0 : Option (Grid 12) := box21513_0_gram6_run0Rows.map Grid.ofRows
private theorem box21513_0_gram6_run0_eq : (box21513_0_gram2_right.bind (run row21513Orientation.signs 1 0x7540)) = box21513_0_gram6_run0 := by decide +kernel

private theorem box21513_0_gram6_run : box21513_0_gram2_right.bind (run row21513Orientation.signs 1 0x7540) = box21513_0_gram6_run0 :=
  box21513_0_gram6_run0_eq

def box21513_0_gram6 : Tree 12 := .close 1 0x7540
private theorem box21513_0_gram6_checked : box21513_0_gram6.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box21513_0_gram6_run (by decide +kernel)

def box21513_0_gram2 : Tree 12 := .split 0 0x0 4 7 (-156520458802562) box21513_0_gram3 box21513_0_gram6
private theorem box21513_0_gram2_checked : box21513_0_gram2.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box21513_0_gram2_run box21513_0_gram2_left_eq box21513_0_gram2_right_eq box21513_0_gram3_checked box21513_0_gram6_checked

private theorem box21513_0_gram7_run : box21513_0_gram1_right.bind (run row21513Orientation.signs 0 0x0) = box21513_0_gram1_right :=
  run_from_zero row21513Orientation.signs 0 box21513_0_gram1_right

private def box21513_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram1_right 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box21513_0_gram7_left : Option (Grid 12) := box21513_0_gram7_leftRows.map Grid.ofRows
private theorem box21513_0_gram7_left_eq : splitChild? row21513Orientation.signs box21513_0_gram1_right 0 0 4 7 (-156520458802562) false = box21513_0_gram7_left := by decide +kernel

private def box21513_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram1_right 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box21513_0_gram7_right : Option (Grid 12) := box21513_0_gram7_rightRows.map Grid.ofRows
private theorem box21513_0_gram7_right_eq : splitChild? row21513Orientation.signs box21513_0_gram1_right 0 0 4 7 (-156520458802562) true = box21513_0_gram7_right := by decide +kernel

private def box21513_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_0_gram7_left.bind (run row21513Orientation.signs 9 0x214021303210214342979281917471947140))).map Grid.toRows)
private def box21513_0_gram8_run0 : Option (Grid 12) := box21513_0_gram8_run0Rows.map Grid.ofRows
private theorem box21513_0_gram8_run0_eq : (box21513_0_gram7_left.bind (run row21513Orientation.signs 9 0x214021303210214342979281917471947140)) = box21513_0_gram8_run0 := by decide +kernel

private theorem box21513_0_gram8_run : box21513_0_gram7_left.bind (run row21513Orientation.signs 9 0x214021303210214342979281917471947140) = box21513_0_gram8_run0 :=
  box21513_0_gram8_run0_eq

def box21513_0_gram8 : Tree 12 := .close 9 0x214021303210214342979281917471947140
private theorem box21513_0_gram8_checked : box21513_0_gram8.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box21513_0_gram8_run (by decide +kernel)

private theorem box21513_0_gram9_run : box21513_0_gram7_right.bind (run row21513Orientation.signs 0 0x0) = box21513_0_gram7_right :=
  run_from_zero row21513Orientation.signs 0 box21513_0_gram7_right

private def box21513_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram7_right 0 0 0 7 (163210954092155) false).map Grid.toRows)
private def box21513_0_gram9_left : Option (Grid 12) := box21513_0_gram9_leftRows.map Grid.ofRows
private theorem box21513_0_gram9_left_eq : splitChild? row21513Orientation.signs box21513_0_gram7_right 0 0 0 7 (163210954092155) false = box21513_0_gram9_left := by decide +kernel

private def box21513_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram7_right 0 0 0 7 (163210954092155) true).map Grid.toRows)
private def box21513_0_gram9_right : Option (Grid 12) := box21513_0_gram9_rightRows.map Grid.ofRows
private theorem box21513_0_gram9_right_eq : splitChild? row21513Orientation.signs box21513_0_gram7_right 0 0 0 7 (163210954092155) true = box21513_0_gram9_right := by decide +kernel

private def box21513_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_0_gram9_left.bind (run row21513Orientation.signs 5 0x74204297928191747120))).map Grid.toRows)
private def box21513_0_gram10_run0 : Option (Grid 12) := box21513_0_gram10_run0Rows.map Grid.ofRows
private theorem box21513_0_gram10_run0_eq : (box21513_0_gram9_left.bind (run row21513Orientation.signs 5 0x74204297928191747120)) = box21513_0_gram10_run0 := by decide +kernel

private theorem box21513_0_gram10_run : box21513_0_gram9_left.bind (run row21513Orientation.signs 5 0x74204297928191747120) = box21513_0_gram10_run0 :=
  box21513_0_gram10_run0_eq

def box21513_0_gram10 : Tree 12 := .close 5 0x74204297928191747120
private theorem box21513_0_gram10_checked : box21513_0_gram10.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box21513_0_gram10_run (by decide +kernel)

private def box21513_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_0_gram9_right.bind (run row21513Orientation.signs 5 0x21404297928191747140))).map Grid.toRows)
private def box21513_0_gram11_run0 : Option (Grid 12) := box21513_0_gram11_run0Rows.map Grid.ofRows
private theorem box21513_0_gram11_run0_eq : (box21513_0_gram9_right.bind (run row21513Orientation.signs 5 0x21404297928191747140)) = box21513_0_gram11_run0 := by decide +kernel

private theorem box21513_0_gram11_run : box21513_0_gram9_right.bind (run row21513Orientation.signs 5 0x21404297928191747140) = box21513_0_gram11_run0 :=
  box21513_0_gram11_run0_eq

def box21513_0_gram11 : Tree 12 := .close 5 0x21404297928191747140
private theorem box21513_0_gram11_checked : box21513_0_gram11.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box21513_0_gram11_run (by decide +kernel)

def box21513_0_gram9 : Tree 12 := .split 0 0x0 0 7 (163210954092155) box21513_0_gram10 box21513_0_gram11
private theorem box21513_0_gram9_checked : box21513_0_gram9.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box21513_0_gram9_run box21513_0_gram9_left_eq box21513_0_gram9_right_eq box21513_0_gram10_checked box21513_0_gram11_checked

def box21513_0_gram7 : Tree 12 := .split 0 0x0 4 7 (-156520458802562) box21513_0_gram8 box21513_0_gram9
private theorem box21513_0_gram7_checked : box21513_0_gram7.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box21513_0_gram7_run box21513_0_gram7_left_eq box21513_0_gram7_right_eq box21513_0_gram8_checked box21513_0_gram9_checked

def box21513_0_gram1 : Tree 12 := .split 12 0x421021303210215321305410321021535021213032102153 0 7 (122264589138865) box21513_0_gram2 box21513_0_gram7
private theorem box21513_0_gram1_checked : box21513_0_gram1.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box21513_0_gram1_run box21513_0_gram1_left_eq box21513_0_gram1_right_eq box21513_0_gram2_checked box21513_0_gram7_checked

private def box21513_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_0_gram0_right.bind (run row21513Orientation.signs 12 0x705471205410421070542153502121305410321021535021))).map Grid.toRows)
private def box21513_0_gram12_run0 : Option (Grid 12) := box21513_0_gram12_run0Rows.map Grid.ofRows
private theorem box21513_0_gram12_run0_eq : (box21513_0_gram0_right.bind (run row21513Orientation.signs 12 0x705471205410421070542153502121305410321021535021)) = box21513_0_gram12_run0 := by decide +kernel

private theorem box21513_0_gram12_run : box21513_0_gram0_right.bind (run row21513Orientation.signs 12 0x705471205410421070542153502121305410321021535021) = box21513_0_gram12_run0 :=
  box21513_0_gram12_run0_eq

private def box21513_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram12_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box21513_0_gram12_left : Option (Grid 12) := box21513_0_gram12_leftRows.map Grid.ofRows
private theorem box21513_0_gram12_left_eq : splitChild? row21513Orientation.signs box21513_0_gram12_run0 0 0 4 7 (-61246738316794) false = box21513_0_gram12_left := by decide +kernel

private def box21513_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_0_gram12_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box21513_0_gram12_right : Option (Grid 12) := box21513_0_gram12_rightRows.map Grid.ofRows
private theorem box21513_0_gram12_right_eq : splitChild? row21513Orientation.signs box21513_0_gram12_run0 0 0 4 7 (-61246738316794) true = box21513_0_gram12_right := by decide +kernel

private def box21513_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_0_gram12_left.bind (run row21513Orientation.signs 5 0x74204297928191747140))).map Grid.toRows)
private def box21513_0_gram13_run0 : Option (Grid 12) := box21513_0_gram13_run0Rows.map Grid.ofRows
private theorem box21513_0_gram13_run0_eq : (box21513_0_gram12_left.bind (run row21513Orientation.signs 5 0x74204297928191747140)) = box21513_0_gram13_run0 := by decide +kernel

private theorem box21513_0_gram13_run : box21513_0_gram12_left.bind (run row21513Orientation.signs 5 0x74204297928191747140) = box21513_0_gram13_run0 :=
  box21513_0_gram13_run0_eq

def box21513_0_gram13 : Tree 12 := .close 5 0x74204297928191747140
private theorem box21513_0_gram13_checked : box21513_0_gram13.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box21513_0_gram13_run (by decide +kernel)

private def box21513_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_0_gram12_right.bind (run row21513Orientation.signs 16 0x7043735270427540734032407420541042975074735470545471734175407140))).map Grid.toRows)
private def box21513_0_gram14_run0 : Option (Grid 12) := box21513_0_gram14_run0Rows.map Grid.ofRows
private theorem box21513_0_gram14_run0_eq : (box21513_0_gram12_right.bind (run row21513Orientation.signs 16 0x7043735270427540734032407420541042975074735470545471734175407140)) = box21513_0_gram14_run0 := by decide +kernel

private theorem box21513_0_gram14_run : box21513_0_gram12_right.bind (run row21513Orientation.signs 16 0x7043735270427540734032407420541042975074735470545471734175407140) = box21513_0_gram14_run0 :=
  box21513_0_gram14_run0_eq

def box21513_0_gram14 : Tree 12 := .close 16 0x7043735270427540734032407420541042975074735470545471734175407140
private theorem box21513_0_gram14_checked : box21513_0_gram14.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box21513_0_gram14_run (by decide +kernel)

def box21513_0_gram12 : Tree 12 := .split 12 0x705471205410421070542153502121305410321021535021 4 7 (-61246738316794) box21513_0_gram13 box21513_0_gram14
private theorem box21513_0_gram12_checked : box21513_0_gram12.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21513_0_gram12_run box21513_0_gram12_left_eq box21513_0_gram12_right_eq box21513_0_gram13_checked box21513_0_gram14_checked

def box21513_0_gram0 : Tree 12 := .split 12 0x423154302130321050214230213032102153328021303210 4 7 (-108883598559678) box21513_0_gram1 box21513_0_gram12
private theorem box21513_0_gram0_checked : box21513_0_gram0.checkToFrom row21513Orientation.signs (fun _ => false) box21513_0_start = true :=
  Tree.checkToFrom_split_eq box21513_0_gram0_run box21513_0_gram0_left_eq box21513_0_gram0_right_eq box21513_0_gram1_checked box21513_0_gram12_checked

def box21513_0 : CoherenceTree 12 := .box box21513_0_gram0

theorem box21513_0_checked : box21513_0.withAngles row21513Pattern row21513Orientation.signs row21513Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21513Pattern) (s := row21513Orientation.signs) (cuts := row21513Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box21513_0_gram0)
    box21513_0_start_eq box21513_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
