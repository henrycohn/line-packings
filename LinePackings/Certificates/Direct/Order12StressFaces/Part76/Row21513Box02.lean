module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21513 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21513_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21513Pattern row21513Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box21513_2_start : Option (Grid 12) := box21513_2_startRows.map Grid.ofRows
private theorem box21513_2_start_eq : (some (angleStart row21513Pattern row21513Cuts (204526754952379, 204896190859312))) = box21513_2_start := by decide +kernel

private def box21513_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_start.bind (run row21513Orientation.signs 12 0x215354324231213032102153423021303210215385313280))).map Grid.toRows)
private def box21513_2_gram0_run0 : Option (Grid 12) := box21513_2_gram0_run0Rows.map Grid.ofRows
private theorem box21513_2_gram0_run0_eq : (box21513_2_start.bind (run row21513Orientation.signs 12 0x215354324231213032102153423021303210215385313280)) = box21513_2_gram0_run0 := by decide +kernel

private theorem box21513_2_gram0_run : box21513_2_start.bind (run row21513Orientation.signs 12 0x215354324231213032102153423021303210215385313280) = box21513_2_gram0_run0 :=
  box21513_2_gram0_run0_eq

private def box21513_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram0_run0 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box21513_2_gram0_left : Option (Grid 12) := box21513_2_gram0_leftRows.map Grid.ofRows
private theorem box21513_2_gram0_left_eq : splitChild? row21513Orientation.signs box21513_2_gram0_run0 0 0 4 7 (-110324860391599) false = box21513_2_gram0_left := by decide +kernel

private def box21513_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram0_run0 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box21513_2_gram0_right : Option (Grid 12) := box21513_2_gram0_rightRows.map Grid.ofRows
private theorem box21513_2_gram0_right_eq : splitChild? row21513Orientation.signs box21513_2_gram0_run0 0 0 4 7 (-110324860391599) true = box21513_2_gram0_right := by decide +kernel

private def box21513_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_gram0_left.bind (run row21513Orientation.signs 17 0x54105021213042103210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21513_2_gram1_run0 : Option (Grid 12) := box21513_2_gram1_run0Rows.map Grid.ofRows
private theorem box21513_2_gram1_run0_eq : (box21513_2_gram0_left.bind (run row21513Orientation.signs 17 0x54105021213042103210215321303210215321303210215321303210215321303210)) = box21513_2_gram1_run0 := by decide +kernel

private theorem box21513_2_gram1_run : box21513_2_gram0_left.bind (run row21513Orientation.signs 17 0x54105021213042103210215321303210215321303210215321303210215321303210) = box21513_2_gram1_run0 :=
  box21513_2_gram1_run0_eq

private def box21513_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram1_run0 0 0 0 7 (120077477127195) false).map Grid.toRows)
private def box21513_2_gram1_left : Option (Grid 12) := box21513_2_gram1_leftRows.map Grid.ofRows
private theorem box21513_2_gram1_left_eq : splitChild? row21513Orientation.signs box21513_2_gram1_run0 0 0 0 7 (120077477127195) false = box21513_2_gram1_left := by decide +kernel

private def box21513_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram1_run0 0 0 0 7 (120077477127195) true).map Grid.toRows)
private def box21513_2_gram1_right : Option (Grid 12) := box21513_2_gram1_rightRows.map Grid.ofRows
private theorem box21513_2_gram1_right_eq : splitChild? row21513Orientation.signs box21513_2_gram1_run0 0 0 0 7 (120077477127195) true = box21513_2_gram1_right := by decide +kernel

private theorem box21513_2_gram2_run : box21513_2_gram1_left.bind (run row21513Orientation.signs 0 0x0) = box21513_2_gram1_left :=
  run_from_zero row21513Orientation.signs 0 box21513_2_gram1_left

private def box21513_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram1_left 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box21513_2_gram2_left : Option (Grid 12) := box21513_2_gram2_leftRows.map Grid.ofRows
private theorem box21513_2_gram2_left_eq : splitChild? row21513Orientation.signs box21513_2_gram1_left 0 0 4 7 (-157610525625456) false = box21513_2_gram2_left := by decide +kernel

private def box21513_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram1_left 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box21513_2_gram2_right : Option (Grid 12) := box21513_2_gram2_rightRows.map Grid.ofRows
private theorem box21513_2_gram2_right_eq : splitChild? row21513Orientation.signs box21513_2_gram1_left 0 0 4 7 (-157610525625456) true = box21513_2_gram2_right := by decide +kernel

private def box21513_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_gram2_left.bind (run row21513Orientation.signs 2 0x71947054))).map Grid.toRows)
private def box21513_2_gram3_run0 : Option (Grid 12) := box21513_2_gram3_run0Rows.map Grid.ofRows
private theorem box21513_2_gram3_run0_eq : (box21513_2_gram2_left.bind (run row21513Orientation.signs 2 0x71947054)) = box21513_2_gram3_run0 := by decide +kernel

private theorem box21513_2_gram3_run : box21513_2_gram2_left.bind (run row21513Orientation.signs 2 0x71947054) = box21513_2_gram3_run0 :=
  box21513_2_gram3_run0_eq

private def box21513_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram3_run0 0 0 0 7 (78259555480348) false).map Grid.toRows)
private def box21513_2_gram3_left : Option (Grid 12) := box21513_2_gram3_leftRows.map Grid.ofRows
private theorem box21513_2_gram3_left_eq : splitChild? row21513Orientation.signs box21513_2_gram3_run0 0 0 0 7 (78259555480348) false = box21513_2_gram3_left := by decide +kernel

private def box21513_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram3_run0 0 0 0 7 (78259555480348) true).map Grid.toRows)
private def box21513_2_gram3_right : Option (Grid 12) := box21513_2_gram3_rightRows.map Grid.ofRows
private theorem box21513_2_gram3_right_eq : splitChild? row21513Orientation.signs box21513_2_gram3_run0 0 0 0 7 (78259555480348) true = box21513_2_gram3_right := by decide +kernel

private def box21513_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_gram3_left.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_2_gram4_run0 : Option (Grid 12) := box21513_2_gram4_run0Rows.map Grid.ofRows
private theorem box21513_2_gram4_run0_eq : (box21513_2_gram3_left.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_2_gram4_run0 := by decide +kernel

private theorem box21513_2_gram4_run : box21513_2_gram3_left.bind (run row21513Orientation.signs 2 0x50415470) = box21513_2_gram4_run0 :=
  box21513_2_gram4_run0_eq

def box21513_2_gram4 : Tree 12 := .close 2 0x50415470
private theorem box21513_2_gram4_checked : box21513_2_gram4.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box21513_2_gram4_run (by decide +kernel)

private def box21513_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_gram3_right.bind (run row21513Orientation.signs 4 0x4297928191747140))).map Grid.toRows)
private def box21513_2_gram5_run0 : Option (Grid 12) := box21513_2_gram5_run0Rows.map Grid.ofRows
private theorem box21513_2_gram5_run0_eq : (box21513_2_gram3_right.bind (run row21513Orientation.signs 4 0x4297928191747140)) = box21513_2_gram5_run0 := by decide +kernel

private theorem box21513_2_gram5_run : box21513_2_gram3_right.bind (run row21513Orientation.signs 4 0x4297928191747140) = box21513_2_gram5_run0 :=
  box21513_2_gram5_run0_eq

private def box21513_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram5_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box21513_2_gram5_left : Option (Grid 12) := box21513_2_gram5_leftRows.map Grid.ofRows
private theorem box21513_2_gram5_left_eq : splitChild? row21513Orientation.signs box21513_2_gram5_run0 0 0 4 7 (-181253358242384) false = box21513_2_gram5_left := by decide +kernel

private def box21513_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram5_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box21513_2_gram5_right : Option (Grid 12) := box21513_2_gram5_rightRows.map Grid.ofRows
private theorem box21513_2_gram5_right_eq : splitChild? row21513Orientation.signs box21513_2_gram5_run0 0 0 4 7 (-181253358242384) true = box21513_2_gram5_right := by decide +kernel

private def box21513_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_gram5_left.bind (run row21513Orientation.signs 9 0x402121402130429792813240429791747140))).map Grid.toRows)
private def box21513_2_gram6_run0 : Option (Grid 12) := box21513_2_gram6_run0Rows.map Grid.ofRows
private theorem box21513_2_gram6_run0_eq : (box21513_2_gram5_left.bind (run row21513Orientation.signs 9 0x402121402130429792813240429791747140)) = box21513_2_gram6_run0 := by decide +kernel

private theorem box21513_2_gram6_run : box21513_2_gram5_left.bind (run row21513Orientation.signs 9 0x402121402130429792813240429791747140) = box21513_2_gram6_run0 :=
  box21513_2_gram6_run0_eq

def box21513_2_gram6 : Tree 12 := .close 9 0x402121402130429792813240429791747140
private theorem box21513_2_gram6_checked : box21513_2_gram6.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box21513_2_gram6_run (by decide +kernel)

private def box21513_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_gram5_right.bind (run row21513Orientation.signs 5 0x50425041547042707540))).map Grid.toRows)
private def box21513_2_gram7_run0 : Option (Grid 12) := box21513_2_gram7_run0Rows.map Grid.ofRows
private theorem box21513_2_gram7_run0_eq : (box21513_2_gram5_right.bind (run row21513Orientation.signs 5 0x50425041547042707540)) = box21513_2_gram7_run0 := by decide +kernel

private theorem box21513_2_gram7_run : box21513_2_gram5_right.bind (run row21513Orientation.signs 5 0x50425041547042707540) = box21513_2_gram7_run0 :=
  box21513_2_gram7_run0_eq

def box21513_2_gram7 : Tree 12 := .close 5 0x50425041547042707540
private theorem box21513_2_gram7_checked : box21513_2_gram7.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box21513_2_gram7_run (by decide +kernel)

def box21513_2_gram5 : Tree 12 := .split 4 0x4297928191747140 4 7 (-181253358242384) box21513_2_gram6 box21513_2_gram7
private theorem box21513_2_gram5_checked : box21513_2_gram5.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box21513_2_gram5_run box21513_2_gram5_left_eq box21513_2_gram5_right_eq box21513_2_gram6_checked box21513_2_gram7_checked

def box21513_2_gram3 : Tree 12 := .split 2 0x71947054 0 7 (78259555480348) box21513_2_gram4 box21513_2_gram5
private theorem box21513_2_gram3_checked : box21513_2_gram3.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box21513_2_gram3_run box21513_2_gram3_left_eq box21513_2_gram3_right_eq box21513_2_gram4_checked box21513_2_gram5_checked

private def box21513_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_gram2_right.bind (run row21513Orientation.signs 1 0x7540))).map Grid.toRows)
private def box21513_2_gram8_run0 : Option (Grid 12) := box21513_2_gram8_run0Rows.map Grid.ofRows
private theorem box21513_2_gram8_run0_eq : (box21513_2_gram2_right.bind (run row21513Orientation.signs 1 0x7540)) = box21513_2_gram8_run0 := by decide +kernel

private theorem box21513_2_gram8_run : box21513_2_gram2_right.bind (run row21513Orientation.signs 1 0x7540) = box21513_2_gram8_run0 :=
  box21513_2_gram8_run0_eq

def box21513_2_gram8 : Tree 12 := .close 1 0x7540
private theorem box21513_2_gram8_checked : box21513_2_gram8.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box21513_2_gram8_run (by decide +kernel)

def box21513_2_gram2 : Tree 12 := .split 0 0x0 4 7 (-157610525625456) box21513_2_gram3 box21513_2_gram8
private theorem box21513_2_gram2_checked : box21513_2_gram2.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box21513_2_gram2_run box21513_2_gram2_left_eq box21513_2_gram2_right_eq box21513_2_gram3_checked box21513_2_gram8_checked

private theorem box21513_2_gram9_run : box21513_2_gram1_right.bind (run row21513Orientation.signs 0 0x0) = box21513_2_gram1_right :=
  run_from_zero row21513Orientation.signs 0 box21513_2_gram1_right

private def box21513_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram1_right 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box21513_2_gram9_left : Option (Grid 12) := box21513_2_gram9_leftRows.map Grid.ofRows
private theorem box21513_2_gram9_left_eq : splitChild? row21513Orientation.signs box21513_2_gram1_right 0 0 4 7 (-157610525625456) false = box21513_2_gram9_left := by decide +kernel

private def box21513_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram1_right 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box21513_2_gram9_right : Option (Grid 12) := box21513_2_gram9_rightRows.map Grid.ofRows
private theorem box21513_2_gram9_right_eq : splitChild? row21513Orientation.signs box21513_2_gram1_right 0 0 4 7 (-157610525625456) true = box21513_2_gram9_right := by decide +kernel

private def box21513_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_gram9_left.bind (run row21513Orientation.signs 23 0x81969174618261529842843281324231324021402130712042103210214365828532324042979281917471947140))).map Grid.toRows)
private def box21513_2_gram10_run0 : Option (Grid 12) := box21513_2_gram10_run0Rows.map Grid.ofRows
private theorem box21513_2_gram10_run0_eq : (box21513_2_gram9_left.bind (run row21513Orientation.signs 23 0x81969174618261529842843281324231324021402130712042103210214365828532324042979281917471947140)) = box21513_2_gram10_run0 := by decide +kernel

private theorem box21513_2_gram10_run : box21513_2_gram9_left.bind (run row21513Orientation.signs 23 0x81969174618261529842843281324231324021402130712042103210214365828532324042979281917471947140) = box21513_2_gram10_run0 :=
  box21513_2_gram10_run0_eq

def box21513_2_gram10 : Tree 12 := .close 23 0x81969174618261529842843281324231324021402130712042103210214365828532324042979281917471947140
private theorem box21513_2_gram10_checked : box21513_2_gram10.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box21513_2_gram10_run (by decide +kernel)

private theorem box21513_2_gram11_run : box21513_2_gram9_right.bind (run row21513Orientation.signs 0 0x0) = box21513_2_gram9_right :=
  run_from_zero row21513Orientation.signs 0 box21513_2_gram9_right

private def box21513_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram9_right 0 0 0 7 (162486833993253) false).map Grid.toRows)
private def box21513_2_gram11_left : Option (Grid 12) := box21513_2_gram11_leftRows.map Grid.ofRows
private theorem box21513_2_gram11_left_eq : splitChild? row21513Orientation.signs box21513_2_gram9_right 0 0 0 7 (162486833993253) false = box21513_2_gram11_left := by decide +kernel

private def box21513_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram9_right 0 0 0 7 (162486833993253) true).map Grid.toRows)
private def box21513_2_gram11_right : Option (Grid 12) := box21513_2_gram11_rightRows.map Grid.ofRows
private theorem box21513_2_gram11_right_eq : splitChild? row21513Orientation.signs box21513_2_gram9_right 0 0 0 7 (162486833993253) true = box21513_2_gram11_right := by decide +kernel

private def box21513_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_gram11_left.bind (run row21513Orientation.signs 6 0x742042979281917471407120))).map Grid.toRows)
private def box21513_2_gram12_run0 : Option (Grid 12) := box21513_2_gram12_run0Rows.map Grid.ofRows
private theorem box21513_2_gram12_run0_eq : (box21513_2_gram11_left.bind (run row21513Orientation.signs 6 0x742042979281917471407120)) = box21513_2_gram12_run0 := by decide +kernel

private theorem box21513_2_gram12_run : box21513_2_gram11_left.bind (run row21513Orientation.signs 6 0x742042979281917471407120) = box21513_2_gram12_run0 :=
  box21513_2_gram12_run0_eq

def box21513_2_gram12 : Tree 12 := .close 6 0x742042979281917471407120
private theorem box21513_2_gram12_checked : box21513_2_gram12.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box21513_2_gram12_run (by decide +kernel)

private def box21513_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_gram11_right.bind (run row21513Orientation.signs 8 0x21402130214332404297928191747140))).map Grid.toRows)
private def box21513_2_gram13_run0 : Option (Grid 12) := box21513_2_gram13_run0Rows.map Grid.ofRows
private theorem box21513_2_gram13_run0_eq : (box21513_2_gram11_right.bind (run row21513Orientation.signs 8 0x21402130214332404297928191747140)) = box21513_2_gram13_run0 := by decide +kernel

private theorem box21513_2_gram13_run : box21513_2_gram11_right.bind (run row21513Orientation.signs 8 0x21402130214332404297928191747140) = box21513_2_gram13_run0 :=
  box21513_2_gram13_run0_eq

def box21513_2_gram13 : Tree 12 := .close 8 0x21402130214332404297928191747140
private theorem box21513_2_gram13_checked : box21513_2_gram13.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box21513_2_gram13_run (by decide +kernel)

def box21513_2_gram11 : Tree 12 := .split 0 0x0 0 7 (162486833993253) box21513_2_gram12 box21513_2_gram13
private theorem box21513_2_gram11_checked : box21513_2_gram11.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box21513_2_gram11_run box21513_2_gram11_left_eq box21513_2_gram11_right_eq box21513_2_gram12_checked box21513_2_gram13_checked

def box21513_2_gram9 : Tree 12 := .split 0 0x0 4 7 (-157610525625456) box21513_2_gram10 box21513_2_gram11
private theorem box21513_2_gram9_checked : box21513_2_gram9.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box21513_2_gram9_run box21513_2_gram9_left_eq box21513_2_gram9_right_eq box21513_2_gram10_checked box21513_2_gram11_checked

def box21513_2_gram1 : Tree 12 := .split 17 0x54105021213042103210215321303210215321303210215321303210215321303210 0 7 (120077477127195) box21513_2_gram2 box21513_2_gram9
private theorem box21513_2_gram1_checked : box21513_2_gram1.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box21513_2_gram1_run box21513_2_gram1_left_eq box21513_2_gram1_right_eq box21513_2_gram2_checked box21513_2_gram9_checked

private def box21513_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_gram0_right.bind (run row21513Orientation.signs 22 0x7054541042105021213071203210705421535410321050212130321021532130321021303210215321303210))).map Grid.toRows)
private def box21513_2_gram14_run0 : Option (Grid 12) := box21513_2_gram14_run0Rows.map Grid.ofRows
private theorem box21513_2_gram14_run0_eq : (box21513_2_gram0_right.bind (run row21513Orientation.signs 22 0x7054541042105021213071203210705421535410321050212130321021532130321021303210215321303210)) = box21513_2_gram14_run0 := by decide +kernel

private theorem box21513_2_gram14_run : box21513_2_gram0_right.bind (run row21513Orientation.signs 22 0x7054541042105021213071203210705421535410321050212130321021532130321021303210215321303210) = box21513_2_gram14_run0 :=
  box21513_2_gram14_run0_eq

private def box21513_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram14_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box21513_2_gram14_left : Option (Grid 12) := box21513_2_gram14_leftRows.map Grid.ofRows
private theorem box21513_2_gram14_left_eq : splitChild? row21513Orientation.signs box21513_2_gram14_run0 0 0 4 7 (-63039195157743) false = box21513_2_gram14_left := by decide +kernel

private def box21513_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_2_gram14_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box21513_2_gram14_right : Option (Grid 12) := box21513_2_gram14_rightRows.map Grid.ofRows
private theorem box21513_2_gram14_right_eq : splitChild? row21513Orientation.signs box21513_2_gram14_run0 0 0 4 7 (-63039195157743) true = box21513_2_gram14_right := by decide +kernel

private def box21513_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_gram14_left.bind (run row21513Orientation.signs 18 0x829498749274874284324231324021307420421042972153928132407420429791747140))).map Grid.toRows)
private def box21513_2_gram15_run0 : Option (Grid 12) := box21513_2_gram15_run0Rows.map Grid.ofRows
private theorem box21513_2_gram15_run0_eq : (box21513_2_gram14_left.bind (run row21513Orientation.signs 18 0x829498749274874284324231324021307420421042972153928132407420429791747140)) = box21513_2_gram15_run0 := by decide +kernel

private theorem box21513_2_gram15_run : box21513_2_gram14_left.bind (run row21513Orientation.signs 18 0x829498749274874284324231324021307420421042972153928132407420429791747140) = box21513_2_gram15_run0 :=
  box21513_2_gram15_run0_eq

def box21513_2_gram15 : Tree 12 := .close 18 0x829498749274874284324231324021307420421042972153928132407420429791747140
private theorem box21513_2_gram15_checked : box21513_2_gram15.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box21513_2_gram15_run (by decide +kernel)

private def box21513_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_2_gram14_right.bind (run row21513Orientation.signs 20 0x42966475927476427681872142707140742061527042654070545471754071405410429750747054))).map Grid.toRows)
private def box21513_2_gram16_run0 : Option (Grid 12) := box21513_2_gram16_run0Rows.map Grid.ofRows
private theorem box21513_2_gram16_run0_eq : (box21513_2_gram14_right.bind (run row21513Orientation.signs 20 0x42966475927476427681872142707140742061527042654070545471754071405410429750747054)) = box21513_2_gram16_run0 := by decide +kernel

private theorem box21513_2_gram16_run : box21513_2_gram14_right.bind (run row21513Orientation.signs 20 0x42966475927476427681872142707140742061527042654070545471754071405410429750747054) = box21513_2_gram16_run0 :=
  box21513_2_gram16_run0_eq

def box21513_2_gram16 : Tree 12 := .close 20 0x42966475927476427681872142707140742061527042654070545471754071405410429750747054
private theorem box21513_2_gram16_checked : box21513_2_gram16.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box21513_2_gram16_run (by decide +kernel)

def box21513_2_gram14 : Tree 12 := .split 22 0x7054541042105021213071203210705421535410321050212130321021532130321021303210215321303210 4 7 (-63039195157743) box21513_2_gram15 box21513_2_gram16
private theorem box21513_2_gram14_checked : box21513_2_gram14.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21513_2_gram14_run box21513_2_gram14_left_eq box21513_2_gram14_right_eq box21513_2_gram15_checked box21513_2_gram16_checked

def box21513_2_gram0 : Tree 12 := .split 12 0x215354324231213032102153423021303210215385313280 4 7 (-110324860391599) box21513_2_gram1 box21513_2_gram14
private theorem box21513_2_gram0_checked : box21513_2_gram0.checkToFrom row21513Orientation.signs (fun _ => false) box21513_2_start = true :=
  Tree.checkToFrom_split_eq box21513_2_gram0_run box21513_2_gram0_left_eq box21513_2_gram0_right_eq box21513_2_gram1_checked box21513_2_gram14_checked

def box21513_2 : CoherenceTree 12 := .box box21513_2_gram0

theorem box21513_2_checked : box21513_2.withAngles row21513Pattern row21513Orientation.signs row21513Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21513Pattern) (s := row21513Orientation.signs) (cuts := row21513Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box21513_2_gram0)
    box21513_2_start_eq box21513_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
