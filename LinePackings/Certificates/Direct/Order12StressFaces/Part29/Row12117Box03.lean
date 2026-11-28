module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12117_3_start : Option (Grid 12) := box12117_3_startRows.map Grid.ofRows
private theorem box12117_3_start_eq : (some (angleStart row12117Pattern row12117Cuts (204896190859312, 205265626766245))) = box12117_3_start := by decide +kernel

private def box12117_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_start.bind (run row12117Orientation.signs 14 0x213032102130321081732130321063b7b38774a67496a96487b35120))).map Grid.toRows)
private def box12117_3_gram0_run0 : Option (Grid 12) := box12117_3_gram0_run0Rows.map Grid.ofRows
private theorem box12117_3_gram0_run0_eq : (box12117_3_start.bind (run row12117Orientation.signs 14 0x213032102130321081732130321063b7b38774a67496a96487b35120)) = box12117_3_gram0_run0 := by decide +kernel

private theorem box12117_3_gram0_run : box12117_3_start.bind (run row12117Orientation.signs 14 0x213032102130321081732130321063b7b38774a67496a96487b35120) = box12117_3_gram0_run0 :=
  box12117_3_gram0_run0_eq

private def box12117_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram0_run0 0 0 5 9 (-111046945961444) false).map Grid.toRows)
private def box12117_3_gram0_left : Option (Grid 12) := box12117_3_gram0_leftRows.map Grid.ofRows
private theorem box12117_3_gram0_left_eq : splitChild? row12117Orientation.signs box12117_3_gram0_run0 0 0 5 9 (-111046945961444) false = box12117_3_gram0_left := by decide +kernel

private def box12117_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram0_run0 0 0 5 9 (-111046945961444) true).map Grid.toRows)
private def box12117_3_gram0_right : Option (Grid 12) := box12117_3_gram0_rightRows.map Grid.ofRows
private theorem box12117_3_gram0_right_eq : splitChild? row12117Orientation.signs box12117_3_gram0_run0 0 0 5 9 (-111046945961444) true = box12117_3_gram0_right := by decide +kernel

private def box12117_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram0_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_3_gram1_run0 : Option (Grid 12) := box12117_3_gram1_run0Rows.map Grid.ofRows
private theorem box12117_3_gram1_run0_eq : (box12117_3_gram0_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_3_gram1_run0 := by decide +kernel

private theorem box12117_3_gram1_run : box12117_3_gram0_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_3_gram1_run0 :=
  box12117_3_gram1_run0_eq

private def box12117_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram1_run0 0 0 5 11 (-81763644407880) false).map Grid.toRows)
private def box12117_3_gram1_left : Option (Grid 12) := box12117_3_gram1_leftRows.map Grid.ofRows
private theorem box12117_3_gram1_left_eq : splitChild? row12117Orientation.signs box12117_3_gram1_run0 0 0 5 11 (-81763644407880) false = box12117_3_gram1_left := by decide +kernel

private def box12117_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram1_run0 0 0 5 11 (-81763644407880) true).map Grid.toRows)
private def box12117_3_gram1_right : Option (Grid 12) := box12117_3_gram1_rightRows.map Grid.ofRows
private theorem box12117_3_gram1_right_eq : splitChild? row12117Orientation.signs box12117_3_gram1_run0 0 0 5 11 (-81763644407880) true = box12117_3_gram1_right := by decide +kernel

private def box12117_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495))).map Grid.toRows)
private def box12117_3_gram2_run0 : Option (Grid 12) := box12117_3_gram2_run0Rows.map Grid.ofRows
private theorem box12117_3_gram2_run0_eq : (box12117_3_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495)) = box12117_3_gram2_run0 := by decide +kernel

private theorem box12117_3_gram2_run : box12117_3_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495) = box12117_3_gram2_run0 :=
  box12117_3_gram2_run0_eq

def box12117_3_gram2 : Tree 12 := .close 10 0x3120219772969174725454ba75b974b992b5b495
private theorem box12117_3_gram2_checked : box12117_3_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram2_run (by decide +kernel)

private theorem box12117_3_gram3_run : box12117_3_gram1_right.bind (run row12117Orientation.signs 0 0x0) = box12117_3_gram1_right :=
  run_from_zero row12117Orientation.signs 0 box12117_3_gram1_right

private def box12117_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram1_right 0 0 5 9 (-158156286363845) false).map Grid.toRows)
private def box12117_3_gram3_left : Option (Grid 12) := box12117_3_gram3_leftRows.map Grid.ofRows
private theorem box12117_3_gram3_left_eq : splitChild? row12117Orientation.signs box12117_3_gram1_right 0 0 5 9 (-158156286363845) false = box12117_3_gram3_left := by decide +kernel

private def box12117_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram1_right 0 0 5 9 (-158156286363845) true).map Grid.toRows)
private def box12117_3_gram3_right : Option (Grid 12) := box12117_3_gram3_rightRows.map Grid.ofRows
private theorem box12117_3_gram3_right_eq : splitChild? row12117Orientation.signs box12117_3_gram1_right 0 0 5 9 (-158156286363845) true = box12117_3_gram3_right := by decide +kernel

private def box12117_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram3_left.bind (run row12117Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12117_3_gram4_run0 : Option (Grid 12) := box12117_3_gram4_run0Rows.map Grid.ofRows
private theorem box12117_3_gram4_run0_eq : (box12117_3_gram3_left.bind (run row12117Orientation.signs 1 0xa095)) = box12117_3_gram4_run0 := by decide +kernel

private theorem box12117_3_gram4_run : box12117_3_gram3_left.bind (run row12117Orientation.signs 1 0xa095) = box12117_3_gram4_run0 :=
  box12117_3_gram4_run0_eq

def box12117_3_gram4 : Tree 12 := .close 1 0xa095
private theorem box12117_3_gram4_checked : box12117_3_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram4_run (by decide +kernel)

private theorem box12117_3_gram5_run : box12117_3_gram3_right.bind (run row12117Orientation.signs 0 0x0) = box12117_3_gram3_right :=
  run_from_zero row12117Orientation.signs 0 box12117_3_gram3_right

private def box12117_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram3_right 0 0 5 11 (-49295954782261) false).map Grid.toRows)
private def box12117_3_gram5_left : Option (Grid 12) := box12117_3_gram5_leftRows.map Grid.ofRows
private theorem box12117_3_gram5_left_eq : splitChild? row12117Orientation.signs box12117_3_gram3_right 0 0 5 11 (-49295954782261) false = box12117_3_gram5_left := by decide +kernel

private def box12117_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram3_right 0 0 5 11 (-49295954782261) true).map Grid.toRows)
private def box12117_3_gram5_right : Option (Grid 12) := box12117_3_gram5_rightRows.map Grid.ofRows
private theorem box12117_3_gram5_right_eq : splitChild? row12117Orientation.signs box12117_3_gram3_right 0 0 5 11 (-49295954782261) true = box12117_3_gram5_right := by decide +kernel

private def box12117_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram5_left.bind (run row12117Orientation.signs 24 0x621021b77296726392b163716031b1769176b1a461a461949174a197619791a4a197a7b9a796a96464b974b6a9b5b495))).map Grid.toRows)
private def box12117_3_gram6_run0 : Option (Grid 12) := box12117_3_gram6_run0Rows.map Grid.ofRows
private theorem box12117_3_gram6_run0_eq : (box12117_3_gram5_left.bind (run row12117Orientation.signs 24 0x621021b77296726392b163716031b1769176b1a461a461949174a197619791a4a197a7b9a796a96464b974b6a9b5b495)) = box12117_3_gram6_run0 := by decide +kernel

private theorem box12117_3_gram6_run : box12117_3_gram5_left.bind (run row12117Orientation.signs 24 0x621021b77296726392b163716031b1769176b1a461a461949174a197619791a4a197a7b9a796a96464b974b6a9b5b495) = box12117_3_gram6_run0 :=
  box12117_3_gram6_run0_eq

def box12117_3_gram6 : Tree 12 := .close 24 0x621021b77296726392b163716031b1769176b1a461a461949174a197619791a4a197a7b9a796a96464b974b6a9b5b495
private theorem box12117_3_gram6_checked : box12117_3_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram6_run (by decide +kernel)

private def box12117_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram5_right.bind (run row12117Orientation.signs 26 0xb1522130321021b851985197b1769176b1a461a4619481b2a1976197b1a491a451a4a19791a475baa7b975b8a197a796a9b582b5))).map Grid.toRows)
private def box12117_3_gram7_run0 : Option (Grid 12) := box12117_3_gram7_run0Rows.map Grid.ofRows
private theorem box12117_3_gram7_run0_eq : (box12117_3_gram5_right.bind (run row12117Orientation.signs 26 0xb1522130321021b851985197b1769176b1a461a4619481b2a1976197b1a491a451a4a19791a475baa7b975b8a197a796a9b582b5)) = box12117_3_gram7_run0 := by decide +kernel

private theorem box12117_3_gram7_run : box12117_3_gram5_right.bind (run row12117Orientation.signs 26 0xb1522130321021b851985197b1769176b1a461a4619481b2a1976197b1a491a451a4a19791a475baa7b975b8a197a796a9b582b5) = box12117_3_gram7_run0 :=
  box12117_3_gram7_run0_eq

def box12117_3_gram7 : Tree 12 := .close 26 0xb1522130321021b851985197b1769176b1a461a4619481b2a1976197b1a491a451a4a19791a475baa7b975b8a197a796a9b582b5
private theorem box12117_3_gram7_checked : box12117_3_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box12117_3_gram7_run (by decide +kernel)

def box12117_3_gram5 : Tree 12 := .split 0 0x0 5 11 (-49295954782261) box12117_3_gram6 box12117_3_gram7
private theorem box12117_3_gram5_checked : box12117_3_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box12117_3_gram5_run box12117_3_gram5_left_eq box12117_3_gram5_right_eq box12117_3_gram6_checked box12117_3_gram7_checked

def box12117_3_gram3 : Tree 12 := .split 0 0x0 5 9 (-158156286363845) box12117_3_gram4 box12117_3_gram5
private theorem box12117_3_gram3_checked : box12117_3_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box12117_3_gram3_run box12117_3_gram3_left_eq box12117_3_gram3_right_eq box12117_3_gram4_checked box12117_3_gram5_checked

def box12117_3_gram1 : Tree 12 := .split 1 0xb495 5 11 (-81763644407880) box12117_3_gram2 box12117_3_gram3
private theorem box12117_3_gram1_checked : box12117_3_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_3_gram1_run box12117_3_gram1_left_eq box12117_3_gram1_right_eq box12117_3_gram2_checked box12117_3_gram3_checked

private theorem box12117_3_gram8_run : box12117_3_gram0_right.bind (run row12117Orientation.signs 0 0x0) = box12117_3_gram0_right :=
  run_from_zero row12117Orientation.signs 0 box12117_3_gram0_right

private def box12117_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram0_right 0 0 5 11 (-111046945961444) false).map Grid.toRows)
private def box12117_3_gram8_left : Option (Grid 12) := box12117_3_gram8_leftRows.map Grid.ofRows
private theorem box12117_3_gram8_left_eq : splitChild? row12117Orientation.signs box12117_3_gram0_right 0 0 5 11 (-111046945961444) false = box12117_3_gram8_left := by decide +kernel

private def box12117_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram0_right 0 0 5 11 (-111046945961444) true).map Grid.toRows)
private def box12117_3_gram8_right : Option (Grid 12) := box12117_3_gram8_rightRows.map Grid.ofRows
private theorem box12117_3_gram8_right_eq : splitChild? row12117Orientation.signs box12117_3_gram0_right 0 0 5 11 (-111046945961444) true = box12117_3_gram8_right := by decide +kernel

private def box12117_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram8_left.bind (run row12117Orientation.signs 6 0x54bab5a8a8b582b5b8a5b495))).map Grid.toRows)
private def box12117_3_gram9_run0 : Option (Grid 12) := box12117_3_gram9_run0Rows.map Grid.ofRows
private theorem box12117_3_gram9_run0_eq : (box12117_3_gram8_left.bind (run row12117Orientation.signs 6 0x54bab5a8a8b582b5b8a5b495)) = box12117_3_gram9_run0 := by decide +kernel

private theorem box12117_3_gram9_run : box12117_3_gram8_left.bind (run row12117Orientation.signs 6 0x54bab5a8a8b582b5b8a5b495) = box12117_3_gram9_run0 :=
  box12117_3_gram9_run0_eq

private def box12117_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram9_run0 0 0 5 9 (-63937605559043) false).map Grid.toRows)
private def box12117_3_gram9_left : Option (Grid 12) := box12117_3_gram9_leftRows.map Grid.ofRows
private theorem box12117_3_gram9_left_eq : splitChild? row12117Orientation.signs box12117_3_gram9_run0 0 0 5 9 (-63937605559043) false = box12117_3_gram9_left := by decide +kernel

private def box12117_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram9_run0 0 0 5 9 (-63937605559043) true).map Grid.toRows)
private def box12117_3_gram9_right : Option (Grid 12) := box12117_3_gram9_rightRows.map Grid.ofRows
private theorem box12117_3_gram9_right_eq : splitChild? row12117Orientation.signs box12117_3_gram9_run0 0 0 5 9 (-63937605559043) true = box12117_3_gram9_right := by decide +kernel

private def box12117_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram9_left.bind (run row12117Orientation.signs 5 0x7296728575b992b5b495))).map Grid.toRows)
private def box12117_3_gram10_run0 : Option (Grid 12) := box12117_3_gram10_run0Rows.map Grid.ofRows
private theorem box12117_3_gram10_run0_eq : (box12117_3_gram9_left.bind (run row12117Orientation.signs 5 0x7296728575b992b5b495)) = box12117_3_gram10_run0 := by decide +kernel

private theorem box12117_3_gram10_run : box12117_3_gram9_left.bind (run row12117Orientation.signs 5 0x7296728575b992b5b495) = box12117_3_gram10_run0 :=
  box12117_3_gram10_run0_eq

private def box12117_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram10_run0 0 0 5 11 (-138372652594744) false).map Grid.toRows)
private def box12117_3_gram10_left : Option (Grid 12) := box12117_3_gram10_leftRows.map Grid.ofRows
private theorem box12117_3_gram10_left_eq : splitChild? row12117Orientation.signs box12117_3_gram10_run0 0 0 5 11 (-138372652594744) false = box12117_3_gram10_left := by decide +kernel

private def box12117_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram10_run0 0 0 5 11 (-138372652594744) true).map Grid.toRows)
private def box12117_3_gram10_right : Option (Grid 12) := box12117_3_gram10_rightRows.map Grid.ofRows
private theorem box12117_3_gram10_right_eq : splitChild? row12117Orientation.signs box12117_3_gram10_run0 0 0 5 11 (-138372652594744) true = box12117_3_gram10_right := by decide +kernel

private def box12117_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram10_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_3_gram11_run0 : Option (Grid 12) := box12117_3_gram11_run0Rows.map Grid.ofRows
private theorem box12117_3_gram11_run0_eq : (box12117_3_gram10_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_3_gram11_run0 := by decide +kernel

private theorem box12117_3_gram11_run : box12117_3_gram10_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_3_gram11_run0 :=
  box12117_3_gram11_run0_eq

def box12117_3_gram11 : Tree 12 := .close 1 0xb8a5
private theorem box12117_3_gram11_checked : box12117_3_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram11_run (by decide +kernel)

private def box12117_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram10_right.bind (run row12117Orientation.signs 1 0x54ba))).map Grid.toRows)
private def box12117_3_gram12_run0 : Option (Grid 12) := box12117_3_gram12_run0Rows.map Grid.ofRows
private theorem box12117_3_gram12_run0_eq : (box12117_3_gram10_right.bind (run row12117Orientation.signs 1 0x54ba)) = box12117_3_gram12_run0 := by decide +kernel

private theorem box12117_3_gram12_run : box12117_3_gram10_right.bind (run row12117Orientation.signs 1 0x54ba) = box12117_3_gram12_run0 :=
  box12117_3_gram12_run0_eq

private def box12117_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram12_run0 0 0 5 9 (-87492275760244) false).map Grid.toRows)
private def box12117_3_gram12_left : Option (Grid 12) := box12117_3_gram12_leftRows.map Grid.ofRows
private theorem box12117_3_gram12_left_eq : splitChild? row12117Orientation.signs box12117_3_gram12_run0 0 0 5 9 (-87492275760244) false = box12117_3_gram12_left := by decide +kernel

private def box12117_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram12_run0 0 0 5 9 (-87492275760244) true).map Grid.toRows)
private def box12117_3_gram12_right : Option (Grid 12) := box12117_3_gram12_rightRows.map Grid.ofRows
private theorem box12117_3_gram12_right_eq : splitChild? row12117Orientation.signs box12117_3_gram12_run0 0 0 5 9 (-87492275760244) true = box12117_3_gram12_right := by decide +kernel

private def box12117_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram12_left.bind (run row12117Orientation.signs 9 0x421021979174427174b94297729692b5b495))).map Grid.toRows)
private def box12117_3_gram13_run0 : Option (Grid 12) := box12117_3_gram13_run0Rows.map Grid.ofRows
private theorem box12117_3_gram13_run0_eq : (box12117_3_gram12_left.bind (run row12117Orientation.signs 9 0x421021979174427174b94297729692b5b495)) = box12117_3_gram13_run0 := by decide +kernel

private theorem box12117_3_gram13_run : box12117_3_gram12_left.bind (run row12117Orientation.signs 9 0x421021979174427174b94297729692b5b495) = box12117_3_gram13_run0 :=
  box12117_3_gram13_run0_eq

def box12117_3_gram13 : Tree 12 := .close 9 0x421021979174427174b94297729692b5b495
private theorem box12117_3_gram13_checked : box12117_3_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram13_run (by decide +kernel)

private def box12117_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram12_right.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_3_gram14_run0 : Option (Grid 12) := box12117_3_gram14_run0Rows.map Grid.ofRows
private theorem box12117_3_gram14_run0_eq : (box12117_3_gram12_right.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_3_gram14_run0 := by decide +kernel

private theorem box12117_3_gram14_run : box12117_3_gram12_right.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_3_gram14_run0 :=
  box12117_3_gram14_run0_eq

private def box12117_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram14_run0 0 0 5 11 (-124709799278094) false).map Grid.toRows)
private def box12117_3_gram14_left : Option (Grid 12) := box12117_3_gram14_leftRows.map Grid.ofRows
private theorem box12117_3_gram14_left_eq : splitChild? row12117Orientation.signs box12117_3_gram14_run0 0 0 5 11 (-124709799278094) false = box12117_3_gram14_left := by decide +kernel

private def box12117_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram14_run0 0 0 5 11 (-124709799278094) true).map Grid.toRows)
private def box12117_3_gram14_right : Option (Grid 12) := box12117_3_gram14_rightRows.map Grid.ofRows
private theorem box12117_3_gram14_right_eq : splitChild? row12117Orientation.signs box12117_3_gram14_run0 0 0 5 11 (-124709799278094) true = box12117_3_gram14_right := by decide +kernel

private def box12117_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram14_left.bind (run row12117Orientation.signs 17 0xb1949174b1729172213074b932b8b1a8a1977296a9b5a8b5a7b592b582b5b4a5b495))).map Grid.toRows)
private def box12117_3_gram15_run0 : Option (Grid 12) := box12117_3_gram15_run0Rows.map Grid.ofRows
private theorem box12117_3_gram15_run0_eq : (box12117_3_gram14_left.bind (run row12117Orientation.signs 17 0xb1949174b1729172213074b932b8b1a8a1977296a9b5a8b5a7b592b582b5b4a5b495)) = box12117_3_gram15_run0 := by decide +kernel

private theorem box12117_3_gram15_run : box12117_3_gram14_left.bind (run row12117Orientation.signs 17 0xb1949174b1729172213074b932b8b1a8a1977296a9b5a8b5a7b592b582b5b4a5b495) = box12117_3_gram15_run0 :=
  box12117_3_gram15_run0_eq

def box12117_3_gram15 : Tree 12 := .close 17 0xb1949174b1729172213074b932b8b1a8a1977296a9b5a8b5a7b592b582b5b4a5b495
private theorem box12117_3_gram15_checked : box12117_3_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram15_run (by decide +kernel)

private def box12117_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram14_right.bind (run row12117Orientation.signs 28 0x54b2b47274626452654272b1427172412130321074b964b9b1a821b7a19742a6a2b542b5b4a5b1a491a454baa2b8a197a9b5a8b5a7b5b4a5))).map Grid.toRows)
private def box12117_3_gram16_run0 : Option (Grid 12) := box12117_3_gram16_run0Rows.map Grid.ofRows
private theorem box12117_3_gram16_run0_eq : (box12117_3_gram14_right.bind (run row12117Orientation.signs 28 0x54b2b47274626452654272b1427172412130321074b964b9b1a821b7a19742a6a2b542b5b4a5b1a491a454baa2b8a197a9b5a8b5a7b5b4a5)) = box12117_3_gram16_run0 := by decide +kernel

private theorem box12117_3_gram16_run : box12117_3_gram14_right.bind (run row12117Orientation.signs 28 0x54b2b47274626452654272b1427172412130321074b964b9b1a821b7a19742a6a2b542b5b4a5b1a491a454baa2b8a197a9b5a8b5a7b5b4a5) = box12117_3_gram16_run0 :=
  box12117_3_gram16_run0_eq

def box12117_3_gram16 : Tree 12 := .close 28 0x54b2b47274626452654272b1427172412130321074b964b9b1a821b7a19742a6a2b542b5b4a5b1a491a454baa2b8a197a9b5a8b5a7b5b4a5
private theorem box12117_3_gram16_checked : box12117_3_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box12117_3_gram16_run (by decide +kernel)

def box12117_3_gram14 : Tree 12 := .split 2 0x75b97596 5 11 (-124709799278094) box12117_3_gram15 box12117_3_gram16
private theorem box12117_3_gram14_checked : box12117_3_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box12117_3_gram14_run box12117_3_gram14_left_eq box12117_3_gram14_right_eq box12117_3_gram15_checked box12117_3_gram16_checked

def box12117_3_gram12 : Tree 12 := .split 1 0x54ba 5 9 (-87492275760244) box12117_3_gram13 box12117_3_gram14
private theorem box12117_3_gram12_checked : box12117_3_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box12117_3_gram12_run box12117_3_gram12_left_eq box12117_3_gram12_right_eq box12117_3_gram13_checked box12117_3_gram14_checked

def box12117_3_gram10 : Tree 12 := .split 5 0x7296728575b992b5b495 5 11 (-138372652594744) box12117_3_gram11 box12117_3_gram12
private theorem box12117_3_gram10_checked : box12117_3_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box12117_3_gram10_run box12117_3_gram10_left_eq box12117_3_gram10_right_eq box12117_3_gram11_checked box12117_3_gram12_checked

private def box12117_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram9_right.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_3_gram17_run0 : Option (Grid 12) := box12117_3_gram17_run0Rows.map Grid.ofRows
private theorem box12117_3_gram17_run0_eq : (box12117_3_gram9_right.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_3_gram17_run0 := by decide +kernel

private theorem box12117_3_gram17_run : box12117_3_gram9_right.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_3_gram17_run0 :=
  box12117_3_gram17_run0_eq

private def box12117_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram17_run0 0 0 5 11 (-142381566838661) false).map Grid.toRows)
private def box12117_3_gram17_left : Option (Grid 12) := box12117_3_gram17_leftRows.map Grid.ofRows
private theorem box12117_3_gram17_left_eq : splitChild? row12117Orientation.signs box12117_3_gram17_run0 0 0 5 11 (-142381566838661) false = box12117_3_gram17_left := by decide +kernel

private def box12117_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram17_run0 0 0 5 11 (-142381566838661) true).map Grid.toRows)
private def box12117_3_gram17_right : Option (Grid 12) := box12117_3_gram17_rightRows.map Grid.ofRows
private theorem box12117_3_gram17_right_eq : splitChild? row12117Orientation.signs box12117_3_gram17_run0 0 0 5 11 (-142381566838661) true = box12117_3_gram17_right := by decide +kernel

private def box12117_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram17_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_3_gram18_run0 : Option (Grid 12) := box12117_3_gram18_run0Rows.map Grid.ofRows
private theorem box12117_3_gram18_run0_eq : (box12117_3_gram17_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_3_gram18_run0 := by decide +kernel

private theorem box12117_3_gram18_run : box12117_3_gram17_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_3_gram18_run0 :=
  box12117_3_gram18_run0_eq

def box12117_3_gram18 : Tree 12 := .close 1 0xb8a5
private theorem box12117_3_gram18_checked : box12117_3_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram18_run (by decide +kernel)

private theorem box12117_3_gram19_run : box12117_3_gram17_right.bind (run row12117Orientation.signs 0 0x0) = box12117_3_gram17_right :=
  run_from_zero row12117Orientation.signs 0 box12117_3_gram17_right

private def box12117_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram17_right 0 0 5 9 (-40382935357843) false).map Grid.toRows)
private def box12117_3_gram19_left : Option (Grid 12) := box12117_3_gram19_leftRows.map Grid.ofRows
private theorem box12117_3_gram19_left_eq : splitChild? row12117Orientation.signs box12117_3_gram17_right 0 0 5 9 (-40382935357843) false = box12117_3_gram19_left := by decide +kernel

private def box12117_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram17_right 0 0 5 9 (-40382935357843) true).map Grid.toRows)
private def box12117_3_gram19_right : Option (Grid 12) := box12117_3_gram19_rightRows.map Grid.ofRows
private theorem box12117_3_gram19_right_eq : splitChild? row12117Orientation.signs box12117_3_gram17_right 0 0 5 9 (-40382935357843) true = box12117_3_gram19_right := by decide +kernel

private def box12117_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram19_left.bind (run row12117Orientation.signs 32 0x5064605460737043506274314031431040656054506260545062403143106054506240314310605450626054506240314310605450624031431060544031431040314371749554ba65b97596b495))).map Grid.toRows)
private def box12117_3_gram20_run0 : Option (Grid 12) := box12117_3_gram20_run0Rows.map Grid.ofRows
private theorem box12117_3_gram20_run0_eq : (box12117_3_gram19_left.bind (run row12117Orientation.signs 32 0x5064605460737043506274314031431040656054506260545062403143106054506240314310605450626054506240314310605450624031431060544031431040314371749554ba65b97596b495)) = box12117_3_gram20_run0 := by decide +kernel

private def box12117_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram20_run0.bind (run row12117Orientation.signs 7 0x5064605460737043506274314031))).map Grid.toRows)
private def box12117_3_gram20_run32 : Option (Grid 12) := box12117_3_gram20_run32Rows.map Grid.ofRows
private theorem box12117_3_gram20_run32_eq : (box12117_3_gram20_run0.bind (run row12117Orientation.signs 7 0x5064605460737043506274314031)) = box12117_3_gram20_run32 := by decide +kernel

private theorem box12117_3_gram20_run : box12117_3_gram19_left.bind (run row12117Orientation.signs 39 0x5064605460737043506274314031431040656054506260545062403143106054506240314310605450626054506240314310605450624031431060544031431040314371749554ba65b97596b495) = box12117_3_gram20_run32 :=
  run_from_eq row12117Orientation.signs 32 7 0x5064605460737043506274314031431040656054506260545062403143106054506240314310605450626054506240314310605450624031431060544031431040314371749554ba65b97596b495 box12117_3_gram20_run0_eq (box12117_3_gram20_run32_eq)

def box12117_3_gram20 : Tree 12 := .close 39 0x5064605460737043506274314031431040656054506260545062403143106054506240314310605450626054506240314310605450624031431060544031431040314371749554ba65b97596b495
private theorem box12117_3_gram20_checked : box12117_3_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram20_run (by decide +kernel)

private def box12117_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram19_right.bind (run row12117Orientation.signs 22 0x4096409590859064506460544031431050989064605440314310437140317495437175b965b974b9b4957495))).map Grid.toRows)
private def box12117_3_gram21_run0 : Option (Grid 12) := box12117_3_gram21_run0Rows.map Grid.ofRows
private theorem box12117_3_gram21_run0_eq : (box12117_3_gram19_right.bind (run row12117Orientation.signs 22 0x4096409590859064506460544031431050989064605440314310437140317495437175b965b974b9b4957495)) = box12117_3_gram21_run0 := by decide +kernel

private theorem box12117_3_gram21_run : box12117_3_gram19_right.bind (run row12117Orientation.signs 22 0x4096409590859064506460544031431050989064605440314310437140317495437175b965b974b9b4957495) = box12117_3_gram21_run0 :=
  box12117_3_gram21_run0_eq

def box12117_3_gram21 : Tree 12 := .close 22 0x4096409590859064506460544031431050989064605440314310437140317495437175b965b974b9b4957495
private theorem box12117_3_gram21_checked : box12117_3_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box12117_3_gram21_run (by decide +kernel)

def box12117_3_gram19 : Tree 12 := .split 0 0x0 5 9 (-40382935357843) box12117_3_gram20 box12117_3_gram21
private theorem box12117_3_gram19_checked : box12117_3_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box12117_3_gram19_run box12117_3_gram19_left_eq box12117_3_gram19_right_eq box12117_3_gram20_checked box12117_3_gram21_checked

def box12117_3_gram17 : Tree 12 := .split 2 0x75b97596 5 11 (-142381566838661) box12117_3_gram18 box12117_3_gram19
private theorem box12117_3_gram17_checked : box12117_3_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box12117_3_gram17_run box12117_3_gram17_left_eq box12117_3_gram17_right_eq box12117_3_gram18_checked box12117_3_gram19_checked

def box12117_3_gram9 : Tree 12 := .split 6 0x54bab5a8a8b582b5b8a5b495 5 9 (-63937605559043) box12117_3_gram10 box12117_3_gram17
private theorem box12117_3_gram9_checked : box12117_3_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box12117_3_gram9_run box12117_3_gram9_left_eq box12117_3_gram9_right_eq box12117_3_gram10_checked box12117_3_gram17_checked

private theorem box12117_3_gram22_run : box12117_3_gram8_right.bind (run row12117Orientation.signs 0 0x0) = box12117_3_gram8_right :=
  run_from_zero row12117Orientation.signs 0 box12117_3_gram8_right

private def box12117_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram8_right 0 0 5 9 (-63937605559043) false).map Grid.toRows)
private def box12117_3_gram22_left : Option (Grid 12) := box12117_3_gram22_leftRows.map Grid.ofRows
private theorem box12117_3_gram22_left_eq : splitChild? row12117Orientation.signs box12117_3_gram8_right 0 0 5 9 (-63937605559043) false = box12117_3_gram22_left := by decide +kernel

private def box12117_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram8_right 0 0 5 9 (-63937605559043) true).map Grid.toRows)
private def box12117_3_gram22_right : Option (Grid 12) := box12117_3_gram22_rightRows.map Grid.ofRows
private theorem box12117_3_gram22_right_eq : splitChild? row12117Orientation.signs box12117_3_gram8_right 0 0 5 9 (-63937605559043) true = box12117_3_gram22_right := by decide +kernel

private def box12117_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram22_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_3_gram23_run0 : Option (Grid 12) := box12117_3_gram23_run0Rows.map Grid.ofRows
private theorem box12117_3_gram23_run0_eq : (box12117_3_gram22_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_3_gram23_run0 := by decide +kernel

private theorem box12117_3_gram23_run : box12117_3_gram22_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_3_gram23_run0 :=
  box12117_3_gram23_run0_eq

private def box12117_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram23_run0 0 0 5 11 (-63937605559043) false).map Grid.toRows)
private def box12117_3_gram23_left : Option (Grid 12) := box12117_3_gram23_leftRows.map Grid.ofRows
private theorem box12117_3_gram23_left_eq : splitChild? row12117Orientation.signs box12117_3_gram23_run0 0 0 5 11 (-63937605559043) false = box12117_3_gram23_left := by decide +kernel

private def box12117_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram23_run0 0 0 5 11 (-63937605559043) true).map Grid.toRows)
private def box12117_3_gram23_right : Option (Grid 12) := box12117_3_gram23_rightRows.map Grid.ofRows
private theorem box12117_3_gram23_right_eq : splitChild? row12117Orientation.signs box12117_3_gram23_run0 0 0 5 11 (-63937605559043) true = box12117_3_gram23_right := by decide +kernel

private theorem box12117_3_gram24_run : box12117_3_gram23_left.bind (run row12117Orientation.signs 0 0x0) = box12117_3_gram23_left :=
  run_from_zero row12117Orientation.signs 0 box12117_3_gram23_left

private def box12117_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram23_left 0 0 5 9 (-87492275760244) false).map Grid.toRows)
private def box12117_3_gram24_left : Option (Grid 12) := box12117_3_gram24_leftRows.map Grid.ofRows
private theorem box12117_3_gram24_left_eq : splitChild? row12117Orientation.signs box12117_3_gram23_left 0 0 5 9 (-87492275760244) false = box12117_3_gram24_left := by decide +kernel

private def box12117_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram23_left 0 0 5 9 (-87492275760244) true).map Grid.toRows)
private def box12117_3_gram24_right : Option (Grid 12) := box12117_3_gram24_rightRows.map Grid.ofRows
private theorem box12117_3_gram24_right_eq : splitChild? row12117Orientation.signs box12117_3_gram23_left 0 0 5 9 (-87492275760244) true = box12117_3_gram24_right := by decide +kernel

private def box12117_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram24_left.bind (run row12117Orientation.signs 2 0x54bab495))).map Grid.toRows)
private def box12117_3_gram25_run0 : Option (Grid 12) := box12117_3_gram25_run0Rows.map Grid.ofRows
private theorem box12117_3_gram25_run0_eq : (box12117_3_gram24_left.bind (run row12117Orientation.signs 2 0x54bab495)) = box12117_3_gram25_run0 := by decide +kernel

private theorem box12117_3_gram25_run : box12117_3_gram24_left.bind (run row12117Orientation.signs 2 0x54bab495) = box12117_3_gram25_run0 :=
  box12117_3_gram25_run0_eq

private def box12117_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram25_run0 0 0 5 11 (-87492275760244) false).map Grid.toRows)
private def box12117_3_gram25_left : Option (Grid 12) := box12117_3_gram25_leftRows.map Grid.ofRows
private theorem box12117_3_gram25_left_eq : splitChild? row12117Orientation.signs box12117_3_gram25_run0 0 0 5 11 (-87492275760244) false = box12117_3_gram25_left := by decide +kernel

private def box12117_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram25_run0 0 0 5 11 (-87492275760244) true).map Grid.toRows)
private def box12117_3_gram25_right : Option (Grid 12) := box12117_3_gram25_rightRows.map Grid.ofRows
private theorem box12117_3_gram25_right_eq : splitChild? row12117Orientation.signs box12117_3_gram25_run0 0 0 5 11 (-87492275760244) true = box12117_3_gram25_right := by decide +kernel

private def box12117_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram25_left.bind (run row12117Orientation.signs 9 0x729672b5a96475b974b964b9a8b592b5b495))).map Grid.toRows)
private def box12117_3_gram26_run0 : Option (Grid 12) := box12117_3_gram26_run0Rows.map Grid.ofRows
private theorem box12117_3_gram26_run0_eq : (box12117_3_gram25_left.bind (run row12117Orientation.signs 9 0x729672b5a96475b974b964b9a8b592b5b495)) = box12117_3_gram26_run0 := by decide +kernel

private theorem box12117_3_gram26_run : box12117_3_gram25_left.bind (run row12117Orientation.signs 9 0x729672b5a96475b974b964b9a8b592b5b495) = box12117_3_gram26_run0 :=
  box12117_3_gram26_run0_eq

private def box12117_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram26_run0 0 0 5 9 (-99269610860844) false).map Grid.toRows)
private def box12117_3_gram26_left : Option (Grid 12) := box12117_3_gram26_leftRows.map Grid.ofRows
private theorem box12117_3_gram26_left_eq : splitChild? row12117Orientation.signs box12117_3_gram26_run0 0 0 5 9 (-99269610860844) false = box12117_3_gram26_left := by decide +kernel

private def box12117_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram26_run0 0 0 5 9 (-99269610860844) true).map Grid.toRows)
private def box12117_3_gram26_right : Option (Grid 12) := box12117_3_gram26_rightRows.map Grid.ofRows
private theorem box12117_3_gram26_right_eq : splitChild? row12117Orientation.signs box12117_3_gram26_run0 0 0 5 9 (-99269610860844) true = box12117_3_gram26_right := by decide +kernel

private def box12117_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram26_left.bind (run row12117Orientation.signs 6 0x31202197917474b992b5b495))).map Grid.toRows)
private def box12117_3_gram27_run0 : Option (Grid 12) := box12117_3_gram27_run0Rows.map Grid.ofRows
private theorem box12117_3_gram27_run0_eq : (box12117_3_gram26_left.bind (run row12117Orientation.signs 6 0x31202197917474b992b5b495)) = box12117_3_gram27_run0 := by decide +kernel

private theorem box12117_3_gram27_run : box12117_3_gram26_left.bind (run row12117Orientation.signs 6 0x31202197917474b992b5b495) = box12117_3_gram27_run0 :=
  box12117_3_gram27_run0_eq

def box12117_3_gram27 : Tree 12 := .close 6 0x31202197917474b992b5b495
private theorem box12117_3_gram27_checked : box12117_3_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram27_run (by decide +kernel)

private def box12117_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram26_right.bind (run row12117Orientation.signs 23 0x71b661a4b194a194619491749172b132927121306120321021b7a197b1a491a460a8a1978695a7b965b9a796a9b5))).map Grid.toRows)
private def box12117_3_gram28_run0 : Option (Grid 12) := box12117_3_gram28_run0Rows.map Grid.ofRows
private theorem box12117_3_gram28_run0_eq : (box12117_3_gram26_right.bind (run row12117Orientation.signs 23 0x71b661a4b194a194619491749172b132927121306120321021b7a197b1a491a460a8a1978695a7b965b9a796a9b5)) = box12117_3_gram28_run0 := by decide +kernel

private theorem box12117_3_gram28_run : box12117_3_gram26_right.bind (run row12117Orientation.signs 23 0x71b661a4b194a194619491749172b132927121306120321021b7a197b1a491a460a8a1978695a7b965b9a796a9b5) = box12117_3_gram28_run0 :=
  box12117_3_gram28_run0_eq

def box12117_3_gram28 : Tree 12 := .close 23 0x71b661a4b194a194619491749172b132927121306120321021b7a197b1a491a460a8a1978695a7b965b9a796a9b5
private theorem box12117_3_gram28_checked : box12117_3_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box12117_3_gram28_run (by decide +kernel)

def box12117_3_gram26 : Tree 12 := .split 9 0x729672b5a96475b974b964b9a8b592b5b495 5 9 (-99269610860844) box12117_3_gram27 box12117_3_gram28
private theorem box12117_3_gram26_checked : box12117_3_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box12117_3_gram26_run box12117_3_gram26_left_eq box12117_3_gram26_right_eq box12117_3_gram27_checked box12117_3_gram28_checked

private def box12117_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram25_right.bind (run row12117Orientation.signs 6 0x75b9759665b9a2b8a8b582b5))).map Grid.toRows)
private def box12117_3_gram29_run0 : Option (Grid 12) := box12117_3_gram29_run0Rows.map Grid.ofRows
private theorem box12117_3_gram29_run0_eq : (box12117_3_gram25_right.bind (run row12117Orientation.signs 6 0x75b9759665b9a2b8a8b582b5)) = box12117_3_gram29_run0 := by decide +kernel

private theorem box12117_3_gram29_run : box12117_3_gram25_right.bind (run row12117Orientation.signs 6 0x75b9759665b9a2b8a8b582b5) = box12117_3_gram29_run0 :=
  box12117_3_gram29_run0_eq

private def box12117_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram29_run0 0 0 5 11 (-75714940659644) false).map Grid.toRows)
private def box12117_3_gram29_left : Option (Grid 12) := box12117_3_gram29_leftRows.map Grid.ofRows
private theorem box12117_3_gram29_left_eq : splitChild? row12117Orientation.signs box12117_3_gram29_run0 0 0 5 11 (-75714940659644) false = box12117_3_gram29_left := by decide +kernel

private def box12117_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram29_run0 0 0 5 11 (-75714940659644) true).map Grid.toRows)
private def box12117_3_gram29_right : Option (Grid 12) := box12117_3_gram29_rightRows.map Grid.ofRows
private theorem box12117_3_gram29_right_eq : splitChild? row12117Orientation.signs box12117_3_gram29_run0 0 0 5 11 (-75714940659644) true = box12117_3_gram29_right := by decide +kernel

private def box12117_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram29_left.bind (run row12117Orientation.signs 22 0x916491546154615265425142425151b851b7519742b542a5b1a491a451a454ba75b9a197a9b5a7b5a2b5b495))).map Grid.toRows)
private def box12117_3_gram30_run0 : Option (Grid 12) := box12117_3_gram30_run0Rows.map Grid.ofRows
private theorem box12117_3_gram30_run0_eq : (box12117_3_gram29_left.bind (run row12117Orientation.signs 22 0x916491546154615265425142425151b851b7519742b542a5b1a491a451a454ba75b9a197a9b5a7b5a2b5b495)) = box12117_3_gram30_run0 := by decide +kernel

private theorem box12117_3_gram30_run : box12117_3_gram29_left.bind (run row12117Orientation.signs 22 0x916491546154615265425142425151b851b7519742b542a5b1a491a451a454ba75b9a197a9b5a7b5a2b5b495) = box12117_3_gram30_run0 :=
  box12117_3_gram30_run0_eq

def box12117_3_gram30 : Tree 12 := .close 22 0x916491546154615265425142425151b851b7519742b542a5b1a491a451a454ba75b9a197a9b5a7b5a2b5b495
private theorem box12117_3_gram30_checked : box12117_3_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram30_run (by decide +kernel)

private def box12117_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram29_right.bind (run row12117Orientation.signs 24 0xb152514242512130321051b8b1a8a19751972197927672b542b542a59265b1a491a451a475b965b9a197a9b5a7b5a2b5))).map Grid.toRows)
private def box12117_3_gram31_run0 : Option (Grid 12) := box12117_3_gram31_run0Rows.map Grid.ofRows
private theorem box12117_3_gram31_run0_eq : (box12117_3_gram29_right.bind (run row12117Orientation.signs 24 0xb152514242512130321051b8b1a8a19751972197927672b542b542a59265b1a491a451a475b965b9a197a9b5a7b5a2b5)) = box12117_3_gram31_run0 := by decide +kernel

private theorem box12117_3_gram31_run : box12117_3_gram29_right.bind (run row12117Orientation.signs 24 0xb152514242512130321051b8b1a8a19751972197927672b542b542a59265b1a491a451a475b965b9a197a9b5a7b5a2b5) = box12117_3_gram31_run0 :=
  box12117_3_gram31_run0_eq

def box12117_3_gram31 : Tree 12 := .close 24 0xb152514242512130321051b8b1a8a19751972197927672b542b542a59265b1a491a451a475b965b9a197a9b5a7b5a2b5
private theorem box12117_3_gram31_checked : box12117_3_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box12117_3_gram31_run (by decide +kernel)

def box12117_3_gram29 : Tree 12 := .split 6 0x75b9759665b9a2b8a8b582b5 5 11 (-75714940659644) box12117_3_gram30 box12117_3_gram31
private theorem box12117_3_gram29_checked : box12117_3_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box12117_3_gram29_run box12117_3_gram29_left_eq box12117_3_gram29_right_eq box12117_3_gram30_checked box12117_3_gram31_checked

def box12117_3_gram25 : Tree 12 := .split 2 0x54bab495 5 11 (-87492275760244) box12117_3_gram26 box12117_3_gram29
private theorem box12117_3_gram25_checked : box12117_3_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box12117_3_gram25_run box12117_3_gram25_left_eq box12117_3_gram25_right_eq box12117_3_gram26_checked box12117_3_gram29_checked

private def box12117_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram24_right.bind (run row12117Orientation.signs 2 0x759665b9))).map Grid.toRows)
private def box12117_3_gram32_run0 : Option (Grid 12) := box12117_3_gram32_run0Rows.map Grid.ofRows
private theorem box12117_3_gram32_run0_eq : (box12117_3_gram24_right.bind (run row12117Orientation.signs 2 0x759665b9)) = box12117_3_gram32_run0 := by decide +kernel

private theorem box12117_3_gram32_run : box12117_3_gram24_right.bind (run row12117Orientation.signs 2 0x759665b9) = box12117_3_gram32_run0 :=
  box12117_3_gram32_run0_eq

private def box12117_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram32_run0 0 0 5 11 (-87492275760244) false).map Grid.toRows)
private def box12117_3_gram32_left : Option (Grid 12) := box12117_3_gram32_leftRows.map Grid.ofRows
private theorem box12117_3_gram32_left_eq : splitChild? row12117Orientation.signs box12117_3_gram32_run0 0 0 5 11 (-87492275760244) false = box12117_3_gram32_left := by decide +kernel

private def box12117_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram32_run0 0 0 5 11 (-87492275760244) true).map Grid.toRows)
private def box12117_3_gram32_right : Option (Grid 12) := box12117_3_gram32_rightRows.map Grid.ofRows
private theorem box12117_3_gram32_right_eq : splitChild? row12117Orientation.signs box12117_3_gram32_run0 0 0 5 11 (-87492275760244) true = box12117_3_gram32_right := by decide +kernel

private def box12117_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram32_left.bind (run row12117Orientation.signs 4 0x54ba75b9a8b5b495))).map Grid.toRows)
private def box12117_3_gram33_run0 : Option (Grid 12) := box12117_3_gram33_run0Rows.map Grid.ofRows
private theorem box12117_3_gram33_run0_eq : (box12117_3_gram32_left.bind (run row12117Orientation.signs 4 0x54ba75b9a8b5b495)) = box12117_3_gram33_run0 := by decide +kernel

private theorem box12117_3_gram33_run : box12117_3_gram32_left.bind (run row12117Orientation.signs 4 0x54ba75b9a8b5b495) = box12117_3_gram33_run0 :=
  box12117_3_gram33_run0_eq

private def box12117_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram33_run0 0 0 5 9 (-75714940659644) false).map Grid.toRows)
private def box12117_3_gram33_left : Option (Grid 12) := box12117_3_gram33_leftRows.map Grid.ofRows
private theorem box12117_3_gram33_left_eq : splitChild? row12117Orientation.signs box12117_3_gram33_run0 0 0 5 9 (-75714940659644) false = box12117_3_gram33_left := by decide +kernel

private def box12117_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram33_run0 0 0 5 9 (-75714940659644) true).map Grid.toRows)
private def box12117_3_gram33_right : Option (Grid 12) := box12117_3_gram33_rightRows.map Grid.ofRows
private theorem box12117_3_gram33_right_eq : splitChild? row12117Orientation.signs box12117_3_gram33_run0 0 0 5 9 (-75714940659644) true = box12117_3_gram33_right := by decide +kernel

private def box12117_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram33_left.bind (run row12117Orientation.signs 22 0x51ba5198b197a1975197b176917661a46194a1976197b1a491a4a197a187a7b5879587b375b9a7b8a9b58795))).map Grid.toRows)
private def box12117_3_gram34_run0 : Option (Grid 12) := box12117_3_gram34_run0Rows.map Grid.ofRows
private theorem box12117_3_gram34_run0_eq : (box12117_3_gram33_left.bind (run row12117Orientation.signs 22 0x51ba5198b197a1975197b176917661a46194a1976197b1a491a4a197a187a7b5879587b375b9a7b8a9b58795)) = box12117_3_gram34_run0 := by decide +kernel

private theorem box12117_3_gram34_run : box12117_3_gram33_left.bind (run row12117Orientation.signs 22 0x51ba5198b197a1975197b176917661a46194a1976197b1a491a4a197a187a7b5879587b375b9a7b8a9b58795) = box12117_3_gram34_run0 :=
  box12117_3_gram34_run0_eq

def box12117_3_gram34 : Tree 12 := .close 22 0x51ba5198b197a1975197b176917661a46194a1976197b1a491a4a197a187a7b5879587b375b9a7b8a9b58795
private theorem box12117_3_gram34_checked : box12117_3_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram34_run (by decide +kernel)

private def box12117_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram33_right.bind (run row12117Orientation.signs 32 0x6052604242515041403121304310321051985197219772a542a591a4a96460548173403164b9a197a1877296a7b5a2b5926587b3437175b965b974b9a2b8a9b5a8b582b5b895b495))).map Grid.toRows)
private def box12117_3_gram35_run0 : Option (Grid 12) := box12117_3_gram35_run0Rows.map Grid.ofRows
private theorem box12117_3_gram35_run0_eq : (box12117_3_gram33_right.bind (run row12117Orientation.signs 32 0x6052604242515041403121304310321051985197219772a542a591a4a96460548173403164b9a197a1877296a7b5a2b5926587b3437175b965b974b9a2b8a9b5a8b582b5b895b495)) = box12117_3_gram35_run0 := by decide +kernel

private def box12117_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram35_run0.bind (run row12117Orientation.signs 4 0x6052604242515041))).map Grid.toRows)
private def box12117_3_gram35_run32 : Option (Grid 12) := box12117_3_gram35_run32Rows.map Grid.ofRows
private theorem box12117_3_gram35_run32_eq : (box12117_3_gram35_run0.bind (run row12117Orientation.signs 4 0x6052604242515041)) = box12117_3_gram35_run32 := by decide +kernel

private theorem box12117_3_gram35_run : box12117_3_gram33_right.bind (run row12117Orientation.signs 36 0x6052604242515041403121304310321051985197219772a542a591a4a96460548173403164b9a197a1877296a7b5a2b5926587b3437175b965b974b9a2b8a9b5a8b582b5b895b495) = box12117_3_gram35_run32 :=
  run_from_eq row12117Orientation.signs 32 4 0x6052604242515041403121304310321051985197219772a542a591a4a96460548173403164b9a197a1877296a7b5a2b5926587b3437175b965b974b9a2b8a9b5a8b582b5b895b495 box12117_3_gram35_run0_eq (box12117_3_gram35_run32_eq)

def box12117_3_gram35 : Tree 12 := .close 36 0x6052604242515041403121304310321051985197219772a542a591a4a96460548173403164b9a197a1877296a7b5a2b5926587b3437175b965b974b9a2b8a9b5a8b582b5b895b495
private theorem box12117_3_gram35_checked : box12117_3_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box12117_3_gram35_run (by decide +kernel)

def box12117_3_gram33 : Tree 12 := .split 4 0x54ba75b9a8b5b495 5 9 (-75714940659644) box12117_3_gram34 box12117_3_gram35
private theorem box12117_3_gram33_checked : box12117_3_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box12117_3_gram33_run box12117_3_gram33_left_eq box12117_3_gram33_right_eq box12117_3_gram34_checked box12117_3_gram35_checked

private def box12117_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram32_right.bind (run row12117Orientation.signs 7 0x9276a7b572b57295926575b965b9))).map Grid.toRows)
private def box12117_3_gram36_run0 : Option (Grid 12) := box12117_3_gram36_run0Rows.map Grid.ofRows
private theorem box12117_3_gram36_run0_eq : (box12117_3_gram32_right.bind (run row12117Orientation.signs 7 0x9276a7b572b57295926575b965b9)) = box12117_3_gram36_run0 := by decide +kernel

private theorem box12117_3_gram36_run : box12117_3_gram32_right.bind (run row12117Orientation.signs 7 0x9276a7b572b57295926575b965b9) = box12117_3_gram36_run0 :=
  box12117_3_gram36_run0_eq

private def box12117_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram36_run0 0 0 5 9 (-75714940659644) false).map Grid.toRows)
private def box12117_3_gram36_left : Option (Grid 12) := box12117_3_gram36_leftRows.map Grid.ofRows
private theorem box12117_3_gram36_left_eq : splitChild? row12117Orientation.signs box12117_3_gram36_run0 0 0 5 9 (-75714940659644) false = box12117_3_gram36_left := by decide +kernel

private def box12117_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram36_run0 0 0 5 9 (-75714940659644) true).map Grid.toRows)
private def box12117_3_gram36_right : Option (Grid 12) := box12117_3_gram36_rightRows.map Grid.ofRows
private theorem box12117_3_gram36_right_eq : splitChild? row12117Orientation.signs box12117_3_gram36_run0 0 0 5 9 (-75714940659644) true = box12117_3_gram36_right := by decide +kernel

private def box12117_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram36_left.bind (run row12117Orientation.signs 17 0x9721723021303210219792767295917591a4517375b953b8a197a187a9b5a8b5b895))).map Grid.toRows)
private def box12117_3_gram37_run0 : Option (Grid 12) := box12117_3_gram37_run0Rows.map Grid.ofRows
private theorem box12117_3_gram37_run0_eq : (box12117_3_gram36_left.bind (run row12117Orientation.signs 17 0x9721723021303210219792767295917591a4517375b953b8a197a187a9b5a8b5b895)) = box12117_3_gram37_run0 := by decide +kernel

private theorem box12117_3_gram37_run : box12117_3_gram36_left.bind (run row12117Orientation.signs 17 0x9721723021303210219792767295917591a4517375b953b8a197a187a9b5a8b5b895) = box12117_3_gram37_run0 :=
  box12117_3_gram37_run0_eq

def box12117_3_gram37 : Tree 12 := .close 17 0x9721723021303210219792767295917591a4517375b953b8a197a187a9b5a8b5b895
private theorem box12117_3_gram37_checked : box12117_3_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram37_run (by decide +kernel)

private def box12117_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram36_right.bind (run row12117Orientation.signs 19 0xa16461323210a19761972197a187a9769276a7b5879572959175517375b953b8a9b5a8b592b5))).map Grid.toRows)
private def box12117_3_gram38_run0 : Option (Grid 12) := box12117_3_gram38_run0Rows.map Grid.ofRows
private theorem box12117_3_gram38_run0_eq : (box12117_3_gram36_right.bind (run row12117Orientation.signs 19 0xa16461323210a19761972197a187a9769276a7b5879572959175517375b953b8a9b5a8b592b5)) = box12117_3_gram38_run0 := by decide +kernel

private theorem box12117_3_gram38_run : box12117_3_gram36_right.bind (run row12117Orientation.signs 19 0xa16461323210a19761972197a187a9769276a7b5879572959175517375b953b8a9b5a8b592b5) = box12117_3_gram38_run0 :=
  box12117_3_gram38_run0_eq

def box12117_3_gram38 : Tree 12 := .close 19 0xa16461323210a19761972197a187a9769276a7b5879572959175517375b953b8a9b5a8b592b5
private theorem box12117_3_gram38_checked : box12117_3_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box12117_3_gram38_run (by decide +kernel)

def box12117_3_gram36 : Tree 12 := .split 7 0x9276a7b572b57295926575b965b9 5 9 (-75714940659644) box12117_3_gram37 box12117_3_gram38
private theorem box12117_3_gram36_checked : box12117_3_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box12117_3_gram36_run box12117_3_gram36_left_eq box12117_3_gram36_right_eq box12117_3_gram37_checked box12117_3_gram38_checked

def box12117_3_gram32 : Tree 12 := .split 2 0x759665b9 5 11 (-87492275760244) box12117_3_gram33 box12117_3_gram36
private theorem box12117_3_gram32_checked : box12117_3_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box12117_3_gram32_run box12117_3_gram32_left_eq box12117_3_gram32_right_eq box12117_3_gram33_checked box12117_3_gram36_checked

def box12117_3_gram24 : Tree 12 := .split 0 0x0 5 9 (-87492275760244) box12117_3_gram25 box12117_3_gram32
private theorem box12117_3_gram24_checked : box12117_3_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box12117_3_gram24_run box12117_3_gram24_left_eq box12117_3_gram24_right_eq box12117_3_gram25_checked box12117_3_gram32_checked

private def box12117_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram23_right.bind (run row12117Orientation.signs 4 0x7596928565b982b5))).map Grid.toRows)
private def box12117_3_gram39_run0 : Option (Grid 12) := box12117_3_gram39_run0Rows.map Grid.ofRows
private theorem box12117_3_gram39_run0_eq : (box12117_3_gram23_right.bind (run row12117Orientation.signs 4 0x7596928565b982b5)) = box12117_3_gram39_run0 := by decide +kernel

private theorem box12117_3_gram39_run : box12117_3_gram23_right.bind (run row12117Orientation.signs 4 0x7596928565b982b5) = box12117_3_gram39_run0 :=
  box12117_3_gram39_run0_eq

private def box12117_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram39_run0 0 0 5 9 (-87492275760244) false).map Grid.toRows)
private def box12117_3_gram39_left : Option (Grid 12) := box12117_3_gram39_leftRows.map Grid.ofRows
private theorem box12117_3_gram39_left_eq : splitChild? row12117Orientation.signs box12117_3_gram39_run0 0 0 5 9 (-87492275760244) false = box12117_3_gram39_left := by decide +kernel

private def box12117_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram39_run0 0 0 5 9 (-87492275760244) true).map Grid.toRows)
private def box12117_3_gram39_right : Option (Grid 12) := box12117_3_gram39_rightRows.map Grid.ofRows
private theorem box12117_3_gram39_right_eq : splitChild? row12117Orientation.signs box12117_3_gram39_run0 0 0 5 9 (-87492275760244) true = box12117_3_gram39_right := by decide +kernel

private def box12117_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram39_left.bind (run row12117Orientation.signs 8 0x7295429692b5927672959276729575b9))).map Grid.toRows)
private def box12117_3_gram40_run0 : Option (Grid 12) := box12117_3_gram40_run0Rows.map Grid.ofRows
private theorem box12117_3_gram40_run0_eq : (box12117_3_gram39_left.bind (run row12117Orientation.signs 8 0x7295429692b5927672959276729575b9)) = box12117_3_gram40_run0 := by decide +kernel

private theorem box12117_3_gram40_run : box12117_3_gram39_left.bind (run row12117Orientation.signs 8 0x7295429692b5927672959276729575b9) = box12117_3_gram40_run0 :=
  box12117_3_gram40_run0_eq

private def box12117_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram40_run0 0 0 5 11 (-40382935357843) false).map Grid.toRows)
private def box12117_3_gram40_left : Option (Grid 12) := box12117_3_gram40_leftRows.map Grid.ofRows
private theorem box12117_3_gram40_left_eq : splitChild? row12117Orientation.signs box12117_3_gram40_run0 0 0 5 11 (-40382935357843) false = box12117_3_gram40_left := by decide +kernel

private def box12117_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram40_run0 0 0 5 11 (-40382935357843) true).map Grid.toRows)
private def box12117_3_gram40_right : Option (Grid 12) := box12117_3_gram40_rightRows.map Grid.ofRows
private theorem box12117_3_gram40_right_eq : splitChild? row12117Orientation.signs box12117_3_gram40_run0 0 0 5 11 (-40382935357843) true = box12117_3_gram40_right := by decide +kernel

private def box12117_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram40_left.bind (run row12117Orientation.signs 19 0x514242714251723154212130321051985197219791a45497a197a7b575b974b942b9a9b5b495))).map Grid.toRows)
private def box12117_3_gram41_run0 : Option (Grid 12) := box12117_3_gram41_run0Rows.map Grid.ofRows
private theorem box12117_3_gram41_run0_eq : (box12117_3_gram40_left.bind (run row12117Orientation.signs 19 0x514242714251723154212130321051985197219791a45497a197a7b575b974b942b9a9b5b495)) = box12117_3_gram41_run0 := by decide +kernel

private theorem box12117_3_gram41_run : box12117_3_gram40_left.bind (run row12117Orientation.signs 19 0x514242714251723154212130321051985197219791a45497a197a7b575b974b942b9a9b5b495) = box12117_3_gram41_run0 :=
  box12117_3_gram41_run0_eq

def box12117_3_gram41 : Tree 12 := .close 19 0x514242714251723154212130321051985197219791a45497a197a7b575b974b942b9a9b5b495
private theorem box12117_3_gram41_checked : box12117_3_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram41_run (by decide +kernel)

private def box12117_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram40_right.bind (run row12117Orientation.signs 23 0x70b37093b0839083b073b3929382906260527032603292718231723121308120321065b92197729692b582b5b895))).map Grid.toRows)
private def box12117_3_gram42_run0 : Option (Grid 12) := box12117_3_gram42_run0Rows.map Grid.ofRows
private theorem box12117_3_gram42_run0_eq : (box12117_3_gram40_right.bind (run row12117Orientation.signs 23 0x70b37093b0839083b073b3929382906260527032603292718231723121308120321065b92197729692b582b5b895)) = box12117_3_gram42_run0 := by decide +kernel

private theorem box12117_3_gram42_run : box12117_3_gram40_right.bind (run row12117Orientation.signs 23 0x70b37093b0839083b073b3929382906260527032603292718231723121308120321065b92197729692b582b5b895) = box12117_3_gram42_run0 :=
  box12117_3_gram42_run0_eq

def box12117_3_gram42 : Tree 12 := .close 23 0x70b37093b0839083b073b3929382906260527032603292718231723121308120321065b92197729692b582b5b895
private theorem box12117_3_gram42_checked : box12117_3_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box12117_3_gram42_run (by decide +kernel)

def box12117_3_gram40 : Tree 12 := .split 8 0x7295429692b5927672959276729575b9 5 11 (-40382935357843) box12117_3_gram41 box12117_3_gram42
private theorem box12117_3_gram40_checked : box12117_3_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box12117_3_gram40_run box12117_3_gram40_left_eq box12117_3_gram40_right_eq box12117_3_gram41_checked box12117_3_gram42_checked

private def box12117_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram39_right.bind (run row12117Orientation.signs 32 0x41324391437142717451935142517231321042b9549751972197b27692767295719593859175517353b27592b38221305120321075b921977296429692b582959285))).map Grid.toRows)
private def box12117_3_gram43_run0 : Option (Grid 12) := box12117_3_gram43_run0Rows.map Grid.ofRows
private theorem box12117_3_gram43_run0_eq : (box12117_3_gram39_right.bind (run row12117Orientation.signs 32 0x41324391437142717451935142517231321042b9549751972197b27692767295719593859175517353b27592b38221305120321075b921977296429692b582959285)) = box12117_3_gram43_run0 := by decide +kernel

private def box12117_3_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram43_run0.bind (run row12117Orientation.signs 1 0x4132))).map Grid.toRows)
private def box12117_3_gram43_run32 : Option (Grid 12) := box12117_3_gram43_run32Rows.map Grid.ofRows
private theorem box12117_3_gram43_run32_eq : (box12117_3_gram43_run0.bind (run row12117Orientation.signs 1 0x4132)) = box12117_3_gram43_run32 := by decide +kernel

private theorem box12117_3_gram43_run : box12117_3_gram39_right.bind (run row12117Orientation.signs 33 0x41324391437142717451935142517231321042b9549751972197b27692767295719593859175517353b27592b38221305120321075b921977296429692b582959285) = box12117_3_gram43_run32 :=
  run_from_eq row12117Orientation.signs 32 1 0x41324391437142717451935142517231321042b9549751972197b27692767295719593859175517353b27592b38221305120321075b921977296429692b582959285 box12117_3_gram43_run0_eq (box12117_3_gram43_run32_eq)

def box12117_3_gram43 : Tree 12 := .close 33 0x41324391437142717451935142517231321042b9549751972197b27692767295719593859175517353b27592b38221305120321075b921977296429692b582959285
private theorem box12117_3_gram43_checked : box12117_3_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box12117_3_gram43_run (by decide +kernel)

def box12117_3_gram39 : Tree 12 := .split 4 0x7596928565b982b5 5 9 (-87492275760244) box12117_3_gram40 box12117_3_gram43
private theorem box12117_3_gram39_checked : box12117_3_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box12117_3_gram39_run box12117_3_gram39_left_eq box12117_3_gram39_right_eq box12117_3_gram40_checked box12117_3_gram43_checked

def box12117_3_gram23 : Tree 12 := .split 1 0xb495 5 11 (-63937605559043) box12117_3_gram24 box12117_3_gram39
private theorem box12117_3_gram23_checked : box12117_3_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box12117_3_gram23_run box12117_3_gram23_left_eq box12117_3_gram23_right_eq box12117_3_gram24_checked box12117_3_gram39_checked

private def box12117_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram22_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_3_gram44_run0 : Option (Grid 12) := box12117_3_gram44_run0Rows.map Grid.ofRows
private theorem box12117_3_gram44_run0_eq : (box12117_3_gram22_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_3_gram44_run0 := by decide +kernel

private theorem box12117_3_gram44_run : box12117_3_gram22_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_3_gram44_run0 :=
  box12117_3_gram44_run0_eq

private def box12117_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram44_run0 0 0 5 11 (-63937605559043) false).map Grid.toRows)
private def box12117_3_gram44_left : Option (Grid 12) := box12117_3_gram44_leftRows.map Grid.ofRows
private theorem box12117_3_gram44_left_eq : splitChild? row12117Orientation.signs box12117_3_gram44_run0 0 0 5 11 (-63937605559043) false = box12117_3_gram44_left := by decide +kernel

private def box12117_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram44_run0 0 0 5 11 (-63937605559043) true).map Grid.toRows)
private def box12117_3_gram44_right : Option (Grid 12) := box12117_3_gram44_rightRows.map Grid.ofRows
private theorem box12117_3_gram44_right_eq : splitChild? row12117Orientation.signs box12117_3_gram44_run0 0 0 5 11 (-63937605559043) true = box12117_3_gram44_right := by decide +kernel

private def box12117_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram44_left.bind (run row12117Orientation.signs 2 0x53b8a8b5))).map Grid.toRows)
private def box12117_3_gram45_run0 : Option (Grid 12) := box12117_3_gram45_run0Rows.map Grid.ofRows
private theorem box12117_3_gram45_run0_eq : (box12117_3_gram44_left.bind (run row12117Orientation.signs 2 0x53b8a8b5)) = box12117_3_gram45_run0 := by decide +kernel

private theorem box12117_3_gram45_run : box12117_3_gram44_left.bind (run row12117Orientation.signs 2 0x53b8a8b5) = box12117_3_gram45_run0 :=
  box12117_3_gram45_run0_eq

private def box12117_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram45_run0 0 0 5 9 (-40382935357843) false).map Grid.toRows)
private def box12117_3_gram45_left : Option (Grid 12) := box12117_3_gram45_leftRows.map Grid.ofRows
private theorem box12117_3_gram45_left_eq : splitChild? row12117Orientation.signs box12117_3_gram45_run0 0 0 5 9 (-40382935357843) false = box12117_3_gram45_left := by decide +kernel

private def box12117_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram45_run0 0 0 5 9 (-40382935357843) true).map Grid.toRows)
private def box12117_3_gram45_right : Option (Grid 12) := box12117_3_gram45_rightRows.map Grid.ofRows
private theorem box12117_3_gram45_right_eq : splitChild? row12117Orientation.signs box12117_3_gram45_run0 0 0 5 9 (-40382935357843) true = box12117_3_gram45_right := by decide +kernel

private theorem box12117_3_gram46_run : box12117_3_gram45_left.bind (run row12117Orientation.signs 0 0x0) = box12117_3_gram45_left :=
  run_from_zero row12117Orientation.signs 0 box12117_3_gram45_left

private def box12117_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram45_left 0 0 5 11 (-87492275760244) false).map Grid.toRows)
private def box12117_3_gram46_left : Option (Grid 12) := box12117_3_gram46_leftRows.map Grid.ofRows
private theorem box12117_3_gram46_left_eq : splitChild? row12117Orientation.signs box12117_3_gram45_left 0 0 5 11 (-87492275760244) false = box12117_3_gram46_left := by decide +kernel

private def box12117_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_3_gram45_left 0 0 5 11 (-87492275760244) true).map Grid.toRows)
private def box12117_3_gram46_right : Option (Grid 12) := box12117_3_gram46_rightRows.map Grid.ofRows
private theorem box12117_3_gram46_right_eq : splitChild? row12117Orientation.signs box12117_3_gram45_left 0 0 5 11 (-87492275760244) true = box12117_3_gram46_right := by decide +kernel

private def box12117_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram46_left.bind (run row12117Orientation.signs 19 0x70437431403143104065705450626054506260544031431040314371749554ba75b965b9b495))).map Grid.toRows)
private def box12117_3_gram47_run0 : Option (Grid 12) := box12117_3_gram47_run0Rows.map Grid.ofRows
private theorem box12117_3_gram47_run0_eq : (box12117_3_gram46_left.bind (run row12117Orientation.signs 19 0x70437431403143104065705450626054506260544031431040314371749554ba75b965b9b495)) = box12117_3_gram47_run0 := by decide +kernel

private theorem box12117_3_gram47_run : box12117_3_gram46_left.bind (run row12117Orientation.signs 19 0x70437431403143104065705450626054506260544031431040314371749554ba75b965b9b495) = box12117_3_gram47_run0 :=
  box12117_3_gram47_run0_eq

def box12117_3_gram47 : Tree 12 := .close 19 0x70437431403143104065705450626054506260544031431040314371749554ba75b965b9b495
private theorem box12117_3_gram47_checked : box12117_3_gram47.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram46_left = true :=
  Tree.checkToFrom_close_eq box12117_3_gram47_run (by decide +kernel)

private def box12117_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram46_right.bind (run row12117Orientation.signs 17 0x917591a451a45173536232102197a187a9769276a7b587957295926575b965b9a8b5))).map Grid.toRows)
private def box12117_3_gram48_run0 : Option (Grid 12) := box12117_3_gram48_run0Rows.map Grid.ofRows
private theorem box12117_3_gram48_run0_eq : (box12117_3_gram46_right.bind (run row12117Orientation.signs 17 0x917591a451a45173536232102197a187a9769276a7b587957295926575b965b9a8b5)) = box12117_3_gram48_run0 := by decide +kernel

private theorem box12117_3_gram48_run : box12117_3_gram46_right.bind (run row12117Orientation.signs 17 0x917591a451a45173536232102197a187a9769276a7b587957295926575b965b9a8b5) = box12117_3_gram48_run0 :=
  box12117_3_gram48_run0_eq

def box12117_3_gram48 : Tree 12 := .close 17 0x917591a451a45173536232102197a187a9769276a7b587957295926575b965b9a8b5
private theorem box12117_3_gram48_checked : box12117_3_gram48.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram46_right = true :=
  Tree.checkToFrom_close_eq box12117_3_gram48_run (by decide +kernel)

def box12117_3_gram46 : Tree 12 := .split 0 0x0 5 11 (-87492275760244) box12117_3_gram47 box12117_3_gram48
private theorem box12117_3_gram46_checked : box12117_3_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram45_left = true :=
  Tree.checkToFrom_split_eq box12117_3_gram46_run box12117_3_gram46_left_eq box12117_3_gram46_right_eq box12117_3_gram47_checked box12117_3_gram48_checked

private def box12117_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram45_right.bind (run row12117Orientation.signs 10 0x91a4a971a187a194a7b587959175517375b97598))).map Grid.toRows)
private def box12117_3_gram49_run0 : Option (Grid 12) := box12117_3_gram49_run0Rows.map Grid.ofRows
private theorem box12117_3_gram49_run0_eq : (box12117_3_gram45_right.bind (run row12117Orientation.signs 10 0x91a4a971a187a194a7b587959175517375b97598)) = box12117_3_gram49_run0 := by decide +kernel

private theorem box12117_3_gram49_run : box12117_3_gram45_right.bind (run row12117Orientation.signs 10 0x91a4a971a187a194a7b587959175517375b97598) = box12117_3_gram49_run0 :=
  box12117_3_gram49_run0_eq

def box12117_3_gram49 : Tree 12 := .close 10 0x91a4a971a187a194a7b587959175517375b97598
private theorem box12117_3_gram49_checked : box12117_3_gram49.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box12117_3_gram49_run (by decide +kernel)

def box12117_3_gram45 : Tree 12 := .split 2 0x53b8a8b5 5 9 (-40382935357843) box12117_3_gram46 box12117_3_gram49
private theorem box12117_3_gram45_checked : box12117_3_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram44_left = true :=
  Tree.checkToFrom_split_eq box12117_3_gram45_run box12117_3_gram45_left_eq box12117_3_gram45_right_eq box12117_3_gram46_checked box12117_3_gram49_checked

private def box12117_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_3_gram44_right.bind (run row12117Orientation.signs 6 0x31202197729692b5928582b5))).map Grid.toRows)
private def box12117_3_gram50_run0 : Option (Grid 12) := box12117_3_gram50_run0Rows.map Grid.ofRows
private theorem box12117_3_gram50_run0_eq : (box12117_3_gram44_right.bind (run row12117Orientation.signs 6 0x31202197729692b5928582b5)) = box12117_3_gram50_run0 := by decide +kernel

private theorem box12117_3_gram50_run : box12117_3_gram44_right.bind (run row12117Orientation.signs 6 0x31202197729692b5928582b5) = box12117_3_gram50_run0 :=
  box12117_3_gram50_run0_eq

def box12117_3_gram50 : Tree 12 := .close 6 0x31202197729692b5928582b5
private theorem box12117_3_gram50_checked : box12117_3_gram50.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box12117_3_gram50_run (by decide +kernel)

def box12117_3_gram44 : Tree 12 := .split 1 0x7596 5 11 (-63937605559043) box12117_3_gram45 box12117_3_gram50
private theorem box12117_3_gram44_checked : box12117_3_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box12117_3_gram44_run box12117_3_gram44_left_eq box12117_3_gram44_right_eq box12117_3_gram45_checked box12117_3_gram50_checked

def box12117_3_gram22 : Tree 12 := .split 0 0x0 5 9 (-63937605559043) box12117_3_gram23 box12117_3_gram44
private theorem box12117_3_gram22_checked : box12117_3_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box12117_3_gram22_run box12117_3_gram22_left_eq box12117_3_gram22_right_eq box12117_3_gram23_checked box12117_3_gram44_checked

def box12117_3_gram8 : Tree 12 := .split 0 0x0 5 11 (-111046945961444) box12117_3_gram9 box12117_3_gram22
private theorem box12117_3_gram8_checked : box12117_3_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_3_gram8_run box12117_3_gram8_left_eq box12117_3_gram8_right_eq box12117_3_gram9_checked box12117_3_gram22_checked

def box12117_3_gram0 : Tree 12 := .split 14 0x213032102130321081732130321063b7b38774a67496a96487b35120 5 9 (-111046945961444) box12117_3_gram1 box12117_3_gram8
private theorem box12117_3_gram0_checked : box12117_3_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_3_start = true :=
  Tree.checkToFrom_split_eq box12117_3_gram0_run box12117_3_gram0_left_eq box12117_3_gram0_right_eq box12117_3_gram1_checked box12117_3_gram8_checked

def box12117_3 : CoherenceTree 12 := .box box12117_3_gram0

theorem box12117_3_checked : box12117_3.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12117_3_gram0)
    box12117_3_start_eq box12117_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
