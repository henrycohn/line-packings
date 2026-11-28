module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27121_12_start : Option (Grid 12) := box27121_12_startRows.map Grid.ofRows
private theorem box27121_12_start_eq : (some (angleStart row27121Pattern row27121Cuts (208221114021707, 208590549928640))) = box27121_12_start := by decide +kernel

private def box27121_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_start.bind (run row27121Orientation.signs 15 0x42b674959275a9b486b4b164a06484a354a350a3b043a043908190418230))).map Grid.toRows)
private def box27121_12_gram0_run0 : Option (Grid 12) := box27121_12_gram0_run0Rows.map Grid.ofRows
private theorem box27121_12_gram0_run0_eq : (box27121_12_start.bind (run row27121Orientation.signs 15 0x42b674959275a9b486b4b164a06484a354a350a3b043a043908190418230)) = box27121_12_gram0_run0 := by decide +kernel

private theorem box27121_12_gram0_run : box27121_12_start.bind (run row27121Orientation.signs 15 0x42b674959275a9b486b4b164a06484a354a350a3b043a043908190418230) = box27121_12_gram0_run0 :=
  box27121_12_gram0_run0_eq

private def box27121_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram0_run0 0 0 0 7 (117589355706549) false).map Grid.toRows)
private def box27121_12_gram0_left : Option (Grid 12) := box27121_12_gram0_leftRows.map Grid.ofRows
private theorem box27121_12_gram0_left_eq : splitChild? row27121Orientation.signs box27121_12_gram0_run0 0 0 0 7 (117589355706549) false = box27121_12_gram0_left := by decide +kernel

private def box27121_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram0_run0 0 0 0 7 (117589355706549) true).map Grid.toRows)
private def box27121_12_gram0_right : Option (Grid 12) := box27121_12_gram0_rightRows.map Grid.ofRows
private theorem box27121_12_gram0_right_eq : splitChild? row27121Orientation.signs box27121_12_gram0_run0 0 0 0 7 (117589355706549) true = box27121_12_gram0_right := by decide +kernel

private def box27121_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram0_left.bind (run row27121Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27121_12_gram1_run0 : Option (Grid 12) := box27121_12_gram1_run0Rows.map Grid.ofRows
private theorem box27121_12_gram1_run0_eq : (box27121_12_gram0_left.bind (run row27121Orientation.signs 1 0xb072)) = box27121_12_gram1_run0 := by decide +kernel

private theorem box27121_12_gram1_run : box27121_12_gram0_left.bind (run row27121Orientation.signs 1 0xb072) = box27121_12_gram1_run0 :=
  box27121_12_gram1_run0_eq

private def box27121_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram1_run0 0 0 4 7 (-129650662833183) false).map Grid.toRows)
private def box27121_12_gram1_left : Option (Grid 12) := box27121_12_gram1_leftRows.map Grid.ofRows
private theorem box27121_12_gram1_left_eq : splitChild? row27121Orientation.signs box27121_12_gram1_run0 0 0 4 7 (-129650662833183) false = box27121_12_gram1_left := by decide +kernel

private def box27121_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram1_run0 0 0 4 7 (-129650662833183) true).map Grid.toRows)
private def box27121_12_gram1_right : Option (Grid 12) := box27121_12_gram1_rightRows.map Grid.ofRows
private theorem box27121_12_gram1_right_eq : splitChild? row27121Orientation.signs box27121_12_gram1_run0 0 0 4 7 (-129650662833183) true = box27121_12_gram1_right := by decide +kernel

private theorem box27121_12_gram2_run : box27121_12_gram1_left.bind (run row27121Orientation.signs 0 0x0) = box27121_12_gram1_left :=
  run_from_zero row27121Orientation.signs 0 box27121_12_gram1_left

private def box27121_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram1_left 0 0 0 7 (72088758595503) false).map Grid.toRows)
private def box27121_12_gram2_left : Option (Grid 12) := box27121_12_gram2_leftRows.map Grid.ofRows
private theorem box27121_12_gram2_left_eq : splitChild? row27121Orientation.signs box27121_12_gram1_left 0 0 0 7 (72088758595503) false = box27121_12_gram2_left := by decide +kernel

private def box27121_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram1_left 0 0 0 7 (72088758595503) true).map Grid.toRows)
private def box27121_12_gram2_right : Option (Grid 12) := box27121_12_gram2_rightRows.map Grid.ofRows
private theorem box27121_12_gram2_right_eq : splitChild? row27121Orientation.signs box27121_12_gram1_left 0 0 0 7 (72088758595503) true = box27121_12_gram2_right := by decide +kernel

private def box27121_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740))).map Grid.toRows)
private def box27121_12_gram3_run0 : Option (Grid 12) := box27121_12_gram3_run0Rows.map Grid.ofRows
private theorem box27121_12_gram3_run0_eq : (box27121_12_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740)) = box27121_12_gram3_run0 := by decide +kernel

private theorem box27121_12_gram3_run : box27121_12_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740) = box27121_12_gram3_run0 :=
  box27121_12_gram3_run0_eq

def box27121_12_gram3 : Tree 12 := .close 5 0x70bab0a7a0b4b072b740
private theorem box27121_12_gram3_checked : box27121_12_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_12_gram3_run (by decide +kernel)

private def box27121_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram2_right.bind (run row27121Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27121_12_gram4_run0 : Option (Grid 12) := box27121_12_gram4_run0Rows.map Grid.ofRows
private theorem box27121_12_gram4_run0_eq : (box27121_12_gram2_right.bind (run row27121Orientation.signs 1 0x9072)) = box27121_12_gram4_run0 := by decide +kernel

private theorem box27121_12_gram4_run : box27121_12_gram2_right.bind (run row27121Orientation.signs 1 0x9072) = box27121_12_gram4_run0 :=
  box27121_12_gram4_run0_eq

private def box27121_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram4_run0 0 0 4 7 (-169120606380912) false).map Grid.toRows)
private def box27121_12_gram4_left : Option (Grid 12) := box27121_12_gram4_leftRows.map Grid.ofRows
private theorem box27121_12_gram4_left_eq : splitChild? row27121Orientation.signs box27121_12_gram4_run0 0 0 4 7 (-169120606380912) false = box27121_12_gram4_left := by decide +kernel

private def box27121_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram4_run0 0 0 4 7 (-169120606380912) true).map Grid.toRows)
private def box27121_12_gram4_right : Option (Grid 12) := box27121_12_gram4_rightRows.map Grid.ofRows
private theorem box27121_12_gram4_right_eq : splitChild? row27121Orientation.signs box27121_12_gram4_run0 0 0 4 7 (-169120606380912) true = box27121_12_gram4_right := by decide +kernel

private theorem box27121_12_gram5_run : box27121_12_gram4_left.bind (run row27121Orientation.signs 0 0x0) = box27121_12_gram4_left :=
  run_from_zero row27121Orientation.signs 0 box27121_12_gram4_left

private def box27121_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram4_left 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box27121_12_gram5_left : Option (Grid 12) := box27121_12_gram5_leftRows.map Grid.ofRows
private theorem box27121_12_gram5_left_eq : splitChild? row27121Orientation.signs box27121_12_gram4_left 0 0 0 7 (94839057151026) false = box27121_12_gram5_left := by decide +kernel

private def box27121_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram4_left 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box27121_12_gram5_right : Option (Grid 12) := box27121_12_gram5_rightRows.map Grid.ofRows
private theorem box27121_12_gram5_right_eq : splitChild? row27121Orientation.signs box27121_12_gram4_left 0 0 0 7 (94839057151026) true = box27121_12_gram5_right := by decide +kernel

private def box27121_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram5_left.bind (run row27121Orientation.signs 8 0x70949074749090755091907550919072))).map Grid.toRows)
private def box27121_12_gram6_run0 : Option (Grid 12) := box27121_12_gram6_run0Rows.map Grid.ofRows
private theorem box27121_12_gram6_run0_eq : (box27121_12_gram5_left.bind (run row27121Orientation.signs 8 0x70949074749090755091907550919072)) = box27121_12_gram6_run0 := by decide +kernel

private theorem box27121_12_gram6_run : box27121_12_gram5_left.bind (run row27121Orientation.signs 8 0x70949074749090755091907550919072) = box27121_12_gram6_run0 :=
  box27121_12_gram6_run0_eq

def box27121_12_gram6 : Tree 12 := .close 8 0x70949074749090755091907550919072
private theorem box27121_12_gram6_checked : box27121_12_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27121_12_gram6_run (by decide +kernel)

private def box27121_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram5_right.bind (run row27121Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27121_12_gram7_run0 : Option (Grid 12) := box27121_12_gram7_run0Rows.map Grid.ofRows
private theorem box27121_12_gram7_run0_eq : (box27121_12_gram5_right.bind (run row27121Orientation.signs 1 0x7320)) = box27121_12_gram7_run0 := by decide +kernel

private theorem box27121_12_gram7_run : box27121_12_gram5_right.bind (run row27121Orientation.signs 1 0x7320) = box27121_12_gram7_run0 :=
  box27121_12_gram7_run0_eq

private def box27121_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram7_run0 0 0 4 7 (-188855578154776) false).map Grid.toRows)
private def box27121_12_gram7_left : Option (Grid 12) := box27121_12_gram7_leftRows.map Grid.ofRows
private theorem box27121_12_gram7_left_eq : splitChild? row27121Orientation.signs box27121_12_gram7_run0 0 0 4 7 (-188855578154776) false = box27121_12_gram7_left := by decide +kernel

private def box27121_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram7_run0 0 0 4 7 (-188855578154776) true).map Grid.toRows)
private def box27121_12_gram7_right : Option (Grid 12) := box27121_12_gram7_rightRows.map Grid.ofRows
private theorem box27121_12_gram7_right_eq : splitChild? row27121Orientation.signs box27121_12_gram7_run0 0 0 4 7 (-188855578154776) true = box27121_12_gram7_right := by decide +kernel

private def box27121_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram7_left.bind (run row27121Orientation.signs 5 0x713071a4a194a9747340))).map Grid.toRows)
private def box27121_12_gram8_run0 : Option (Grid 12) := box27121_12_gram8_run0Rows.map Grid.ofRows
private theorem box27121_12_gram8_run0_eq : (box27121_12_gram7_left.bind (run row27121Orientation.signs 5 0x713071a4a194a9747340)) = box27121_12_gram8_run0 := by decide +kernel

private theorem box27121_12_gram8_run : box27121_12_gram7_left.bind (run row27121Orientation.signs 5 0x713071a4a194a9747340) = box27121_12_gram8_run0 :=
  box27121_12_gram8_run0_eq

private def box27121_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram8_run0 0 0 0 7 (106214206428787) false).map Grid.toRows)
private def box27121_12_gram8_left : Option (Grid 12) := box27121_12_gram8_leftRows.map Grid.ofRows
private theorem box27121_12_gram8_left_eq : splitChild? row27121Orientation.signs box27121_12_gram8_run0 0 0 0 7 (106214206428787) false = box27121_12_gram8_left := by decide +kernel

private def box27121_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram8_run0 0 0 0 7 (106214206428787) true).map Grid.toRows)
private def box27121_12_gram8_right : Option (Grid 12) := box27121_12_gram8_rightRows.map Grid.ofRows
private theorem box27121_12_gram8_right_eq : splitChild? row27121Orientation.signs box27121_12_gram8_run0 0 0 0 7 (106214206428787) true = box27121_12_gram8_right := by decide +kernel

private def box27121_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram8_left.bind (run row27121Orientation.signs 4 0x3170734071307310))).map Grid.toRows)
private def box27121_12_gram9_run0 : Option (Grid 12) := box27121_12_gram9_run0Rows.map Grid.ofRows
private theorem box27121_12_gram9_run0_eq : (box27121_12_gram8_left.bind (run row27121Orientation.signs 4 0x3170734071307310)) = box27121_12_gram9_run0 := by decide +kernel

private theorem box27121_12_gram9_run : box27121_12_gram8_left.bind (run row27121Orientation.signs 4 0x3170734071307310) = box27121_12_gram9_run0 :=
  box27121_12_gram9_run0_eq

def box27121_12_gram9 : Tree 12 := .close 4 0x3170734071307310
private theorem box27121_12_gram9_checked : box27121_12_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27121_12_gram9_run (by decide +kernel)

private def box27121_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram8_right.bind (run row27121Orientation.signs 5 0xa470a074a07373407320))).map Grid.toRows)
private def box27121_12_gram10_run0 : Option (Grid 12) := box27121_12_gram10_run0Rows.map Grid.ofRows
private theorem box27121_12_gram10_run0_eq : (box27121_12_gram8_right.bind (run row27121Orientation.signs 5 0xa470a074a07373407320)) = box27121_12_gram10_run0 := by decide +kernel

private theorem box27121_12_gram10_run : box27121_12_gram8_right.bind (run row27121Orientation.signs 5 0xa470a074a07373407320) = box27121_12_gram10_run0 :=
  box27121_12_gram10_run0_eq

def box27121_12_gram10 : Tree 12 := .close 5 0xa470a074a07373407320
private theorem box27121_12_gram10_checked : box27121_12_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27121_12_gram10_run (by decide +kernel)

def box27121_12_gram8 : Tree 12 := .split 5 0x713071a4a194a9747340 0 7 (106214206428787) box27121_12_gram9 box27121_12_gram10
private theorem box27121_12_gram8_checked : box27121_12_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box27121_12_gram8_run box27121_12_gram8_left_eq box27121_12_gram8_right_eq box27121_12_gram9_checked box27121_12_gram10_checked

private def box27121_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram7_right.bind (run row27121Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box27121_12_gram11_run0 : Option (Grid 12) := box27121_12_gram11_run0Rows.map Grid.ofRows
private theorem box27121_12_gram11_run0_eq : (box27121_12_gram7_right.bind (run row27121Orientation.signs 2 0x70949074)) = box27121_12_gram11_run0 := by decide +kernel

private theorem box27121_12_gram11_run : box27121_12_gram7_right.bind (run row27121Orientation.signs 2 0x70949074) = box27121_12_gram11_run0 :=
  box27121_12_gram11_run0_eq

def box27121_12_gram11 : Tree 12 := .close 2 0x70949074
private theorem box27121_12_gram11_checked : box27121_12_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27121_12_gram11_run (by decide +kernel)

def box27121_12_gram7 : Tree 12 := .split 1 0x7320 4 7 (-188855578154776) box27121_12_gram8 box27121_12_gram11
private theorem box27121_12_gram7_checked : box27121_12_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27121_12_gram7_run box27121_12_gram7_left_eq box27121_12_gram7_right_eq box27121_12_gram8_checked box27121_12_gram11_checked

def box27121_12_gram5 : Tree 12 := .split 0 0x0 0 7 (94839057151026) box27121_12_gram6 box27121_12_gram7
private theorem box27121_12_gram5_checked : box27121_12_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27121_12_gram5_run box27121_12_gram5_left_eq box27121_12_gram5_right_eq box27121_12_gram6_checked box27121_12_gram7_checked

private def box27121_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram4_right.bind (run row27121Orientation.signs 5 0x9074749090a77094a974))).map Grid.toRows)
private def box27121_12_gram12_run0 : Option (Grid 12) := box27121_12_gram12_run0Rows.map Grid.ofRows
private theorem box27121_12_gram12_run0_eq : (box27121_12_gram4_right.bind (run row27121Orientation.signs 5 0x9074749090a77094a974)) = box27121_12_gram12_run0 := by decide +kernel

private theorem box27121_12_gram12_run : box27121_12_gram4_right.bind (run row27121Orientation.signs 5 0x9074749090a77094a974) = box27121_12_gram12_run0 :=
  box27121_12_gram12_run0_eq

def box27121_12_gram12 : Tree 12 := .close 5 0x9074749090a77094a974
private theorem box27121_12_gram12_checked : box27121_12_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27121_12_gram12_run (by decide +kernel)

def box27121_12_gram4 : Tree 12 := .split 1 0x9072 4 7 (-169120606380912) box27121_12_gram5 box27121_12_gram12
private theorem box27121_12_gram4_checked : box27121_12_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27121_12_gram4_run box27121_12_gram4_left_eq box27121_12_gram4_right_eq box27121_12_gram5_checked box27121_12_gram12_checked

def box27121_12_gram2 : Tree 12 := .split 0 0x0 0 7 (72088758595503) box27121_12_gram3 box27121_12_gram4
private theorem box27121_12_gram2_checked : box27121_12_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_12_gram2_run box27121_12_gram2_left_eq box27121_12_gram2_right_eq box27121_12_gram3_checked box27121_12_gram4_checked

private def box27121_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram1_right.bind (run row27121Orientation.signs 10 0x40a7a09790b470b4b794b974a974b074b072b740))).map Grid.toRows)
private def box27121_12_gram13_run0 : Option (Grid 12) := box27121_12_gram13_run0Rows.map Grid.ofRows
private theorem box27121_12_gram13_run0_eq : (box27121_12_gram1_right.bind (run row27121Orientation.signs 10 0x40a7a09790b470b4b794b974a974b074b072b740)) = box27121_12_gram13_run0 := by decide +kernel

private theorem box27121_12_gram13_run : box27121_12_gram1_right.bind (run row27121Orientation.signs 10 0x40a7a09790b470b4b794b974a974b074b072b740) = box27121_12_gram13_run0 :=
  box27121_12_gram13_run0_eq

def box27121_12_gram13 : Tree 12 := .close 10 0x40a7a09790b470b4b794b974a974b074b072b740
private theorem box27121_12_gram13_checked : box27121_12_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_12_gram13_run (by decide +kernel)

def box27121_12_gram1 : Tree 12 := .split 1 0xb072 4 7 (-129650662833183) box27121_12_gram2 box27121_12_gram13
private theorem box27121_12_gram1_checked : box27121_12_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_12_gram1_run box27121_12_gram1_left_eq box27121_12_gram1_right_eq box27121_12_gram2_checked box27121_12_gram13_checked

private def box27121_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram0_right.bind (run row27121Orientation.signs 12 0xb5732130b7a8a8733270b3a873a8a87373a8a87373a87320))).map Grid.toRows)
private def box27121_12_gram14_run0 : Option (Grid 12) := box27121_12_gram14_run0Rows.map Grid.ofRows
private theorem box27121_12_gram14_run0_eq : (box27121_12_gram0_right.bind (run row27121Orientation.signs 12 0xb5732130b7a8a8733270b3a873a8a87373a8a87373a87320)) = box27121_12_gram14_run0 := by decide +kernel

private theorem box27121_12_gram14_run : box27121_12_gram0_right.bind (run row27121Orientation.signs 12 0xb5732130b7a8a8733270b3a873a8a87373a8a87373a87320) = box27121_12_gram14_run0 :=
  box27121_12_gram14_run0_eq

private def box27121_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram14_run0 0 0 4 7 (-129650662833183) false).map Grid.toRows)
private def box27121_12_gram14_left : Option (Grid 12) := box27121_12_gram14_leftRows.map Grid.ofRows
private theorem box27121_12_gram14_left_eq : splitChild? row27121Orientation.signs box27121_12_gram14_run0 0 0 4 7 (-129650662833183) false = box27121_12_gram14_left := by decide +kernel

private def box27121_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram14_run0 0 0 4 7 (-129650662833183) true).map Grid.toRows)
private def box27121_12_gram14_right : Option (Grid 12) := box27121_12_gram14_rightRows.map Grid.ofRows
private theorem box27121_12_gram14_right_eq : splitChild? row27121Orientation.signs box27121_12_gram14_run0 0 0 4 7 (-129650662833183) true = box27121_12_gram14_right := by decide +kernel

private theorem box27121_12_gram15_run : box27121_12_gram14_left.bind (run row27121Orientation.signs 0 0x0) = box27121_12_gram14_left :=
  run_from_zero row27121Orientation.signs 0 box27121_12_gram14_left

private def box27121_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram14_left 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box27121_12_gram15_left : Option (Grid 12) := box27121_12_gram15_leftRows.map Grid.ofRows
private theorem box27121_12_gram15_left_eq : splitChild? row27121Orientation.signs box27121_12_gram14_left 0 0 0 7 (163089952817594) false = box27121_12_gram15_left := by decide +kernel

private def box27121_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram14_left 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box27121_12_gram15_right : Option (Grid 12) := box27121_12_gram15_rightRows.map Grid.ofRows
private theorem box27121_12_gram15_right_eq : splitChild? row27121Orientation.signs box27121_12_gram14_left 0 0 0 7 (163089952817594) true = box27121_12_gram15_right := by decide +kernel

private def box27121_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram15_left.bind (run row27121Orientation.signs 1 0x6072))).map Grid.toRows)
private def box27121_12_gram16_run0 : Option (Grid 12) := box27121_12_gram16_run0Rows.map Grid.ofRows
private theorem box27121_12_gram16_run0_eq : (box27121_12_gram15_left.bind (run row27121Orientation.signs 1 0x6072)) = box27121_12_gram16_run0 := by decide +kernel

private theorem box27121_12_gram16_run : box27121_12_gram15_left.bind (run row27121Orientation.signs 1 0x6072) = box27121_12_gram16_run0 :=
  box27121_12_gram16_run0_eq

private def box27121_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram16_run0 0 0 4 7 (-169120606380912) false).map Grid.toRows)
private def box27121_12_gram16_left : Option (Grid 12) := box27121_12_gram16_leftRows.map Grid.ofRows
private theorem box27121_12_gram16_left_eq : splitChild? row27121Orientation.signs box27121_12_gram16_run0 0 0 4 7 (-169120606380912) false = box27121_12_gram16_left := by decide +kernel

private def box27121_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram16_run0 0 0 4 7 (-169120606380912) true).map Grid.toRows)
private def box27121_12_gram16_right : Option (Grid 12) := box27121_12_gram16_rightRows.map Grid.ofRows
private theorem box27121_12_gram16_right_eq : splitChild? row27121Orientation.signs box27121_12_gram16_run0 0 0 4 7 (-169120606380912) true = box27121_12_gram16_right := by decide +kernel

private def box27121_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram16_left.bind (run row27121Orientation.signs 5 0xb7a8b3a8a87373a4a974))).map Grid.toRows)
private def box27121_12_gram17_run0 : Option (Grid 12) := box27121_12_gram17_run0Rows.map Grid.ofRows
private theorem box27121_12_gram17_run0_eq : (box27121_12_gram16_left.bind (run row27121Orientation.signs 5 0xb7a8b3a8a87373a4a974)) = box27121_12_gram17_run0 := by decide +kernel

private theorem box27121_12_gram17_run : box27121_12_gram16_left.bind (run row27121Orientation.signs 5 0xb7a8b3a8a87373a4a974) = box27121_12_gram17_run0 :=
  box27121_12_gram17_run0_eq

private def box27121_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram17_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27121_12_gram17_left : Option (Grid 12) := box27121_12_gram17_leftRows.map Grid.ofRows
private theorem box27121_12_gram17_left_eq : splitChild? row27121Orientation.signs box27121_12_gram17_run0 0 0 0 7 (140339654262071) false = box27121_12_gram17_left := by decide +kernel

private def box27121_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram17_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27121_12_gram17_right : Option (Grid 12) := box27121_12_gram17_rightRows.map Grid.ofRows
private theorem box27121_12_gram17_right_eq : splitChild? row27121Orientation.signs box27121_12_gram17_run0 0 0 0 7 (140339654262071) true = box27121_12_gram17_right := by decide +kernel

private def box27121_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram17_left.bind (run row27121Orientation.signs 32 0x50315398508785b686409340907260425091857192a08490a9409310429785b671a4b573b7a29072a13292819081423192a0827071302130a2738273a0738073907232707340))).map Grid.toRows)
private def box27121_12_gram18_run0 : Option (Grid 12) := box27121_12_gram18_run0Rows.map Grid.ofRows
private theorem box27121_12_gram18_run0_eq : (box27121_12_gram17_left.bind (run row27121Orientation.signs 32 0x50315398508785b686409340907260425091857192a08490a9409310429785b671a4b573b7a29072a13292819081423192a0827071302130a2738273a0738073907232707340)) = box27121_12_gram18_run0 := by decide +kernel

private def box27121_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram18_run0.bind (run row27121Orientation.signs 3 0x503153985087))).map Grid.toRows)
private def box27121_12_gram18_run32 : Option (Grid 12) := box27121_12_gram18_run32Rows.map Grid.ofRows
private theorem box27121_12_gram18_run32_eq : (box27121_12_gram18_run0.bind (run row27121Orientation.signs 3 0x503153985087)) = box27121_12_gram18_run32 := by decide +kernel

private theorem box27121_12_gram18_run : box27121_12_gram17_left.bind (run row27121Orientation.signs 35 0x50315398508785b686409340907260425091857192a08490a9409310429785b671a4b573b7a29072a13292819081423192a0827071302130a2738273a0738073907232707340) = box27121_12_gram18_run32 :=
  run_from_eq row27121Orientation.signs 32 3 0x50315398508785b686409340907260425091857192a08490a9409310429785b671a4b573b7a29072a13292819081423192a0827071302130a2738273a0738073907232707340 box27121_12_gram18_run0_eq (box27121_12_gram18_run32_eq)

def box27121_12_gram18 : Tree 12 := .close 35 0x50315398508785b686409340907260425091857192a08490a9409310429785b671a4b573b7a29072a13292819081423192a0827071302130a2738273a0738073907232707340
private theorem box27121_12_gram18_checked : box27121_12_gram18.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box27121_12_gram18_run (by decide +kernel)

private def box27121_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram17_right.bind (run row27121Orientation.signs 32 0x214021304210321021b8429782969276b1a58675b57382738143b7a27632857132a08640a140a13071302130632063b8b3a885b6b3a586b475a3a873b5738473a273a0738073a0726072327073407320))).map Grid.toRows)
private def box27121_12_gram19_run0 : Option (Grid 12) := box27121_12_gram19_run0Rows.map Grid.ofRows
private theorem box27121_12_gram19_run0_eq : (box27121_12_gram17_right.bind (run row27121Orientation.signs 32 0x214021304210321021b8429782969276b1a58675b57382738143b7a27632857132a08640a140a13071302130632063b8b3a885b6b3a586b475a3a873b5738473a273a0738073a0726072327073407320)) = box27121_12_gram19_run0 := by decide +kernel

private def box27121_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram19_run0.bind (run row27121Orientation.signs 8 0x214021304210321021b8429782969276))).map Grid.toRows)
private def box27121_12_gram19_run32 : Option (Grid 12) := box27121_12_gram19_run32Rows.map Grid.ofRows
private theorem box27121_12_gram19_run32_eq : (box27121_12_gram19_run0.bind (run row27121Orientation.signs 8 0x214021304210321021b8429782969276)) = box27121_12_gram19_run32 := by decide +kernel

private theorem box27121_12_gram19_run : box27121_12_gram17_right.bind (run row27121Orientation.signs 40 0x214021304210321021b8429782969276b1a58675b57382738143b7a27632857132a08640a140a13071302130632063b8b3a885b6b3a586b475a3a873b5738473a273a0738073a0726072327073407320) = box27121_12_gram19_run32 :=
  run_from_eq row27121Orientation.signs 32 8 0x214021304210321021b8429782969276b1a58675b57382738143b7a27632857132a08640a140a13071302130632063b8b3a885b6b3a586b475a3a873b5738473a273a0738073a0726072327073407320 box27121_12_gram19_run0_eq (box27121_12_gram19_run32_eq)

def box27121_12_gram19 : Tree 12 := .close 40 0x214021304210321021b8429782969276b1a58675b57382738143b7a27632857132a08640a140a13071302130632063b8b3a885b6b3a586b475a3a873b5738473a273a0738073a0726072327073407320
private theorem box27121_12_gram19_checked : box27121_12_gram19.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box27121_12_gram19_run (by decide +kernel)

def box27121_12_gram17 : Tree 12 := .split 5 0xb7a8b3a8a87373a4a974 0 7 (140339654262071) box27121_12_gram18 box27121_12_gram19
private theorem box27121_12_gram17_checked : box27121_12_gram17.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box27121_12_gram17_run box27121_12_gram17_left_eq box27121_12_gram17_right_eq box27121_12_gram18_checked box27121_12_gram19_checked

private def box27121_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram16_right.bind (run row27121Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27121_12_gram20_run0 : Option (Grid 12) := box27121_12_gram20_run0Rows.map Grid.ofRows
private theorem box27121_12_gram20_run0_eq : (box27121_12_gram16_right.bind (run row27121Orientation.signs 1 0xa974)) = box27121_12_gram20_run0 := by decide +kernel

private theorem box27121_12_gram20_run : box27121_12_gram16_right.bind (run row27121Orientation.signs 1 0xa974) = box27121_12_gram20_run0 :=
  box27121_12_gram20_run0_eq

private def box27121_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram20_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27121_12_gram20_left : Option (Grid 12) := box27121_12_gram20_leftRows.map Grid.ofRows
private theorem box27121_12_gram20_left_eq : splitChild? row27121Orientation.signs box27121_12_gram20_run0 0 0 0 7 (140339654262071) false = box27121_12_gram20_left := by decide +kernel

private def box27121_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram20_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27121_12_gram20_right : Option (Grid 12) := box27121_12_gram20_rightRows.map Grid.ofRows
private theorem box27121_12_gram20_right_eq : splitChild? row27121Orientation.signs box27121_12_gram20_run0 0 0 0 7 (140339654262071) true = box27121_12_gram20_right := by decide +kernel

private def box27121_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram20_left.bind (run row27121Orientation.signs 7 0x423132702130429773a03270a073))).map Grid.toRows)
private def box27121_12_gram21_run0 : Option (Grid 12) := box27121_12_gram21_run0Rows.map Grid.ofRows
private theorem box27121_12_gram21_run0_eq : (box27121_12_gram20_left.bind (run row27121Orientation.signs 7 0x423132702130429773a03270a073)) = box27121_12_gram21_run0 := by decide +kernel

private theorem box27121_12_gram21_run : box27121_12_gram20_left.bind (run row27121Orientation.signs 7 0x423132702130429773a03270a073) = box27121_12_gram21_run0 :=
  box27121_12_gram21_run0_eq

private def box27121_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram21_run0 0 0 4 7 (-149385634607048) false).map Grid.toRows)
private def box27121_12_gram21_left : Option (Grid 12) := box27121_12_gram21_leftRows.map Grid.ofRows
private theorem box27121_12_gram21_left_eq : splitChild? row27121Orientation.signs box27121_12_gram21_run0 0 0 4 7 (-149385634607048) false = box27121_12_gram21_left := by decide +kernel

private def box27121_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_12_gram21_run0 0 0 4 7 (-149385634607048) true).map Grid.toRows)
private def box27121_12_gram21_right : Option (Grid 12) := box27121_12_gram21_rightRows.map Grid.ofRows
private theorem box27121_12_gram21_right_eq : splitChild? row27121Orientation.signs box27121_12_gram21_run0 0 0 4 7 (-149385634607048) true = box27121_12_gram21_right := by decide +kernel

private def box27121_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram21_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340))).map Grid.toRows)
private def box27121_12_gram22_run0 : Option (Grid 12) := box27121_12_gram22_run0Rows.map Grid.ofRows
private theorem box27121_12_gram22_run0_eq : (box27121_12_gram21_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340)) = box27121_12_gram22_run0 := by decide +kernel

private theorem box27121_12_gram22_run : box27121_12_gram21_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340) = box27121_12_gram22_run0 :=
  box27121_12_gram22_run0_eq

def box27121_12_gram22 : Tree 12 := .close 4 0x70a4a074a0737340
private theorem box27121_12_gram22_checked : box27121_12_gram22.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box27121_12_gram22_run (by decide +kernel)

private def box27121_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram21_right.bind (run row27121Orientation.signs 2 0x70424270))).map Grid.toRows)
private def box27121_12_gram23_run0 : Option (Grid 12) := box27121_12_gram23_run0Rows.map Grid.ofRows
private theorem box27121_12_gram23_run0_eq : (box27121_12_gram21_right.bind (run row27121Orientation.signs 2 0x70424270)) = box27121_12_gram23_run0 := by decide +kernel

private theorem box27121_12_gram23_run : box27121_12_gram21_right.bind (run row27121Orientation.signs 2 0x70424270) = box27121_12_gram23_run0 :=
  box27121_12_gram23_run0_eq

def box27121_12_gram23 : Tree 12 := .close 2 0x70424270
private theorem box27121_12_gram23_checked : box27121_12_gram23.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box27121_12_gram23_run (by decide +kernel)

def box27121_12_gram21 : Tree 12 := .split 7 0x423132702130429773a03270a073 4 7 (-149385634607048) box27121_12_gram22 box27121_12_gram23
private theorem box27121_12_gram21_checked : box27121_12_gram21.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box27121_12_gram21_run box27121_12_gram21_left_eq box27121_12_gram21_right_eq box27121_12_gram22_checked box27121_12_gram23_checked

private def box27121_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram20_right.bind (run row27121Orientation.signs 32 0x21402130421042972187829692a471a4a2738273a132423186403240a14071302130429792a48473a273a0738073604242313270213073a842979275a8735273a07232707320))).map Grid.toRows)
private def box27121_12_gram24_run0 : Option (Grid 12) := box27121_12_gram24_run0Rows.map Grid.ofRows
private theorem box27121_12_gram24_run0_eq : (box27121_12_gram20_right.bind (run row27121Orientation.signs 32 0x21402130421042972187829692a471a4a2738273a132423186403240a14071302130429792a48473a273a0738073604242313270213073a842979275a8735273a07232707320)) = box27121_12_gram24_run0 := by decide +kernel

private def box27121_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram24_run0.bind (run row27121Orientation.signs 3 0x214021304210))).map Grid.toRows)
private def box27121_12_gram24_run32 : Option (Grid 12) := box27121_12_gram24_run32Rows.map Grid.ofRows
private theorem box27121_12_gram24_run32_eq : (box27121_12_gram24_run0.bind (run row27121Orientation.signs 3 0x214021304210)) = box27121_12_gram24_run32 := by decide +kernel

private theorem box27121_12_gram24_run : box27121_12_gram20_right.bind (run row27121Orientation.signs 35 0x21402130421042972187829692a471a4a2738273a132423186403240a14071302130429792a48473a273a0738073604242313270213073a842979275a8735273a07232707320) = box27121_12_gram24_run32 :=
  run_from_eq row27121Orientation.signs 32 3 0x21402130421042972187829692a471a4a2738273a132423186403240a14071302130429792a48473a273a0738073604242313270213073a842979275a8735273a07232707320 box27121_12_gram24_run0_eq (box27121_12_gram24_run32_eq)

def box27121_12_gram24 : Tree 12 := .close 35 0x21402130421042972187829692a471a4a2738273a132423186403240a14071302130429792a48473a273a0738073604242313270213073a842979275a8735273a07232707320
private theorem box27121_12_gram24_checked : box27121_12_gram24.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box27121_12_gram24_run (by decide +kernel)

def box27121_12_gram20 : Tree 12 := .split 1 0xa974 0 7 (140339654262071) box27121_12_gram21 box27121_12_gram24
private theorem box27121_12_gram20_checked : box27121_12_gram20.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box27121_12_gram20_run box27121_12_gram20_left_eq box27121_12_gram20_right_eq box27121_12_gram21_checked box27121_12_gram24_checked

def box27121_12_gram16 : Tree 12 := .split 1 0x6072 4 7 (-169120606380912) box27121_12_gram17 box27121_12_gram20
private theorem box27121_12_gram16_checked : box27121_12_gram16.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box27121_12_gram16_run box27121_12_gram16_left_eq box27121_12_gram16_right_eq box27121_12_gram17_checked box27121_12_gram20_checked

private def box27121_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram15_right.bind (run row27121Orientation.signs 7 0x732073a832a7a873a27332707320))).map Grid.toRows)
private def box27121_12_gram25_run0 : Option (Grid 12) := box27121_12_gram25_run0Rows.map Grid.ofRows
private theorem box27121_12_gram25_run0_eq : (box27121_12_gram15_right.bind (run row27121Orientation.signs 7 0x732073a832a7a873a27332707320)) = box27121_12_gram25_run0 := by decide +kernel

private theorem box27121_12_gram25_run : box27121_12_gram15_right.bind (run row27121Orientation.signs 7 0x732073a832a7a873a27332707320) = box27121_12_gram25_run0 :=
  box27121_12_gram25_run0_eq

def box27121_12_gram25 : Tree 12 := .close 7 0x732073a832a7a873a27332707320
private theorem box27121_12_gram25_checked : box27121_12_gram25.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box27121_12_gram25_run (by decide +kernel)

def box27121_12_gram15 : Tree 12 := .split 0 0x0 0 7 (163089952817594) box27121_12_gram16 box27121_12_gram25
private theorem box27121_12_gram15_checked : box27121_12_gram15.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box27121_12_gram15_run box27121_12_gram15_left_eq box27121_12_gram15_right_eq box27121_12_gram16_checked box27121_12_gram25_checked

private def box27121_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_12_gram14_right.bind (run row27121Orientation.signs 21 0x403232414231214042302130321042a7a29792a621b4a64242a7a29792b642a6b9a5b1a5a695a195a974))).map Grid.toRows)
private def box27121_12_gram26_run0 : Option (Grid 12) := box27121_12_gram26_run0Rows.map Grid.ofRows
private theorem box27121_12_gram26_run0_eq : (box27121_12_gram14_right.bind (run row27121Orientation.signs 21 0x403232414231214042302130321042a7a29792a621b4a64242a7a29792b642a6b9a5b1a5a695a195a974)) = box27121_12_gram26_run0 := by decide +kernel

private theorem box27121_12_gram26_run : box27121_12_gram14_right.bind (run row27121Orientation.signs 21 0x403232414231214042302130321042a7a29792a621b4a64242a7a29792b642a6b9a5b1a5a695a195a974) = box27121_12_gram26_run0 :=
  box27121_12_gram26_run0_eq

def box27121_12_gram26 : Tree 12 := .close 21 0x403232414231214042302130321042a7a29792a621b4a64242a7a29792b642a6b9a5b1a5a695a195a974
private theorem box27121_12_gram26_checked : box27121_12_gram26.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27121_12_gram26_run (by decide +kernel)

def box27121_12_gram14 : Tree 12 := .split 12 0xb5732130b7a8a8733270b3a873a8a87373a8a87373a87320 4 7 (-129650662833183) box27121_12_gram15 box27121_12_gram26
private theorem box27121_12_gram14_checked : box27121_12_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_12_gram14_run box27121_12_gram14_left_eq box27121_12_gram14_right_eq box27121_12_gram15_checked box27121_12_gram26_checked

def box27121_12_gram0 : Tree 12 := .split 15 0x42b674959275a9b486b4b164a06484a354a350a3b043a043908190418230 0 7 (117589355706549) box27121_12_gram1 box27121_12_gram14
private theorem box27121_12_gram0_checked : box27121_12_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_12_start = true :=
  Tree.checkToFrom_split_eq box27121_12_gram0_run box27121_12_gram0_left_eq box27121_12_gram0_right_eq box27121_12_gram1_checked box27121_12_gram14_checked

def box27121_12 : CoherenceTree 12 := .box box27121_12_gram0

theorem box27121_12_checked : box27121_12.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27121_12_gram0)
    box27121_12_start_eq box27121_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
