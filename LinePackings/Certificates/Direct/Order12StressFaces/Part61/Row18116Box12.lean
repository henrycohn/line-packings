module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box18116_12_start : Option (Grid 12) := box18116_12_startRows.map Grid.ofRows
private theorem box18116_12_start_eq : (some (angleStart row18116Pattern row18116Cuts (208221114021707, 208590549928640))) = box18116_12_start := by decide +kernel

private def box18116_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_start.bind (run row18116Orientation.signs 22 0x42312130321021532130321042302130321098a4a394749342532153904354a1837132518041723021303210))).map Grid.toRows)
private def box18116_12_gram0_run0 : Option (Grid 12) := box18116_12_gram0_run0Rows.map Grid.ofRows
private theorem box18116_12_gram0_run0_eq : (box18116_12_start.bind (run row18116Orientation.signs 22 0x42312130321021532130321042302130321098a4a394749342532153904354a1837132518041723021303210)) = box18116_12_gram0_run0 := by decide +kernel

private theorem box18116_12_gram0_run : box18116_12_start.bind (run row18116Orientation.signs 22 0x42312130321021532130321042302130321098a4a394749342532153904354a1837132518041723021303210) = box18116_12_gram0_run0 :=
  box18116_12_gram0_run0_eq

private def box18116_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram0_run0 0 0 0 6 (106678967863166) false).map Grid.toRows)
private def box18116_12_gram0_left : Option (Grid 12) := box18116_12_gram0_leftRows.map Grid.ofRows
private theorem box18116_12_gram0_left_eq : splitChild? row18116Orientation.signs box18116_12_gram0_run0 0 0 0 6 (106678967863166) false = box18116_12_gram0_left := by decide +kernel

private def box18116_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram0_run0 0 0 0 6 (106678967863166) true).map Grid.toRows)
private def box18116_12_gram0_right : Option (Grid 12) := box18116_12_gram0_rightRows.map Grid.ofRows
private theorem box18116_12_gram0_right_eq : splitChild? row18116Orientation.signs box18116_12_gram0_run0 0 0 0 6 (106678967863166) true = box18116_12_gram0_right := by decide +kernel

private def box18116_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram0_left.bind (run row18116Orientation.signs 15 0x502121305410321021535021213032102153213032102153213032102153))).map Grid.toRows)
private def box18116_12_gram1_run0 : Option (Grid 12) := box18116_12_gram1_run0Rows.map Grid.ofRows
private theorem box18116_12_gram1_run0_eq : (box18116_12_gram0_left.bind (run row18116Orientation.signs 15 0x502121305410321021535021213032102153213032102153213032102153)) = box18116_12_gram1_run0 := by decide +kernel

private theorem box18116_12_gram1_run : box18116_12_gram0_left.bind (run row18116Orientation.signs 15 0x502121305410321021535021213032102153213032102153213032102153) = box18116_12_gram1_run0 :=
  box18116_12_gram1_run0_eq

private def box18116_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram1_run0 0 0 4 6 (-129650662833183) false).map Grid.toRows)
private def box18116_12_gram1_left : Option (Grid 12) := box18116_12_gram1_leftRows.map Grid.ofRows
private theorem box18116_12_gram1_left_eq : splitChild? row18116Orientation.signs box18116_12_gram1_run0 0 0 4 6 (-129650662833183) false = box18116_12_gram1_left := by decide +kernel

private def box18116_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram1_run0 0 0 4 6 (-129650662833183) true).map Grid.toRows)
private def box18116_12_gram1_right : Option (Grid 12) := box18116_12_gram1_rightRows.map Grid.ofRows
private theorem box18116_12_gram1_right_eq : splitChild? row18116Orientation.signs box18116_12_gram1_run0 0 0 4 6 (-129650662833183) true = box18116_12_gram1_right := by decide +kernel

private def box18116_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram1_left.bind (run row18116Orientation.signs 1 0x6384))).map Grid.toRows)
private def box18116_12_gram2_run0 : Option (Grid 12) := box18116_12_gram2_run0Rows.map Grid.ofRows
private theorem box18116_12_gram2_run0_eq : (box18116_12_gram1_left.bind (run row18116Orientation.signs 1 0x6384)) = box18116_12_gram2_run0 := by decide +kernel

private theorem box18116_12_gram2_run : box18116_12_gram1_left.bind (run row18116Orientation.signs 1 0x6384) = box18116_12_gram2_run0 :=
  box18116_12_gram2_run0_eq

private def box18116_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram2_run0 0 0 0 6 (66633564673812) false).map Grid.toRows)
private def box18116_12_gram2_left : Option (Grid 12) := box18116_12_gram2_leftRows.map Grid.ofRows
private theorem box18116_12_gram2_left_eq : splitChild? row18116Orientation.signs box18116_12_gram2_run0 0 0 0 6 (66633564673812) false = box18116_12_gram2_left := by decide +kernel

private def box18116_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram2_run0 0 0 0 6 (66633564673812) true).map Grid.toRows)
private def box18116_12_gram2_right : Option (Grid 12) := box18116_12_gram2_rightRows.map Grid.ofRows
private theorem box18116_12_gram2_right_eq : splitChild? row18116Orientation.signs box18116_12_gram2_run0 0 0 0 6 (66633564673812) true = box18116_12_gram2_right := by decide +kernel

private def box18116_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram2_left.bind (run row18116Orientation.signs 7 0x6084809661206084809690636320))).map Grid.toRows)
private def box18116_12_gram3_run0 : Option (Grid 12) := box18116_12_gram3_run0Rows.map Grid.ofRows
private theorem box18116_12_gram3_run0_eq : (box18116_12_gram2_left.bind (run row18116Orientation.signs 7 0x6084809661206084809690636320)) = box18116_12_gram3_run0 := by decide +kernel

private theorem box18116_12_gram3_run : box18116_12_gram2_left.bind (run row18116Orientation.signs 7 0x6084809661206084809690636320) = box18116_12_gram3_run0 :=
  box18116_12_gram3_run0_eq

private def box18116_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram3_run0 0 0 4 6 (-169120606380912) false).map Grid.toRows)
private def box18116_12_gram3_left : Option (Grid 12) := box18116_12_gram3_leftRows.map Grid.ofRows
private theorem box18116_12_gram3_left_eq : splitChild? row18116Orientation.signs box18116_12_gram3_run0 0 0 4 6 (-169120606380912) false = box18116_12_gram3_left := by decide +kernel

private def box18116_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram3_run0 0 0 4 6 (-169120606380912) true).map Grid.toRows)
private def box18116_12_gram3_right : Option (Grid 12) := box18116_12_gram3_rightRows.map Grid.ofRows
private theorem box18116_12_gram3_right_eq : splitChild? row18116Orientation.signs box18116_12_gram3_run0 0 0 4 6 (-169120606380912) true = box18116_12_gram3_right := by decide +kernel

private def box18116_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram3_left.bind (run row18116Orientation.signs 2 0x60848064))).map Grid.toRows)
private def box18116_12_gram4_run0 : Option (Grid 12) := box18116_12_gram4_run0Rows.map Grid.ofRows
private theorem box18116_12_gram4_run0_eq : (box18116_12_gram3_left.bind (run row18116Orientation.signs 2 0x60848064)) = box18116_12_gram4_run0 := by decide +kernel

private theorem box18116_12_gram4_run : box18116_12_gram3_left.bind (run row18116Orientation.signs 2 0x60848064) = box18116_12_gram4_run0 :=
  box18116_12_gram4_run0_eq

def box18116_12_gram4 : Tree 12 := .close 2 0x60848064
private theorem box18116_12_gram4_checked : box18116_12_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box18116_12_gram4_run (by decide +kernel)

private def box18116_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram3_right.bind (run row18116Orientation.signs 4 0x6351634165406140))).map Grid.toRows)
private def box18116_12_gram5_run0 : Option (Grid 12) := box18116_12_gram5_run0Rows.map Grid.ofRows
private theorem box18116_12_gram5_run0_eq : (box18116_12_gram3_right.bind (run row18116Orientation.signs 4 0x6351634165406140)) = box18116_12_gram5_run0 := by decide +kernel

private theorem box18116_12_gram5_run : box18116_12_gram3_right.bind (run row18116Orientation.signs 4 0x6351634165406140) = box18116_12_gram5_run0 :=
  box18116_12_gram5_run0_eq

def box18116_12_gram5 : Tree 12 := .close 4 0x6351634165406140
private theorem box18116_12_gram5_checked : box18116_12_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box18116_12_gram5_run (by decide +kernel)

def box18116_12_gram3 : Tree 12 := .split 7 0x6084809661206084809690636320 4 6 (-169120606380912) box18116_12_gram4 box18116_12_gram5
private theorem box18116_12_gram3_checked : box18116_12_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box18116_12_gram3_run box18116_12_gram3_left_eq box18116_12_gram3_right_eq box18116_12_gram4_checked box18116_12_gram5_checked

private def box18116_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram2_right.bind (run row18116Orientation.signs 3 0x653265206320))).map Grid.toRows)
private def box18116_12_gram6_run0 : Option (Grid 12) := box18116_12_gram6_run0Rows.map Grid.ofRows
private theorem box18116_12_gram6_run0_eq : (box18116_12_gram2_right.bind (run row18116Orientation.signs 3 0x653265206320)) = box18116_12_gram6_run0 := by decide +kernel

private theorem box18116_12_gram6_run : box18116_12_gram2_right.bind (run row18116Orientation.signs 3 0x653265206320) = box18116_12_gram6_run0 :=
  box18116_12_gram6_run0_eq

private def box18116_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram6_run0 0 0 4 6 (-169120606380912) false).map Grid.toRows)
private def box18116_12_gram6_left : Option (Grid 12) := box18116_12_gram6_leftRows.map Grid.ofRows
private theorem box18116_12_gram6_left_eq : splitChild? row18116Orientation.signs box18116_12_gram6_run0 0 0 4 6 (-169120606380912) false = box18116_12_gram6_left := by decide +kernel

private def box18116_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram6_run0 0 0 4 6 (-169120606380912) true).map Grid.toRows)
private def box18116_12_gram6_right : Option (Grid 12) := box18116_12_gram6_rightRows.map Grid.ofRows
private theorem box18116_12_gram6_right_eq : splitChild? row18116Orientation.signs box18116_12_gram6_run0 0 0 4 6 (-169120606380912) true = box18116_12_gram6_right := by decide +kernel

private theorem box18116_12_gram7_run : box18116_12_gram6_left.bind (run row18116Orientation.signs 0 0x0) = box18116_12_gram6_left :=
  run_from_zero row18116Orientation.signs 0 box18116_12_gram6_left

private def box18116_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram6_left 0 0 0 6 (86656266268489) false).map Grid.toRows)
private def box18116_12_gram7_left : Option (Grid 12) := box18116_12_gram7_leftRows.map Grid.ofRows
private theorem box18116_12_gram7_left_eq : splitChild? row18116Orientation.signs box18116_12_gram6_left 0 0 0 6 (86656266268489) false = box18116_12_gram7_left := by decide +kernel

private def box18116_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram6_left 0 0 0 6 (86656266268489) true).map Grid.toRows)
private def box18116_12_gram7_right : Option (Grid 12) := box18116_12_gram7_rightRows.map Grid.ofRows
private theorem box18116_12_gram7_right_eq : splitChild? row18116Orientation.signs box18116_12_gram6_left 0 0 0 6 (86656266268489) true = box18116_12_gram7_right := by decide +kernel

private def box18116_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram7_left.bind (run row18116Orientation.signs 4 0x8640809690648064))).map Grid.toRows)
private def box18116_12_gram8_run0 : Option (Grid 12) := box18116_12_gram8_run0Rows.map Grid.ofRows
private theorem box18116_12_gram8_run0_eq : (box18116_12_gram7_left.bind (run row18116Orientation.signs 4 0x8640809690648064)) = box18116_12_gram8_run0 := by decide +kernel

private theorem box18116_12_gram8_run : box18116_12_gram7_left.bind (run row18116Orientation.signs 4 0x8640809690648064) = box18116_12_gram8_run0 :=
  box18116_12_gram8_run0_eq

def box18116_12_gram8 : Tree 12 := .close 4 0x8640809690648064
private theorem box18116_12_gram8_checked : box18116_12_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box18116_12_gram8_run (by decide +kernel)

private def box18116_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram7_right.bind (run row18116Orientation.signs 2 0x65326320))).map Grid.toRows)
private def box18116_12_gram9_run0 : Option (Grid 12) := box18116_12_gram9_run0Rows.map Grid.ofRows
private theorem box18116_12_gram9_run0_eq : (box18116_12_gram7_right.bind (run row18116Orientation.signs 2 0x65326320)) = box18116_12_gram9_run0 := by decide +kernel

private theorem box18116_12_gram9_run : box18116_12_gram7_right.bind (run row18116Orientation.signs 2 0x65326320) = box18116_12_gram9_run0 :=
  box18116_12_gram9_run0_eq

private def box18116_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram9_run0 0 0 4 6 (-188855578154776) false).map Grid.toRows)
private def box18116_12_gram9_left : Option (Grid 12) := box18116_12_gram9_leftRows.map Grid.ofRows
private theorem box18116_12_gram9_left_eq : splitChild? row18116Orientation.signs box18116_12_gram9_run0 0 0 4 6 (-188855578154776) false = box18116_12_gram9_left := by decide +kernel

private def box18116_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram9_run0 0 0 4 6 (-188855578154776) true).map Grid.toRows)
private def box18116_12_gram9_right : Option (Grid 12) := box18116_12_gram9_rightRows.map Grid.ofRows
private theorem box18116_12_gram9_right_eq : splitChild? row18116Orientation.signs box18116_12_gram9_run0 0 0 4 6 (-188855578154776) true = box18116_12_gram9_right := by decide +kernel

private def box18116_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram9_left.bind (run row18116Orientation.signs 5 0x60949084986490648064))).map Grid.toRows)
private def box18116_12_gram10_run0 : Option (Grid 12) := box18116_12_gram10_run0Rows.map Grid.ofRows
private theorem box18116_12_gram10_run0_eq : (box18116_12_gram9_left.bind (run row18116Orientation.signs 5 0x60949084986490648064)) = box18116_12_gram10_run0 := by decide +kernel

private theorem box18116_12_gram10_run : box18116_12_gram9_left.bind (run row18116Orientation.signs 5 0x60949084986490648064) = box18116_12_gram10_run0 :=
  box18116_12_gram10_run0_eq

def box18116_12_gram10 : Tree 12 := .close 5 0x60949084986490648064
private theorem box18116_12_gram10_checked : box18116_12_gram10.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box18116_12_gram10_run (by decide +kernel)

private def box18116_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram9_right.bind (run row18116Orientation.signs 3 0x205150415460))).map Grid.toRows)
private def box18116_12_gram11_run0 : Option (Grid 12) := box18116_12_gram11_run0Rows.map Grid.ofRows
private theorem box18116_12_gram11_run0_eq : (box18116_12_gram9_right.bind (run row18116Orientation.signs 3 0x205150415460)) = box18116_12_gram11_run0 := by decide +kernel

private theorem box18116_12_gram11_run : box18116_12_gram9_right.bind (run row18116Orientation.signs 3 0x205150415460) = box18116_12_gram11_run0 :=
  box18116_12_gram11_run0_eq

def box18116_12_gram11 : Tree 12 := .close 3 0x205150415460
private theorem box18116_12_gram11_checked : box18116_12_gram11.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box18116_12_gram11_run (by decide +kernel)

def box18116_12_gram9 : Tree 12 := .split 2 0x65326320 4 6 (-188855578154776) box18116_12_gram10 box18116_12_gram11
private theorem box18116_12_gram9_checked : box18116_12_gram9.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box18116_12_gram9_run box18116_12_gram9_left_eq box18116_12_gram9_right_eq box18116_12_gram10_checked box18116_12_gram11_checked

def box18116_12_gram7 : Tree 12 := .split 0 0x0 0 6 (86656266268489) box18116_12_gram8 box18116_12_gram9
private theorem box18116_12_gram7_checked : box18116_12_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box18116_12_gram7_run box18116_12_gram7_left_eq box18116_12_gram7_right_eq box18116_12_gram8_checked box18116_12_gram9_checked

private def box18116_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram6_right.bind (run row18116Orientation.signs 8 0x60949064906363526052504154606540))).map Grid.toRows)
private def box18116_12_gram12_run0 : Option (Grid 12) := box18116_12_gram12_run0Rows.map Grid.ofRows
private theorem box18116_12_gram12_run0_eq : (box18116_12_gram6_right.bind (run row18116Orientation.signs 8 0x60949064906363526052504154606540)) = box18116_12_gram12_run0 := by decide +kernel

private theorem box18116_12_gram12_run : box18116_12_gram6_right.bind (run row18116Orientation.signs 8 0x60949064906363526052504154606540) = box18116_12_gram12_run0 :=
  box18116_12_gram12_run0_eq

def box18116_12_gram12 : Tree 12 := .close 8 0x60949064906363526052504154606540
private theorem box18116_12_gram12_checked : box18116_12_gram12.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box18116_12_gram12_run (by decide +kernel)

def box18116_12_gram6 : Tree 12 := .split 3 0x653265206320 4 6 (-169120606380912) box18116_12_gram7 box18116_12_gram12
private theorem box18116_12_gram6_checked : box18116_12_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box18116_12_gram6_run box18116_12_gram6_left_eq box18116_12_gram6_right_eq box18116_12_gram7_checked box18116_12_gram12_checked

def box18116_12_gram2 : Tree 12 := .split 1 0x6384 0 6 (66633564673812) box18116_12_gram3 box18116_12_gram6
private theorem box18116_12_gram2_checked : box18116_12_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_12_gram2_run box18116_12_gram2_left_eq box18116_12_gram2_right_eq box18116_12_gram3_checked box18116_12_gram6_checked

private def box18116_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram1_right.bind (run row18116Orientation.signs 8 0x93209286908680769864706460526540))).map Grid.toRows)
private def box18116_12_gram13_run0 : Option (Grid 12) := box18116_12_gram13_run0Rows.map Grid.ofRows
private theorem box18116_12_gram13_run0_eq : (box18116_12_gram1_right.bind (run row18116Orientation.signs 8 0x93209286908680769864706460526540)) = box18116_12_gram13_run0 := by decide +kernel

private theorem box18116_12_gram13_run : box18116_12_gram1_right.bind (run row18116Orientation.signs 8 0x93209286908680769864706460526540) = box18116_12_gram13_run0 :=
  box18116_12_gram13_run0_eq

def box18116_12_gram13 : Tree 12 := .close 8 0x93209286908680769864706460526540
private theorem box18116_12_gram13_checked : box18116_12_gram13.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box18116_12_gram13_run (by decide +kernel)

def box18116_12_gram1 : Tree 12 := .split 15 0x502121305410321021535021213032102153213032102153213032102153 4 6 (-129650662833183) box18116_12_gram2 box18116_12_gram13
private theorem box18116_12_gram1_checked : box18116_12_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_12_gram1_run box18116_12_gram1_left_eq box18116_12_gram1_right_eq box18116_12_gram2_checked box18116_12_gram13_checked

private def box18116_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram0_right.bind (run row18116Orientation.signs 29 0x92636397976361526532639797634210321063979763215360525021213032106397976321532130321063979763215321303210639721536320))).map Grid.toRows)
private def box18116_12_gram14_run0 : Option (Grid 12) := box18116_12_gram14_run0Rows.map Grid.ofRows
private theorem box18116_12_gram14_run0_eq : (box18116_12_gram0_right.bind (run row18116Orientation.signs 29 0x92636397976361526532639797634210321063979763215360525021213032106397976321532130321063979763215321303210639721536320)) = box18116_12_gram14_run0 := by decide +kernel

private theorem box18116_12_gram14_run : box18116_12_gram0_right.bind (run row18116Orientation.signs 29 0x92636397976361526532639797634210321063979763215360525021213032106397976321532130321063979763215321303210639721536320) = box18116_12_gram14_run0 :=
  box18116_12_gram14_run0_eq

private def box18116_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram14_run0 0 0 4 6 (-129650662833183) false).map Grid.toRows)
private def box18116_12_gram14_left : Option (Grid 12) := box18116_12_gram14_leftRows.map Grid.ofRows
private theorem box18116_12_gram14_left_eq : splitChild? row18116Orientation.signs box18116_12_gram14_run0 0 0 4 6 (-129650662833183) false = box18116_12_gram14_left := by decide +kernel

private def box18116_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram14_run0 0 0 4 6 (-129650662833183) true).map Grid.toRows)
private def box18116_12_gram14_right : Option (Grid 12) := box18116_12_gram14_rightRows.map Grid.ofRows
private theorem box18116_12_gram14_right_eq : splitChild? row18116Orientation.signs box18116_12_gram14_run0 0 0 4 6 (-129650662833183) true = box18116_12_gram14_right := by decide +kernel

private theorem box18116_12_gram15_run : box18116_12_gram14_left.bind (run row18116Orientation.signs 0 0x0) = box18116_12_gram14_left :=
  run_from_zero row18116Orientation.signs 0 box18116_12_gram14_left

private def box18116_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram14_left 0 0 0 6 (146723565450437) false).map Grid.toRows)
private def box18116_12_gram15_left : Option (Grid 12) := box18116_12_gram15_leftRows.map Grid.ofRows
private theorem box18116_12_gram15_left_eq : splitChild? row18116Orientation.signs box18116_12_gram14_left 0 0 0 6 (146723565450437) false = box18116_12_gram15_left := by decide +kernel

private def box18116_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram14_left 0 0 0 6 (146723565450437) true).map Grid.toRows)
private def box18116_12_gram15_right : Option (Grid 12) := box18116_12_gram15_rightRows.map Grid.ofRows
private theorem box18116_12_gram15_right_eq : splitChild? row18116Orientation.signs box18116_12_gram14_left 0 0 0 6 (146723565450437) true = box18116_12_gram15_right := by decide +kernel

private theorem box18116_12_gram16_run : box18116_12_gram15_left.bind (run row18116Orientation.signs 0 0x0) = box18116_12_gram15_left :=
  run_from_zero row18116Orientation.signs 0 box18116_12_gram15_left

private def box18116_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram15_left 0 0 4 6 (-169120606380912) false).map Grid.toRows)
private def box18116_12_gram16_left : Option (Grid 12) := box18116_12_gram16_leftRows.map Grid.ofRows
private theorem box18116_12_gram16_left_eq : splitChild? row18116Orientation.signs box18116_12_gram15_left 0 0 4 6 (-169120606380912) false = box18116_12_gram16_left := by decide +kernel

private def box18116_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram15_left 0 0 4 6 (-169120606380912) true).map Grid.toRows)
private def box18116_12_gram16_right : Option (Grid 12) := box18116_12_gram16_rightRows.map Grid.ofRows
private theorem box18116_12_gram16_right_eq : splitChild? row18116Orientation.signs box18116_12_gram15_left 0 0 4 6 (-169120606380912) true = box18116_12_gram16_right := by decide +kernel

private def box18116_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram16_left.bind (run row18116Orientation.signs 4 0x8296986492636340))).map Grid.toRows)
private def box18116_12_gram17_run0 : Option (Grid 12) := box18116_12_gram17_run0Rows.map Grid.ofRows
private theorem box18116_12_gram17_run0_eq : (box18116_12_gram16_left.bind (run row18116Orientation.signs 4 0x8296986492636340)) = box18116_12_gram17_run0 := by decide +kernel

private theorem box18116_12_gram17_run : box18116_12_gram16_left.bind (run row18116Orientation.signs 4 0x8296986492636340) = box18116_12_gram17_run0 :=
  box18116_12_gram17_run0_eq

private def box18116_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram17_run0 0 0 0 6 (126701266656801) false).map Grid.toRows)
private def box18116_12_gram17_left : Option (Grid 12) := box18116_12_gram17_leftRows.map Grid.ofRows
private theorem box18116_12_gram17_left_eq : splitChild? row18116Orientation.signs box18116_12_gram17_run0 0 0 0 6 (126701266656801) false = box18116_12_gram17_left := by decide +kernel

private def box18116_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_12_gram17_run0 0 0 0 6 (126701266656801) true).map Grid.toRows)
private def box18116_12_gram17_right : Option (Grid 12) := box18116_12_gram17_rightRows.map Grid.ofRows
private theorem box18116_12_gram17_right_eq : splitChild? row18116Orientation.signs box18116_12_gram17_run0 0 0 0 6 (126701266656801) true = box18116_12_gram17_right := by decide +kernel

private def box18116_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram17_left.bind (run row18116Orientation.signs 30 0x402121402130421032104286214382713240723021304286726370438290748098403240428680628271807182907260926372639063706380626340))).map Grid.toRows)
private def box18116_12_gram18_run0 : Option (Grid 12) := box18116_12_gram18_run0Rows.map Grid.ofRows
private theorem box18116_12_gram18_run0_eq : (box18116_12_gram17_left.bind (run row18116Orientation.signs 30 0x402121402130421032104286214382713240723021304286726370438290748098403240428680628271807182907260926372639063706380626340)) = box18116_12_gram18_run0 := by decide +kernel

private theorem box18116_12_gram18_run : box18116_12_gram17_left.bind (run row18116Orientation.signs 30 0x402121402130421032104286214382713240723021304286726370438290748098403240428680628271807182907260926372639063706380626340) = box18116_12_gram18_run0 :=
  box18116_12_gram18_run0_eq

def box18116_12_gram18 : Tree 12 := .close 30 0x402121402130421032104286214382713240723021304286726370438290748098403240428680628271807182907260926372639063706380626340
private theorem box18116_12_gram18_checked : box18116_12_gram18.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box18116_12_gram18_run (by decide +kernel)

private def box18116_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram17_right.bind (run row18116Orientation.signs 32 0x72a8a28772a5a765a274756372637243a6526532423182907480984032402130421075ba4286b5632153a7438062a352827180713240a3b7b697b39742868276a265a7b49763746392637263906370639062653263406320))).map Grid.toRows)
private def box18116_12_gram19_run0 : Option (Grid 12) := box18116_12_gram19_run0Rows.map Grid.ofRows
private theorem box18116_12_gram19_run0_eq : (box18116_12_gram17_right.bind (run row18116Orientation.signs 32 0x72a8a28772a5a765a274756372637243a6526532423182907480984032402130421075ba4286b5632153a7438062a352827180713240a3b7b697b39742868276a265a7b49763746392637263906370639062653263406320)) = box18116_12_gram19_run0 := by decide +kernel

private def box18116_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram19_run0.bind (run row18116Orientation.signs 12 0x72a8a28772a5a765a274756372637243a652653242318290))).map Grid.toRows)
private def box18116_12_gram19_run32 : Option (Grid 12) := box18116_12_gram19_run32Rows.map Grid.ofRows
private theorem box18116_12_gram19_run32_eq : (box18116_12_gram19_run0.bind (run row18116Orientation.signs 12 0x72a8a28772a5a765a274756372637243a652653242318290)) = box18116_12_gram19_run32 := by decide +kernel

private theorem box18116_12_gram19_run : box18116_12_gram17_right.bind (run row18116Orientation.signs 44 0x72a8a28772a5a765a274756372637243a6526532423182907480984032402130421075ba4286b5632153a7438062a352827180713240a3b7b697b39742868276a265a7b49763746392637263906370639062653263406320) = box18116_12_gram19_run32 :=
  run_from_eq row18116Orientation.signs 32 12 0x72a8a28772a5a765a274756372637243a6526532423182907480984032402130421075ba4286b5632153a7438062a352827180713240a3b7b697b39742868276a265a7b49763746392637263906370639062653263406320 box18116_12_gram19_run0_eq (box18116_12_gram19_run32_eq)

def box18116_12_gram19 : Tree 12 := .close 44 0x72a8a28772a5a765a274756372637243a6526532423182907480984032402130421075ba4286b5632153a7438062a352827180713240a3b7b697b39742868276a265a7b49763746392637263906370639062653263406320
private theorem box18116_12_gram19_checked : box18116_12_gram19.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box18116_12_gram19_run (by decide +kernel)

def box18116_12_gram17 : Tree 12 := .split 4 0x8296986492636340 0 6 (126701266656801) box18116_12_gram18 box18116_12_gram19
private theorem box18116_12_gram17_checked : box18116_12_gram17.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box18116_12_gram17_run box18116_12_gram17_left_eq box18116_12_gram17_right_eq box18116_12_gram18_checked box18116_12_gram19_checked

private def box18116_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram16_right.bind (run row18116Orientation.signs 7 0x6420428682949264429698644260))).map Grid.toRows)
private def box18116_12_gram20_run0 : Option (Grid 12) := box18116_12_gram20_run0Rows.map Grid.ofRows
private theorem box18116_12_gram20_run0_eq : (box18116_12_gram16_right.bind (run row18116Orientation.signs 7 0x6420428682949264429698644260)) = box18116_12_gram20_run0 := by decide +kernel

private theorem box18116_12_gram20_run : box18116_12_gram16_right.bind (run row18116Orientation.signs 7 0x6420428682949264429698644260) = box18116_12_gram20_run0 :=
  box18116_12_gram20_run0_eq

def box18116_12_gram20 : Tree 12 := .close 7 0x6420428682949264429698644260
private theorem box18116_12_gram20_checked : box18116_12_gram20.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box18116_12_gram20_run (by decide +kernel)

def box18116_12_gram16 : Tree 12 := .split 0 0x0 4 6 (-169120606380912) box18116_12_gram17 box18116_12_gram20
private theorem box18116_12_gram16_checked : box18116_12_gram16.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box18116_12_gram16_run box18116_12_gram16_left_eq box18116_12_gram16_right_eq box18116_12_gram17_checked box18116_12_gram20_checked

private def box18116_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram15_right.bind (run row18116Orientation.signs 15 0x312032a5a265a653653221505310a3b7b397b376a7b4b693746350626320))).map Grid.toRows)
private def box18116_12_gram21_run0 : Option (Grid 12) := box18116_12_gram21_run0Rows.map Grid.ofRows
private theorem box18116_12_gram21_run0_eq : (box18116_12_gram15_right.bind (run row18116Orientation.signs 15 0x312032a5a265a653653221505310a3b7b397b376a7b4b693746350626320)) = box18116_12_gram21_run0 := by decide +kernel

private theorem box18116_12_gram21_run : box18116_12_gram15_right.bind (run row18116Orientation.signs 15 0x312032a5a265a653653221505310a3b7b397b376a7b4b693746350626320) = box18116_12_gram21_run0 :=
  box18116_12_gram21_run0_eq

def box18116_12_gram21 : Tree 12 := .close 15 0x312032a5a265a653653221505310a3b7b397b376a7b4b693746350626320
private theorem box18116_12_gram21_checked : box18116_12_gram21.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box18116_12_gram21_run (by decide +kernel)

def box18116_12_gram15 : Tree 12 := .split 0 0x0 0 6 (146723565450437) box18116_12_gram16 box18116_12_gram21
private theorem box18116_12_gram15_checked : box18116_12_gram15.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box18116_12_gram15_run box18116_12_gram15_left_eq box18116_12_gram15_right_eq box18116_12_gram16_checked box18116_12_gram21_checked

private def box18116_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_12_gram14_right.bind (run row18116Orientation.signs 7 0x4296928682949864926363416140))).map Grid.toRows)
private def box18116_12_gram22_run0 : Option (Grid 12) := box18116_12_gram22_run0Rows.map Grid.ofRows
private theorem box18116_12_gram22_run0_eq : (box18116_12_gram14_right.bind (run row18116Orientation.signs 7 0x4296928682949864926363416140)) = box18116_12_gram22_run0 := by decide +kernel

private theorem box18116_12_gram22_run : box18116_12_gram14_right.bind (run row18116Orientation.signs 7 0x4296928682949864926363416140) = box18116_12_gram22_run0 :=
  box18116_12_gram22_run0_eq

def box18116_12_gram22 : Tree 12 := .close 7 0x4296928682949864926363416140
private theorem box18116_12_gram22_checked : box18116_12_gram22.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box18116_12_gram22_run (by decide +kernel)

def box18116_12_gram14 : Tree 12 := .split 29 0x92636397976361526532639797634210321063979763215360525021213032106397976321532130321063979763215321303210639721536320 4 6 (-129650662833183) box18116_12_gram15 box18116_12_gram22
private theorem box18116_12_gram14_checked : box18116_12_gram14.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box18116_12_gram14_run box18116_12_gram14_left_eq box18116_12_gram14_right_eq box18116_12_gram15_checked box18116_12_gram22_checked

def box18116_12_gram0 : Tree 12 := .split 22 0x42312130321021532130321042302130321098a4a394749342532153904354a1837132518041723021303210 0 6 (106678967863166) box18116_12_gram1 box18116_12_gram14
private theorem box18116_12_gram0_checked : box18116_12_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_12_start = true :=
  Tree.checkToFrom_split_eq box18116_12_gram0_run box18116_12_gram0_left_eq box18116_12_gram0_right_eq box18116_12_gram1_checked box18116_12_gram14_checked

def box18116_12 : CoherenceTree 12 := .box box18116_12_gram0

theorem box18116_12_checked : box18116_12.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box18116_12_gram0)
    box18116_12_start_eq box18116_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
