module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11109 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11109_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11109Pattern row11109Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11109_13_start : Option (Grid 12) := box11109_13_startRows.map Grid.ofRows
private theorem box11109_13_start_eq : (some (angleStart row11109Pattern row11109Cuts (208590549928640, 208959985835573))) = box11109_13_start := by decide +kernel

private def box11109_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_13_start.bind (run row11109Orientation.signs 2 0xa042a671))).map Grid.toRows)
private def box11109_13_gram0_run0 : Option (Grid 12) := box11109_13_gram0_run0Rows.map Grid.ofRows
private theorem box11109_13_gram0_run0_eq : (box11109_13_start.bind (run row11109Orientation.signs 2 0xa042a671)) = box11109_13_gram0_run0 := by decide +kernel

private theorem box11109_13_gram0_run : box11109_13_start.bind (run row11109Orientation.signs 2 0xa042a671) = box11109_13_gram0_run0 :=
  box11109_13_gram0_run0_eq

private def box11109_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_13_gram0_run0 0 0 5 9 (-118321138968951) false).map Grid.toRows)
private def box11109_13_gram0_left : Option (Grid 12) := box11109_13_gram0_leftRows.map Grid.ofRows
private theorem box11109_13_gram0_left_eq : splitChild? row11109Orientation.signs box11109_13_gram0_run0 0 0 5 9 (-118321138968951) false = box11109_13_gram0_left := by decide +kernel

private def box11109_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_13_gram0_run0 0 0 5 9 (-118321138968951) true).map Grid.toRows)
private def box11109_13_gram0_right : Option (Grid 12) := box11109_13_gram0_rightRows.map Grid.ofRows
private theorem box11109_13_gram0_right_eq : splitChild? row11109Orientation.signs box11109_13_gram0_run0 0 0 5 9 (-118321138968951) true = box11109_13_gram0_right := by decide +kernel

private def box11109_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_13_gram0_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5))).map Grid.toRows)
private def box11109_13_gram1_run0 : Option (Grid 12) := box11109_13_gram1_run0Rows.map Grid.ofRows
private theorem box11109_13_gram1_run0_eq : (box11109_13_gram0_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5)) = box11109_13_gram1_run0 := by decide +kernel

private theorem box11109_13_gram1_run : box11109_13_gram0_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5) = box11109_13_gram1_run0 :=
  box11109_13_gram1_run0_eq

def box11109_13_gram1 : Tree 12 := .close 5 0x85b995b898b595b898b5
private theorem box11109_13_gram1_checked : box11109_13_gram1.checkToFrom row11109Orientation.signs (fun _ => false) box11109_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box11109_13_gram1_run (by decide +kernel)

private theorem box11109_13_gram2_run : box11109_13_gram0_right.bind (run row11109Orientation.signs 0 0x0) = box11109_13_gram0_right :=
  run_from_zero row11109Orientation.signs 0 box11109_13_gram0_right

private def box11109_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_13_gram0_right 0 0 4 5 (115210183657349) false).map Grid.toRows)
private def box11109_13_gram2_left : Option (Grid 12) := box11109_13_gram2_leftRows.map Grid.ofRows
private theorem box11109_13_gram2_left_eq : splitChild? row11109Orientation.signs box11109_13_gram0_right 0 0 4 5 (115210183657349) false = box11109_13_gram2_left := by decide +kernel

private def box11109_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_13_gram0_right 0 0 4 5 (115210183657349) true).map Grid.toRows)
private def box11109_13_gram2_right : Option (Grid 12) := box11109_13_gram2_rightRows.map Grid.ofRows
private theorem box11109_13_gram2_right_eq : splitChild? row11109Orientation.signs box11109_13_gram0_right 0 0 4 5 (115210183657349) true = box11109_13_gram2_right := by decide +kernel

private theorem box11109_13_gram3_run : box11109_13_gram2_left.bind (run row11109Orientation.signs 0 0x0) = box11109_13_gram2_left :=
  run_from_zero row11109Orientation.signs 0 box11109_13_gram2_left

private def box11109_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_13_gram2_left 0 0 5 9 (-73001715535640) false).map Grid.toRows)
private def box11109_13_gram3_left : Option (Grid 12) := box11109_13_gram3_leftRows.map Grid.ofRows
private theorem box11109_13_gram3_left_eq : splitChild? row11109Orientation.signs box11109_13_gram2_left 0 0 5 9 (-73001715535640) false = box11109_13_gram3_left := by decide +kernel

private def box11109_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_13_gram2_left 0 0 5 9 (-73001715535640) true).map Grid.toRows)
private def box11109_13_gram3_right : Option (Grid 12) := box11109_13_gram3_rightRows.map Grid.ofRows
private theorem box11109_13_gram3_right_eq : splitChild? row11109Orientation.signs box11109_13_gram2_left 0 0 5 9 (-73001715535640) true = box11109_13_gram3_right := by decide +kernel

private def box11109_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_13_gram3_left.bind (run row11109Orientation.signs 1 0x98b5))).map Grid.toRows)
private def box11109_13_gram4_run0 : Option (Grid 12) := box11109_13_gram4_run0Rows.map Grid.ofRows
private theorem box11109_13_gram4_run0_eq : (box11109_13_gram3_left.bind (run row11109Orientation.signs 1 0x98b5)) = box11109_13_gram4_run0 := by decide +kernel

private theorem box11109_13_gram4_run : box11109_13_gram3_left.bind (run row11109Orientation.signs 1 0x98b5) = box11109_13_gram4_run0 :=
  box11109_13_gram4_run0_eq

private def box11109_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_13_gram4_run0 0 0 4 5 (71446237879838) false).map Grid.toRows)
private def box11109_13_gram4_left : Option (Grid 12) := box11109_13_gram4_leftRows.map Grid.ofRows
private theorem box11109_13_gram4_left_eq : splitChild? row11109Orientation.signs box11109_13_gram4_run0 0 0 4 5 (71446237879838) false = box11109_13_gram4_left := by decide +kernel

private def box11109_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_13_gram4_run0 0 0 4 5 (71446237879838) true).map Grid.toRows)
private def box11109_13_gram4_right : Option (Grid 12) := box11109_13_gram4_rightRows.map Grid.ofRows
private theorem box11109_13_gram4_right_eq : splitChild? row11109Orientation.signs box11109_13_gram4_run0 0 0 4 5 (71446237879838) true = box11109_13_gram4_right := by decide +kernel

private def box11109_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_13_gram4_left.bind (run row11109Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box11109_13_gram5_run0 : Option (Grid 12) := box11109_13_gram5_run0Rows.map Grid.ofRows
private theorem box11109_13_gram5_run0_eq : (box11109_13_gram4_left.bind (run row11109Orientation.signs 1 0x84a5)) = box11109_13_gram5_run0 := by decide +kernel

private theorem box11109_13_gram5_run : box11109_13_gram4_left.bind (run row11109Orientation.signs 1 0x84a5) = box11109_13_gram5_run0 :=
  box11109_13_gram5_run0_eq

private def box11109_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_13_gram5_run0 0 0 5 9 (-95661427252296) false).map Grid.toRows)
private def box11109_13_gram5_left : Option (Grid 12) := box11109_13_gram5_leftRows.map Grid.ofRows
private theorem box11109_13_gram5_left_eq : splitChild? row11109Orientation.signs box11109_13_gram5_run0 0 0 5 9 (-95661427252296) false = box11109_13_gram5_left := by decide +kernel

private def box11109_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_13_gram5_run0 0 0 5 9 (-95661427252296) true).map Grid.toRows)
private def box11109_13_gram5_right : Option (Grid 12) := box11109_13_gram5_rightRows.map Grid.ofRows
private theorem box11109_13_gram5_right_eq : splitChild? row11109Orientation.signs box11109_13_gram5_run0 0 0 5 9 (-95661427252296) true = box11109_13_gram5_right := by decide +kernel

private def box11109_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_13_gram5_left.bind (run row11109Orientation.signs 16 0xa8658694a69886a584a5a89598b58694659495b898b5849595b898b595b898b5))).map Grid.toRows)
private def box11109_13_gram6_run0 : Option (Grid 12) := box11109_13_gram6_run0Rows.map Grid.ofRows
private theorem box11109_13_gram6_run0_eq : (box11109_13_gram5_left.bind (run row11109Orientation.signs 16 0xa8658694a69886a584a5a89598b58694659495b898b5849595b898b595b898b5)) = box11109_13_gram6_run0 := by decide +kernel

private theorem box11109_13_gram6_run : box11109_13_gram5_left.bind (run row11109Orientation.signs 16 0xa8658694a69886a584a5a89598b58694659495b898b5849595b898b595b898b5) = box11109_13_gram6_run0 :=
  box11109_13_gram6_run0_eq

def box11109_13_gram6 : Tree 12 := .close 16 0xa8658694a69886a584a5a89598b58694659495b898b5849595b898b595b898b5
private theorem box11109_13_gram6_checked : box11109_13_gram6.checkToFrom row11109Orientation.signs (fun _ => false) box11109_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box11109_13_gram6_run (by decide +kernel)

private def box11109_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_13_gram5_right.bind (run row11109Orientation.signs 7 0x64b9b49898b584a5a895b6956594))).map Grid.toRows)
private def box11109_13_gram7_run0 : Option (Grid 12) := box11109_13_gram7_run0Rows.map Grid.ofRows
private theorem box11109_13_gram7_run0_eq : (box11109_13_gram5_right.bind (run row11109Orientation.signs 7 0x64b9b49898b584a5a895b6956594)) = box11109_13_gram7_run0 := by decide +kernel

private theorem box11109_13_gram7_run : box11109_13_gram5_right.bind (run row11109Orientation.signs 7 0x64b9b49898b584a5a895b6956594) = box11109_13_gram7_run0 :=
  box11109_13_gram7_run0_eq

def box11109_13_gram7 : Tree 12 := .close 7 0x64b9b49898b584a5a895b6956594
private theorem box11109_13_gram7_checked : box11109_13_gram7.checkToFrom row11109Orientation.signs (fun _ => false) box11109_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box11109_13_gram7_run (by decide +kernel)

def box11109_13_gram5 : Tree 12 := .split 1 0x84a5 5 9 (-95661427252296) box11109_13_gram6 box11109_13_gram7
private theorem box11109_13_gram5_checked : box11109_13_gram5.checkToFrom row11109Orientation.signs (fun _ => false) box11109_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11109_13_gram5_run box11109_13_gram5_left_eq box11109_13_gram5_right_eq box11109_13_gram6_checked box11109_13_gram7_checked

private def box11109_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_13_gram4_right.bind (run row11109Orientation.signs 6 0x928484a5a852a25484525042))).map Grid.toRows)
private def box11109_13_gram8_run0 : Option (Grid 12) := box11109_13_gram8_run0Rows.map Grid.ofRows
private theorem box11109_13_gram8_run0_eq : (box11109_13_gram4_right.bind (run row11109Orientation.signs 6 0x928484a5a852a25484525042)) = box11109_13_gram8_run0 := by decide +kernel

private theorem box11109_13_gram8_run : box11109_13_gram4_right.bind (run row11109Orientation.signs 6 0x928484a5a852a25484525042) = box11109_13_gram8_run0 :=
  box11109_13_gram8_run0_eq

private def box11109_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_13_gram8_run0 0 0 5 9 (-95661427252296) false).map Grid.toRows)
private def box11109_13_gram8_left : Option (Grid 12) := box11109_13_gram8_leftRows.map Grid.ofRows
private theorem box11109_13_gram8_left_eq : splitChild? row11109Orientation.signs box11109_13_gram8_run0 0 0 5 9 (-95661427252296) false = box11109_13_gram8_left := by decide +kernel

private def box11109_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_13_gram8_run0 0 0 5 9 (-95661427252296) true).map Grid.toRows)
private def box11109_13_gram8_right : Option (Grid 12) := box11109_13_gram8_rightRows.map Grid.ofRows
private theorem box11109_13_gram8_right_eq : splitChild? row11109Orientation.signs box11109_13_gram8_run0 0 0 5 9 (-95661427252296) true = box11109_13_gram8_right := by decide +kernel

private def box11109_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_13_gram8_left.bind (run row11109Orientation.signs 19 0x6498849698b584a5846586948654a89095b8a09798b58495908295b8709898b5659490829052))).map Grid.toRows)
private def box11109_13_gram9_run0 : Option (Grid 12) := box11109_13_gram9_run0Rows.map Grid.ofRows
private theorem box11109_13_gram9_run0_eq : (box11109_13_gram8_left.bind (run row11109Orientation.signs 19 0x6498849698b584a5846586948654a89095b8a09798b58495908295b8709898b5659490829052)) = box11109_13_gram9_run0 := by decide +kernel

private theorem box11109_13_gram9_run : box11109_13_gram8_left.bind (run row11109Orientation.signs 19 0x6498849698b584a5846586948654a89095b8a09798b58495908295b8709898b5659490829052) = box11109_13_gram9_run0 :=
  box11109_13_gram9_run0_eq

def box11109_13_gram9 : Tree 12 := .close 19 0x6498849698b584a5846586948654a89095b8a09798b58495908295b8709898b5659490829052
private theorem box11109_13_gram9_checked : box11109_13_gram9.checkToFrom row11109Orientation.signs (fun _ => false) box11109_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box11109_13_gram9_run (by decide +kernel)

private def box11109_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_13_gram8_right.bind (run row11109Orientation.signs 8 0x9862864292a8429898b584a582a5a895))).map Grid.toRows)
private def box11109_13_gram10_run0 : Option (Grid 12) := box11109_13_gram10_run0Rows.map Grid.ofRows
private theorem box11109_13_gram10_run0_eq : (box11109_13_gram8_right.bind (run row11109Orientation.signs 8 0x9862864292a8429898b584a582a5a895)) = box11109_13_gram10_run0 := by decide +kernel

private theorem box11109_13_gram10_run : box11109_13_gram8_right.bind (run row11109Orientation.signs 8 0x9862864292a8429898b584a582a5a895) = box11109_13_gram10_run0 :=
  box11109_13_gram10_run0_eq

def box11109_13_gram10 : Tree 12 := .close 8 0x9862864292a8429898b584a582a5a895
private theorem box11109_13_gram10_checked : box11109_13_gram10.checkToFrom row11109Orientation.signs (fun _ => false) box11109_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box11109_13_gram10_run (by decide +kernel)

def box11109_13_gram8 : Tree 12 := .split 6 0x928484a5a852a25484525042 5 9 (-95661427252296) box11109_13_gram9 box11109_13_gram10
private theorem box11109_13_gram8_checked : box11109_13_gram8.checkToFrom row11109Orientation.signs (fun _ => false) box11109_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box11109_13_gram8_run box11109_13_gram8_left_eq box11109_13_gram8_right_eq box11109_13_gram9_checked box11109_13_gram10_checked

def box11109_13_gram4 : Tree 12 := .split 1 0x98b5 4 5 (71446237879838) box11109_13_gram5 box11109_13_gram8
private theorem box11109_13_gram4_checked : box11109_13_gram4.checkToFrom row11109Orientation.signs (fun _ => false) box11109_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box11109_13_gram4_run box11109_13_gram4_left_eq box11109_13_gram4_right_eq box11109_13_gram5_checked box11109_13_gram8_checked

private def box11109_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_13_gram3_right.bind (run row11109Orientation.signs 27 0xa296a694a697a985928595b898b598a595b898b598a595b898b598a595b898b598a595b898a5a895a8b998a5a875879575a9759698b5))).map Grid.toRows)
private def box11109_13_gram11_run0 : Option (Grid 12) := box11109_13_gram11_run0Rows.map Grid.ofRows
private theorem box11109_13_gram11_run0_eq : (box11109_13_gram3_right.bind (run row11109Orientation.signs 27 0xa296a694a697a985928595b898b598a595b898b598a595b898b598a595b898b598a595b898a5a895a8b998a5a875879575a9759698b5)) = box11109_13_gram11_run0 := by decide +kernel

private theorem box11109_13_gram11_run : box11109_13_gram3_right.bind (run row11109Orientation.signs 27 0xa296a694a697a985928595b898b598a595b898b598a595b898b598a595b898b598a595b898a5a895a8b998a5a875879575a9759698b5) = box11109_13_gram11_run0 :=
  box11109_13_gram11_run0_eq

def box11109_13_gram11 : Tree 12 := .close 27 0xa296a694a697a985928595b898b598a595b898b598a595b898b598a595b898b598a595b898a5a895a8b998a5a875879575a9759698b5
private theorem box11109_13_gram11_checked : box11109_13_gram11.checkToFrom row11109Orientation.signs (fun _ => false) box11109_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box11109_13_gram11_run (by decide +kernel)

def box11109_13_gram3 : Tree 12 := .split 0 0x0 5 9 (-73001715535640) box11109_13_gram4 box11109_13_gram11
private theorem box11109_13_gram3_checked : box11109_13_gram3.checkToFrom row11109Orientation.signs (fun _ => false) box11109_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11109_13_gram3_run box11109_13_gram3_left_eq box11109_13_gram3_right_eq box11109_13_gram4_checked box11109_13_gram11_checked

private def box11109_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_13_gram2_right.bind (run row11109Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11109_13_gram12_run0 : Option (Grid 12) := box11109_13_gram12_run0Rows.map Grid.ofRows
private theorem box11109_13_gram12_run0_eq : (box11109_13_gram2_right.bind (run row11109Orientation.signs 1 0x42a5)) = box11109_13_gram12_run0 := by decide +kernel

private theorem box11109_13_gram12_run : box11109_13_gram2_right.bind (run row11109Orientation.signs 1 0x42a5) = box11109_13_gram12_run0 :=
  box11109_13_gram12_run0_eq

def box11109_13_gram12 : Tree 12 := .close 1 0x42a5
private theorem box11109_13_gram12_checked : box11109_13_gram12.checkToFrom row11109Orientation.signs (fun _ => false) box11109_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box11109_13_gram12_run (by decide +kernel)

def box11109_13_gram2 : Tree 12 := .split 0 0x0 4 5 (115210183657349) box11109_13_gram3 box11109_13_gram12
private theorem box11109_13_gram2_checked : box11109_13_gram2.checkToFrom row11109Orientation.signs (fun _ => false) box11109_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11109_13_gram2_run box11109_13_gram2_left_eq box11109_13_gram2_right_eq box11109_13_gram3_checked box11109_13_gram12_checked

def box11109_13_gram0 : Tree 12 := .split 2 0xa042a671 5 9 (-118321138968951) box11109_13_gram1 box11109_13_gram2
private theorem box11109_13_gram0_checked : box11109_13_gram0.checkToFrom row11109Orientation.signs (fun _ => false) box11109_13_start = true :=
  Tree.checkToFrom_split_eq box11109_13_gram0_run box11109_13_gram0_left_eq box11109_13_gram0_right_eq box11109_13_gram1_checked box11109_13_gram2_checked

def box11109_13 : CoherenceTree 12 := .box box11109_13_gram0

theorem box11109_13_checked : box11109_13.withAngles row11109Pattern row11109Orientation.signs row11109Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11109Pattern) (s := row11109Orientation.signs) (cuts := row11109Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11109_13_gram0)
    box11109_13_start_eq box11109_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
