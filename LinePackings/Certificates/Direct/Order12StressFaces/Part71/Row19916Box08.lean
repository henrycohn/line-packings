module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19916 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19916_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19916Pattern row19916Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box19916_8_start : Option (Grid 12) := box19916_8_startRows.map Grid.ofRows
private theorem box19916_8_start_eq : (some (angleStart row19916Pattern row19916Cuts (206743370393976, 207112806300908))) = box19916_8_start := by decide +kernel

private def box19916_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_8_start.bind (run row19916Orientation.signs 13 0x215321303210215321303210215321303210215321303210b175))).map Grid.toRows)
private def box19916_8_gram0_run0 : Option (Grid 12) := box19916_8_gram0_run0Rows.map Grid.ofRows
private theorem box19916_8_gram0_run0_eq : (box19916_8_start.bind (run row19916Orientation.signs 13 0x215321303210215321303210215321303210215321303210b175)) = box19916_8_gram0_run0 := by decide +kernel

private theorem box19916_8_gram0_run : box19916_8_start.bind (run row19916Orientation.signs 13 0x215321303210215321303210215321303210215321303210b175) = box19916_8_gram0_run0 :=
  box19916_8_gram0_run0_eq

private def box19916_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_8_gram0_run0 0 0 1 9 (114671920349500) false).map Grid.toRows)
private def box19916_8_gram0_left : Option (Grid 12) := box19916_8_gram0_leftRows.map Grid.ofRows
private theorem box19916_8_gram0_left_eq : splitChild? row19916Orientation.signs box19916_8_gram0_run0 0 0 1 9 (114671920349500) false = box19916_8_gram0_left := by decide +kernel

private def box19916_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_8_gram0_run0 0 0 1 9 (114671920349500) true).map Grid.toRows)
private def box19916_8_gram0_right : Option (Grid 12) := box19916_8_gram0_rightRows.map Grid.ofRows
private theorem box19916_8_gram0_right_eq : splitChild? row19916Orientation.signs box19916_8_gram0_run0 0 0 1 9 (114671920349500) true = box19916_8_gram0_right := by decide +kernel

private def box19916_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_8_gram0_left.bind (run row19916Orientation.signs 4 0x21b5b19292b1b291))).map Grid.toRows)
private def box19916_8_gram1_run0 : Option (Grid 12) := box19916_8_gram1_run0Rows.map Grid.ofRows
private theorem box19916_8_gram1_run0_eq : (box19916_8_gram0_left.bind (run row19916Orientation.signs 4 0x21b5b19292b1b291)) = box19916_8_gram1_run0 := by decide +kernel

private theorem box19916_8_gram1_run : box19916_8_gram0_left.bind (run row19916Orientation.signs 4 0x21b5b19292b1b291) = box19916_8_gram1_run0 :=
  box19916_8_gram1_run0_eq

def box19916_8_gram1 : Tree 12 := .close 4 0x21b5b19292b1b291
private theorem box19916_8_gram1_checked : box19916_8_gram1.checkToFrom row19916Orientation.signs (fun _ => false) box19916_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box19916_8_gram1_run (by decide +kernel)

private def box19916_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_8_gram0_right.bind (run row19916Orientation.signs 18 0xb26561526532213032102153603221303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19916_8_gram2_run0 : Option (Grid 12) := box19916_8_gram2_run0Rows.map Grid.ofRows
private theorem box19916_8_gram2_run0_eq : (box19916_8_gram0_right.bind (run row19916Orientation.signs 18 0xb26561526532213032102153603221303210215321303210215321303210215321303210)) = box19916_8_gram2_run0 := by decide +kernel

private theorem box19916_8_gram2_run : box19916_8_gram0_right.bind (run row19916Orientation.signs 18 0xb26561526532213032102153603221303210215321303210215321303210215321303210) = box19916_8_gram2_run0 :=
  box19916_8_gram2_run0_eq

private def box19916_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_8_gram2_run0 0 0 1 8 (116833522949415) false).map Grid.toRows)
private def box19916_8_gram2_left : Option (Grid 12) := box19916_8_gram2_leftRows.map Grid.ofRows
private theorem box19916_8_gram2_left_eq : splitChild? row19916Orientation.signs box19916_8_gram2_run0 0 0 1 8 (116833522949415) false = box19916_8_gram2_left := by decide +kernel

private def box19916_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_8_gram2_run0 0 0 1 8 (116833522949415) true).map Grid.toRows)
private def box19916_8_gram2_right : Option (Grid 12) := box19916_8_gram2_rightRows.map Grid.ofRows
private theorem box19916_8_gram2_right_eq : splitChild? row19916Orientation.signs box19916_8_gram2_run0 0 0 1 8 (116833522949415) true = box19916_8_gram2_right := by decide +kernel

private theorem box19916_8_gram3_run : box19916_8_gram2_left.bind (run row19916Orientation.signs 0 0x0) = box19916_8_gram2_left :=
  run_from_zero row19916Orientation.signs 0 box19916_8_gram2_left

private def box19916_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_8_gram2_left 0 0 1 9 (160892363325204) false).map Grid.toRows)
private def box19916_8_gram3_left : Option (Grid 12) := box19916_8_gram3_leftRows.map Grid.ofRows
private theorem box19916_8_gram3_left_eq : splitChild? row19916Orientation.signs box19916_8_gram2_left 0 0 1 9 (160892363325204) false = box19916_8_gram3_left := by decide +kernel

private def box19916_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_8_gram2_left 0 0 1 9 (160892363325204) true).map Grid.toRows)
private def box19916_8_gram3_right : Option (Grid 12) := box19916_8_gram3_rightRows.map Grid.ofRows
private theorem box19916_8_gram3_right_eq : splitChild? row19916Orientation.signs box19916_8_gram2_left 0 0 1 9 (160892363325204) true = box19916_8_gram3_right := by decide +kernel

private def box19916_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_8_gram3_left.bind (run row19916Orientation.signs 5 0x10525032326150616198))).map Grid.toRows)
private def box19916_8_gram4_run0 : Option (Grid 12) := box19916_8_gram4_run0Rows.map Grid.ofRows
private theorem box19916_8_gram4_run0_eq : (box19916_8_gram3_left.bind (run row19916Orientation.signs 5 0x10525032326150616198)) = box19916_8_gram4_run0 := by decide +kernel

private theorem box19916_8_gram4_run : box19916_8_gram3_left.bind (run row19916Orientation.signs 5 0x10525032326150616198) = box19916_8_gram4_run0 :=
  box19916_8_gram4_run0_eq

def box19916_8_gram4 : Tree 12 := .close 5 0x10525032326150616198
private theorem box19916_8_gram4_checked : box19916_8_gram4.checkToFrom row19916Orientation.signs (fun _ => false) box19916_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box19916_8_gram4_run (by decide +kernel)

private def box19916_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_8_gram3_right.bind (run row19916Orientation.signs 2 0x90319381))).map Grid.toRows)
private def box19916_8_gram5_run0 : Option (Grid 12) := box19916_8_gram5_run0Rows.map Grid.ofRows
private theorem box19916_8_gram5_run0_eq : (box19916_8_gram3_right.bind (run row19916Orientation.signs 2 0x90319381)) = box19916_8_gram5_run0 := by decide +kernel

private theorem box19916_8_gram5_run : box19916_8_gram3_right.bind (run row19916Orientation.signs 2 0x90319381) = box19916_8_gram5_run0 :=
  box19916_8_gram5_run0_eq

private def box19916_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_8_gram5_run0 0 0 1 8 (71693881273668) false).map Grid.toRows)
private def box19916_8_gram5_left : Option (Grid 12) := box19916_8_gram5_leftRows.map Grid.ofRows
private theorem box19916_8_gram5_left_eq : splitChild? row19916Orientation.signs box19916_8_gram5_run0 0 0 1 8 (71693881273668) false = box19916_8_gram5_left := by decide +kernel

private def box19916_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_8_gram5_run0 0 0 1 8 (71693881273668) true).map Grid.toRows)
private def box19916_8_gram5_right : Option (Grid 12) := box19916_8_gram5_rightRows.map Grid.ofRows
private theorem box19916_8_gram5_right_eq : splitChild? row19916Orientation.signs box19916_8_gram5_run0 0 0 1 8 (71693881273668) true = box19916_8_gram5_right := by decide +kernel

private def box19916_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_8_gram5_left.bind (run row19916Orientation.signs 6 0x105250325361326150616183))).map Grid.toRows)
private def box19916_8_gram6_run0 : Option (Grid 12) := box19916_8_gram6_run0Rows.map Grid.ofRows
private theorem box19916_8_gram6_run0_eq : (box19916_8_gram5_left.bind (run row19916Orientation.signs 6 0x105250325361326150616183)) = box19916_8_gram6_run0 := by decide +kernel

private theorem box19916_8_gram6_run : box19916_8_gram5_left.bind (run row19916Orientation.signs 6 0x105250325361326150616183) = box19916_8_gram6_run0 :=
  box19916_8_gram6_run0_eq

def box19916_8_gram6 : Tree 12 := .close 6 0x105250325361326150616183
private theorem box19916_8_gram6_checked : box19916_8_gram6.checkToFrom row19916Orientation.signs (fun _ => false) box19916_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box19916_8_gram6_run (by decide +kernel)

private def box19916_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_8_gram5_right.bind (run row19916Orientation.signs 12 0x819661323261213061203210216360316120619860988031))).map Grid.toRows)
private def box19916_8_gram7_run0 : Option (Grid 12) := box19916_8_gram7_run0Rows.map Grid.ofRows
private theorem box19916_8_gram7_run0_eq : (box19916_8_gram5_right.bind (run row19916Orientation.signs 12 0x819661323261213061203210216360316120619860988031)) = box19916_8_gram7_run0 := by decide +kernel

private theorem box19916_8_gram7_run : box19916_8_gram5_right.bind (run row19916Orientation.signs 12 0x819661323261213061203210216360316120619860988031) = box19916_8_gram7_run0 :=
  box19916_8_gram7_run0_eq

def box19916_8_gram7 : Tree 12 := .close 12 0x819661323261213061203210216360316120619860988031
private theorem box19916_8_gram7_checked : box19916_8_gram7.checkToFrom row19916Orientation.signs (fun _ => false) box19916_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box19916_8_gram7_run (by decide +kernel)

def box19916_8_gram5 : Tree 12 := .split 2 0x90319381 1 8 (71693881273668) box19916_8_gram6 box19916_8_gram7
private theorem box19916_8_gram5_checked : box19916_8_gram5.checkToFrom row19916Orientation.signs (fun _ => false) box19916_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box19916_8_gram5_run box19916_8_gram5_left_eq box19916_8_gram5_right_eq box19916_8_gram6_checked box19916_8_gram7_checked

def box19916_8_gram3 : Tree 12 := .split 0 0x0 1 9 (160892363325204) box19916_8_gram4 box19916_8_gram5
private theorem box19916_8_gram3_checked : box19916_8_gram3.checkToFrom row19916Orientation.signs (fun _ => false) box19916_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box19916_8_gram3_run box19916_8_gram3_left_eq box19916_8_gram3_right_eq box19916_8_gram4_checked box19916_8_gram5_checked

private theorem box19916_8_gram8_run : box19916_8_gram2_right.bind (run row19916Orientation.signs 0 0x0) = box19916_8_gram2_right :=
  run_from_zero row19916Orientation.signs 0 box19916_8_gram2_right

private def box19916_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_8_gram2_right 0 0 1 9 (160892363325204) false).map Grid.toRows)
private def box19916_8_gram8_left : Option (Grid 12) := box19916_8_gram8_leftRows.map Grid.ofRows
private theorem box19916_8_gram8_left_eq : splitChild? row19916Orientation.signs box19916_8_gram2_right 0 0 1 9 (160892363325204) false = box19916_8_gram8_left := by decide +kernel

private def box19916_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_8_gram2_right 0 0 1 9 (160892363325204) true).map Grid.toRows)
private def box19916_8_gram8_right : Option (Grid 12) := box19916_8_gram8_rightRows.map Grid.ofRows
private theorem box19916_8_gram8_right_eq : splitChild? row19916Orientation.signs box19916_8_gram2_right 0 0 1 9 (160892363325204) true = box19916_8_gram8_right := by decide +kernel

private def box19916_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_8_gram8_left.bind (run row19916Orientation.signs 9 0x21b5b192b291b2512130321021b9b198b192))).map Grid.toRows)
private def box19916_8_gram9_run0 : Option (Grid 12) := box19916_8_gram9_run0Rows.map Grid.ofRows
private theorem box19916_8_gram9_run0_eq : (box19916_8_gram8_left.bind (run row19916Orientation.signs 9 0x21b5b192b291b2512130321021b9b198b192)) = box19916_8_gram9_run0 := by decide +kernel

private theorem box19916_8_gram9_run : box19916_8_gram8_left.bind (run row19916Orientation.signs 9 0x21b5b192b291b2512130321021b9b198b192) = box19916_8_gram9_run0 :=
  box19916_8_gram9_run0_eq

def box19916_8_gram9 : Tree 12 := .close 9 0x21b5b192b291b2512130321021b9b198b192
private theorem box19916_8_gram9_checked : box19916_8_gram9.checkToFrom row19916Orientation.signs (fun _ => false) box19916_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box19916_8_gram9_run (by decide +kernel)

private def box19916_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_8_gram8_right.bind (run row19916Orientation.signs 4 0x9541543143919341))).map Grid.toRows)
private def box19916_8_gram10_run0 : Option (Grid 12) := box19916_8_gram10_run0Rows.map Grid.ofRows
private theorem box19916_8_gram10_run0_eq : (box19916_8_gram8_right.bind (run row19916Orientation.signs 4 0x9541543143919341)) = box19916_8_gram10_run0 := by decide +kernel

private theorem box19916_8_gram10_run : box19916_8_gram8_right.bind (run row19916Orientation.signs 4 0x9541543143919341) = box19916_8_gram10_run0 :=
  box19916_8_gram10_run0_eq

private def box19916_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_8_gram10_run0 0 0 1 8 (161973164625161) false).map Grid.toRows)
private def box19916_8_gram10_left : Option (Grid 12) := box19916_8_gram10_leftRows.map Grid.ofRows
private theorem box19916_8_gram10_left_eq : splitChild? row19916Orientation.signs box19916_8_gram10_run0 0 0 1 8 (161973164625161) false = box19916_8_gram10_left := by decide +kernel

private def box19916_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_8_gram10_run0 0 0 1 8 (161973164625161) true).map Grid.toRows)
private def box19916_8_gram10_right : Option (Grid 12) := box19916_8_gram10_rightRows.map Grid.ofRows
private theorem box19916_8_gram10_right_eq : splitChild? row19916Orientation.signs box19916_8_gram10_run0 0 0 1 8 (161973164625161) true = box19916_8_gram10_right := by decide +kernel

private def box19916_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_8_gram10_left.bind (run row19916Orientation.signs 18 0x632121303210639861988196918393526132954121303210546321634381649861988491))).map Grid.toRows)
private def box19916_8_gram11_run0 : Option (Grid 12) := box19916_8_gram11_run0Rows.map Grid.ofRows
private theorem box19916_8_gram11_run0_eq : (box19916_8_gram10_left.bind (run row19916Orientation.signs 18 0x632121303210639861988196918393526132954121303210546321634381649861988491)) = box19916_8_gram11_run0 := by decide +kernel

private theorem box19916_8_gram11_run : box19916_8_gram10_left.bind (run row19916Orientation.signs 18 0x632121303210639861988196918393526132954121303210546321634381649861988491) = box19916_8_gram11_run0 :=
  box19916_8_gram11_run0_eq

def box19916_8_gram11 : Tree 12 := .close 18 0x632121303210639861988196918393526132954121303210546321634381649861988491
private theorem box19916_8_gram11_checked : box19916_8_gram11.checkToFrom row19916Orientation.signs (fun _ => false) box19916_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box19916_8_gram11_run (by decide +kernel)

private def box19916_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_8_gram10_right.bind (run row19916Orientation.signs 9 0x918381535392935295415493953243919381))).map Grid.toRows)
private def box19916_8_gram12_run0 : Option (Grid 12) := box19916_8_gram12_run0Rows.map Grid.ofRows
private theorem box19916_8_gram12_run0_eq : (box19916_8_gram10_right.bind (run row19916Orientation.signs 9 0x918381535392935295415493953243919381)) = box19916_8_gram12_run0 := by decide +kernel

private theorem box19916_8_gram12_run : box19916_8_gram10_right.bind (run row19916Orientation.signs 9 0x918381535392935295415493953243919381) = box19916_8_gram12_run0 :=
  box19916_8_gram12_run0_eq

def box19916_8_gram12 : Tree 12 := .close 9 0x918381535392935295415493953243919381
private theorem box19916_8_gram12_checked : box19916_8_gram12.checkToFrom row19916Orientation.signs (fun _ => false) box19916_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box19916_8_gram12_run (by decide +kernel)

def box19916_8_gram10 : Tree 12 := .split 4 0x9541543143919341 1 8 (161973164625161) box19916_8_gram11 box19916_8_gram12
private theorem box19916_8_gram10_checked : box19916_8_gram10.checkToFrom row19916Orientation.signs (fun _ => false) box19916_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box19916_8_gram10_run box19916_8_gram10_left_eq box19916_8_gram10_right_eq box19916_8_gram11_checked box19916_8_gram12_checked

def box19916_8_gram8 : Tree 12 := .split 0 0x0 1 9 (160892363325204) box19916_8_gram9 box19916_8_gram10
private theorem box19916_8_gram8_checked : box19916_8_gram8.checkToFrom row19916Orientation.signs (fun _ => false) box19916_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box19916_8_gram8_run box19916_8_gram8_left_eq box19916_8_gram8_right_eq box19916_8_gram9_checked box19916_8_gram10_checked

def box19916_8_gram2 : Tree 12 := .split 18 0xb26561526532213032102153603221303210215321303210215321303210215321303210 1 8 (116833522949415) box19916_8_gram3 box19916_8_gram8
private theorem box19916_8_gram2_checked : box19916_8_gram2.checkToFrom row19916Orientation.signs (fun _ => false) box19916_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box19916_8_gram2_run box19916_8_gram2_left_eq box19916_8_gram2_right_eq box19916_8_gram3_checked box19916_8_gram8_checked

def box19916_8_gram0 : Tree 12 := .split 13 0x215321303210215321303210215321303210215321303210b175 1 9 (114671920349500) box19916_8_gram1 box19916_8_gram2
private theorem box19916_8_gram0_checked : box19916_8_gram0.checkToFrom row19916Orientation.signs (fun _ => false) box19916_8_start = true :=
  Tree.checkToFrom_split_eq box19916_8_gram0_run box19916_8_gram0_left_eq box19916_8_gram0_right_eq box19916_8_gram1_checked box19916_8_gram2_checked

def box19916_8 : CoherenceTree 12 := .box box19916_8_gram0

theorem box19916_8_checked : box19916_8.withAngles row19916Pattern row19916Orientation.signs row19916Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19916Pattern) (s := row19916Orientation.signs) (cuts := row19916Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box19916_8_gram0)
    box19916_8_start_eq box19916_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
