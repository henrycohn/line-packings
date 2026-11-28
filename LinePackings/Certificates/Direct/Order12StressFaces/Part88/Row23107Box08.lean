module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23107 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23107_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23107Pattern row23107Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box23107_8_start : Option (Grid 12) := box23107_8_startRows.map Grid.ofRows
private theorem box23107_8_start_eq : (some (angleStart row23107Pattern row23107Cuts (206743370393976, 207112806300908))) = box23107_8_start := by decide +kernel

private theorem box23107_8_gram0_run : box23107_8_start.bind (run row23107Orientation.signs 0 0x0) = box23107_8_start :=
  run_from_zero row23107Orientation.signs 0 box23107_8_start

private def box23107_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_8_start 0 0 0 7 (136982901324320) false).map Grid.toRows)
private def box23107_8_gram0_left : Option (Grid 12) := box23107_8_gram0_leftRows.map Grid.ofRows
private theorem box23107_8_gram0_left_eq : splitChild? row23107Orientation.signs box23107_8_start 0 0 0 7 (136982901324320) false = box23107_8_gram0_left := by decide +kernel

private def box23107_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_8_start 0 0 0 7 (136982901324320) true).map Grid.toRows)
private def box23107_8_gram0_right : Option (Grid 12) := box23107_8_gram0_rightRows.map Grid.ofRows
private theorem box23107_8_gram0_right_eq : splitChild? row23107Orientation.signs box23107_8_start 0 0 0 7 (136982901324320) true = box23107_8_gram0_right := by decide +kernel

private def box23107_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_8_gram0_left.bind (run row23107Orientation.signs 10 0x3210703221303210502121303210216021303210))).map Grid.toRows)
private def box23107_8_gram1_run0 : Option (Grid 12) := box23107_8_gram1_run0Rows.map Grid.ofRows
private theorem box23107_8_gram1_run0_eq : (box23107_8_gram0_left.bind (run row23107Orientation.signs 10 0x3210703221303210502121303210216021303210)) = box23107_8_gram1_run0 := by decide +kernel

private theorem box23107_8_gram1_run : box23107_8_gram0_left.bind (run row23107Orientation.signs 10 0x3210703221303210502121303210216021303210) = box23107_8_gram1_run0 :=
  box23107_8_gram1_run0_eq

private def box23107_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_8_gram1_run0 0 0 0 7 (101918056998254) false).map Grid.toRows)
private def box23107_8_gram1_left : Option (Grid 12) := box23107_8_gram1_leftRows.map Grid.ofRows
private theorem box23107_8_gram1_left_eq : splitChild? row23107Orientation.signs box23107_8_gram1_run0 0 0 0 7 (101918056998254) false = box23107_8_gram1_left := by decide +kernel

private def box23107_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_8_gram1_run0 0 0 0 7 (101918056998254) true).map Grid.toRows)
private def box23107_8_gram1_right : Option (Grid 12) := box23107_8_gram1_rightRows.map Grid.ofRows
private theorem box23107_8_gram1_right_eq : splitChild? row23107Orientation.signs box23107_8_gram1_run0 0 0 0 7 (101918056998254) true = box23107_8_gram1_right := by decide +kernel

private def box23107_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_8_gram1_left.bind (run row23107Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23107_8_gram2_run0 : Option (Grid 12) := box23107_8_gram2_run0Rows.map Grid.ofRows
private theorem box23107_8_gram2_run0_eq : (box23107_8_gram1_left.bind (run row23107Orientation.signs 4 0x7531537071307320)) = box23107_8_gram2_run0 := by decide +kernel

private theorem box23107_8_gram2_run : box23107_8_gram1_left.bind (run row23107Orientation.signs 4 0x7531537071307320) = box23107_8_gram2_run0 :=
  box23107_8_gram2_run0_eq

def box23107_8_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23107_8_gram2_checked : box23107_8_gram2.checkToFrom row23107Orientation.signs (fun _ => false) box23107_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box23107_8_gram2_run (by decide +kernel)

private def box23107_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_8_gram1_right.bind (run row23107Orientation.signs 14 0x21602130605250737532735171307351713073517130738573517120))).map Grid.toRows)
private def box23107_8_gram3_run0 : Option (Grid 12) := box23107_8_gram3_run0Rows.map Grid.ofRows
private theorem box23107_8_gram3_run0_eq : (box23107_8_gram1_right.bind (run row23107Orientation.signs 14 0x21602130605250737532735171307351713073517130738573517120)) = box23107_8_gram3_run0 := by decide +kernel

private theorem box23107_8_gram3_run : box23107_8_gram1_right.bind (run row23107Orientation.signs 14 0x21602130605250737532735171307351713073517130738573517120) = box23107_8_gram3_run0 :=
  box23107_8_gram3_run0_eq

private def box23107_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_8_gram3_run0 0 0 1 2 (84084353713404) false).map Grid.toRows)
private def box23107_8_gram3_left : Option (Grid 12) := box23107_8_gram3_leftRows.map Grid.ofRows
private theorem box23107_8_gram3_left_eq : splitChild? row23107Orientation.signs box23107_8_gram3_run0 0 0 1 2 (84084353713404) false = box23107_8_gram3_left := by decide +kernel

private def box23107_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_8_gram3_run0 0 0 1 2 (84084353713404) true).map Grid.toRows)
private def box23107_8_gram3_right : Option (Grid 12) := box23107_8_gram3_rightRows.map Grid.ofRows
private theorem box23107_8_gram3_right_eq : splitChild? row23107Orientation.signs box23107_8_gram3_run0 0 0 1 2 (84084353713404) true = box23107_8_gram3_right := by decide +kernel

private def box23107_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_8_gram3_left.bind (run row23107Orientation.signs 7 0x7032325153967385635253213210))).map Grid.toRows)
private def box23107_8_gram4_run0 : Option (Grid 12) := box23107_8_gram4_run0Rows.map Grid.ofRows
private theorem box23107_8_gram4_run0_eq : (box23107_8_gram3_left.bind (run row23107Orientation.signs 7 0x7032325153967385635253213210)) = box23107_8_gram4_run0 := by decide +kernel

private theorem box23107_8_gram4_run : box23107_8_gram3_left.bind (run row23107Orientation.signs 7 0x7032325153967385635253213210) = box23107_8_gram4_run0 :=
  box23107_8_gram4_run0_eq

def box23107_8_gram4 : Tree 12 := .close 7 0x7032325153967385635253213210
private theorem box23107_8_gram4_checked : box23107_8_gram4.checkToFrom row23107Orientation.signs (fun _ => false) box23107_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box23107_8_gram4_run (by decide +kernel)

private def box23107_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_8_gram3_right.bind (run row23107Orientation.signs 9 0x732171307320731032107132703221303210))).map Grid.toRows)
private def box23107_8_gram5_run0 : Option (Grid 12) := box23107_8_gram5_run0Rows.map Grid.ofRows
private theorem box23107_8_gram5_run0_eq : (box23107_8_gram3_right.bind (run row23107Orientation.signs 9 0x732171307320731032107132703221303210)) = box23107_8_gram5_run0 := by decide +kernel

private theorem box23107_8_gram5_run : box23107_8_gram3_right.bind (run row23107Orientation.signs 9 0x732171307320731032107132703221303210) = box23107_8_gram5_run0 :=
  box23107_8_gram5_run0_eq

def box23107_8_gram5 : Tree 12 := .close 9 0x732171307320731032107132703221303210
private theorem box23107_8_gram5_checked : box23107_8_gram5.checkToFrom row23107Orientation.signs (fun _ => false) box23107_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box23107_8_gram5_run (by decide +kernel)

def box23107_8_gram3 : Tree 12 := .split 14 0x21602130605250737532735171307351713073517130738573517120 1 2 (84084353713404) box23107_8_gram4 box23107_8_gram5
private theorem box23107_8_gram3_checked : box23107_8_gram3.checkToFrom row23107Orientation.signs (fun _ => false) box23107_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box23107_8_gram3_run box23107_8_gram3_left_eq box23107_8_gram3_right_eq box23107_8_gram4_checked box23107_8_gram5_checked

def box23107_8_gram1 : Tree 12 := .split 10 0x3210703221303210502121303210216021303210 0 7 (101918056998254) box23107_8_gram2 box23107_8_gram3
private theorem box23107_8_gram1_checked : box23107_8_gram1.checkToFrom row23107Orientation.signs (fun _ => false) box23107_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box23107_8_gram1_run box23107_8_gram1_left_eq box23107_8_gram1_right_eq box23107_8_gram2_checked box23107_8_gram3_checked

private def box23107_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_8_gram0_right.bind (run row23107Orientation.signs 6 0x213032102130321021602130))).map Grid.toRows)
private def box23107_8_gram6_run0 : Option (Grid 12) := box23107_8_gram6_run0Rows.map Grid.ofRows
private theorem box23107_8_gram6_run0_eq : (box23107_8_gram0_right.bind (run row23107Orientation.signs 6 0x213032102130321021602130)) = box23107_8_gram6_run0 := by decide +kernel

private theorem box23107_8_gram6_run : box23107_8_gram0_right.bind (run row23107Orientation.signs 6 0x213032102130321021602130) = box23107_8_gram6_run0 :=
  box23107_8_gram6_run0_eq

private def box23107_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_8_gram6_run0 0 0 0 7 (172047853812614) false).map Grid.toRows)
private def box23107_8_gram6_left : Option (Grid 12) := box23107_8_gram6_leftRows.map Grid.ofRows
private theorem box23107_8_gram6_left_eq : splitChild? row23107Orientation.signs box23107_8_gram6_run0 0 0 0 7 (172047853812614) false = box23107_8_gram6_left := by decide +kernel

private def box23107_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_8_gram6_run0 0 0 0 7 (172047853812614) true).map Grid.toRows)
private def box23107_8_gram6_right : Option (Grid 12) := box23107_8_gram6_rightRows.map Grid.ofRows
private theorem box23107_8_gram6_right_eq : splitChild? row23107Orientation.signs box23107_8_gram6_run0 0 0 0 7 (172047853812614) true = box23107_8_gram6_right := by decide +kernel

private theorem box23107_8_gram7_run : box23107_8_gram6_left.bind (run row23107Orientation.signs 0 0x0) = box23107_8_gram6_left :=
  run_from_zero row23107Orientation.signs 0 box23107_8_gram6_left

private def box23107_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_8_gram6_left 0 0 1 2 (83770130873002) false).map Grid.toRows)
private def box23107_8_gram7_left : Option (Grid 12) := box23107_8_gram7_leftRows.map Grid.ofRows
private theorem box23107_8_gram7_left_eq : splitChild? row23107Orientation.signs box23107_8_gram6_left 0 0 1 2 (83770130873002) false = box23107_8_gram7_left := by decide +kernel

private def box23107_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_8_gram6_left 0 0 1 2 (83770130873002) true).map Grid.toRows)
private def box23107_8_gram7_right : Option (Grid 12) := box23107_8_gram7_rightRows.map Grid.ofRows
private theorem box23107_8_gram7_right_eq : splitChild? row23107Orientation.signs box23107_8_gram6_left 0 0 1 2 (83770130873002) true = box23107_8_gram7_right := by decide +kernel

private def box23107_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_8_gram7_left.bind (run row23107Orientation.signs 15 0x529692639253956263523251532153969265956263529231916061203210))).map Grid.toRows)
private def box23107_8_gram8_run0 : Option (Grid 12) := box23107_8_gram8_run0Rows.map Grid.ofRows
private theorem box23107_8_gram8_run0_eq : (box23107_8_gram7_left.bind (run row23107Orientation.signs 15 0x529692639253956263523251532153969265956263529231916061203210)) = box23107_8_gram8_run0 := by decide +kernel

private theorem box23107_8_gram8_run : box23107_8_gram7_left.bind (run row23107Orientation.signs 15 0x529692639253956263523251532153969265956263529231916061203210) = box23107_8_gram8_run0 :=
  box23107_8_gram8_run0_eq

def box23107_8_gram8 : Tree 12 := .close 15 0x529692639253956263523251532153969265956263529231916061203210
private theorem box23107_8_gram8_checked : box23107_8_gram8.checkToFrom row23107Orientation.signs (fun _ => false) box23107_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box23107_8_gram8_run (by decide +kernel)

private def box23107_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_8_gram7_right.bind (run row23107Orientation.signs 14 0x52969263635232519231532191602130321053966352615221303210))).map Grid.toRows)
private def box23107_8_gram9_run0 : Option (Grid 12) := box23107_8_gram9_run0Rows.map Grid.ofRows
private theorem box23107_8_gram9_run0_eq : (box23107_8_gram7_right.bind (run row23107Orientation.signs 14 0x52969263635232519231532191602130321053966352615221303210)) = box23107_8_gram9_run0 := by decide +kernel

private theorem box23107_8_gram9_run : box23107_8_gram7_right.bind (run row23107Orientation.signs 14 0x52969263635232519231532191602130321053966352615221303210) = box23107_8_gram9_run0 :=
  box23107_8_gram9_run0_eq

def box23107_8_gram9 : Tree 12 := .close 14 0x52969263635232519231532191602130321053966352615221303210
private theorem box23107_8_gram9_checked : box23107_8_gram9.checkToFrom row23107Orientation.signs (fun _ => false) box23107_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box23107_8_gram9_run (by decide +kernel)

def box23107_8_gram7 : Tree 12 := .split 0 0x0 1 2 (83770130873002) box23107_8_gram8 box23107_8_gram9
private theorem box23107_8_gram7_checked : box23107_8_gram7.checkToFrom row23107Orientation.signs (fun _ => false) box23107_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box23107_8_gram7_run box23107_8_gram7_left_eq box23107_8_gram7_right_eq box23107_8_gram8_checked box23107_8_gram9_checked

private theorem box23107_8_gram10_run : box23107_8_gram6_right.bind (run row23107Orientation.signs 0 0x0) = box23107_8_gram6_right :=
  run_from_zero row23107Orientation.signs 0 box23107_8_gram6_right

private def box23107_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_8_gram6_right 0 0 1 2 (83770130873002) false).map Grid.toRows)
private def box23107_8_gram10_left : Option (Grid 12) := box23107_8_gram10_leftRows.map Grid.ofRows
private theorem box23107_8_gram10_left_eq : splitChild? row23107Orientation.signs box23107_8_gram6_right 0 0 1 2 (83770130873002) false = box23107_8_gram10_left := by decide +kernel

private def box23107_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_8_gram6_right 0 0 1 2 (83770130873002) true).map Grid.toRows)
private def box23107_8_gram10_right : Option (Grid 12) := box23107_8_gram10_rightRows.map Grid.ofRows
private theorem box23107_8_gram10_right_eq : splitChild? row23107Orientation.signs box23107_8_gram6_right 0 0 1 2 (83770130873002) true = box23107_8_gram10_right := by decide +kernel

private def box23107_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_8_gram10_left.bind (run row23107Orientation.signs 15 0x529692639253956263523251532153969265956263529231916061203210))).map Grid.toRows)
private def box23107_8_gram11_run0 : Option (Grid 12) := box23107_8_gram11_run0Rows.map Grid.ofRows
private theorem box23107_8_gram11_run0_eq : (box23107_8_gram10_left.bind (run row23107Orientation.signs 15 0x529692639253956263523251532153969265956263529231916061203210)) = box23107_8_gram11_run0 := by decide +kernel

private theorem box23107_8_gram11_run : box23107_8_gram10_left.bind (run row23107Orientation.signs 15 0x529692639253956263523251532153969265956263529231916061203210) = box23107_8_gram11_run0 :=
  box23107_8_gram11_run0_eq

def box23107_8_gram11 : Tree 12 := .close 15 0x529692639253956263523251532153969265956263529231916061203210
private theorem box23107_8_gram11_checked : box23107_8_gram11.checkToFrom row23107Orientation.signs (fun _ => false) box23107_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box23107_8_gram11_run (by decide +kernel)

private def box23107_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_8_gram10_right.bind (run row23107Orientation.signs 14 0x52969263635232519231532191602130321053966352615221303210))).map Grid.toRows)
private def box23107_8_gram12_run0 : Option (Grid 12) := box23107_8_gram12_run0Rows.map Grid.ofRows
private theorem box23107_8_gram12_run0_eq : (box23107_8_gram10_right.bind (run row23107Orientation.signs 14 0x52969263635232519231532191602130321053966352615221303210)) = box23107_8_gram12_run0 := by decide +kernel

private theorem box23107_8_gram12_run : box23107_8_gram10_right.bind (run row23107Orientation.signs 14 0x52969263635232519231532191602130321053966352615221303210) = box23107_8_gram12_run0 :=
  box23107_8_gram12_run0_eq

def box23107_8_gram12 : Tree 12 := .close 14 0x52969263635232519231532191602130321053966352615221303210
private theorem box23107_8_gram12_checked : box23107_8_gram12.checkToFrom row23107Orientation.signs (fun _ => false) box23107_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box23107_8_gram12_run (by decide +kernel)

def box23107_8_gram10 : Tree 12 := .split 0 0x0 1 2 (83770130873002) box23107_8_gram11 box23107_8_gram12
private theorem box23107_8_gram10_checked : box23107_8_gram10.checkToFrom row23107Orientation.signs (fun _ => false) box23107_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box23107_8_gram10_run box23107_8_gram10_left_eq box23107_8_gram10_right_eq box23107_8_gram11_checked box23107_8_gram12_checked

def box23107_8_gram6 : Tree 12 := .split 6 0x213032102130321021602130 0 7 (172047853812614) box23107_8_gram7 box23107_8_gram10
private theorem box23107_8_gram6_checked : box23107_8_gram6.checkToFrom row23107Orientation.signs (fun _ => false) box23107_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box23107_8_gram6_run box23107_8_gram6_left_eq box23107_8_gram6_right_eq box23107_8_gram7_checked box23107_8_gram10_checked

def box23107_8_gram0 : Tree 12 := .split 0 0x0 0 7 (136982901324320) box23107_8_gram1 box23107_8_gram6
private theorem box23107_8_gram0_checked : box23107_8_gram0.checkToFrom row23107Orientation.signs (fun _ => false) box23107_8_start = true :=
  Tree.checkToFrom_split_eq box23107_8_gram0_run box23107_8_gram0_left_eq box23107_8_gram0_right_eq box23107_8_gram1_checked box23107_8_gram6_checked

def box23107_8 : CoherenceTree 12 := .box box23107_8_gram0

theorem box23107_8_checked : box23107_8.withAngles row23107Pattern row23107Orientation.signs row23107Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23107Pattern) (s := row23107Orientation.signs) (cuts := row23107Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box23107_8_gram0)
    box23107_8_start_eq box23107_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
