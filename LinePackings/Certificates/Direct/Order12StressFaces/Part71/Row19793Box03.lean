module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19793 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19793_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19793Pattern row19793Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box19793_3_start : Option (Grid 12) := box19793_3_startRows.map Grid.ofRows
private theorem box19793_3_start_eq : (some (angleStart row19793Pattern row19793Cuts (204896190859312, 205265626766245))) = box19793_3_start := by decide +kernel

private def box19793_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_3_start.bind (run row19793Orientation.signs 28 0x213032102153605265715021618021306120321081b372a3215360526032b321502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19793_3_gram0_run0 : Option (Grid 12) := box19793_3_gram0_run0Rows.map Grid.ofRows
private theorem box19793_3_gram0_run0_eq : (box19793_3_start.bind (run row19793Orientation.signs 28 0x213032102153605265715021618021306120321081b372a3215360526032b321502121303210215321303210215321303210215321303210)) = box19793_3_gram0_run0 := by decide +kernel

private theorem box19793_3_gram0_run : box19793_3_start.bind (run row19793Orientation.signs 28 0x213032102153605265715021618021306120321081b372a3215360526032b321502121303210215321303210215321303210215321303210) = box19793_3_gram0_run0 :=
  box19793_3_gram0_run0_eq

private def box19793_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_3_gram0_run0 0 0 3 6 (105799036588536) false).map Grid.toRows)
private def box19793_3_gram0_left : Option (Grid 12) := box19793_3_gram0_leftRows.map Grid.ofRows
private theorem box19793_3_gram0_left_eq : splitChild? row19793Orientation.signs box19793_3_gram0_run0 0 0 3 6 (105799036588536) false = box19793_3_gram0_left := by decide +kernel

private def box19793_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_3_gram0_run0 0 0 3 6 (105799036588536) true).map Grid.toRows)
private def box19793_3_gram0_right : Option (Grid 12) := box19793_3_gram0_rightRows.map Grid.ofRows
private theorem box19793_3_gram0_right_eq : splitChild? row19793Orientation.signs box19793_3_gram0_run0 0 0 3 6 (105799036588536) true = box19793_3_gram0_right := by decide +kernel

private def box19793_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_3_gram0_left.bind (run row19793Orientation.signs 6 0xb26582732153653260323210))).map Grid.toRows)
private def box19793_3_gram1_run0 : Option (Grid 12) := box19793_3_gram1_run0Rows.map Grid.ofRows
private theorem box19793_3_gram1_run0_eq : (box19793_3_gram0_left.bind (run row19793Orientation.signs 6 0xb26582732153653260323210)) = box19793_3_gram1_run0 := by decide +kernel

private theorem box19793_3_gram1_run : box19793_3_gram0_left.bind (run row19793Orientation.signs 6 0xb26582732153653260323210) = box19793_3_gram1_run0 :=
  box19793_3_gram1_run0_eq

private def box19793_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_3_gram1_run0 0 0 0 6 (115248125804159) false).map Grid.toRows)
private def box19793_3_gram1_left : Option (Grid 12) := box19793_3_gram1_leftRows.map Grid.ofRows
private theorem box19793_3_gram1_left_eq : splitChild? row19793Orientation.signs box19793_3_gram1_run0 0 0 0 6 (115248125804159) false = box19793_3_gram1_left := by decide +kernel

private def box19793_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_3_gram1_run0 0 0 0 6 (115248125804159) true).map Grid.toRows)
private def box19793_3_gram1_right : Option (Grid 12) := box19793_3_gram1_rightRows.map Grid.ofRows
private theorem box19793_3_gram1_right_eq : splitChild? row19793Orientation.signs box19793_3_gram1_run0 0 0 0 6 (115248125804159) true = box19793_3_gram1_right := by decide +kernel

private def box19793_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_3_gram1_left.bind (run row19793Orientation.signs 26 0x5362325153212180812082b58563b2818561536163512180613082b56375b2658165856361536532856163516130615363516130))).map Grid.toRows)
private def box19793_3_gram2_run0 : Option (Grid 12) := box19793_3_gram2_run0Rows.map Grid.ofRows
private theorem box19793_3_gram2_run0_eq : (box19793_3_gram1_left.bind (run row19793Orientation.signs 26 0x5362325153212180812082b58563b2818561536163512180613082b56375b2658165856361536532856163516130615363516130)) = box19793_3_gram2_run0 := by decide +kernel

private theorem box19793_3_gram2_run : box19793_3_gram1_left.bind (run row19793Orientation.signs 26 0x5362325153212180812082b58563b2818561536163512180613082b56375b2658165856361536532856163516130615363516130) = box19793_3_gram2_run0 :=
  box19793_3_gram2_run0_eq

def box19793_3_gram2 : Tree 12 := .close 26 0x5362325153212180812082b58563b2818561536163512180613082b56375b2658165856361536532856163516130615363516130
private theorem box19793_3_gram2_checked : box19793_3_gram2.checkToFrom row19793Orientation.signs (fun _ => false) box19793_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box19793_3_gram2_run (by decide +kernel)

private theorem box19793_3_gram3_run : box19793_3_gram1_right.bind (run row19793Orientation.signs 0 0x0) = box19793_3_gram1_right :=
  run_from_zero row19793Orientation.signs 0 box19793_3_gram1_right

private def box19793_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_3_gram1_right 0 0 3 6 (64328392303282) false).map Grid.toRows)
private def box19793_3_gram3_left : Option (Grid 12) := box19793_3_gram3_leftRows.map Grid.ofRows
private theorem box19793_3_gram3_left_eq : splitChild? row19793Orientation.signs box19793_3_gram1_right 0 0 3 6 (64328392303282) false = box19793_3_gram3_left := by decide +kernel

private def box19793_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_3_gram1_right 0 0 3 6 (64328392303282) true).map Grid.toRows)
private def box19793_3_gram3_right : Option (Grid 12) := box19793_3_gram3_rightRows.map Grid.ofRows
private theorem box19793_3_gram3_right_eq : splitChild? row19793Orientation.signs box19793_3_gram1_right 0 0 3 6 (64328392303282) true = box19793_3_gram3_right := by decide +kernel

private def box19793_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_3_gram3_left.bind (run row19793Orientation.signs 20 0x21b8b183826321535362b352813282b1b2813251532121808120821082b5b2658563816361536532))).map Grid.toRows)
private def box19793_3_gram4_run0 : Option (Grid 12) := box19793_3_gram4_run0Rows.map Grid.ofRows
private theorem box19793_3_gram4_run0_eq : (box19793_3_gram3_left.bind (run row19793Orientation.signs 20 0x21b8b183826321535362b352813282b1b2813251532121808120821082b5b2658563816361536532)) = box19793_3_gram4_run0 := by decide +kernel

private theorem box19793_3_gram4_run : box19793_3_gram3_left.bind (run row19793Orientation.signs 20 0x21b8b183826321535362b352813282b1b2813251532121808120821082b5b2658563816361536532) = box19793_3_gram4_run0 :=
  box19793_3_gram4_run0_eq

def box19793_3_gram4 : Tree 12 := .close 20 0x21b8b183826321535362b352813282b1b2813251532121808120821082b5b2658563816361536532
private theorem box19793_3_gram4_checked : box19793_3_gram4.checkToFrom row19793Orientation.signs (fun _ => false) box19793_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box19793_3_gram4_run (by decide +kernel)

private def box19793_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_3_gram3_right.bind (run row19793Orientation.signs 13 0x72b1b7817261213081206120321082b585638163615321535362))).map Grid.toRows)
private def box19793_3_gram5_run0 : Option (Grid 12) := box19793_3_gram5_run0Rows.map Grid.ofRows
private theorem box19793_3_gram5_run0_eq : (box19793_3_gram3_right.bind (run row19793Orientation.signs 13 0x72b1b7817261213081206120321082b585638163615321535362)) = box19793_3_gram5_run0 := by decide +kernel

private theorem box19793_3_gram5_run : box19793_3_gram3_right.bind (run row19793Orientation.signs 13 0x72b1b7817261213081206120321082b585638163615321535362) = box19793_3_gram5_run0 :=
  box19793_3_gram5_run0_eq

def box19793_3_gram5 : Tree 12 := .close 13 0x72b1b7817261213081206120321082b585638163615321535362
private theorem box19793_3_gram5_checked : box19793_3_gram5.checkToFrom row19793Orientation.signs (fun _ => false) box19793_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box19793_3_gram5_run (by decide +kernel)

def box19793_3_gram3 : Tree 12 := .split 0 0x0 3 6 (64328392303282) box19793_3_gram4 box19793_3_gram5
private theorem box19793_3_gram3_checked : box19793_3_gram3.checkToFrom row19793Orientation.signs (fun _ => false) box19793_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box19793_3_gram3_run box19793_3_gram3_left_eq box19793_3_gram3_right_eq box19793_3_gram4_checked box19793_3_gram5_checked

def box19793_3_gram1 : Tree 12 := .split 6 0xb26582732153653260323210 0 6 (115248125804159) box19793_3_gram2 box19793_3_gram3
private theorem box19793_3_gram1_checked : box19793_3_gram1.checkToFrom row19793Orientation.signs (fun _ => false) box19793_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box19793_3_gram1_run box19793_3_gram1_left_eq box19793_3_gram1_right_eq box19793_3_gram2_checked box19793_3_gram3_checked

private def box19793_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_3_gram0_right.bind (run row19793Orientation.signs 14 0x60526532536160516531612032106153215353626532603263203210))).map Grid.toRows)
private def box19793_3_gram6_run0 : Option (Grid 12) := box19793_3_gram6_run0Rows.map Grid.ofRows
private theorem box19793_3_gram6_run0_eq : (box19793_3_gram0_right.bind (run row19793Orientation.signs 14 0x60526532536160516531612032106153215353626532603263203210)) = box19793_3_gram6_run0 := by decide +kernel

private theorem box19793_3_gram6_run : box19793_3_gram0_right.bind (run row19793Orientation.signs 14 0x60526532536160516531612032106153215353626532603263203210) = box19793_3_gram6_run0 :=
  box19793_3_gram6_run0_eq

def box19793_3_gram6 : Tree 12 := .close 14 0x60526532536160516531612032106153215353626532603263203210
private theorem box19793_3_gram6_checked : box19793_3_gram6.checkToFrom row19793Orientation.signs (fun _ => false) box19793_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box19793_3_gram6_run (by decide +kernel)

def box19793_3_gram0 : Tree 12 := .split 28 0x213032102153605265715021618021306120321081b372a3215360526032b321502121303210215321303210215321303210215321303210 3 6 (105799036588536) box19793_3_gram1 box19793_3_gram6
private theorem box19793_3_gram0_checked : box19793_3_gram0.checkToFrom row19793Orientation.signs (fun _ => false) box19793_3_start = true :=
  Tree.checkToFrom_split_eq box19793_3_gram0_run box19793_3_gram0_left_eq box19793_3_gram0_right_eq box19793_3_gram1_checked box19793_3_gram6_checked

def box19793_3 : CoherenceTree 12 := .box box19793_3_gram0

theorem box19793_3_checked : box19793_3.withAngles row19793Pattern row19793Orientation.signs row19793Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19793Pattern) (s := row19793Orientation.signs) (cuts := row19793Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box19793_3_gram0)
    box19793_3_start_eq box19793_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
