module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box18838_1_start : Option (Grid 12) := box18838_1_startRows.map Grid.ofRows
private theorem box18838_1_start_eq : (some (angleStart row18838Pattern row18838Cuts (204157319045446, 204526754952379))) = box18838_1_start := by decide +kernel

private def box18838_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_1_start.bind (run row18838Orientation.signs 13 0x21536152653221303210215321303210b6a8a386215321303210))).map Grid.toRows)
private def box18838_1_gram0_run0 : Option (Grid 12) := box18838_1_gram0_run0Rows.map Grid.ofRows
private theorem box18838_1_gram0_run0_eq : (box18838_1_start.bind (run row18838Orientation.signs 13 0x21536152653221303210215321303210b6a8a386215321303210)) = box18838_1_gram0_run0 := by decide +kernel

private theorem box18838_1_gram0_run : box18838_1_start.bind (run row18838Orientation.signs 13 0x21536152653221303210215321303210b6a8a386215321303210) = box18838_1_gram0_run0 :=
  box18838_1_gram0_run0_eq

private def box18838_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_1_gram0_run0 0 0 8 9 (109603744591009) false).map Grid.toRows)
private def box18838_1_gram0_left : Option (Grid 12) := box18838_1_gram0_leftRows.map Grid.ofRows
private theorem box18838_1_gram0_left_eq : splitChild? row18838Orientation.signs box18838_1_gram0_run0 0 0 8 9 (109603744591009) false = box18838_1_gram0_left := by decide +kernel

private def box18838_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_1_gram0_run0 0 0 8 9 (109603744591009) true).map Grid.toRows)
private def box18838_1_gram0_right : Option (Grid 12) := box18838_1_gram0_rightRows.map Grid.ofRows
private theorem box18838_1_gram0_right_eq : splitChild? row18838Orientation.signs box18838_1_gram0_run0 0 0 8 9 (109603744591009) true = box18838_1_gram0_right := by decide +kernel

private def box18838_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_1_gram0_left.bind (run row18838Orientation.signs 12 0xb365a3656532321021536132213032106498215321303210))).map Grid.toRows)
private def box18838_1_gram1_run0 : Option (Grid 12) := box18838_1_gram1_run0Rows.map Grid.ofRows
private theorem box18838_1_gram1_run0_eq : (box18838_1_gram0_left.bind (run row18838Orientation.signs 12 0xb365a3656532321021536132213032106498215321303210)) = box18838_1_gram1_run0 := by decide +kernel

private theorem box18838_1_gram1_run : box18838_1_gram0_left.bind (run row18838Orientation.signs 12 0xb365a3656532321021536132213032106498215321303210) = box18838_1_gram1_run0 :=
  box18838_1_gram1_run0_eq

private def box18838_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_1_gram1_run0 0 0 7 8 (113492243228200) false).map Grid.toRows)
private def box18838_1_gram1_left : Option (Grid 12) := box18838_1_gram1_leftRows.map Grid.ofRows
private theorem box18838_1_gram1_left_eq : splitChild? row18838Orientation.signs box18838_1_gram1_run0 0 0 7 8 (113492243228200) false = box18838_1_gram1_left := by decide +kernel

private def box18838_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_1_gram1_run0 0 0 7 8 (113492243228200) true).map Grid.toRows)
private def box18838_1_gram1_right : Option (Grid 12) := box18838_1_gram1_rightRows.map Grid.ofRows
private theorem box18838_1_gram1_right_eq : splitChild? row18838Orientation.signs box18838_1_gram1_run0 0 0 7 8 (113492243228200) true = box18838_1_gram1_right := by decide +kernel

private def box18838_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_1_gram1_left.bind (run row18838Orientation.signs 7 0x6321213032102163618481748173))).map Grid.toRows)
private def box18838_1_gram2_run0 : Option (Grid 12) := box18838_1_gram2_run0Rows.map Grid.ofRows
private theorem box18838_1_gram2_run0_eq : (box18838_1_gram1_left.bind (run row18838Orientation.signs 7 0x6321213032102163618481748173)) = box18838_1_gram2_run0 := by decide +kernel

private theorem box18838_1_gram2_run : box18838_1_gram1_left.bind (run row18838Orientation.signs 7 0x6321213032102163618481748173) = box18838_1_gram2_run0 :=
  box18838_1_gram2_run0_eq

def box18838_1_gram2 : Tree 12 := .close 7 0x6321213032102163618481748173
private theorem box18838_1_gram2_checked : box18838_1_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box18838_1_gram2_run (by decide +kernel)

private def box18838_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_1_gram1_right.bind (run row18838Orientation.signs 32 0x83b7b3a7b3a5b365b6a365a3a7838763b56376536532b6a8a8b7a3b775a653a6b365a78375bab6a8a8b7a3b7b365a783b563a8b7a3b7a761a165768461848174))).map Grid.toRows)
private def box18838_1_gram3_run0 : Option (Grid 12) := box18838_1_gram3_run0Rows.map Grid.ofRows
private theorem box18838_1_gram3_run0_eq : (box18838_1_gram1_right.bind (run row18838Orientation.signs 32 0x83b7b3a7b3a5b365b6a365a3a7838763b56376536532b6a8a8b7a3b775a653a6b365a78375bab6a8a8b7a3b7b365a783b563a8b7a3b7a761a165768461848174)) = box18838_1_gram3_run0 := by decide +kernel

private theorem box18838_1_gram3_run : box18838_1_gram1_right.bind (run row18838Orientation.signs 32 0x83b7b3a7b3a5b365b6a365a3a7838763b56376536532b6a8a8b7a3b775a653a6b365a78375bab6a8a8b7a3b7b365a783b563a8b7a3b7a761a165768461848174) = box18838_1_gram3_run0 :=
  box18838_1_gram3_run0_eq

def box18838_1_gram3 : Tree 12 := .close 32 0x83b7b3a7b3a5b365b6a365a3a7838763b56376536532b6a8a8b7a3b775a653a6b365a78375bab6a8a8b7a3b7b365a783b563a8b7a3b7a761a165768461848174
private theorem box18838_1_gram3_checked : box18838_1_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box18838_1_gram3_run (by decide +kernel)

def box18838_1_gram1 : Tree 12 := .split 12 0xb365a3656532321021536132213032106498215321303210 7 8 (113492243228200) box18838_1_gram2 box18838_1_gram3
private theorem box18838_1_gram1_checked : box18838_1_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_1_gram1_run box18838_1_gram1_left_eq box18838_1_gram1_right_eq box18838_1_gram2_checked box18838_1_gram3_checked

private def box18838_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_1_gram0_right.bind (run row18838Orientation.signs 18 0x91a8a197819671946194918498748741a798a89681968194619491848163613221303210))).map Grid.toRows)
private def box18838_1_gram4_run0 : Option (Grid 12) := box18838_1_gram4_run0Rows.map Grid.ofRows
private theorem box18838_1_gram4_run0_eq : (box18838_1_gram0_right.bind (run row18838Orientation.signs 18 0x91a8a197819671946194918498748741a798a89681968194619491848163613221303210)) = box18838_1_gram4_run0 := by decide +kernel

private theorem box18838_1_gram4_run : box18838_1_gram0_right.bind (run row18838Orientation.signs 18 0x91a8a197819671946194918498748741a798a89681968194619491848163613221303210) = box18838_1_gram4_run0 :=
  box18838_1_gram4_run0_eq

def box18838_1_gram4 : Tree 12 := .close 18 0x91a8a197819671946194918498748741a798a89681968194619491848163613221303210
private theorem box18838_1_gram4_checked : box18838_1_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_1_gram4_run (by decide +kernel)

def box18838_1_gram0 : Tree 12 := .split 13 0x21536152653221303210215321303210b6a8a386215321303210 8 9 (109603744591009) box18838_1_gram1 box18838_1_gram4
private theorem box18838_1_gram0_checked : box18838_1_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_1_start = true :=
  Tree.checkToFrom_split_eq box18838_1_gram0_run box18838_1_gram0_left_eq box18838_1_gram0_right_eq box18838_1_gram1_checked box18838_1_gram4_checked

def box18838_1 : CoherenceTree 12 := .box box18838_1_gram0

theorem box18838_1_checked : box18838_1.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box18838_1_gram0)
    box18838_1_start_eq box18838_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
