module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box18838_0_start : Option (Grid 12) := box18838_0_startRows.map Grid.ofRows
private theorem box18838_0_start_eq : (some (angleStart row18838Pattern row18838Cuts (203787883138514, 204157319045446))) = box18838_0_start := by decide +kernel

private def box18838_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_0_start.bind (run row18838Orientation.signs 13 0x2153321021536152653221303210215321303210b6a8a3862153))).map Grid.toRows)
private def box18838_0_gram0_run0 : Option (Grid 12) := box18838_0_gram0_run0Rows.map Grid.ofRows
private theorem box18838_0_gram0_run0_eq : (box18838_0_start.bind (run row18838Orientation.signs 13 0x2153321021536152653221303210215321303210b6a8a3862153)) = box18838_0_gram0_run0 := by decide +kernel

private theorem box18838_0_gram0_run : box18838_0_start.bind (run row18838Orientation.signs 13 0x2153321021536152653221303210215321303210b6a8a3862153) = box18838_0_gram0_run0 :=
  box18838_0_gram0_run0_eq

private def box18838_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_0_gram0_run0 0 0 8 9 (108883598559678) false).map Grid.toRows)
private def box18838_0_gram0_left : Option (Grid 12) := box18838_0_gram0_leftRows.map Grid.ofRows
private theorem box18838_0_gram0_left_eq : splitChild? row18838Orientation.signs box18838_0_gram0_run0 0 0 8 9 (108883598559678) false = box18838_0_gram0_left := by decide +kernel

private def box18838_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_0_gram0_run0 0 0 8 9 (108883598559678) true).map Grid.toRows)
private def box18838_0_gram0_right : Option (Grid 12) := box18838_0_gram0_rightRows.map Grid.ofRows
private theorem box18838_0_gram0_right_eq : splitChild? row18838Orientation.signs box18838_0_gram0_run0 0 0 8 9 (108883598559678) true = box18838_0_gram0_right := by decide +kernel

private def box18838_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_0_gram0_left.bind (run row18838Orientation.signs 13 0xb365a365b5636532613232102153213032102153213032106498))).map Grid.toRows)
private def box18838_0_gram1_run0 : Option (Grid 12) := box18838_0_gram1_run0Rows.map Grid.ofRows
private theorem box18838_0_gram1_run0_eq : (box18838_0_gram0_left.bind (run row18838Orientation.signs 13 0xb365a365b5636532613232102153213032102153213032106498)) = box18838_0_gram1_run0 := by decide +kernel

private theorem box18838_0_gram1_run : box18838_0_gram0_left.bind (run row18838Orientation.signs 13 0xb365a365b5636532613232102153213032102153213032106498) = box18838_0_gram1_run0 :=
  box18838_0_gram1_run0_eq

private def box18838_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_0_gram1_run0 0 0 7 8 (114680243528325) false).map Grid.toRows)
private def box18838_0_gram1_left : Option (Grid 12) := box18838_0_gram1_leftRows.map Grid.ofRows
private theorem box18838_0_gram1_left_eq : splitChild? row18838Orientation.signs box18838_0_gram1_run0 0 0 7 8 (114680243528325) false = box18838_0_gram1_left := by decide +kernel

private def box18838_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_0_gram1_run0 0 0 7 8 (114680243528325) true).map Grid.toRows)
private def box18838_0_gram1_right : Option (Grid 12) := box18838_0_gram1_rightRows.map Grid.ofRows
private theorem box18838_0_gram1_right_eq : splitChild? row18838Orientation.signs box18838_0_gram1_run0 0 0 7 8 (114680243528325) true = box18838_0_gram1_right := by decide +kernel

private def box18838_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_0_gram1_left.bind (run row18838Orientation.signs 9 0xa3b7a761a3617631b387a165618481748173))).map Grid.toRows)
private def box18838_0_gram2_run0 : Option (Grid 12) := box18838_0_gram2_run0Rows.map Grid.ofRows
private theorem box18838_0_gram2_run0_eq : (box18838_0_gram1_left.bind (run row18838Orientation.signs 9 0xa3b7a761a3617631b387a165618481748173)) = box18838_0_gram2_run0 := by decide +kernel

private theorem box18838_0_gram2_run : box18838_0_gram1_left.bind (run row18838Orientation.signs 9 0xa3b7a761a3617631b387a165618481748173) = box18838_0_gram2_run0 :=
  box18838_0_gram2_run0_eq

def box18838_0_gram2 : Tree 12 := .close 9 0xa3b7a761a3617631b387a165618481748173
private theorem box18838_0_gram2_checked : box18838_0_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box18838_0_gram2_run (by decide +kernel)

private def box18838_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_0_gram1_right.bind (run row18838Orientation.signs 18 0x639793a663a576a3a783a653a8b7a3b7b365a783b6a8a8b7a3b7a761a165768461848174))).map Grid.toRows)
private def box18838_0_gram3_run0 : Option (Grid 12) := box18838_0_gram3_run0Rows.map Grid.ofRows
private theorem box18838_0_gram3_run0_eq : (box18838_0_gram1_right.bind (run row18838Orientation.signs 18 0x639793a663a576a3a783a653a8b7a3b7b365a783b6a8a8b7a3b7a761a165768461848174)) = box18838_0_gram3_run0 := by decide +kernel

private theorem box18838_0_gram3_run : box18838_0_gram1_right.bind (run row18838Orientation.signs 18 0x639793a663a576a3a783a653a8b7a3b7b365a783b6a8a8b7a3b7a761a165768461848174) = box18838_0_gram3_run0 :=
  box18838_0_gram3_run0_eq

def box18838_0_gram3 : Tree 12 := .close 18 0x639793a663a576a3a783a653a8b7a3b7b365a783b6a8a8b7a3b7a761a165768461848174
private theorem box18838_0_gram3_checked : box18838_0_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box18838_0_gram3_run (by decide +kernel)

def box18838_0_gram1 : Tree 12 := .split 13 0xb365a365b5636532613232102153213032102153213032106498 7 8 (114680243528325) box18838_0_gram2 box18838_0_gram3
private theorem box18838_0_gram1_checked : box18838_0_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_0_gram1_run box18838_0_gram1_left_eq box18838_0_gram1_right_eq box18838_0_gram2_checked box18838_0_gram3_checked

private def box18838_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_0_gram0_right.bind (run row18838Orientation.signs 17 0x91a8a19781966194918498748741a798a89681968194619491848163613221303210))).map Grid.toRows)
private def box18838_0_gram4_run0 : Option (Grid 12) := box18838_0_gram4_run0Rows.map Grid.ofRows
private theorem box18838_0_gram4_run0_eq : (box18838_0_gram0_right.bind (run row18838Orientation.signs 17 0x91a8a19781966194918498748741a798a89681968194619491848163613221303210)) = box18838_0_gram4_run0 := by decide +kernel

private theorem box18838_0_gram4_run : box18838_0_gram0_right.bind (run row18838Orientation.signs 17 0x91a8a19781966194918498748741a798a89681968194619491848163613221303210) = box18838_0_gram4_run0 :=
  box18838_0_gram4_run0_eq

def box18838_0_gram4 : Tree 12 := .close 17 0x91a8a19781966194918498748741a798a89681968194619491848163613221303210
private theorem box18838_0_gram4_checked : box18838_0_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_0_gram4_run (by decide +kernel)

def box18838_0_gram0 : Tree 12 := .split 13 0x2153321021536152653221303210215321303210b6a8a3862153 8 9 (108883598559678) box18838_0_gram1 box18838_0_gram4
private theorem box18838_0_gram0_checked : box18838_0_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_0_start = true :=
  Tree.checkToFrom_split_eq box18838_0_gram0_run box18838_0_gram0_left_eq box18838_0_gram0_right_eq box18838_0_gram1_checked box18838_0_gram4_checked

def box18838_0 : CoherenceTree 12 := .box box18838_0_gram0

theorem box18838_0_checked : box18838_0.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box18838_0_gram0)
    box18838_0_start_eq box18838_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
