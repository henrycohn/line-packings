module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18908 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18908_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18908Pattern row18908Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box18908_9_start : Option (Grid 12) := box18908_9_startRows.map Grid.ofRows
private theorem box18908_9_start_eq : (some (angleStart row18908Pattern row18908Cuts (207112806300908, 207482242207841))) = box18908_9_start := by decide +kernel

private def box18908_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_9_start.bind (run row18908Orientation.signs 22 0x5021823021303210b1a575a4215375a121303210a174215374a121303210a17421532130321074a9a3b7b1a7))).map Grid.toRows)
private def box18908_9_gram0_run0 : Option (Grid 12) := box18908_9_gram0_run0Rows.map Grid.ofRows
private theorem box18908_9_gram0_run0_eq : (box18908_9_start.bind (run row18908Orientation.signs 22 0x5021823021303210b1a575a4215375a121303210a174215374a121303210a17421532130321074a9a3b7b1a7)) = box18908_9_gram0_run0 := by decide +kernel

private theorem box18908_9_gram0_run : box18908_9_start.bind (run row18908Orientation.signs 22 0x5021823021303210b1a575a4215375a121303210a174215374a121303210a17421532130321074a9a3b7b1a7) = box18908_9_gram0_run0 :=
  box18908_9_gram0_run0_eq

private def box18908_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_9_gram0_run0 0 0 2 8 (-23210715433336) false).map Grid.toRows)
private def box18908_9_gram0_left : Option (Grid 12) := box18908_9_gram0_leftRows.map Grid.ofRows
private theorem box18908_9_gram0_left_eq : splitChild? row18908Orientation.signs box18908_9_gram0_run0 0 0 2 8 (-23210715433336) false = box18908_9_gram0_left := by decide +kernel

private def box18908_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_9_gram0_run0 0 0 2 8 (-23210715433336) true).map Grid.toRows)
private def box18908_9_gram0_right : Option (Grid 12) := box18908_9_gram0_rightRows.map Grid.ofRows
private theorem box18908_9_gram0_right_eq : splitChild? row18908Orientation.signs box18908_9_gram0_run0 0 0 2 8 (-23210715433336) true = box18908_9_gram0_right := by decide +kernel

private def box18908_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_9_gram0_left.bind (run row18908Orientation.signs 19 0xa2858253725350212130321072a5a28582532153213032102153213032102153213032102153))).map Grid.toRows)
private def box18908_9_gram1_run0 : Option (Grid 12) := box18908_9_gram1_run0Rows.map Grid.ofRows
private theorem box18908_9_gram1_run0_eq : (box18908_9_gram0_left.bind (run row18908Orientation.signs 19 0xa2858253725350212130321072a5a28582532153213032102153213032102153213032102153)) = box18908_9_gram1_run0 := by decide +kernel

private theorem box18908_9_gram1_run : box18908_9_gram0_left.bind (run row18908Orientation.signs 19 0xa2858253725350212130321072a5a28582532153213032102153213032102153213032102153) = box18908_9_gram1_run0 :=
  box18908_9_gram1_run0_eq

private def box18908_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_9_gram1_run0 0 0 2 7 (25720998616607) false).map Grid.toRows)
private def box18908_9_gram1_left : Option (Grid 12) := box18908_9_gram1_leftRows.map Grid.ofRows
private theorem box18908_9_gram1_left_eq : splitChild? row18908Orientation.signs box18908_9_gram1_run0 0 0 2 7 (25720998616607) false = box18908_9_gram1_left := by decide +kernel

private def box18908_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_9_gram1_run0 0 0 2 7 (25720998616607) true).map Grid.toRows)
private def box18908_9_gram1_right : Option (Grid 12) := box18908_9_gram1_rightRows.map Grid.ofRows
private theorem box18908_9_gram1_right_eq : splitChild? row18908Orientation.signs box18908_9_gram1_run0 0 0 2 7 (25720998616607) true = box18908_9_gram1_right := by decide +kernel

private def box18908_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_9_gram1_left.bind (run row18908Orientation.signs 2 0xb27172b3))).map Grid.toRows)
private def box18908_9_gram2_run0 : Option (Grid 12) := box18908_9_gram2_run0Rows.map Grid.ofRows
private theorem box18908_9_gram2_run0_eq : (box18908_9_gram1_left.bind (run row18908Orientation.signs 2 0xb27172b3)) = box18908_9_gram2_run0 := by decide +kernel

private theorem box18908_9_gram2_run : box18908_9_gram1_left.bind (run row18908Orientation.signs 2 0xb27172b3) = box18908_9_gram2_run0 :=
  box18908_9_gram2_run0_eq

private def box18908_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_9_gram2_run0 0 0 5 11 (103851966514952) false).map Grid.toRows)
private def box18908_9_gram2_left : Option (Grid 12) := box18908_9_gram2_leftRows.map Grid.ofRows
private theorem box18908_9_gram2_left_eq : splitChild? row18908Orientation.signs box18908_9_gram2_run0 0 0 5 11 (103851966514952) false = box18908_9_gram2_left := by decide +kernel

private def box18908_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_9_gram2_run0 0 0 5 11 (103851966514952) true).map Grid.toRows)
private def box18908_9_gram2_right : Option (Grid 12) := box18908_9_gram2_rightRows.map Grid.ofRows
private theorem box18908_9_gram2_right_eq : splitChild? row18908Orientation.signs box18908_9_gram2_run0 0 0 5 11 (103851966514952) true = box18908_9_gram2_right := by decide +kernel

private def box18908_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_9_gram2_left.bind (run row18908Orientation.signs 10 0x312032b721b772a571a575baa2b5b1a5b253b532))).map Grid.toRows)
private def box18908_9_gram3_run0 : Option (Grid 12) := box18908_9_gram3_run0Rows.map Grid.ofRows
private theorem box18908_9_gram3_run0_eq : (box18908_9_gram2_left.bind (run row18908Orientation.signs 10 0x312032b721b772a571a575baa2b5b1a5b253b532)) = box18908_9_gram3_run0 := by decide +kernel

private theorem box18908_9_gram3_run : box18908_9_gram2_left.bind (run row18908Orientation.signs 10 0x312032b721b772a571a575baa2b5b1a5b253b532) = box18908_9_gram3_run0 :=
  box18908_9_gram3_run0_eq

def box18908_9_gram3 : Tree 12 := .close 10 0x312032b721b772a571a575baa2b5b1a5b253b532
private theorem box18908_9_gram3_checked : box18908_9_gram3.checkToFrom row18908Orientation.signs (fun _ => false) box18908_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box18908_9_gram3_run (by decide +kernel)

private def box18908_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_9_gram2_right.bind (run row18908Orientation.signs 7 0x82baa2b8a2b5b53282bab253b532))).map Grid.toRows)
private def box18908_9_gram4_run0 : Option (Grid 12) := box18908_9_gram4_run0Rows.map Grid.ofRows
private theorem box18908_9_gram4_run0_eq : (box18908_9_gram2_right.bind (run row18908Orientation.signs 7 0x82baa2b8a2b5b53282bab253b532)) = box18908_9_gram4_run0 := by decide +kernel

private theorem box18908_9_gram4_run : box18908_9_gram2_right.bind (run row18908Orientation.signs 7 0x82baa2b8a2b5b53282bab253b532) = box18908_9_gram4_run0 :=
  box18908_9_gram4_run0_eq

def box18908_9_gram4 : Tree 12 := .close 7 0x82baa2b8a2b5b53282bab253b532
private theorem box18908_9_gram4_checked : box18908_9_gram4.checkToFrom row18908Orientation.signs (fun _ => false) box18908_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box18908_9_gram4_run (by decide +kernel)

def box18908_9_gram2 : Tree 12 := .split 2 0xb27172b3 5 11 (103851966514952) box18908_9_gram3 box18908_9_gram4
private theorem box18908_9_gram2_checked : box18908_9_gram2.checkToFrom row18908Orientation.signs (fun _ => false) box18908_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box18908_9_gram2_run box18908_9_gram2_left_eq box18908_9_gram2_right_eq box18908_9_gram3_checked box18908_9_gram4_checked

private def box18908_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_9_gram1_right.bind (run row18908Orientation.signs 9 0x5082852082bab2a8805282baa27372b3b273))).map Grid.toRows)
private def box18908_9_gram5_run0 : Option (Grid 12) := box18908_9_gram5_run0Rows.map Grid.ofRows
private theorem box18908_9_gram5_run0_eq : (box18908_9_gram1_right.bind (run row18908Orientation.signs 9 0x5082852082bab2a8805282baa27372b3b273)) = box18908_9_gram5_run0 := by decide +kernel

private theorem box18908_9_gram5_run : box18908_9_gram1_right.bind (run row18908Orientation.signs 9 0x5082852082bab2a8805282baa27372b3b273) = box18908_9_gram5_run0 :=
  box18908_9_gram5_run0_eq

def box18908_9_gram5 : Tree 12 := .close 9 0x5082852082bab2a8805282baa27372b3b273
private theorem box18908_9_gram5_checked : box18908_9_gram5.checkToFrom row18908Orientation.signs (fun _ => false) box18908_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box18908_9_gram5_run (by decide +kernel)

def box18908_9_gram1 : Tree 12 := .split 19 0xa2858253725350212130321072a5a28582532153213032102153213032102153213032102153 2 7 (25720998616607) box18908_9_gram2 box18908_9_gram5
private theorem box18908_9_gram1_checked : box18908_9_gram1.checkToFrom row18908Orientation.signs (fun _ => false) box18908_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box18908_9_gram1_run box18908_9_gram1_left_eq box18908_9_gram1_right_eq box18908_9_gram2_checked box18908_9_gram5_checked

private def box18908_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_9_gram0_right.bind (run row18908Orientation.signs 1 0x8520))).map Grid.toRows)
private def box18908_9_gram6_run0 : Option (Grid 12) := box18908_9_gram6_run0Rows.map Grid.ofRows
private theorem box18908_9_gram6_run0_eq : (box18908_9_gram0_right.bind (run row18908Orientation.signs 1 0x8520)) = box18908_9_gram6_run0 := by decide +kernel

private theorem box18908_9_gram6_run : box18908_9_gram0_right.bind (run row18908Orientation.signs 1 0x8520) = box18908_9_gram6_run0 :=
  box18908_9_gram6_run0_eq

def box18908_9_gram6 : Tree 12 := .close 1 0x8520
private theorem box18908_9_gram6_checked : box18908_9_gram6.checkToFrom row18908Orientation.signs (fun _ => false) box18908_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box18908_9_gram6_run (by decide +kernel)

def box18908_9_gram0 : Tree 12 := .split 22 0x5021823021303210b1a575a4215375a121303210a174215374a121303210a17421532130321074a9a3b7b1a7 2 8 (-23210715433336) box18908_9_gram1 box18908_9_gram6
private theorem box18908_9_gram0_checked : box18908_9_gram0.checkToFrom row18908Orientation.signs (fun _ => false) box18908_9_start = true :=
  Tree.checkToFrom_split_eq box18908_9_gram0_run box18908_9_gram0_left_eq box18908_9_gram0_right_eq box18908_9_gram1_checked box18908_9_gram6_checked

def box18908_9 : CoherenceTree 12 := .box box18908_9_gram0

theorem box18908_9_checked : box18908_9.withAngles row18908Pattern row18908Orientation.signs row18908Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18908Pattern) (s := row18908Orientation.signs) (cuts := row18908Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box18908_9_gram0)
    box18908_9_start_eq box18908_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
