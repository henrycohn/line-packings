module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18908 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18908_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18908Pattern row18908Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box18908_11_start : Option (Grid 12) := box18908_11_startRows.map Grid.ofRows
private theorem box18908_11_start_eq : (some (angleStart row18908Pattern row18908Cuts (207851678114774, 208221114021707))) = box18908_11_start := by decide +kernel

private def box18908_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_11_start.bind (run row18908Orientation.signs 30 0x502182302130321021532130321021532130321075a42153213032102153a374a17475a174a15471435121303210b1a5a174215374a1a17474a154a1))).map Grid.toRows)
private def box18908_11_gram0_run0 : Option (Grid 12) := box18908_11_gram0_run0Rows.map Grid.ofRows
private theorem box18908_11_gram0_run0_eq : (box18908_11_start.bind (run row18908Orientation.signs 30 0x502182302130321021532130321021532130321075a42153213032102153a374a17475a174a15471435121303210b1a5a174215374a1a17474a154a1)) = box18908_11_gram0_run0 := by decide +kernel

private theorem box18908_11_gram0_run : box18908_11_start.bind (run row18908Orientation.signs 30 0x502182302130321021532130321021532130321075a42153213032102153a374a17475a174a15471435121303210b1a5a174215374a1a17474a154a1) = box18908_11_gram0_run0 :=
  box18908_11_gram0_run0_eq

private def box18908_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_11_gram0_run0 0 0 2 8 (-24274954581983) false).map Grid.toRows)
private def box18908_11_gram0_left : Option (Grid 12) := box18908_11_gram0_leftRows.map Grid.ofRows
private theorem box18908_11_gram0_left_eq : splitChild? row18908Orientation.signs box18908_11_gram0_run0 0 0 2 8 (-24274954581983) false = box18908_11_gram0_left := by decide +kernel

private def box18908_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_11_gram0_run0 0 0 2 8 (-24274954581983) true).map Grid.toRows)
private def box18908_11_gram0_right : Option (Grid 12) := box18908_11_gram0_rightRows.map Grid.ofRows
private theorem box18908_11_gram0_right_eq : splitChild? row18908Orientation.signs box18908_11_gram0_run0 0 0 2 8 (-24274954581983) true = box18908_11_gram0_right := by decide +kernel

private def box18908_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_11_gram0_left.bind (run row18908Orientation.signs 16 0xa2858253725321303210215350212130321072a5a28582532153213032102153))).map Grid.toRows)
private def box18908_11_gram1_run0 : Option (Grid 12) := box18908_11_gram1_run0Rows.map Grid.ofRows
private theorem box18908_11_gram1_run0_eq : (box18908_11_gram0_left.bind (run row18908Orientation.signs 16 0xa2858253725321303210215350212130321072a5a28582532153213032102153)) = box18908_11_gram1_run0 := by decide +kernel

private theorem box18908_11_gram1_run : box18908_11_gram0_left.bind (run row18908Orientation.signs 16 0xa2858253725321303210215350212130321072a5a28582532153213032102153) = box18908_11_gram1_run0 :=
  box18908_11_gram1_run0_eq

private def box18908_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_11_gram1_run0 0 0 2 7 (27188268226815) false).map Grid.toRows)
private def box18908_11_gram1_left : Option (Grid 12) := box18908_11_gram1_leftRows.map Grid.ofRows
private theorem box18908_11_gram1_left_eq : splitChild? row18908Orientation.signs box18908_11_gram1_run0 0 0 2 7 (27188268226815) false = box18908_11_gram1_left := by decide +kernel

private def box18908_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_11_gram1_run0 0 0 2 7 (27188268226815) true).map Grid.toRows)
private def box18908_11_gram1_right : Option (Grid 12) := box18908_11_gram1_rightRows.map Grid.ofRows
private theorem box18908_11_gram1_right_eq : splitChild? row18908Orientation.signs box18908_11_gram1_run0 0 0 2 7 (27188268226815) true = box18908_11_gram1_right := by decide +kernel

private def box18908_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_11_gram1_left.bind (run row18908Orientation.signs 1 0x72b3))).map Grid.toRows)
private def box18908_11_gram2_run0 : Option (Grid 12) := box18908_11_gram2_run0Rows.map Grid.ofRows
private theorem box18908_11_gram2_run0_eq : (box18908_11_gram1_left.bind (run row18908Orientation.signs 1 0x72b3)) = box18908_11_gram2_run0 := by decide +kernel

private theorem box18908_11_gram2_run : box18908_11_gram1_left.bind (run row18908Orientation.signs 1 0x72b3) = box18908_11_gram2_run0 :=
  box18908_11_gram2_run0_eq

private def box18908_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_11_gram2_run0 0 0 1 11 (53337155653405) false).map Grid.toRows)
private def box18908_11_gram2_left : Option (Grid 12) := box18908_11_gram2_leftRows.map Grid.ofRows
private theorem box18908_11_gram2_left_eq : splitChild? row18908Orientation.signs box18908_11_gram2_run0 0 0 1 11 (53337155653405) false = box18908_11_gram2_left := by decide +kernel

private def box18908_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_11_gram2_run0 0 0 1 11 (53337155653405) true).map Grid.toRows)
private def box18908_11_gram2_right : Option (Grid 12) := box18908_11_gram2_rightRows.map Grid.ofRows
private theorem box18908_11_gram2_right_eq : splitChild? row18908Orientation.signs box18908_11_gram2_run0 0 0 1 11 (53337155653405) true = box18908_11_gram2_right := by decide +kernel

private def box18908_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_11_gram2_left.bind (run row18908Orientation.signs 18 0xb231b17272a575a471b375a15471b231b1a775a471b35471b1a775a471b3b1725471b1a7))).map Grid.toRows)
private def box18908_11_gram3_run0 : Option (Grid 12) := box18908_11_gram3_run0Rows.map Grid.ofRows
private theorem box18908_11_gram3_run0_eq : (box18908_11_gram2_left.bind (run row18908Orientation.signs 18 0xb231b17272a575a471b375a15471b231b1a775a471b35471b1a775a471b3b1725471b1a7)) = box18908_11_gram3_run0 := by decide +kernel

private theorem box18908_11_gram3_run : box18908_11_gram2_left.bind (run row18908Orientation.signs 18 0xb231b17272a575a471b375a15471b231b1a775a471b35471b1a775a471b3b1725471b1a7) = box18908_11_gram3_run0 :=
  box18908_11_gram3_run0_eq

private def box18908_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_11_gram3_run0 0 0 5 11 (116985942873214) false).map Grid.toRows)
private def box18908_11_gram3_left : Option (Grid 12) := box18908_11_gram3_leftRows.map Grid.ofRows
private theorem box18908_11_gram3_left_eq : splitChild? row18908Orientation.signs box18908_11_gram3_run0 0 0 5 11 (116985942873214) false = box18908_11_gram3_left := by decide +kernel

private def box18908_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_11_gram3_run0 0 0 5 11 (116985942873214) true).map Grid.toRows)
private def box18908_11_gram3_right : Option (Grid 12) := box18908_11_gram3_rightRows.map Grid.ofRows
private theorem box18908_11_gram3_right_eq : splitChild? row18908Orientation.signs box18908_11_gram3_run0 0 0 5 11 (116985942873214) true = box18908_11_gram3_right := by decide +kernel

private def box18908_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_11_gram3_left.bind (run row18908Orientation.signs 9 0x312032b721b772a5b7a175baa2b5b1a5b532))).map Grid.toRows)
private def box18908_11_gram4_run0 : Option (Grid 12) := box18908_11_gram4_run0Rows.map Grid.ofRows
private theorem box18908_11_gram4_run0_eq : (box18908_11_gram3_left.bind (run row18908Orientation.signs 9 0x312032b721b772a5b7a175baa2b5b1a5b532)) = box18908_11_gram4_run0 := by decide +kernel

private theorem box18908_11_gram4_run : box18908_11_gram3_left.bind (run row18908Orientation.signs 9 0x312032b721b772a5b7a175baa2b5b1a5b532) = box18908_11_gram4_run0 :=
  box18908_11_gram4_run0_eq

def box18908_11_gram4 : Tree 12 := .close 9 0x312032b721b772a5b7a175baa2b5b1a5b532
private theorem box18908_11_gram4_checked : box18908_11_gram4.checkToFrom row18908Orientation.signs (fun _ => false) box18908_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box18908_11_gram4_run (by decide +kernel)

private def box18908_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_11_gram3_right.bind (run row18908Orientation.signs 17 0xb083b352b0528052b532b231b0312130321085ba82baa2b521b3b253b153b052b532))).map Grid.toRows)
private def box18908_11_gram5_run0 : Option (Grid 12) := box18908_11_gram5_run0Rows.map Grid.ofRows
private theorem box18908_11_gram5_run0_eq : (box18908_11_gram3_right.bind (run row18908Orientation.signs 17 0xb083b352b0528052b532b231b0312130321085ba82baa2b521b3b253b153b052b532)) = box18908_11_gram5_run0 := by decide +kernel

private theorem box18908_11_gram5_run : box18908_11_gram3_right.bind (run row18908Orientation.signs 17 0xb083b352b0528052b532b231b0312130321085ba82baa2b521b3b253b153b052b532) = box18908_11_gram5_run0 :=
  box18908_11_gram5_run0_eq

def box18908_11_gram5 : Tree 12 := .close 17 0xb083b352b0528052b532b231b0312130321085ba82baa2b521b3b253b153b052b532
private theorem box18908_11_gram5_checked : box18908_11_gram5.checkToFrom row18908Orientation.signs (fun _ => false) box18908_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box18908_11_gram5_run (by decide +kernel)

def box18908_11_gram3 : Tree 12 := .split 18 0xb231b17272a575a471b375a15471b231b1a775a471b35471b1a775a471b3b1725471b1a7 5 11 (116985942873214) box18908_11_gram4 box18908_11_gram5
private theorem box18908_11_gram3_checked : box18908_11_gram3.checkToFrom row18908Orientation.signs (fun _ => false) box18908_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box18908_11_gram3_run box18908_11_gram3_left_eq box18908_11_gram3_right_eq box18908_11_gram4_checked box18908_11_gram5_checked

private def box18908_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_11_gram2_right.bind (run row18908Orientation.signs 5 0xb172b75272b1b5a1b271))).map Grid.toRows)
private def box18908_11_gram6_run0 : Option (Grid 12) := box18908_11_gram6_run0Rows.map Grid.ofRows
private theorem box18908_11_gram6_run0_eq : (box18908_11_gram2_right.bind (run row18908Orientation.signs 5 0xb172b75272b1b5a1b271)) = box18908_11_gram6_run0 := by decide +kernel

private theorem box18908_11_gram6_run : box18908_11_gram2_right.bind (run row18908Orientation.signs 5 0xb172b75272b1b5a1b271) = box18908_11_gram6_run0 :=
  box18908_11_gram6_run0_eq

def box18908_11_gram6 : Tree 12 := .close 5 0xb172b75272b1b5a1b271
private theorem box18908_11_gram6_checked : box18908_11_gram6.checkToFrom row18908Orientation.signs (fun _ => false) box18908_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box18908_11_gram6_run (by decide +kernel)

def box18908_11_gram2 : Tree 12 := .split 1 0x72b3 1 11 (53337155653405) box18908_11_gram3 box18908_11_gram6
private theorem box18908_11_gram2_checked : box18908_11_gram2.checkToFrom row18908Orientation.signs (fun _ => false) box18908_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box18908_11_gram2_run box18908_11_gram2_left_eq box18908_11_gram2_right_eq box18908_11_gram3_checked box18908_11_gram6_checked

private def box18908_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_11_gram1_right.bind (run row18908Orientation.signs 11 0x805181308052814082bab2a8805282baa27372b3b273))).map Grid.toRows)
private def box18908_11_gram7_run0 : Option (Grid 12) := box18908_11_gram7_run0Rows.map Grid.ofRows
private theorem box18908_11_gram7_run0_eq : (box18908_11_gram1_right.bind (run row18908Orientation.signs 11 0x805181308052814082bab2a8805282baa27372b3b273)) = box18908_11_gram7_run0 := by decide +kernel

private theorem box18908_11_gram7_run : box18908_11_gram1_right.bind (run row18908Orientation.signs 11 0x805181308052814082bab2a8805282baa27372b3b273) = box18908_11_gram7_run0 :=
  box18908_11_gram7_run0_eq

def box18908_11_gram7 : Tree 12 := .close 11 0x805181308052814082bab2a8805282baa27372b3b273
private theorem box18908_11_gram7_checked : box18908_11_gram7.checkToFrom row18908Orientation.signs (fun _ => false) box18908_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box18908_11_gram7_run (by decide +kernel)

def box18908_11_gram1 : Tree 12 := .split 16 0xa2858253725321303210215350212130321072a5a28582532153213032102153 2 7 (27188268226815) box18908_11_gram2 box18908_11_gram7
private theorem box18908_11_gram1_checked : box18908_11_gram1.checkToFrom row18908Orientation.signs (fun _ => false) box18908_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box18908_11_gram1_run box18908_11_gram1_left_eq box18908_11_gram1_right_eq box18908_11_gram2_checked box18908_11_gram7_checked

private def box18908_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_11_gram0_right.bind (run row18908Orientation.signs 1 0x8520))).map Grid.toRows)
private def box18908_11_gram8_run0 : Option (Grid 12) := box18908_11_gram8_run0Rows.map Grid.ofRows
private theorem box18908_11_gram8_run0_eq : (box18908_11_gram0_right.bind (run row18908Orientation.signs 1 0x8520)) = box18908_11_gram8_run0 := by decide +kernel

private theorem box18908_11_gram8_run : box18908_11_gram0_right.bind (run row18908Orientation.signs 1 0x8520) = box18908_11_gram8_run0 :=
  box18908_11_gram8_run0_eq

def box18908_11_gram8 : Tree 12 := .close 1 0x8520
private theorem box18908_11_gram8_checked : box18908_11_gram8.checkToFrom row18908Orientation.signs (fun _ => false) box18908_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box18908_11_gram8_run (by decide +kernel)

def box18908_11_gram0 : Tree 12 := .split 30 0x502182302130321021532130321021532130321075a42153213032102153a374a17475a174a15471435121303210b1a5a174215374a1a17474a154a1 2 8 (-24274954581983) box18908_11_gram1 box18908_11_gram8
private theorem box18908_11_gram0_checked : box18908_11_gram0.checkToFrom row18908Orientation.signs (fun _ => false) box18908_11_start = true :=
  Tree.checkToFrom_split_eq box18908_11_gram0_run box18908_11_gram0_left_eq box18908_11_gram0_right_eq box18908_11_gram1_checked box18908_11_gram8_checked

def box18908_11 : CoherenceTree 12 := .box box18908_11_gram0

theorem box18908_11_checked : box18908_11.withAngles row18908Pattern row18908Orientation.signs row18908Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18908Pattern) (s := row18908Orientation.signs) (cuts := row18908Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box18908_11_gram0)
    box18908_11_start_eq box18908_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
