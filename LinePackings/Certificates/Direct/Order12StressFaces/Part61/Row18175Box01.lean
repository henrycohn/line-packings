module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box18175_1_start : Option (Grid 12) := box18175_1_startRows.map Grid.ofRows
private theorem box18175_1_start_eq : (some (angleStart row18175Pattern row18175Cuts (204157319045446, 204526754952379))) = box18175_1_start := by decide +kernel

private def box18175_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_1_start.bind (run row18175Orientation.signs 11 0x4231213032102153423021303210215387b121303210))).map Grid.toRows)
private def box18175_1_gram0_run0 : Option (Grid 12) := box18175_1_gram0_run0Rows.map Grid.ofRows
private theorem box18175_1_gram0_run0_eq : (box18175_1_start.bind (run row18175Orientation.signs 11 0x4231213032102153423021303210215387b121303210)) = box18175_1_gram0_run0 := by decide +kernel

private theorem box18175_1_gram0_run : box18175_1_start.bind (run row18175Orientation.signs 11 0x4231213032102153423021303210215387b121303210) = box18175_1_gram0_run0 :=
  box18175_1_gram0_run0_eq

private def box18175_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_1_gram0_run0 0 0 1 10 (126188489810634) false).map Grid.toRows)
private def box18175_1_gram0_left : Option (Grid 12) := box18175_1_gram0_leftRows.map Grid.ofRows
private theorem box18175_1_gram0_left_eq : splitChild? row18175Orientation.signs box18175_1_gram0_run0 0 0 1 10 (126188489810634) false = box18175_1_gram0_left := by decide +kernel

private def box18175_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_1_gram0_run0 0 0 1 10 (126188489810634) true).map Grid.toRows)
private def box18175_1_gram0_right : Option (Grid 12) := box18175_1_gram0_rightRows.map Grid.ofRows
private theorem box18175_1_gram0_right_eq : splitChild? row18175Orientation.signs box18175_1_gram0_run0 0 0 1 10 (126188489810634) true = box18175_1_gram0_right := by decide +kernel

private def box18175_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_1_gram0_left.bind (run row18175Orientation.signs 21 0x32baa3b7b3a7a2b5ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210))).map Grid.toRows)
private def box18175_1_gram1_run0 : Option (Grid 12) := box18175_1_gram1_run0Rows.map Grid.ofRows
private theorem box18175_1_gram1_run0_eq : (box18175_1_gram0_left.bind (run row18175Orientation.signs 21 0x32baa3b7b3a7a2b5ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210)) = box18175_1_gram1_run0 := by decide +kernel

private theorem box18175_1_gram1_run : box18175_1_gram0_left.bind (run row18175Orientation.signs 21 0x32baa3b7b3a7a2b5ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210) = box18175_1_gram1_run0 :=
  box18175_1_gram1_run0_eq

def box18175_1_gram1 : Tree 12 := .close 21 0x32baa3b7b3a7a2b5ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210
private theorem box18175_1_gram1_checked : box18175_1_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box18175_1_gram1_run (by decide +kernel)

private def box18175_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_1_gram0_right.bind (run row18175Orientation.signs 11 0x42105021213032102153213032102153ba7121303210))).map Grid.toRows)
private def box18175_1_gram2_run0 : Option (Grid 12) := box18175_1_gram2_run0Rows.map Grid.ofRows
private theorem box18175_1_gram2_run0_eq : (box18175_1_gram0_right.bind (run row18175Orientation.signs 11 0x42105021213032102153213032102153ba7121303210)) = box18175_1_gram2_run0 := by decide +kernel

private theorem box18175_1_gram2_run : box18175_1_gram0_right.bind (run row18175Orientation.signs 11 0x42105021213032102153213032102153ba7121303210) = box18175_1_gram2_run0 :=
  box18175_1_gram2_run0_eq

private def box18175_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_1_gram2_run0 0 0 3 10 (-69046323276934) false).map Grid.toRows)
private def box18175_1_gram2_left : Option (Grid 12) := box18175_1_gram2_leftRows.map Grid.ofRows
private theorem box18175_1_gram2_left_eq : splitChild? row18175Orientation.signs box18175_1_gram2_run0 0 0 3 10 (-69046323276934) false = box18175_1_gram2_left := by decide +kernel

private def box18175_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_1_gram2_run0 0 0 3 10 (-69046323276934) true).map Grid.toRows)
private def box18175_1_gram2_right : Option (Grid 12) := box18175_1_gram2_rightRows.map Grid.ofRows
private theorem box18175_1_gram2_right_eq : splitChild? row18175Orientation.signs box18175_1_gram2_run0 0 0 3 10 (-69046323276934) true = box18175_1_gram2_right := by decide +kernel

private def box18175_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_1_gram2_left.bind (run row18175Orientation.signs 18 0x321032ba21b8a3b7b3a7a2b5b1a5b2a3ba73b352ba32a341b231823183b7b3a7b1a5a132))).map Grid.toRows)
private def box18175_1_gram3_run0 : Option (Grid 12) := box18175_1_gram3_run0Rows.map Grid.ofRows
private theorem box18175_1_gram3_run0_eq : (box18175_1_gram2_left.bind (run row18175Orientation.signs 18 0x321032ba21b8a3b7b3a7a2b5b1a5b2a3ba73b352ba32a341b231823183b7b3a7b1a5a132)) = box18175_1_gram3_run0 := by decide +kernel

private theorem box18175_1_gram3_run : box18175_1_gram2_left.bind (run row18175Orientation.signs 18 0x321032ba21b8a3b7b3a7a2b5b1a5b2a3ba73b352ba32a341b231823183b7b3a7b1a5a132) = box18175_1_gram3_run0 :=
  box18175_1_gram3_run0_eq

def box18175_1_gram3 : Tree 12 := .close 18 0x321032ba21b8a3b7b3a7a2b5b1a5b2a3ba73b352ba32a341b231823183b7b3a7b1a5a132
private theorem box18175_1_gram3_checked : box18175_1_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box18175_1_gram3_run (by decide +kernel)

private def box18175_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_1_gram2_right.bind (run row18175Orientation.signs 10 0x92a69253a692953292a69253a69292a695a392a3))).map Grid.toRows)
private def box18175_1_gram4_run0 : Option (Grid 12) := box18175_1_gram4_run0Rows.map Grid.ofRows
private theorem box18175_1_gram4_run0_eq : (box18175_1_gram2_right.bind (run row18175Orientation.signs 10 0x92a69253a692953292a69253a69292a695a392a3)) = box18175_1_gram4_run0 := by decide +kernel

private theorem box18175_1_gram4_run : box18175_1_gram2_right.bind (run row18175Orientation.signs 10 0x92a69253a692953292a69253a69292a695a392a3) = box18175_1_gram4_run0 :=
  box18175_1_gram4_run0_eq

private def box18175_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_1_gram4_run0 0 0 1 10 (165357622381506) false).map Grid.toRows)
private def box18175_1_gram4_left : Option (Grid 12) := box18175_1_gram4_leftRows.map Grid.ofRows
private theorem box18175_1_gram4_left_eq : splitChild? row18175Orientation.signs box18175_1_gram4_run0 0 0 1 10 (165357622381506) false = box18175_1_gram4_left := by decide +kernel

private def box18175_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_1_gram4_run0 0 0 1 10 (165357622381506) true).map Grid.toRows)
private def box18175_1_gram4_right : Option (Grid 12) := box18175_1_gram4_rightRows.map Grid.ofRows
private theorem box18175_1_gram4_right_eq : splitChild? row18175Orientation.signs box18175_1_gram4_run0 0 0 1 10 (165357622381506) true = box18175_1_gram4_right := by decide +kernel

private def box18175_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_1_gram4_left.bind (run row18175Orientation.signs 11 0x214042966498986282b182a1b251a8b7b1a5a8b1ba21))).map Grid.toRows)
private def box18175_1_gram5_run0 : Option (Grid 12) := box18175_1_gram5_run0Rows.map Grid.ofRows
private theorem box18175_1_gram5_run0_eq : (box18175_1_gram4_left.bind (run row18175Orientation.signs 11 0x214042966498986282b182a1b251a8b7b1a5a8b1ba21)) = box18175_1_gram5_run0 := by decide +kernel

private theorem box18175_1_gram5_run : box18175_1_gram4_left.bind (run row18175Orientation.signs 11 0x214042966498986282b182a1b251a8b7b1a5a8b1ba21) = box18175_1_gram5_run0 :=
  box18175_1_gram5_run0_eq

def box18175_1_gram5 : Tree 12 := .close 11 0x214042966498986282b182a1b251a8b7b1a5a8b1ba21
private theorem box18175_1_gram5_checked : box18175_1_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box18175_1_gram5_run (by decide +kernel)

private def box18175_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_1_gram4_right.bind (run row18175Orientation.signs 13 0x2140429664a060a2a69292a6a69292a3a253a341a451a051a431))).map Grid.toRows)
private def box18175_1_gram6_run0 : Option (Grid 12) := box18175_1_gram6_run0Rows.map Grid.ofRows
private theorem box18175_1_gram6_run0_eq : (box18175_1_gram4_right.bind (run row18175Orientation.signs 13 0x2140429664a060a2a69292a6a69292a3a253a341a451a051a431)) = box18175_1_gram6_run0 := by decide +kernel

private theorem box18175_1_gram6_run : box18175_1_gram4_right.bind (run row18175Orientation.signs 13 0x2140429664a060a2a69292a6a69292a3a253a341a451a051a431) = box18175_1_gram6_run0 :=
  box18175_1_gram6_run0_eq

def box18175_1_gram6 : Tree 12 := .close 13 0x2140429664a060a2a69292a6a69292a3a253a341a451a051a431
private theorem box18175_1_gram6_checked : box18175_1_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box18175_1_gram6_run (by decide +kernel)

def box18175_1_gram4 : Tree 12 := .split 10 0x92a69253a692953292a69253a69292a695a392a3 1 10 (165357622381506) box18175_1_gram5 box18175_1_gram6
private theorem box18175_1_gram4_checked : box18175_1_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box18175_1_gram4_run box18175_1_gram4_left_eq box18175_1_gram4_right_eq box18175_1_gram5_checked box18175_1_gram6_checked

def box18175_1_gram2 : Tree 12 := .split 11 0x42105021213032102153213032102153ba7121303210 3 10 (-69046323276934) box18175_1_gram3 box18175_1_gram4
private theorem box18175_1_gram2_checked : box18175_1_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_1_gram2_run box18175_1_gram2_left_eq box18175_1_gram2_right_eq box18175_1_gram3_checked box18175_1_gram4_checked

def box18175_1_gram0 : Tree 12 := .split 11 0x4231213032102153423021303210215387b121303210 1 10 (126188489810634) box18175_1_gram1 box18175_1_gram2
private theorem box18175_1_gram0_checked : box18175_1_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_1_start = true :=
  Tree.checkToFrom_split_eq box18175_1_gram0_run box18175_1_gram0_left_eq box18175_1_gram0_right_eq box18175_1_gram1_checked box18175_1_gram2_checked

def box18175_1 : CoherenceTree 12 := .box box18175_1_gram0

theorem box18175_1_checked : box18175_1.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box18175_1_gram0)
    box18175_1_start_eq box18175_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
