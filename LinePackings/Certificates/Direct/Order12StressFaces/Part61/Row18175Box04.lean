module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box18175_4_start : Option (Grid 12) := box18175_4_startRows.map Grid.ofRows
private theorem box18175_4_start_eq : (some (angleStart row18175Pattern row18175Cuts (205265626766245, 205635062673177))) = box18175_4_start := by decide +kernel

private def box18175_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_4_start.bind (run row18175Orientation.signs 20 0x213032102153213032102153a15242315430213032105021423021303210215387b1804121303210))).map Grid.toRows)
private def box18175_4_gram0_run0 : Option (Grid 12) := box18175_4_gram0_run0Rows.map Grid.ofRows
private theorem box18175_4_gram0_run0_eq : (box18175_4_start.bind (run row18175Orientation.signs 20 0x213032102153213032102153a15242315430213032105021423021303210215387b1804121303210)) = box18175_4_gram0_run0 := by decide +kernel

private theorem box18175_4_gram0_run : box18175_4_start.bind (run row18175Orientation.signs 20 0x213032102153213032102153a15242315430213032105021423021303210215387b1804121303210) = box18175_4_gram0_run0 :=
  box18175_4_gram0_run0_eq

private def box18175_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_4_gram0_run0 0 0 1 10 (127106412567402) false).map Grid.toRows)
private def box18175_4_gram0_left : Option (Grid 12) := box18175_4_gram0_leftRows.map Grid.ofRows
private theorem box18175_4_gram0_left_eq : splitChild? row18175Orientation.signs box18175_4_gram0_run0 0 0 1 10 (127106412567402) false = box18175_4_gram0_left := by decide +kernel

private def box18175_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_4_gram0_run0 0 0 1 10 (127106412567402) true).map Grid.toRows)
private def box18175_4_gram0_right : Option (Grid 12) := box18175_4_gram0_rightRows.map Grid.ofRows
private theorem box18175_4_gram0_right_eq : splitChild? row18175Orientation.signs box18175_4_gram0_run0 0 0 1 10 (127106412567402) true = box18175_4_gram0_right := by decide +kernel

private def box18175_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_4_gram0_left.bind (run row18175Orientation.signs 21 0xa23121303210a3b7ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210))).map Grid.toRows)
private def box18175_4_gram1_run0 : Option (Grid 12) := box18175_4_gram1_run0Rows.map Grid.ofRows
private theorem box18175_4_gram1_run0_eq : (box18175_4_gram0_left.bind (run row18175Orientation.signs 21 0xa23121303210a3b7ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210)) = box18175_4_gram1_run0 := by decide +kernel

private theorem box18175_4_gram1_run : box18175_4_gram0_left.bind (run row18175Orientation.signs 21 0xa23121303210a3b7ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210) = box18175_4_gram1_run0 :=
  box18175_4_gram1_run0_eq

def box18175_4_gram1 : Tree 12 := .close 21 0xa23121303210a3b7ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a32121303210
private theorem box18175_4_gram1_checked : box18175_4_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box18175_4_gram1_run (by decide +kernel)

private def box18175_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_4_gram0_right.bind (run row18175Orientation.signs 16 0x5410321021535021213032102153213032102153213032102153ba7121303210))).map Grid.toRows)
private def box18175_4_gram2_run0 : Option (Grid 12) := box18175_4_gram2_run0Rows.map Grid.ofRows
private theorem box18175_4_gram2_run0_eq : (box18175_4_gram0_right.bind (run row18175Orientation.signs 16 0x5410321021535021213032102153213032102153213032102153ba7121303210)) = box18175_4_gram2_run0 := by decide +kernel

private theorem box18175_4_gram2_run : box18175_4_gram0_right.bind (run row18175Orientation.signs 16 0x5410321021535021213032102153213032102153213032102153ba7121303210) = box18175_4_gram2_run0 :=
  box18175_4_gram2_run0_eq

private def box18175_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_4_gram2_run0 0 0 3 10 (-69199589593426) false).map Grid.toRows)
private def box18175_4_gram2_left : Option (Grid 12) := box18175_4_gram2_leftRows.map Grid.ofRows
private theorem box18175_4_gram2_left_eq : splitChild? row18175Orientation.signs box18175_4_gram2_run0 0 0 3 10 (-69199589593426) false = box18175_4_gram2_left := by decide +kernel

private def box18175_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_4_gram2_run0 0 0 3 10 (-69199589593426) true).map Grid.toRows)
private def box18175_4_gram2_right : Option (Grid 12) := box18175_4_gram2_rightRows.map Grid.ofRows
private theorem box18175_4_gram2_right_eq : splitChild? row18175Orientation.signs box18175_4_gram2_run0 0 0 3 10 (-69199589593426) true = box18175_4_gram2_right := by decide +kernel

private def box18175_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_4_gram2_left.bind (run row18175Orientation.signs 14 0x312021b832b5b2a3ba73b352ba32a341b231823183b7b3a7b1a5a132))).map Grid.toRows)
private def box18175_4_gram3_run0 : Option (Grid 12) := box18175_4_gram3_run0Rows.map Grid.ofRows
private theorem box18175_4_gram3_run0_eq : (box18175_4_gram2_left.bind (run row18175Orientation.signs 14 0x312021b832b5b2a3ba73b352ba32a341b231823183b7b3a7b1a5a132)) = box18175_4_gram3_run0 := by decide +kernel

private theorem box18175_4_gram3_run : box18175_4_gram2_left.bind (run row18175Orientation.signs 14 0x312021b832b5b2a3ba73b352ba32a341b231823183b7b3a7b1a5a132) = box18175_4_gram3_run0 :=
  box18175_4_gram3_run0_eq

def box18175_4_gram3 : Tree 12 := .close 14 0x312021b832b5b2a3ba73b352ba32a341b231823183b7b3a7b1a5a132
private theorem box18175_4_gram3_checked : box18175_4_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box18175_4_gram3_run (by decide +kernel)

private def box18175_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_4_gram2_right.bind (run row18175Orientation.signs 3 0x9041913292a6))).map Grid.toRows)
private def box18175_4_gram4_run0 : Option (Grid 12) := box18175_4_gram4_run0Rows.map Grid.ofRows
private theorem box18175_4_gram4_run0_eq : (box18175_4_gram2_right.bind (run row18175Orientation.signs 3 0x9041913292a6)) = box18175_4_gram4_run0 := by decide +kernel

private theorem box18175_4_gram4_run : box18175_4_gram2_right.bind (run row18175Orientation.signs 3 0x9041913292a6) = box18175_4_gram4_run0 :=
  box18175_4_gram4_run0_eq

private def box18175_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_4_gram4_run0 0 0 1 10 (166370737620289) false).map Grid.toRows)
private def box18175_4_gram4_left : Option (Grid 12) := box18175_4_gram4_leftRows.map Grid.ofRows
private theorem box18175_4_gram4_left_eq : splitChild? row18175Orientation.signs box18175_4_gram4_run0 0 0 1 10 (166370737620289) false = box18175_4_gram4_left := by decide +kernel

private def box18175_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_4_gram4_run0 0 0 1 10 (166370737620289) true).map Grid.toRows)
private def box18175_4_gram4_right : Option (Grid 12) := box18175_4_gram4_rightRows.map Grid.ofRows
private theorem box18175_4_gram4_right_eq : splitChild? row18175Orientation.signs box18175_4_gram4_run0 0 0 1 10 (166370737620289) true = box18175_4_gram4_right := by decide +kernel

private def box18175_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_4_gram4_left.bind (run row18175Orientation.signs 10 0x82b182a1a8b7b352a8b187b1b251b1a5a051ba21))).map Grid.toRows)
private def box18175_4_gram5_run0 : Option (Grid 12) := box18175_4_gram5_run0Rows.map Grid.ofRows
private theorem box18175_4_gram5_run0_eq : (box18175_4_gram4_left.bind (run row18175Orientation.signs 10 0x82b182a1a8b7b352a8b187b1b251b1a5a051ba21)) = box18175_4_gram5_run0 := by decide +kernel

private theorem box18175_4_gram5_run : box18175_4_gram4_left.bind (run row18175Orientation.signs 10 0x82b182a1a8b7b352a8b187b1b251b1a5a051ba21) = box18175_4_gram5_run0 :=
  box18175_4_gram5_run0_eq

private def box18175_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_4_gram5_run0 0 0 3 10 (-43552264760668) false).map Grid.toRows)
private def box18175_4_gram5_left : Option (Grid 12) := box18175_4_gram5_leftRows.map Grid.ofRows
private theorem box18175_4_gram5_left_eq : splitChild? row18175Orientation.signs box18175_4_gram5_run0 0 0 3 10 (-43552264760668) false = box18175_4_gram5_left := by decide +kernel

private def box18175_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_4_gram5_run0 0 0 3 10 (-43552264760668) true).map Grid.toRows)
private def box18175_4_gram5_right : Option (Grid 12) := box18175_4_gram5_rightRows.map Grid.ofRows
private theorem box18175_4_gram5_right_eq : splitChild? row18175Orientation.signs box18175_4_gram5_run0 0 0 3 10 (-43552264760668) true = box18175_4_gram5_right := by decide +kernel

private def box18175_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_4_gram5_left.bind (run row18175Orientation.signs 15 0x421042b82187829672b5b2a375939871b43172a0b3a797a395a392a370a3))).map Grid.toRows)
private def box18175_4_gram6_run0 : Option (Grid 12) := box18175_4_gram6_run0Rows.map Grid.ofRows
private theorem box18175_4_gram6_run0_eq : (box18175_4_gram5_left.bind (run row18175Orientation.signs 15 0x421042b82187829672b5b2a375939871b43172a0b3a797a395a392a370a3)) = box18175_4_gram6_run0 := by decide +kernel

private theorem box18175_4_gram6_run : box18175_4_gram5_left.bind (run row18175Orientation.signs 15 0x421042b82187829672b5b2a375939871b43172a0b3a797a395a392a370a3) = box18175_4_gram6_run0 :=
  box18175_4_gram6_run0_eq

def box18175_4_gram6 : Tree 12 := .close 15 0x421042b82187829672b5b2a375939871b43172a0b3a797a395a392a370a3
private theorem box18175_4_gram6_checked : box18175_4_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box18175_4_gram6_run (by decide +kernel)

private def box18175_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_4_gram5_right.bind (run row18175Orientation.signs 22 0xa27372817230709882969084905497a395a392a3809298628052827182969354905495a392a372a390a3a253))).map Grid.toRows)
private def box18175_4_gram7_run0 : Option (Grid 12) := box18175_4_gram7_run0Rows.map Grid.ofRows
private theorem box18175_4_gram7_run0_eq : (box18175_4_gram5_right.bind (run row18175Orientation.signs 22 0xa27372817230709882969084905497a395a392a3809298628052827182969354905495a392a372a390a3a253)) = box18175_4_gram7_run0 := by decide +kernel

private theorem box18175_4_gram7_run : box18175_4_gram5_right.bind (run row18175Orientation.signs 22 0xa27372817230709882969084905497a395a392a3809298628052827182969354905495a392a372a390a3a253) = box18175_4_gram7_run0 :=
  box18175_4_gram7_run0_eq

def box18175_4_gram7 : Tree 12 := .close 22 0xa27372817230709882969084905497a395a392a3809298628052827182969354905495a392a372a390a3a253
private theorem box18175_4_gram7_checked : box18175_4_gram7.checkToFrom row18175Orientation.signs (fun _ => false) box18175_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box18175_4_gram7_run (by decide +kernel)

def box18175_4_gram5 : Tree 12 := .split 10 0x82b182a1a8b7b352a8b187b1b251b1a5a051ba21 3 10 (-43552264760668) box18175_4_gram6 box18175_4_gram7
private theorem box18175_4_gram5_checked : box18175_4_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box18175_4_gram5_run box18175_4_gram5_left_eq box18175_4_gram5_right_eq box18175_4_gram6_checked box18175_4_gram7_checked

private def box18175_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_4_gram4_right.bind (run row18175Orientation.signs 24 0x92a6a69292a6a69292a6a69292a6a69292a6a69292a6a69292a6a692905495a392a3a253a341904191a390a3a451a051))).map Grid.toRows)
private def box18175_4_gram8_run0 : Option (Grid 12) := box18175_4_gram8_run0Rows.map Grid.ofRows
private theorem box18175_4_gram8_run0_eq : (box18175_4_gram4_right.bind (run row18175Orientation.signs 24 0x92a6a69292a6a69292a6a69292a6a69292a6a69292a6a69292a6a692905495a392a3a253a341904191a390a3a451a051)) = box18175_4_gram8_run0 := by decide +kernel

private theorem box18175_4_gram8_run : box18175_4_gram4_right.bind (run row18175Orientation.signs 24 0x92a6a69292a6a69292a6a69292a6a69292a6a69292a6a69292a6a692905495a392a3a253a341904191a390a3a451a051) = box18175_4_gram8_run0 :=
  box18175_4_gram8_run0_eq

private def box18175_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_4_gram8_run0 0 0 1 10 (186002900146733) false).map Grid.toRows)
private def box18175_4_gram8_left : Option (Grid 12) := box18175_4_gram8_leftRows.map Grid.ofRows
private theorem box18175_4_gram8_left_eq : splitChild? row18175Orientation.signs box18175_4_gram8_run0 0 0 1 10 (186002900146733) false = box18175_4_gram8_left := by decide +kernel

private def box18175_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_4_gram8_run0 0 0 1 10 (186002900146733) true).map Grid.toRows)
private def box18175_4_gram8_right : Option (Grid 12) := box18175_4_gram8_rightRows.map Grid.ofRows
private theorem box18175_4_gram8_right_eq : splitChild? row18175Orientation.signs box18175_4_gram8_run0 0 0 1 10 (186002900146733) true = box18175_4_gram8_right := by decide +kernel

private def box18175_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_4_gram8_left.bind (run row18175Orientation.signs 18 0xa420429692a3a253a34164a032a0935495a3a253a692609254a1a451a051a341a041a431))).map Grid.toRows)
private def box18175_4_gram9_run0 : Option (Grid 12) := box18175_4_gram9_run0Rows.map Grid.ofRows
private theorem box18175_4_gram9_run0_eq : (box18175_4_gram8_left.bind (run row18175Orientation.signs 18 0xa420429692a3a253a34164a032a0935495a3a253a692609254a1a451a051a341a041a431)) = box18175_4_gram9_run0 := by decide +kernel

private theorem box18175_4_gram9_run : box18175_4_gram8_left.bind (run row18175Orientation.signs 18 0xa420429692a3a253a34164a032a0935495a3a253a692609254a1a451a051a341a041a431) = box18175_4_gram9_run0 :=
  box18175_4_gram9_run0_eq

def box18175_4_gram9 : Tree 12 := .close 18 0xa420429692a3a253a34164a032a0935495a3a253a692609254a1a451a051a341a041a431
private theorem box18175_4_gram9_checked : box18175_4_gram9.checkToFrom row18175Orientation.signs (fun _ => false) box18175_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box18175_4_gram9_run (by decide +kernel)

private def box18175_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_4_gram8_right.bind (run row18175Orientation.signs 1 0xa031))).map Grid.toRows)
private def box18175_4_gram10_run0 : Option (Grid 12) := box18175_4_gram10_run0Rows.map Grid.ofRows
private theorem box18175_4_gram10_run0_eq : (box18175_4_gram8_right.bind (run row18175Orientation.signs 1 0xa031)) = box18175_4_gram10_run0 := by decide +kernel

private theorem box18175_4_gram10_run : box18175_4_gram8_right.bind (run row18175Orientation.signs 1 0xa031) = box18175_4_gram10_run0 :=
  box18175_4_gram10_run0_eq

def box18175_4_gram10 : Tree 12 := .close 1 0xa031
private theorem box18175_4_gram10_checked : box18175_4_gram10.checkToFrom row18175Orientation.signs (fun _ => false) box18175_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box18175_4_gram10_run (by decide +kernel)

def box18175_4_gram8 : Tree 12 := .split 24 0x92a6a69292a6a69292a6a69292a6a69292a6a69292a6a69292a6a692905495a392a3a253a341904191a390a3a451a051 1 10 (186002900146733) box18175_4_gram9 box18175_4_gram10
private theorem box18175_4_gram8_checked : box18175_4_gram8.checkToFrom row18175Orientation.signs (fun _ => false) box18175_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box18175_4_gram8_run box18175_4_gram8_left_eq box18175_4_gram8_right_eq box18175_4_gram9_checked box18175_4_gram10_checked

def box18175_4_gram4 : Tree 12 := .split 3 0x9041913292a6 1 10 (166370737620289) box18175_4_gram5 box18175_4_gram8
private theorem box18175_4_gram4_checked : box18175_4_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box18175_4_gram4_run box18175_4_gram4_left_eq box18175_4_gram4_right_eq box18175_4_gram5_checked box18175_4_gram8_checked

def box18175_4_gram2 : Tree 12 := .split 16 0x5410321021535021213032102153213032102153213032102153ba7121303210 3 10 (-69199589593426) box18175_4_gram3 box18175_4_gram4
private theorem box18175_4_gram2_checked : box18175_4_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_4_gram2_run box18175_4_gram2_left_eq box18175_4_gram2_right_eq box18175_4_gram3_checked box18175_4_gram4_checked

def box18175_4_gram0 : Tree 12 := .split 20 0x213032102153213032102153a15242315430213032105021423021303210215387b1804121303210 1 10 (127106412567402) box18175_4_gram1 box18175_4_gram2
private theorem box18175_4_gram0_checked : box18175_4_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_4_start = true :=
  Tree.checkToFrom_split_eq box18175_4_gram0_run box18175_4_gram0_left_eq box18175_4_gram0_right_eq box18175_4_gram1_checked box18175_4_gram2_checked

def box18175_4 : CoherenceTree 12 := .box box18175_4_gram0

theorem box18175_4_checked : box18175_4.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box18175_4_gram0)
    box18175_4_start_eq box18175_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
