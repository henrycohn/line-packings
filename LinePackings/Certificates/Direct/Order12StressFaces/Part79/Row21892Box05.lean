module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21892 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21892_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21892Pattern row21892Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box21892_5_start : Option (Grid 12) := box21892_5_startRows.map Grid.ofRows
private theorem box21892_5_start_eq : (some (angleStart row21892Pattern row21892Cuts (206373934487043, 206743370393976))) = box21892_5_start := by decide +kernel

private def box21892_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_5_start.bind (run row21892Orientation.signs 27 0x215321303210b2832153827121303210a2652153502121303210215321303210b2a6b183215395725371437173513251946021303210))).map Grid.toRows)
private def box21892_5_gram0_run0 : Option (Grid 12) := box21892_5_gram0_run0Rows.map Grid.ofRows
private theorem box21892_5_gram0_run0_eq : (box21892_5_start.bind (run row21892Orientation.signs 27 0x215321303210b2832153827121303210a2652153502121303210215321303210b2a6b183215395725371437173513251946021303210)) = box21892_5_gram0_run0 := by decide +kernel

private theorem box21892_5_gram0_run : box21892_5_start.bind (run row21892Orientation.signs 27 0x215321303210b2832153827121303210a2652153502121303210215321303210b2a6b183215395725371437173513251946021303210) = box21892_5_gram0_run0 :=
  box21892_5_gram0_run0_eq

private def box21892_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_5_gram0_run0 0 0 2 11 (-102551978035545) false).map Grid.toRows)
private def box21892_5_gram0_left : Option (Grid 12) := box21892_5_gram0_leftRows.map Grid.ofRows
private theorem box21892_5_gram0_left_eq : splitChild? row21892Orientation.signs box21892_5_gram0_run0 0 0 2 11 (-102551978035545) false = box21892_5_gram0_left := by decide +kernel

private def box21892_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_5_gram0_run0 0 0 2 11 (-102551978035545) true).map Grid.toRows)
private def box21892_5_gram0_right : Option (Grid 12) := box21892_5_gram0_rightRows.map Grid.ofRows
private theorem box21892_5_gram0_right_eq : splitChild? row21892Orientation.signs box21892_5_gram0_run0 0 0 2 11 (-102551978035545) true = box21892_5_gram0_right := by decide +kernel

private def box21892_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_5_gram0_left.bind (run row21892Orientation.signs 3 0xb352b5323210))).map Grid.toRows)
private def box21892_5_gram1_run0 : Option (Grid 12) := box21892_5_gram1_run0Rows.map Grid.ofRows
private theorem box21892_5_gram1_run0_eq : (box21892_5_gram0_left.bind (run row21892Orientation.signs 3 0xb352b5323210)) = box21892_5_gram1_run0 := by decide +kernel

private theorem box21892_5_gram1_run : box21892_5_gram0_left.bind (run row21892Orientation.signs 3 0xb352b5323210) = box21892_5_gram1_run0 :=
  box21892_5_gram1_run0_eq

def box21892_5_gram1 : Tree 12 := .close 3 0xb352b5323210
private theorem box21892_5_gram1_checked : box21892_5_gram1.checkToFrom row21892Orientation.signs (fun _ => false) box21892_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box21892_5_gram1_run (by decide +kernel)

private def box21892_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_5_gram0_right.bind (run row21892Orientation.signs 21 0xb27361b2b732a34121303210b198b1a59175a154b273b2532153b732b53275324351321054979573b273))).map Grid.toRows)
private def box21892_5_gram2_run0 : Option (Grid 12) := box21892_5_gram2_run0Rows.map Grid.ofRows
private theorem box21892_5_gram2_run0_eq : (box21892_5_gram0_right.bind (run row21892Orientation.signs 21 0xb27361b2b732a34121303210b198b1a59175a154b273b2532153b732b53275324351321054979573b273)) = box21892_5_gram2_run0 := by decide +kernel

private theorem box21892_5_gram2_run : box21892_5_gram0_right.bind (run row21892Orientation.signs 21 0xb27361b2b732a34121303210b198b1a59175a154b273b2532153b732b53275324351321054979573b273) = box21892_5_gram2_run0 :=
  box21892_5_gram2_run0_eq

private def box21892_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_5_gram2_run0 0 0 3 10 (-15970788567725) false).map Grid.toRows)
private def box21892_5_gram2_left : Option (Grid 12) := box21892_5_gram2_leftRows.map Grid.ofRows
private theorem box21892_5_gram2_left_eq : splitChild? row21892Orientation.signs box21892_5_gram2_run0 0 0 3 10 (-15970788567725) false = box21892_5_gram2_left := by decide +kernel

private def box21892_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_5_gram2_run0 0 0 3 10 (-15970788567725) true).map Grid.toRows)
private def box21892_5_gram2_right : Option (Grid 12) := box21892_5_gram2_rightRows.map Grid.ofRows
private theorem box21892_5_gram2_right_eq : splitChild? row21892Orientation.signs box21892_5_gram2_run0 0 0 3 10 (-15970788567725) true = box21892_5_gram2_right := by decide +kernel

private def box21892_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_5_gram2_left.bind (run row21892Orientation.signs 13 0x32baa3b9a9b8b2a5a8b3a2b3a8b9a3b9a9b8a8b9a9b8a9b3a8b3))).map Grid.toRows)
private def box21892_5_gram3_run0 : Option (Grid 12) := box21892_5_gram3_run0Rows.map Grid.ofRows
private theorem box21892_5_gram3_run0_eq : (box21892_5_gram2_left.bind (run row21892Orientation.signs 13 0x32baa3b9a9b8b2a5a8b3a2b3a8b9a3b9a9b8a8b9a9b8a9b3a8b3)) = box21892_5_gram3_run0 := by decide +kernel

private theorem box21892_5_gram3_run : box21892_5_gram2_left.bind (run row21892Orientation.signs 13 0x32baa3b9a9b8b2a5a8b3a2b3a8b9a3b9a9b8a8b9a9b8a9b3a8b3) = box21892_5_gram3_run0 :=
  box21892_5_gram3_run0_eq

def box21892_5_gram3 : Tree 12 := .close 13 0x32baa3b9a9b8b2a5a8b3a2b3a8b9a3b9a9b8a8b9a9b8a9b3a8b3
private theorem box21892_5_gram3_checked : box21892_5_gram3.checkToFrom row21892Orientation.signs (fun _ => false) box21892_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box21892_5_gram3_run (by decide +kernel)

private def box21892_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_5_gram2_right.bind (run row21892Orientation.signs 1 0xa053))).map Grid.toRows)
private def box21892_5_gram4_run0 : Option (Grid 12) := box21892_5_gram4_run0Rows.map Grid.ofRows
private theorem box21892_5_gram4_run0_eq : (box21892_5_gram2_right.bind (run row21892Orientation.signs 1 0xa053)) = box21892_5_gram4_run0 := by decide +kernel

private theorem box21892_5_gram4_run : box21892_5_gram2_right.bind (run row21892Orientation.signs 1 0xa053) = box21892_5_gram4_run0 :=
  box21892_5_gram4_run0_eq

private def box21892_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_5_gram4_run0 0 0 0 10 (27274074859927) false).map Grid.toRows)
private def box21892_5_gram4_left : Option (Grid 12) := box21892_5_gram4_leftRows.map Grid.ofRows
private theorem box21892_5_gram4_left_eq : splitChild? row21892Orientation.signs box21892_5_gram4_run0 0 0 0 10 (27274074859927) false = box21892_5_gram4_left := by decide +kernel

private def box21892_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_5_gram4_run0 0 0 0 10 (27274074859927) true).map Grid.toRows)
private def box21892_5_gram4_right : Option (Grid 12) := box21892_5_gram4_rightRows.map Grid.ofRows
private theorem box21892_5_gram4_right_eq : splitChild? row21892Orientation.signs box21892_5_gram4_run0 0 0 0 10 (27274074859927) true = box21892_5_gram4_right := by decide +kernel

private def box21892_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_5_gram4_left.bind (run row21892Orientation.signs 5 0x98baa8b9a9b8a960a860))).map Grid.toRows)
private def box21892_5_gram5_run0 : Option (Grid 12) := box21892_5_gram5_run0Rows.map Grid.ofRows
private theorem box21892_5_gram5_run0_eq : (box21892_5_gram4_left.bind (run row21892Orientation.signs 5 0x98baa8b9a9b8a960a860)) = box21892_5_gram5_run0 := by decide +kernel

private theorem box21892_5_gram5_run : box21892_5_gram4_left.bind (run row21892Orientation.signs 5 0x98baa8b9a9b8a960a860) = box21892_5_gram5_run0 :=
  box21892_5_gram5_run0_eq

def box21892_5_gram5 : Tree 12 := .close 5 0x98baa8b9a9b8a960a860
private theorem box21892_5_gram5_checked : box21892_5_gram5.checkToFrom row21892Orientation.signs (fun _ => false) box21892_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box21892_5_gram5_run (by decide +kernel)

private theorem box21892_5_gram6_run : box21892_5_gram4_right.bind (run row21892Orientation.signs 0 0x0) = box21892_5_gram4_right :=
  run_from_zero row21892Orientation.signs 0 box21892_5_gram4_right

private def box21892_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_5_gram4_right 0 0 3 10 (79415502345401) false).map Grid.toRows)
private def box21892_5_gram6_left : Option (Grid 12) := box21892_5_gram6_leftRows.map Grid.ofRows
private theorem box21892_5_gram6_left_eq : splitChild? row21892Orientation.signs box21892_5_gram4_right 0 0 3 10 (79415502345401) false = box21892_5_gram6_left := by decide +kernel

private def box21892_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_5_gram4_right 0 0 3 10 (79415502345401) true).map Grid.toRows)
private def box21892_5_gram6_right : Option (Grid 12) := box21892_5_gram6_rightRows.map Grid.ofRows
private theorem box21892_5_gram6_right_eq : splitChild? row21892Orientation.signs box21892_5_gram4_right 0 0 3 10 (79415502345401) true = box21892_5_gram6_right := by decide +kernel

private def box21892_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_5_gram6_left.bind (run row21892Orientation.signs 3 0xa2b3b2a3a253))).map Grid.toRows)
private def box21892_5_gram7_run0 : Option (Grid 12) := box21892_5_gram7_run0Rows.map Grid.ofRows
private theorem box21892_5_gram7_run0_eq : (box21892_5_gram6_left.bind (run row21892Orientation.signs 3 0xa2b3b2a3a253)) = box21892_5_gram7_run0 := by decide +kernel

private theorem box21892_5_gram7_run : box21892_5_gram6_left.bind (run row21892Orientation.signs 3 0xa2b3b2a3a253) = box21892_5_gram7_run0 :=
  box21892_5_gram7_run0_eq

def box21892_5_gram7 : Tree 12 := .close 3 0xa2b3b2a3a253
private theorem box21892_5_gram7_checked : box21892_5_gram7.checkToFrom row21892Orientation.signs (fun _ => false) box21892_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box21892_5_gram7_run (by decide +kernel)

private def box21892_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_5_gram6_right.bind (run row21892Orientation.signs 10 0xa05353a250a2a352a052a341a231a186a8b3a253))).map Grid.toRows)
private def box21892_5_gram8_run0 : Option (Grid 12) := box21892_5_gram8_run0Rows.map Grid.ofRows
private theorem box21892_5_gram8_run0_eq : (box21892_5_gram6_right.bind (run row21892Orientation.signs 10 0xa05353a250a2a352a052a341a231a186a8b3a253)) = box21892_5_gram8_run0 := by decide +kernel

private theorem box21892_5_gram8_run : box21892_5_gram6_right.bind (run row21892Orientation.signs 10 0xa05353a250a2a352a052a341a231a186a8b3a253) = box21892_5_gram8_run0 :=
  box21892_5_gram8_run0_eq

def box21892_5_gram8 : Tree 12 := .close 10 0xa05353a250a2a352a052a341a231a186a8b3a253
private theorem box21892_5_gram8_checked : box21892_5_gram8.checkToFrom row21892Orientation.signs (fun _ => false) box21892_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box21892_5_gram8_run (by decide +kernel)

def box21892_5_gram6 : Tree 12 := .split 0 0x0 3 10 (79415502345401) box21892_5_gram7 box21892_5_gram8
private theorem box21892_5_gram6_checked : box21892_5_gram6.checkToFrom row21892Orientation.signs (fun _ => false) box21892_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box21892_5_gram6_run box21892_5_gram6_left_eq box21892_5_gram6_right_eq box21892_5_gram7_checked box21892_5_gram8_checked

def box21892_5_gram4 : Tree 12 := .split 1 0xa053 0 10 (27274074859927) box21892_5_gram5 box21892_5_gram6
private theorem box21892_5_gram4_checked : box21892_5_gram4.checkToFrom row21892Orientation.signs (fun _ => false) box21892_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box21892_5_gram4_run box21892_5_gram4_left_eq box21892_5_gram4_right_eq box21892_5_gram5_checked box21892_5_gram6_checked

def box21892_5_gram2 : Tree 12 := .split 21 0xb27361b2b732a34121303210b198b1a59175a154b273b2532153b732b53275324351321054979573b273 3 10 (-15970788567725) box21892_5_gram3 box21892_5_gram4
private theorem box21892_5_gram2_checked : box21892_5_gram2.checkToFrom row21892Orientation.signs (fun _ => false) box21892_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21892_5_gram2_run box21892_5_gram2_left_eq box21892_5_gram2_right_eq box21892_5_gram3_checked box21892_5_gram4_checked

def box21892_5_gram0 : Tree 12 := .split 27 0x215321303210b2832153827121303210a2652153502121303210215321303210b2a6b183215395725371437173513251946021303210 2 11 (-102551978035545) box21892_5_gram1 box21892_5_gram2
private theorem box21892_5_gram0_checked : box21892_5_gram0.checkToFrom row21892Orientation.signs (fun _ => false) box21892_5_start = true :=
  Tree.checkToFrom_split_eq box21892_5_gram0_run box21892_5_gram0_left_eq box21892_5_gram0_right_eq box21892_5_gram1_checked box21892_5_gram2_checked

def box21892_5 : CoherenceTree 12 := .box box21892_5_gram0

theorem box21892_5_checked : box21892_5.withAngles row21892Pattern row21892Orientation.signs row21892Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21892Pattern) (s := row21892Orientation.signs) (cuts := row21892Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box21892_5_gram0)
    box21892_5_start_eq box21892_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
