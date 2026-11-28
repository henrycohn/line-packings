module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

/-! # Gram checks for row 27031 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_12_gram60_run0 : Option (Grid 12) := box27031_12_gram60_run0Rows.map Grid.ofRows
private theorem box27031_12_gram60_run0_eq : (box27031_12_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_12_gram60_run0 := by decide +kernel

private theorem box27031_12_gram60_run : box27031_12_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_12_gram60_run0 :=
  box27031_12_gram60_run0_eq

private def box27031_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram60_run0 0 0 4 7 (-117589355706549) false).map Grid.toRows)
private def box27031_12_gram60_left : Option (Grid 12) := box27031_12_gram60_leftRows.map Grid.ofRows
private theorem box27031_12_gram60_left_eq : splitChild? row27031Orientation.signs box27031_12_gram60_run0 0 0 4 7 (-117589355706549) false = box27031_12_gram60_left := by decide +kernel

private def box27031_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram60_run0 0 0 4 7 (-117589355706549) true).map Grid.toRows)
private def box27031_12_gram60_right : Option (Grid 12) := box27031_12_gram60_rightRows.map Grid.ofRows
private theorem box27031_12_gram60_right_eq : splitChild? row27031Orientation.signs box27031_12_gram60_run0 0 0 4 7 (-117589355706549) true = box27031_12_gram60_right := by decide +kernel

private def box27031_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram60_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_12_gram61_run0 : Option (Grid 12) := box27031_12_gram61_run0Rows.map Grid.ofRows
private theorem box27031_12_gram61_run0_eq : (box27031_12_gram60_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_12_gram61_run0 := by decide +kernel

private theorem box27031_12_gram61_run : box27031_12_gram60_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_12_gram61_run0 :=
  box27031_12_gram61_run0_eq

private def box27031_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram61_run0 0 0 0 10 (-161912834265274) false).map Grid.toRows)
private def box27031_12_gram61_left : Option (Grid 12) := box27031_12_gram61_leftRows.map Grid.ofRows
private theorem box27031_12_gram61_left_eq : splitChild? row27031Orientation.signs box27031_12_gram61_run0 0 0 0 10 (-161912834265274) false = box27031_12_gram61_left := by decide +kernel

private def box27031_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram61_run0 0 0 0 10 (-161912834265274) true).map Grid.toRows)
private def box27031_12_gram61_right : Option (Grid 12) := box27031_12_gram61_rightRows.map Grid.ofRows
private theorem box27031_12_gram61_right_eq : splitChild? row27031Orientation.signs box27031_12_gram61_run0 0 0 0 10 (-161912834265274) true = box27031_12_gram61_right := by decide +kernel

private def box27031_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram61_left.bind (run row27031Orientation.signs 32 0x421042a7a253a43132402140a1302130a2104210321042a7a253a372a431532173a0a25032502150a1302130a21052103210a37250a1a341532173a0a1302130a21052103210a372423173a0a350a25032502150a230213052104210321050a1a341a13021303210a350215050a1a130a320a410))).map Grid.toRows)
private def box27031_12_gram62_run0 : Option (Grid 12) := box27031_12_gram62_run0Rows.map Grid.ofRows
private theorem box27031_12_gram62_run0_eq : (box27031_12_gram61_left.bind (run row27031Orientation.signs 32 0x421042a7a253a43132402140a1302130a2104210321042a7a253a372a431532173a0a25032502150a1302130a21052103210a37250a1a341532173a0a1302130a21052103210a372423173a0a350a25032502150a230213052104210321050a1a341a13021303210a350215050a1a130a320a410)) = box27031_12_gram62_run0 := by decide +kernel

private def box27031_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram62_run0.bind (run row27031Orientation.signs 26 0x421042a7a253a43132402140a1302130a2104210321042a7a253a372a431532173a0a25032502150a1302130a21052103210a372))).map Grid.toRows)
private def box27031_12_gram62_run32 : Option (Grid 12) := box27031_12_gram62_run32Rows.map Grid.ofRows
private theorem box27031_12_gram62_run32_eq : (box27031_12_gram62_run0.bind (run row27031Orientation.signs 26 0x421042a7a253a43132402140a1302130a2104210321042a7a253a372a431532173a0a25032502150a1302130a21052103210a372)) = box27031_12_gram62_run32 := by decide +kernel

private theorem box27031_12_gram62_run : box27031_12_gram61_left.bind (run row27031Orientation.signs 58 0x421042a7a253a43132402140a1302130a2104210321042a7a253a372a431532173a0a25032502150a1302130a21052103210a37250a1a341532173a0a1302130a21052103210a372423173a0a350a25032502150a230213052104210321050a1a341a13021303210a350215050a1a130a320a410) = box27031_12_gram62_run32 :=
  run_from_eq row27031Orientation.signs 32 26 0x421042a7a253a43132402140a1302130a2104210321042a7a253a372a431532173a0a25032502150a1302130a21052103210a37250a1a341532173a0a1302130a21052103210a372423173a0a350a25032502150a230213052104210321050a1a341a13021303210a350215050a1a130a320a410 box27031_12_gram62_run0_eq (box27031_12_gram62_run32_eq)

def box27031_12_gram62 : Tree 12 := .close 58 0x421042a7a253a43132402140a1302130a2104210321042a7a253a372a431532173a0a25032502150a1302130a21052103210a37250a1a341532173a0a1302130a21052103210a372423173a0a350a25032502150a230213052104210321050a1a341a13021303210a350215050a1a130a320a410
private theorem box27031_12_gram62_checked : box27031_12_gram62.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram62_run (by decide +kernel)

private theorem box27031_12_gram63_run : box27031_12_gram61_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram61_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram61_right

private def box27031_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram61_right 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box27031_12_gram63_left : Option (Grid 12) := box27031_12_gram63_leftRows.map Grid.ofRows
private theorem box27031_12_gram63_left_eq : splitChild? row27031Orientation.signs box27031_12_gram61_right 0 0 0 7 (163089952817594) false = box27031_12_gram63_left := by decide +kernel

private def box27031_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram61_right 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box27031_12_gram63_right : Option (Grid 12) := box27031_12_gram63_rightRows.map Grid.ofRows
private theorem box27031_12_gram63_right_eq : splitChild? row27031Orientation.signs box27031_12_gram61_right 0 0 0 7 (163089952817594) true = box27031_12_gram63_right := by decide +kernel

private theorem box27031_12_gram64_run : box27031_12_gram63_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram63_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram63_left

private def box27031_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram63_left 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram64_left : Option (Grid 12) := box27031_12_gram64_leftRows.map Grid.ofRows
private theorem box27031_12_gram64_left_eq : splitChild? row27031Orientation.signs box27031_12_gram63_left 0 0 4 7 (-163089952817595) false = box27031_12_gram64_left := by decide +kernel

private def box27031_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram63_left 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram64_right : Option (Grid 12) := box27031_12_gram64_rightRows.map Grid.ofRows
private theorem box27031_12_gram64_right_eq : splitChild? row27031Orientation.signs box27031_12_gram63_left 0 0 4 7 (-163089952817595) true = box27031_12_gram64_right := by decide +kernel

private def box27031_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram64_left.bind (run row27031Orientation.signs 4 0x9174a49771947140))).map Grid.toRows)
private def box27031_12_gram65_run0 : Option (Grid 12) := box27031_12_gram65_run0Rows.map Grid.ofRows
private theorem box27031_12_gram65_run0_eq : (box27031_12_gram64_left.bind (run row27031Orientation.signs 4 0x9174a49771947140)) = box27031_12_gram65_run0 := by decide +kernel

private theorem box27031_12_gram65_run : box27031_12_gram64_left.bind (run row27031Orientation.signs 4 0x9174a49771947140) = box27031_12_gram65_run0 :=
  box27031_12_gram65_run0_eq

private def box27031_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram65_run0 0 0 0 10 (-138573976433591) false).map Grid.toRows)
private def box27031_12_gram65_left : Option (Grid 12) := box27031_12_gram65_leftRows.map Grid.ofRows
private theorem box27031_12_gram65_left_eq : splitChild? row27031Orientation.signs box27031_12_gram65_run0 0 0 0 10 (-138573976433591) false = box27031_12_gram65_left := by decide +kernel

private def box27031_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram65_run0 0 0 0 10 (-138573976433591) true).map Grid.toRows)
private def box27031_12_gram65_right : Option (Grid 12) := box27031_12_gram65_rightRows.map Grid.ofRows
private theorem box27031_12_gram65_right_eq : splitChild? row27031Orientation.signs box27031_12_gram65_run0 0 0 0 10 (-138573976433591) true = box27031_12_gram65_right := by decide +kernel

private def box27031_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram65_left.bind (run row27031Orientation.signs 5 0xa130a320a270a410a310))).map Grid.toRows)
private def box27031_12_gram66_run0 : Option (Grid 12) := box27031_12_gram66_run0Rows.map Grid.ofRows
private theorem box27031_12_gram66_run0_eq : (box27031_12_gram65_left.bind (run row27031Orientation.signs 5 0xa130a320a270a410a310)) = box27031_12_gram66_run0 := by decide +kernel

private theorem box27031_12_gram66_run : box27031_12_gram65_left.bind (run row27031Orientation.signs 5 0xa130a320a270a410a310) = box27031_12_gram66_run0 :=
  box27031_12_gram66_run0_eq

private def box27031_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram66_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram66_left : Option (Grid 12) := box27031_12_gram66_leftRows.map Grid.ofRows
private theorem box27031_12_gram66_left_eq : splitChild? row27031Orientation.signs box27031_12_gram66_run0 0 0 0 7 (140339654262071) false = box27031_12_gram66_left := by decide +kernel

private def box27031_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram66_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram66_right : Option (Grid 12) := box27031_12_gram66_rightRows.map Grid.ofRows
private theorem box27031_12_gram66_right_eq : splitChild? row27031Orientation.signs box27031_12_gram66_run0 0 0 0 7 (140339654262071) true = box27031_12_gram66_right := by decide +kernel

private def box27031_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram66_left.bind (run row27031Orientation.signs 32 0x104242312140213032104297214392a13240213042979143937292a1a9719341423173a032402130429791a492a1a971423132a021a0a430a1302130a3204297917432a0a370a2707140))).map Grid.toRows)
private def box27031_12_gram67_run0 : Option (Grid 12) := box27031_12_gram67_run0Rows.map Grid.ofRows
private theorem box27031_12_gram67_run0_eq : (box27031_12_gram66_left.bind (run row27031Orientation.signs 32 0x104242312140213032104297214392a13240213042979143937292a1a9719341423173a032402130429791a492a1a971423132a021a0a430a1302130a3204297917432a0a370a2707140)) = box27031_12_gram67_run0 := by decide +kernel

private def box27031_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram67_run0.bind (run row27031Orientation.signs 5 0x10424231214021303210))).map Grid.toRows)
private def box27031_12_gram67_run32 : Option (Grid 12) := box27031_12_gram67_run32Rows.map Grid.ofRows
private theorem box27031_12_gram67_run32_eq : (box27031_12_gram67_run0.bind (run row27031Orientation.signs 5 0x10424231214021303210)) = box27031_12_gram67_run32 := by decide +kernel

private theorem box27031_12_gram67_run : box27031_12_gram66_left.bind (run row27031Orientation.signs 37 0x104242312140213032104297214392a13240213042979143937292a1a9719341423173a032402130429791a492a1a971423132a021a0a430a1302130a3204297917432a0a370a2707140) = box27031_12_gram67_run32 :=
  run_from_eq row27031Orientation.signs 32 5 0x104242312140213032104297214392a13240213042979143937292a1a9719341423173a032402130429791a492a1a971423132a021a0a430a1302130a3204297917432a0a370a2707140 box27031_12_gram67_run0_eq (box27031_12_gram67_run32_eq)

def box27031_12_gram67 : Tree 12 := .close 37 0x104242312140213032104297214392a13240213042979143937292a1a9719341423173a032402130429791a492a1a971423132a021a0a430a1302130a3204297917432a0a370a2707140
private theorem box27031_12_gram67_checked : box27031_12_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram66_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram67_run (by decide +kernel)

private def box27031_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram66_right.bind (run row27031Orientation.signs 21 0x904393419340931091a490a4907292a1a971a430a1302130a32091a4a971a43132a0a370a27071407320))).map Grid.toRows)
private def box27031_12_gram68_run0 : Option (Grid 12) := box27031_12_gram68_run0Rows.map Grid.ofRows
private theorem box27031_12_gram68_run0_eq : (box27031_12_gram66_right.bind (run row27031Orientation.signs 21 0x904393419340931091a490a4907292a1a971a430a1302130a32091a4a971a43132a0a370a27071407320)) = box27031_12_gram68_run0 := by decide +kernel

private theorem box27031_12_gram68_run : box27031_12_gram66_right.bind (run row27031Orientation.signs 21 0x904393419340931091a490a4907292a1a971a430a1302130a32091a4a971a43132a0a370a27071407320) = box27031_12_gram68_run0 :=
  box27031_12_gram68_run0_eq

def box27031_12_gram68 : Tree 12 := .close 21 0x904393419340931091a490a4907292a1a971a430a1302130a32091a4a971a43132a0a370a27071407320
private theorem box27031_12_gram68_checked : box27031_12_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram68_run (by decide +kernel)

def box27031_12_gram66 : Tree 12 := .split 5 0xa130a320a270a410a310 0 7 (140339654262071) box27031_12_gram67 box27031_12_gram68
private theorem box27031_12_gram66_checked : box27031_12_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram65_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram66_run box27031_12_gram66_left_eq box27031_12_gram66_right_eq box27031_12_gram67_checked box27031_12_gram68_checked

private def box27031_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram65_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_12_gram69_run0 : Option (Grid 12) := box27031_12_gram69_run0Rows.map Grid.ofRows
private theorem box27031_12_gram69_run0_eq : (box27031_12_gram65_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_12_gram69_run0 := by decide +kernel

private theorem box27031_12_gram69_run : box27031_12_gram65_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_12_gram69_run0 :=
  box27031_12_gram69_run0_eq

private def box27031_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram69_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram69_left : Option (Grid 12) := box27031_12_gram69_leftRows.map Grid.ofRows
private theorem box27031_12_gram69_left_eq : splitChild? row27031Orientation.signs box27031_12_gram69_run0 0 0 0 7 (140339654262071) false = box27031_12_gram69_left := by decide +kernel

private def box27031_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram69_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram69_right : Option (Grid 12) := box27031_12_gram69_rightRows.map Grid.ofRows
private theorem box27031_12_gram69_right_eq : splitChild? row27031Orientation.signs box27031_12_gram69_run0 0 0 0 7 (140339654262071) true = box27031_12_gram69_right := by decide +kernel

private def box27031_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram69_left.bind (run row27031Orientation.signs 8 0x429792a12130a97132a0a130a320a270))).map Grid.toRows)
private def box27031_12_gram70_run0 : Option (Grid 12) := box27031_12_gram70_run0Rows.map Grid.ofRows
private theorem box27031_12_gram70_run0_eq : (box27031_12_gram69_left.bind (run row27031Orientation.signs 8 0x429792a12130a97132a0a130a320a270)) = box27031_12_gram70_run0 := by decide +kernel

private theorem box27031_12_gram70_run : box27031_12_gram69_left.bind (run row27031Orientation.signs 8 0x429792a12130a97132a0a130a320a270) = box27031_12_gram70_run0 :=
  box27031_12_gram70_run0_eq

private def box27031_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram70_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram70_left : Option (Grid 12) := box27031_12_gram70_leftRows.map Grid.ofRows
private theorem box27031_12_gram70_left_eq : splitChild? row27031Orientation.signs box27031_12_gram70_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram70_left := by decide +kernel

private def box27031_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram70_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram70_right : Option (Grid 12) := box27031_12_gram70_rightRows.map Grid.ofRows
private theorem box27031_12_gram70_right_eq : splitChild? row27031Orientation.signs box27031_12_gram70_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram70_right := by decide +kernel

private def box27031_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram70_left.bind (run row27031Orientation.signs 14 0x93419340914090439372907292a1a971907193417194917473407140))).map Grid.toRows)
private def box27031_12_gram71_run0 : Option (Grid 12) := box27031_12_gram71_run0Rows.map Grid.ofRows
private theorem box27031_12_gram71_run0_eq : (box27031_12_gram70_left.bind (run row27031Orientation.signs 14 0x93419340914090439372907292a1a971907193417194917473407140)) = box27031_12_gram71_run0 := by decide +kernel

private theorem box27031_12_gram71_run : box27031_12_gram70_left.bind (run row27031Orientation.signs 14 0x93419340914090439372907292a1a971907193417194917473407140) = box27031_12_gram71_run0 :=
  box27031_12_gram71_run0_eq

def box27031_12_gram71 : Tree 12 := .close 14 0x93419340914090439372907292a1a971907193417194917473407140
private theorem box27031_12_gram71_checked : box27031_12_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram71_run (by decide +kernel)

private def box27031_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram70_right.bind (run row27031Orientation.signs 12 0x432121402130429792a4a971a471423132a0a37073407140))).map Grid.toRows)
private def box27031_12_gram72_run0 : Option (Grid 12) := box27031_12_gram72_run0Rows.map Grid.ofRows
private theorem box27031_12_gram72_run0_eq : (box27031_12_gram70_right.bind (run row27031Orientation.signs 12 0x432121402130429792a4a971a471423132a0a37073407140)) = box27031_12_gram72_run0 := by decide +kernel

private theorem box27031_12_gram72_run : box27031_12_gram70_right.bind (run row27031Orientation.signs 12 0x432121402130429792a4a971a471423132a0a37073407140) = box27031_12_gram72_run0 :=
  box27031_12_gram72_run0_eq

def box27031_12_gram72 : Tree 12 := .close 12 0x432121402130429792a4a971a471423132a0a37073407140
private theorem box27031_12_gram72_checked : box27031_12_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram72_run (by decide +kernel)

def box27031_12_gram70 : Tree 12 := .split 8 0x429792a12130a97132a0a130a320a270 4 7 (-185840251373118) box27031_12_gram71 box27031_12_gram72
private theorem box27031_12_gram70_checked : box27031_12_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram69_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram70_run box27031_12_gram70_left_eq box27031_12_gram70_right_eq box27031_12_gram71_checked box27031_12_gram72_checked

private def box27031_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram69_right.bind (run row27031Orientation.signs 23 0x93419340914090439372907292a1a9719341213091a490a4a971907132a0a430a130a3209174a270734071407320))).map Grid.toRows)
private def box27031_12_gram73_run0 : Option (Grid 12) := box27031_12_gram73_run0Rows.map Grid.ofRows
private theorem box27031_12_gram73_run0_eq : (box27031_12_gram69_right.bind (run row27031Orientation.signs 23 0x93419340914090439372907292a1a9719341213091a490a4a971907132a0a430a130a3209174a270734071407320)) = box27031_12_gram73_run0 := by decide +kernel

private theorem box27031_12_gram73_run : box27031_12_gram69_right.bind (run row27031Orientation.signs 23 0x93419340914090439372907292a1a9719341213091a490a4a971907132a0a430a130a3209174a270734071407320) = box27031_12_gram73_run0 :=
  box27031_12_gram73_run0_eq

def box27031_12_gram73 : Tree 12 := .close 23 0x93419340914090439372907292a1a9719341213091a490a4a971907132a0a430a130a3209174a270734071407320
private theorem box27031_12_gram73_checked : box27031_12_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram73_run (by decide +kernel)

def box27031_12_gram69 : Tree 12 := .split 1 0xa340 0 7 (140339654262071) box27031_12_gram70 box27031_12_gram73
private theorem box27031_12_gram69_checked : box27031_12_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram65_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram69_run box27031_12_gram69_left_eq box27031_12_gram69_right_eq box27031_12_gram70_checked box27031_12_gram73_checked

def box27031_12_gram65 : Tree 12 := .split 4 0x9174a49771947140 0 10 (-138573976433591) box27031_12_gram66 box27031_12_gram69
private theorem box27031_12_gram65_checked : box27031_12_gram65.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram64_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram65_run box27031_12_gram65_left_eq box27031_12_gram65_right_eq box27031_12_gram66_checked box27031_12_gram69_checked

private theorem box27031_12_gram74_run : box27031_12_gram64_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram64_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram64_right

private def box27031_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram64_right 0 0 0 10 (-138573976433591) false).map Grid.toRows)
private def box27031_12_gram74_left : Option (Grid 12) := box27031_12_gram74_leftRows.map Grid.ofRows
private theorem box27031_12_gram74_left_eq : splitChild? row27031Orientation.signs box27031_12_gram64_right 0 0 0 10 (-138573976433591) false = box27031_12_gram74_left := by decide +kernel

private def box27031_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram64_right 0 0 0 10 (-138573976433591) true).map Grid.toRows)
private def box27031_12_gram74_right : Option (Grid 12) := box27031_12_gram74_rightRows.map Grid.ofRows
private theorem box27031_12_gram74_right_eq : splitChild? row27031Orientation.signs box27031_12_gram64_right 0 0 0 10 (-138573976433591) true = box27031_12_gram74_right := by decide +kernel

private def box27031_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram74_left.bind (run row27031Orientation.signs 11 0x4231213032a04230a130a32032a0a270a230a410a310))).map Grid.toRows)
private def box27031_12_gram75_run0 : Option (Grid 12) := box27031_12_gram75_run0Rows.map Grid.ofRows
private theorem box27031_12_gram75_run0_eq : (box27031_12_gram74_left.bind (run row27031Orientation.signs 11 0x4231213032a04230a130a32032a0a270a230a410a310)) = box27031_12_gram75_run0 := by decide +kernel

private theorem box27031_12_gram75_run : box27031_12_gram74_left.bind (run row27031Orientation.signs 11 0x4231213032a04230a130a32032a0a270a230a410a310) = box27031_12_gram75_run0 :=
  box27031_12_gram75_run0_eq

private def box27031_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram75_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram75_left : Option (Grid 12) := box27031_12_gram75_leftRows.map Grid.ofRows
private theorem box27031_12_gram75_left_eq : splitChild? row27031Orientation.signs box27031_12_gram75_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram75_left := by decide +kernel

private def box27031_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram75_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram75_right : Option (Grid 12) := box27031_12_gram75_rightRows.map Grid.ofRows
private theorem box27031_12_gram75_right_eq : splitChild? row27031Orientation.signs box27031_12_gram75_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram75_right := by decide +kernel

private def box27031_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram75_left.bind (run row27031Orientation.signs 8 0x43212140429792a1a971917471947140))).map Grid.toRows)
private def box27031_12_gram76_run0 : Option (Grid 12) := box27031_12_gram76_run0Rows.map Grid.ofRows
private theorem box27031_12_gram76_run0_eq : (box27031_12_gram75_left.bind (run row27031Orientation.signs 8 0x43212140429792a1a971917471947140)) = box27031_12_gram76_run0 := by decide +kernel

private theorem box27031_12_gram76_run : box27031_12_gram75_left.bind (run row27031Orientation.signs 8 0x43212140429792a1a971917471947140) = box27031_12_gram76_run0 :=
  box27031_12_gram76_run0_eq

def box27031_12_gram76 : Tree 12 := .close 8 0x43212140429792a1a971917471947140
private theorem box27031_12_gram76_checked : box27031_12_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram76_run (by decide +kernel)

private def box27031_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram75_right.bind (run row27031Orientation.signs 3 0x42a7a4704270))).map Grid.toRows)
private def box27031_12_gram77_run0 : Option (Grid 12) := box27031_12_gram77_run0Rows.map Grid.ofRows
private theorem box27031_12_gram77_run0_eq : (box27031_12_gram75_right.bind (run row27031Orientation.signs 3 0x42a7a4704270)) = box27031_12_gram77_run0 := by decide +kernel

private theorem box27031_12_gram77_run : box27031_12_gram75_right.bind (run row27031Orientation.signs 3 0x42a7a4704270) = box27031_12_gram77_run0 :=
  box27031_12_gram77_run0_eq

def box27031_12_gram77 : Tree 12 := .close 3 0x42a7a4704270
private theorem box27031_12_gram77_checked : box27031_12_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram77_run (by decide +kernel)

def box27031_12_gram75 : Tree 12 := .split 11 0x4231213032a04230a130a32032a0a270a230a410a310 4 7 (-140339654262072) box27031_12_gram76 box27031_12_gram77
private theorem box27031_12_gram75_checked : box27031_12_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram74_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram75_run box27031_12_gram75_left_eq box27031_12_gram75_right_eq box27031_12_gram76_checked box27031_12_gram77_checked

private def box27031_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram74_right.bind (run row27031Orientation.signs 10 0x4231213032a04230a130a32032a0a270a410a310))).map Grid.toRows)
private def box27031_12_gram78_run0 : Option (Grid 12) := box27031_12_gram78_run0Rows.map Grid.ofRows
private theorem box27031_12_gram78_run0_eq : (box27031_12_gram74_right.bind (run row27031Orientation.signs 10 0x4231213032a04230a130a32032a0a270a410a310)) = box27031_12_gram78_run0 := by decide +kernel

private theorem box27031_12_gram78_run : box27031_12_gram74_right.bind (run row27031Orientation.signs 10 0x4231213032a04230a130a32032a0a270a410a310) = box27031_12_gram78_run0 :=
  box27031_12_gram78_run0_eq

private def box27031_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram78_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram78_left : Option (Grid 12) := box27031_12_gram78_leftRows.map Grid.ofRows
private theorem box27031_12_gram78_left_eq : splitChild? row27031Orientation.signs box27031_12_gram78_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram78_left := by decide +kernel

private def box27031_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram78_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram78_right : Option (Grid 12) := box27031_12_gram78_rightRows.map Grid.ofRows
private theorem box27031_12_gram78_right_eq : splitChild? row27031Orientation.signs box27031_12_gram78_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram78_right := by decide +kernel

private def box27031_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram78_left.bind (run row27031Orientation.signs 12 0x214021304210321021433240429792a1a971917471947140))).map Grid.toRows)
private def box27031_12_gram79_run0 : Option (Grid 12) := box27031_12_gram79_run0Rows.map Grid.ofRows
private theorem box27031_12_gram79_run0_eq : (box27031_12_gram78_left.bind (run row27031Orientation.signs 12 0x214021304210321021433240429792a1a971917471947140)) = box27031_12_gram79_run0 := by decide +kernel

private theorem box27031_12_gram79_run : box27031_12_gram78_left.bind (run row27031Orientation.signs 12 0x214021304210321021433240429792a1a971917471947140) = box27031_12_gram79_run0 :=
  box27031_12_gram79_run0_eq

def box27031_12_gram79 : Tree 12 := .close 12 0x214021304210321021433240429792a1a971917471947140
private theorem box27031_12_gram79_checked : box27031_12_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram78_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram79_run (by decide +kernel)

private def box27031_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram78_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_12_gram80_run0 : Option (Grid 12) := box27031_12_gram80_run0Rows.map Grid.ofRows
private theorem box27031_12_gram80_run0_eq : (box27031_12_gram78_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_12_gram80_run0 := by decide +kernel

private theorem box27031_12_gram80_run : box27031_12_gram78_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_12_gram80_run0 :=
  box27031_12_gram80_run0_eq

private def box27031_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram80_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram80_left : Option (Grid 12) := box27031_12_gram80_leftRows.map Grid.ofRows
private theorem box27031_12_gram80_left_eq : splitChild? row27031Orientation.signs box27031_12_gram80_run0 0 0 0 7 (140339654262071) false = box27031_12_gram80_left := by decide +kernel

private def box27031_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram80_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram80_right : Option (Grid 12) := box27031_12_gram80_rightRows.map Grid.ofRows
private theorem box27031_12_gram80_right_eq : splitChild? row27031Orientation.signs box27031_12_gram80_run0 0 0 0 7 (140339654262071) true = box27031_12_gram80_right := by decide +kernel

private def box27031_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram80_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_12_gram81_run0 : Option (Grid 12) := box27031_12_gram81_run0Rows.map Grid.ofRows
private theorem box27031_12_gram81_run0_eq : (box27031_12_gram80_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_12_gram81_run0 := by decide +kernel

private theorem box27031_12_gram81_run : box27031_12_gram80_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_12_gram81_run0 :=
  box27031_12_gram81_run0_eq

def box27031_12_gram81 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_12_gram81_checked : box27031_12_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram80_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram81_run (by decide +kernel)

private def box27031_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram80_right.bind (run row27031Orientation.signs 8 0xa0949074907292a1a971a471a2707140))).map Grid.toRows)
private def box27031_12_gram82_run0 : Option (Grid 12) := box27031_12_gram82_run0Rows.map Grid.ofRows
private theorem box27031_12_gram82_run0_eq : (box27031_12_gram80_right.bind (run row27031Orientation.signs 8 0xa0949074907292a1a971a471a2707140)) = box27031_12_gram82_run0 := by decide +kernel

private theorem box27031_12_gram82_run : box27031_12_gram80_right.bind (run row27031Orientation.signs 8 0xa0949074907292a1a971a471a2707140) = box27031_12_gram82_run0 :=
  box27031_12_gram82_run0_eq

def box27031_12_gram82 : Tree 12 := .close 8 0xa0949074907292a1a971a471a2707140
private theorem box27031_12_gram82_checked : box27031_12_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram80_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram82_run (by decide +kernel)

def box27031_12_gram80 : Tree 12 := .split 2 0x91747140 0 7 (140339654262071) box27031_12_gram81 box27031_12_gram82
private theorem box27031_12_gram80_checked : box27031_12_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram78_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram80_run box27031_12_gram80_left_eq box27031_12_gram80_right_eq box27031_12_gram81_checked box27031_12_gram82_checked

def box27031_12_gram78 : Tree 12 := .split 10 0x4231213032a04230a130a32032a0a270a410a310 4 7 (-140339654262072) box27031_12_gram79 box27031_12_gram80
private theorem box27031_12_gram78_checked : box27031_12_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram74_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram78_run box27031_12_gram78_left_eq box27031_12_gram78_right_eq box27031_12_gram79_checked box27031_12_gram80_checked

def box27031_12_gram74 : Tree 12 := .split 0 0x0 0 10 (-138573976433591) box27031_12_gram75 box27031_12_gram78
private theorem box27031_12_gram74_checked : box27031_12_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram64_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram74_run box27031_12_gram74_left_eq box27031_12_gram74_right_eq box27031_12_gram75_checked box27031_12_gram78_checked

def box27031_12_gram64 : Tree 12 := .split 0 0x0 4 7 (-163089952817595) box27031_12_gram65 box27031_12_gram74
private theorem box27031_12_gram64_checked : box27031_12_gram64.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram63_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram64_run box27031_12_gram64_left_eq box27031_12_gram64_right_eq box27031_12_gram65_checked box27031_12_gram74_checked

private def box27031_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram63_right.bind (run row27031Orientation.signs 2 0xa2707320))).map Grid.toRows)
private def box27031_12_gram83_run0 : Option (Grid 12) := box27031_12_gram83_run0Rows.map Grid.ofRows
private theorem box27031_12_gram83_run0_eq : (box27031_12_gram63_right.bind (run row27031Orientation.signs 2 0xa2707320)) = box27031_12_gram83_run0 := by decide +kernel

private theorem box27031_12_gram83_run : box27031_12_gram63_right.bind (run row27031Orientation.signs 2 0xa2707320) = box27031_12_gram83_run0 :=
  box27031_12_gram83_run0_eq

private def box27031_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram83_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram83_left : Option (Grid 12) := box27031_12_gram83_leftRows.map Grid.ofRows
private theorem box27031_12_gram83_left_eq : splitChild? row27031Orientation.signs box27031_12_gram83_run0 0 0 4 7 (-163089952817595) false = box27031_12_gram83_left := by decide +kernel

private def box27031_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram83_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram83_right : Option (Grid 12) := box27031_12_gram83_rightRows.map Grid.ofRows
private theorem box27031_12_gram83_right_eq : splitChild? row27031Orientation.signs box27031_12_gram83_run0 0 0 4 7 (-163089952817595) true = box27031_12_gram83_right := by decide +kernel

private def box27031_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram83_left.bind (run row27031Orientation.signs 1 0x3074))).map Grid.toRows)
private def box27031_12_gram84_run0 : Option (Grid 12) := box27031_12_gram84_run0Rows.map Grid.ofRows
private theorem box27031_12_gram84_run0_eq : (box27031_12_gram83_left.bind (run row27031Orientation.signs 1 0x3074)) = box27031_12_gram84_run0 := by decide +kernel

private theorem box27031_12_gram84_run : box27031_12_gram83_left.bind (run row27031Orientation.signs 1 0x3074) = box27031_12_gram84_run0 :=
  box27031_12_gram84_run0_eq

def box27031_12_gram84 : Tree 12 := .close 1 0x3074
private theorem box27031_12_gram84_checked : box27031_12_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram83_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram84_run (by decide +kernel)

private def box27031_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram83_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_12_gram85_run0 : Option (Grid 12) := box27031_12_gram85_run0Rows.map Grid.ofRows
private theorem box27031_12_gram85_run0_eq : (box27031_12_gram83_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_12_gram85_run0 := by decide +kernel

private theorem box27031_12_gram85_run : box27031_12_gram83_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_12_gram85_run0 :=
  box27031_12_gram85_run0_eq

private def box27031_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram85_run0 0 0 0 10 (-138573976433591) false).map Grid.toRows)
private def box27031_12_gram85_left : Option (Grid 12) := box27031_12_gram85_leftRows.map Grid.ofRows
private theorem box27031_12_gram85_left_eq : splitChild? row27031Orientation.signs box27031_12_gram85_run0 0 0 0 10 (-138573976433591) false = box27031_12_gram85_left := by decide +kernel

private def box27031_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram85_run0 0 0 0 10 (-138573976433591) true).map Grid.toRows)
private def box27031_12_gram85_right : Option (Grid 12) := box27031_12_gram85_rightRows.map Grid.ofRows
private theorem box27031_12_gram85_right_eq : splitChild? row27031Orientation.signs box27031_12_gram85_run0 0 0 0 10 (-138573976433591) true = box27031_12_gram85_right := by decide +kernel

private def box27031_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram85_left.bind (run row27031Orientation.signs 21 0x43212140429792a1a9714231213091a4a97432a021a0a430a230a130a32042a7a270a430a320a410a310))).map Grid.toRows)
private def box27031_12_gram86_run0 : Option (Grid 12) := box27031_12_gram86_run0Rows.map Grid.ofRows
private theorem box27031_12_gram86_run0_eq : (box27031_12_gram85_left.bind (run row27031Orientation.signs 21 0x43212140429792a1a9714231213091a4a97432a021a0a430a230a130a32042a7a270a430a320a410a310)) = box27031_12_gram86_run0 := by decide +kernel

private theorem box27031_12_gram86_run : box27031_12_gram85_left.bind (run row27031Orientation.signs 21 0x43212140429792a1a9714231213091a4a97432a021a0a430a230a130a32042a7a270a430a320a410a310) = box27031_12_gram86_run0 :=
  box27031_12_gram86_run0_eq

def box27031_12_gram86 : Tree 12 := .close 21 0x43212140429792a1a9714231213091a4a97432a021a0a430a230a130a32042a7a270a430a320a410a310
private theorem box27031_12_gram86_checked : box27031_12_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram85_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram86_run (by decide +kernel)

private def box27031_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram85_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310))).map Grid.toRows)
private def box27031_12_gram87_run0 : Option (Grid 12) := box27031_12_gram87_run0Rows.map Grid.ofRows
private theorem box27031_12_gram87_run0_eq : (box27031_12_gram85_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310)) = box27031_12_gram87_run0 := by decide +kernel

private theorem box27031_12_gram87_run : box27031_12_gram85_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310) = box27031_12_gram87_run0 :=
  box27031_12_gram87_run0_eq

private def box27031_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram87_run0 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box27031_12_gram87_left : Option (Grid 12) := box27031_12_gram87_leftRows.map Grid.ofRows
private theorem box27031_12_gram87_left_eq : splitChild? row27031Orientation.signs box27031_12_gram87_run0 0 0 0 7 (185840251373117) false = box27031_12_gram87_left := by decide +kernel

private def box27031_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram87_run0 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box27031_12_gram87_right : Option (Grid 12) := box27031_12_gram87_rightRows.map Grid.ofRows
private theorem box27031_12_gram87_right_eq : splitChild? row27031Orientation.signs box27031_12_gram87_run0 0 0 0 7 (185840251373117) true = box27031_12_gram87_right := by decide +kernel

private def box27031_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram87_left.bind (run row27031Orientation.signs 13 0x429792a1423121304210a97432a0a430a130a3209174a2707140))).map Grid.toRows)
private def box27031_12_gram88_run0 : Option (Grid 12) := box27031_12_gram88_run0Rows.map Grid.ofRows
private theorem box27031_12_gram88_run0_eq : (box27031_12_gram87_left.bind (run row27031Orientation.signs 13 0x429792a1423121304210a97432a0a430a130a3209174a2707140)) = box27031_12_gram88_run0 := by decide +kernel

private theorem box27031_12_gram88_run : box27031_12_gram87_left.bind (run row27031Orientation.signs 13 0x429792a1423121304210a97432a0a430a130a3209174a2707140) = box27031_12_gram88_run0 :=
  box27031_12_gram88_run0_eq

private def box27031_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram88_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram88_left : Option (Grid 12) := box27031_12_gram88_leftRows.map Grid.ofRows
private theorem box27031_12_gram88_left_eq : splitChild? row27031Orientation.signs box27031_12_gram88_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram88_left := by decide +kernel

private def box27031_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram88_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram88_right : Option (Grid 12) := box27031_12_gram88_rightRows.map Grid.ofRows
private theorem box27031_12_gram88_right_eq : splitChild? row27031Orientation.signs box27031_12_gram88_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram88_right := by decide +kernel

private def box27031_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram88_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140))).map Grid.toRows)
private def box27031_12_gram89_run0 : Option (Grid 12) := box27031_12_gram89_run0Rows.map Grid.ofRows
private theorem box27031_12_gram89_run0_eq : (box27031_12_gram88_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140)) = box27031_12_gram89_run0 := by decide +kernel

private theorem box27031_12_gram89_run : box27031_12_gram88_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140) = box27031_12_gram89_run0 :=
  box27031_12_gram89_run0_eq

def box27031_12_gram89 : Tree 12 := .close 9 0x421042972197917492a1a971719491747140
private theorem box27031_12_gram89_checked : box27031_12_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram89_run (by decide +kernel)

private def box27031_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram88_right.bind (run row27031Orientation.signs 8 0x429792a4a97492a1a971a47142707140))).map Grid.toRows)
private def box27031_12_gram90_run0 : Option (Grid 12) := box27031_12_gram90_run0Rows.map Grid.ofRows
private theorem box27031_12_gram90_run0_eq : (box27031_12_gram88_right.bind (run row27031Orientation.signs 8 0x429792a4a97492a1a971a47142707140)) = box27031_12_gram90_run0 := by decide +kernel

private theorem box27031_12_gram90_run : box27031_12_gram88_right.bind (run row27031Orientation.signs 8 0x429792a4a97492a1a971a47142707140) = box27031_12_gram90_run0 :=
  box27031_12_gram90_run0_eq

def box27031_12_gram90 : Tree 12 := .close 8 0x429792a4a97492a1a971a47142707140
private theorem box27031_12_gram90_checked : box27031_12_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram90_run (by decide +kernel)

def box27031_12_gram88 : Tree 12 := .split 13 0x429792a1423121304210a97432a0a430a130a3209174a2707140 4 7 (-140339654262072) box27031_12_gram89 box27031_12_gram90
private theorem box27031_12_gram88_checked : box27031_12_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram87_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram88_run box27031_12_gram88_left_eq box27031_12_gram88_right_eq box27031_12_gram89_checked box27031_12_gram90_checked

private def box27031_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram87_right.bind (run row27031Orientation.signs 18 0x432121402130429792a1a971423132a0a1302130a3204210917432a0a370a27071307320))).map Grid.toRows)
private def box27031_12_gram91_run0 : Option (Grid 12) := box27031_12_gram91_run0Rows.map Grid.ofRows
private theorem box27031_12_gram91_run0_eq : (box27031_12_gram87_right.bind (run row27031Orientation.signs 18 0x432121402130429792a1a971423132a0a1302130a3204210917432a0a370a27071307320)) = box27031_12_gram91_run0 := by decide +kernel

private theorem box27031_12_gram91_run : box27031_12_gram87_right.bind (run row27031Orientation.signs 18 0x432121402130429792a1a971423132a0a1302130a3204210917432a0a370a27071307320) = box27031_12_gram91_run0 :=
  box27031_12_gram91_run0_eq

def box27031_12_gram91 : Tree 12 := .close 18 0x432121402130429792a1a971423132a0a1302130a3204210917432a0a370a27071307320
private theorem box27031_12_gram91_checked : box27031_12_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram91_run (by decide +kernel)

def box27031_12_gram87 : Tree 12 := .split 4 0x213032a0a410a310 0 7 (185840251373117) box27031_12_gram88 box27031_12_gram91
private theorem box27031_12_gram87_checked : box27031_12_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram85_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram87_run box27031_12_gram87_left_eq box27031_12_gram87_right_eq box27031_12_gram88_checked box27031_12_gram91_checked

def box27031_12_gram85 : Tree 12 := .split 1 0x7140 0 10 (-138573976433591) box27031_12_gram86 box27031_12_gram87
private theorem box27031_12_gram85_checked : box27031_12_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram83_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram85_run box27031_12_gram85_left_eq box27031_12_gram85_right_eq box27031_12_gram86_checked box27031_12_gram87_checked

def box27031_12_gram83 : Tree 12 := .split 2 0xa2707320 4 7 (-163089952817595) box27031_12_gram84 box27031_12_gram85
private theorem box27031_12_gram83_checked : box27031_12_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram83_run box27031_12_gram83_left_eq box27031_12_gram83_right_eq box27031_12_gram84_checked box27031_12_gram85_checked

def box27031_12_gram63 : Tree 12 := .split 0 0x0 0 7 (163089952817594) box27031_12_gram64 box27031_12_gram83
private theorem box27031_12_gram63_checked : box27031_12_gram63.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram63_run box27031_12_gram63_left_eq box27031_12_gram63_right_eq box27031_12_gram64_checked box27031_12_gram83_checked

def box27031_12_gram61 : Tree 12 := .split 1 0x7194 0 10 (-161912834265274) box27031_12_gram62 box27031_12_gram63
private theorem box27031_12_gram61_checked : box27031_12_gram61.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram61_run box27031_12_gram61_left_eq box27031_12_gram61_right_eq box27031_12_gram62_checked box27031_12_gram63_checked

private theorem box27031_12_gram92_run : box27031_12_gram60_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram60_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram60_right

private def box27031_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram60_right 0 0 0 10 (-161912834265274) false).map Grid.toRows)
private def box27031_12_gram92_left : Option (Grid 12) := box27031_12_gram92_leftRows.map Grid.ofRows
private theorem box27031_12_gram92_left_eq : splitChild? row27031Orientation.signs box27031_12_gram60_right 0 0 0 10 (-161912834265274) false = box27031_12_gram92_left := by decide +kernel

private def box27031_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram60_right 0 0 0 10 (-161912834265274) true).map Grid.toRows)
private def box27031_12_gram92_right : Option (Grid 12) := box27031_12_gram92_rightRows.map Grid.ofRows
private theorem box27031_12_gram92_right_eq : splitChild? row27031Orientation.signs box27031_12_gram60_right 0 0 0 10 (-161912834265274) true = box27031_12_gram92_right := by decide +kernel

private def box27031_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram92_left.bind (run row27031Orientation.signs 29 0xa3727342a341423173a03240a230213074204210321042a7a472a341a43142314230a1302130321042a7a431a3502150a23050a1a130a410a310))).map Grid.toRows)
private def box27031_12_gram93_run0 : Option (Grid 12) := box27031_12_gram93_run0Rows.map Grid.ofRows
private theorem box27031_12_gram93_run0_eq : (box27031_12_gram92_left.bind (run row27031Orientation.signs 29 0xa3727342a341423173a03240a230213074204210321042a7a472a341a43142314230a1302130321042a7a431a3502150a23050a1a130a410a310)) = box27031_12_gram93_run0 := by decide +kernel

private theorem box27031_12_gram93_run : box27031_12_gram92_left.bind (run row27031Orientation.signs 29 0xa3727342a341423173a03240a230213074204210321042a7a472a341a43142314230a1302130321042a7a431a3502150a23050a1a130a410a310) = box27031_12_gram93_run0 :=
  box27031_12_gram93_run0_eq

def box27031_12_gram93 : Tree 12 := .close 29 0xa3727342a341423173a03240a230213074204210321042a7a472a341a43142314230a1302130321042a7a431a3502150a23050a1a130a410a310
private theorem box27031_12_gram93_checked : box27031_12_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram92_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram93_run (by decide +kernel)

private def box27031_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram92_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_12_gram94_run0 : Option (Grid 12) := box27031_12_gram94_run0Rows.map Grid.ofRows
private theorem box27031_12_gram94_run0_eq : (box27031_12_gram92_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_12_gram94_run0 := by decide +kernel

private theorem box27031_12_gram94_run : box27031_12_gram92_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_12_gram94_run0 :=
  box27031_12_gram94_run0_eq

private def box27031_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram94_run0 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box27031_12_gram94_left : Option (Grid 12) := box27031_12_gram94_leftRows.map Grid.ofRows
private theorem box27031_12_gram94_left_eq : splitChild? row27031Orientation.signs box27031_12_gram94_run0 0 0 0 7 (163089952817594) false = box27031_12_gram94_left := by decide +kernel

private def box27031_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram94_run0 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box27031_12_gram94_right : Option (Grid 12) := box27031_12_gram94_rightRows.map Grid.ofRows
private theorem box27031_12_gram94_right_eq : splitChild? row27031Orientation.signs box27031_12_gram94_run0 0 0 0 7 (163089952817594) true = box27031_12_gram94_right := by decide +kernel

private def box27031_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram94_left.bind (run row27031Orientation.signs 2 0x7120a270))).map Grid.toRows)
private def box27031_12_gram95_run0 : Option (Grid 12) := box27031_12_gram95_run0Rows.map Grid.ofRows
private theorem box27031_12_gram95_run0_eq : (box27031_12_gram94_left.bind (run row27031Orientation.signs 2 0x7120a270)) = box27031_12_gram95_run0 := by decide +kernel

private theorem box27031_12_gram95_run : box27031_12_gram94_left.bind (run row27031Orientation.signs 2 0x7120a270) = box27031_12_gram95_run0 :=
  box27031_12_gram95_run0_eq

private def box27031_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram95_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27031_12_gram95_left : Option (Grid 12) := box27031_12_gram95_leftRows.map Grid.ofRows
private theorem box27031_12_gram95_left_eq : splitChild? row27031Orientation.signs box27031_12_gram95_run0 0 0 4 7 (-72088758595504) false = box27031_12_gram95_left := by decide +kernel

private def box27031_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram95_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27031_12_gram95_right : Option (Grid 12) := box27031_12_gram95_rightRows.map Grid.ofRows
private theorem box27031_12_gram95_right_eq : splitChild? row27031Orientation.signs box27031_12_gram95_run0 0 0 4 7 (-72088758595504) true = box27031_12_gram95_right := by decide +kernel

private theorem box27031_12_gram96_run : box27031_12_gram95_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram95_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram95_left

private def box27031_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram95_left 0 0 0 10 (-138573976433591) false).map Grid.toRows)
private def box27031_12_gram96_left : Option (Grid 12) := box27031_12_gram96_leftRows.map Grid.ofRows
private theorem box27031_12_gram96_left_eq : splitChild? row27031Orientation.signs box27031_12_gram95_left 0 0 0 10 (-138573976433591) false = box27031_12_gram96_left := by decide +kernel

private def box27031_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram95_left 0 0 0 10 (-138573976433591) true).map Grid.toRows)
private def box27031_12_gram96_right : Option (Grid 12) := box27031_12_gram96_rightRows.map Grid.ofRows
private theorem box27031_12_gram96_right_eq : splitChild? row27031Orientation.signs box27031_12_gram95_left 0 0 0 10 (-138573976433591) true = box27031_12_gram96_right := by decide +kernel

private def box27031_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram96_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310))).map Grid.toRows)
private def box27031_12_gram97_run0 : Option (Grid 12) := box27031_12_gram97_run0Rows.map Grid.ofRows
private theorem box27031_12_gram97_run0_eq : (box27031_12_gram96_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310)) = box27031_12_gram97_run0 := by decide +kernel

private theorem box27031_12_gram97_run : box27031_12_gram96_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310) = box27031_12_gram97_run0 :=
  box27031_12_gram97_run0_eq

def box27031_12_gram97 : Tree 12 := .close 11 0x432132a0427042302130a32042a732a0a470a230a310
private theorem box27031_12_gram97_checked : box27031_12_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram96_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram97_run (by decide +kernel)

private def box27031_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram96_right.bind (run row27031Orientation.signs 11 0x7042423132a04230213042a7a34132a0a470a270a310))).map Grid.toRows)
private def box27031_12_gram98_run0 : Option (Grid 12) := box27031_12_gram98_run0Rows.map Grid.ofRows
private theorem box27031_12_gram98_run0_eq : (box27031_12_gram96_right.bind (run row27031Orientation.signs 11 0x7042423132a04230213042a7a34132a0a470a270a310)) = box27031_12_gram98_run0 := by decide +kernel

private theorem box27031_12_gram98_run : box27031_12_gram96_right.bind (run row27031Orientation.signs 11 0x7042423132a04230213042a7a34132a0a470a270a310) = box27031_12_gram98_run0 :=
  box27031_12_gram98_run0_eq

def box27031_12_gram98 : Tree 12 := .close 11 0x7042423132a04230213042a7a34132a0a470a270a310
private theorem box27031_12_gram98_checked : box27031_12_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram96_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram98_run (by decide +kernel)

def box27031_12_gram96 : Tree 12 := .split 0 0x0 0 10 (-138573976433591) box27031_12_gram97 box27031_12_gram98
private theorem box27031_12_gram96_checked : box27031_12_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram95_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram96_run box27031_12_gram96_left_eq box27031_12_gram96_right_eq box27031_12_gram97_checked box27031_12_gram98_checked

private def box27031_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram95_right.bind (run row27031Orientation.signs 10 0x721021a7a17371437340a23073a0a340a4707140))).map Grid.toRows)
private def box27031_12_gram99_run0 : Option (Grid 12) := box27031_12_gram99_run0Rows.map Grid.ofRows
private theorem box27031_12_gram99_run0_eq : (box27031_12_gram95_right.bind (run row27031Orientation.signs 10 0x721021a7a17371437340a23073a0a340a4707140)) = box27031_12_gram99_run0 := by decide +kernel

private theorem box27031_12_gram99_run : box27031_12_gram95_right.bind (run row27031Orientation.signs 10 0x721021a7a17371437340a23073a0a340a4707140) = box27031_12_gram99_run0 :=
  box27031_12_gram99_run0_eq

def box27031_12_gram99 : Tree 12 := .close 10 0x721021a7a17371437340a23073a0a340a4707140
private theorem box27031_12_gram99_checked : box27031_12_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram95_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram99_run (by decide +kernel)

def box27031_12_gram95 : Tree 12 := .split 2 0x7120a270 4 7 (-72088758595504) box27031_12_gram96 box27031_12_gram99
private theorem box27031_12_gram95_checked : box27031_12_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram94_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram95_run box27031_12_gram95_left_eq box27031_12_gram95_right_eq box27031_12_gram96_checked box27031_12_gram99_checked

private def box27031_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram94_right.bind (run row27031Orientation.signs 8 0x4230213032a0a341a130a320a2707320))).map Grid.toRows)
private def box27031_12_gram100_run0 : Option (Grid 12) := box27031_12_gram100_run0Rows.map Grid.ofRows
private theorem box27031_12_gram100_run0_eq : (box27031_12_gram94_right.bind (run row27031Orientation.signs 8 0x4230213032a0a341a130a320a2707320)) = box27031_12_gram100_run0 := by decide +kernel

private theorem box27031_12_gram100_run : box27031_12_gram94_right.bind (run row27031Orientation.signs 8 0x4230213032a0a341a130a320a2707320) = box27031_12_gram100_run0 :=
  box27031_12_gram100_run0_eq

private def box27031_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram100_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27031_12_gram100_left : Option (Grid 12) := box27031_12_gram100_leftRows.map Grid.ofRows
private theorem box27031_12_gram100_left_eq : splitChild? row27031Orientation.signs box27031_12_gram100_run0 0 0 4 7 (-72088758595504) false = box27031_12_gram100_left := by decide +kernel

private def box27031_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram100_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27031_12_gram100_right : Option (Grid 12) := box27031_12_gram100_rightRows.map Grid.ofRows
private theorem box27031_12_gram100_right_eq : splitChild? row27031Orientation.signs box27031_12_gram100_run0 0 0 4 7 (-72088758595504) true = box27031_12_gram100_right := by decide +kernel

private theorem box27031_12_gram101_run : box27031_12_gram100_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram100_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram100_left

private def box27031_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram100_left 0 0 0 10 (-138573976433591) false).map Grid.toRows)
private def box27031_12_gram101_left : Option (Grid 12) := box27031_12_gram101_leftRows.map Grid.ofRows
private theorem box27031_12_gram101_left_eq : splitChild? row27031Orientation.signs box27031_12_gram100_left 0 0 0 10 (-138573976433591) false = box27031_12_gram101_left := by decide +kernel

private def box27031_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram100_left 0 0 0 10 (-138573976433591) true).map Grid.toRows)
private def box27031_12_gram101_right : Option (Grid 12) := box27031_12_gram101_rightRows.map Grid.ofRows
private theorem box27031_12_gram101_right_eq : splitChild? row27031Orientation.signs box27031_12_gram100_left 0 0 0 10 (-138573976433591) true = box27031_12_gram101_right := by decide +kernel

private def box27031_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram101_left.bind (run row27031Orientation.signs 13 0x43212140213042a7423132a021a0a270a430a230a320a410a310))).map Grid.toRows)
private def box27031_12_gram102_run0 : Option (Grid 12) := box27031_12_gram102_run0Rows.map Grid.ofRows
private theorem box27031_12_gram102_run0_eq : (box27031_12_gram101_left.bind (run row27031Orientation.signs 13 0x43212140213042a7423132a021a0a270a430a230a320a410a310)) = box27031_12_gram102_run0 := by decide +kernel

private theorem box27031_12_gram102_run : box27031_12_gram101_left.bind (run row27031Orientation.signs 13 0x43212140213042a7423132a021a0a270a430a230a320a410a310) = box27031_12_gram102_run0 :=
  box27031_12_gram102_run0_eq

def box27031_12_gram102 : Tree 12 := .close 13 0x43212140213042a7423132a021a0a270a430a230a320a410a310
private theorem box27031_12_gram102_checked : box27031_12_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram101_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram102_run (by decide +kernel)

private def box27031_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram101_right.bind (run row27031Orientation.signs 3 0x73a0a410a310))).map Grid.toRows)
private def box27031_12_gram103_run0 : Option (Grid 12) := box27031_12_gram103_run0Rows.map Grid.ofRows
private theorem box27031_12_gram103_run0_eq : (box27031_12_gram101_right.bind (run row27031Orientation.signs 3 0x73a0a410a310)) = box27031_12_gram103_run0 := by decide +kernel

private theorem box27031_12_gram103_run : box27031_12_gram101_right.bind (run row27031Orientation.signs 3 0x73a0a410a310) = box27031_12_gram103_run0 :=
  box27031_12_gram103_run0_eq

private def box27031_12_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram103_run0 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box27031_12_gram103_left : Option (Grid 12) := box27031_12_gram103_leftRows.map Grid.ofRows
private theorem box27031_12_gram103_left_eq : splitChild? row27031Orientation.signs box27031_12_gram103_run0 0 0 0 7 (185840251373117) false = box27031_12_gram103_left := by decide +kernel

private def box27031_12_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram103_run0 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box27031_12_gram103_right : Option (Grid 12) := box27031_12_gram103_rightRows.map Grid.ofRows
private theorem box27031_12_gram103_right_eq : splitChild? row27031Orientation.signs box27031_12_gram103_run0 0 0 0 7 (185840251373117) true = box27031_12_gram103_right := by decide +kernel

private def box27031_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram103_left.bind (run row27031Orientation.signs 16 0x927492a1a97174a042a021a0a470a270a1309174a074a471a370734071407130))).map Grid.toRows)
private def box27031_12_gram104_run0 : Option (Grid 12) := box27031_12_gram104_run0Rows.map Grid.ofRows
private theorem box27031_12_gram104_run0_eq : (box27031_12_gram103_left.bind (run row27031Orientation.signs 16 0x927492a1a97174a042a021a0a470a270a1309174a074a471a370734071407130)) = box27031_12_gram104_run0 := by decide +kernel

private theorem box27031_12_gram104_run : box27031_12_gram103_left.bind (run row27031Orientation.signs 16 0x927492a1a97174a042a021a0a470a270a1309174a074a471a370734071407130) = box27031_12_gram104_run0 :=
  box27031_12_gram104_run0_eq

def box27031_12_gram104 : Tree 12 := .close 16 0x927492a1a97174a042a021a0a470a270a1309174a074a471a370734071407130
private theorem box27031_12_gram104_checked : box27031_12_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram103_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram104_run (by decide +kernel)

private def box27031_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram103_right.bind (run row27031Orientation.signs 26 0x4210429792a4a97421433240a42074204210429792a1a97491744231a430a13071302130a32073a032a021a0a370a27071407320))).map Grid.toRows)
private def box27031_12_gram105_run0 : Option (Grid 12) := box27031_12_gram105_run0Rows.map Grid.ofRows
private theorem box27031_12_gram105_run0_eq : (box27031_12_gram103_right.bind (run row27031Orientation.signs 26 0x4210429792a4a97421433240a42074204210429792a1a97491744231a430a13071302130a32073a032a021a0a370a27071407320)) = box27031_12_gram105_run0 := by decide +kernel

private theorem box27031_12_gram105_run : box27031_12_gram103_right.bind (run row27031Orientation.signs 26 0x4210429792a4a97421433240a42074204210429792a1a97491744231a430a13071302130a32073a032a021a0a370a27071407320) = box27031_12_gram105_run0 :=
  box27031_12_gram105_run0_eq

def box27031_12_gram105 : Tree 12 := .close 26 0x4210429792a4a97421433240a42074204210429792a1a97491744231a430a13071302130a32073a032a021a0a370a27071407320
private theorem box27031_12_gram105_checked : box27031_12_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram103_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram105_run (by decide +kernel)

def box27031_12_gram103 : Tree 12 := .split 3 0x73a0a410a310 0 7 (185840251373117) box27031_12_gram104 box27031_12_gram105
private theorem box27031_12_gram103_checked : box27031_12_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram101_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram103_run box27031_12_gram103_left_eq box27031_12_gram103_right_eq box27031_12_gram104_checked box27031_12_gram105_checked

def box27031_12_gram101 : Tree 12 := .split 0 0x0 0 10 (-138573976433591) box27031_12_gram102 box27031_12_gram103
private theorem box27031_12_gram101_checked : box27031_12_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram100_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram101_run box27031_12_gram101_left_eq box27031_12_gram101_right_eq box27031_12_gram102_checked box27031_12_gram103_checked

private def box27031_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram100_right.bind (run row27031Orientation.signs 8 0x704242312140423042a732a0a340a470))).map Grid.toRows)
private def box27031_12_gram106_run0 : Option (Grid 12) := box27031_12_gram106_run0Rows.map Grid.ofRows
private theorem box27031_12_gram106_run0_eq : (box27031_12_gram100_right.bind (run row27031Orientation.signs 8 0x704242312140423042a732a0a340a470)) = box27031_12_gram106_run0 := by decide +kernel

private theorem box27031_12_gram106_run : box27031_12_gram100_right.bind (run row27031Orientation.signs 8 0x704242312140423042a732a0a340a470) = box27031_12_gram106_run0 :=
  box27031_12_gram106_run0_eq

def box27031_12_gram106 : Tree 12 := .close 8 0x704242312140423042a732a0a340a470
private theorem box27031_12_gram106_checked : box27031_12_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram100_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram106_run (by decide +kernel)

def box27031_12_gram100 : Tree 12 := .split 8 0x4230213032a0a341a130a320a2707320 4 7 (-72088758595504) box27031_12_gram101 box27031_12_gram106
private theorem box27031_12_gram100_checked : box27031_12_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram94_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram100_run box27031_12_gram100_left_eq box27031_12_gram100_right_eq box27031_12_gram101_checked box27031_12_gram106_checked

def box27031_12_gram94 : Tree 12 := .split 1 0xa410 0 7 (163089952817594) box27031_12_gram95 box27031_12_gram100
private theorem box27031_12_gram94_checked : box27031_12_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram92_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram94_run box27031_12_gram94_left_eq box27031_12_gram94_right_eq box27031_12_gram95_checked box27031_12_gram100_checked

def box27031_12_gram92 : Tree 12 := .split 0 0x0 0 10 (-161912834265274) box27031_12_gram93 box27031_12_gram94
private theorem box27031_12_gram92_checked : box27031_12_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram92_run box27031_12_gram92_left_eq box27031_12_gram92_right_eq box27031_12_gram93_checked box27031_12_gram94_checked

def box27031_12_gram60 : Tree 12 := .split 1 0x7320 4 7 (-117589355706549) box27031_12_gram61 box27031_12_gram92
theorem box27031_12_gram60_checked : box27031_12_gram60.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram60_run box27031_12_gram60_left_eq box27031_12_gram60_right_eq box27031_12_gram61_checked box27031_12_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
