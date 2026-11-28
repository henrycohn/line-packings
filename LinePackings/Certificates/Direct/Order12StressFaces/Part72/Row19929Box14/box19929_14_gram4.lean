module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.Bounds

/-! # Gram checks for row 19929 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19929_14_gram4_run : box19929_14_gram3_left.bind (run row19929Orientation.signs 0 0x0) = box19929_14_gram3_left :=
  run_from_zero row19929Orientation.signs 0 box19929_14_gram3_left

private def box19929_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram3_left 0 0 0 7 (169704248627220) false).map Grid.toRows)
private def box19929_14_gram4_left : Option (Grid 12) := box19929_14_gram4_leftRows.map Grid.ofRows
private theorem box19929_14_gram4_left_eq : splitChild? row19929Orientation.signs box19929_14_gram3_left 0 0 0 7 (169704248627220) false = box19929_14_gram4_left := by decide +kernel

private def box19929_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram3_left 0 0 0 7 (169704248627220) true).map Grid.toRows)
private def box19929_14_gram4_right : Option (Grid 12) := box19929_14_gram4_rightRows.map Grid.ofRows
private theorem box19929_14_gram4_right_eq : splitChild? row19929Orientation.signs box19929_14_gram3_left 0 0 0 7 (169704248627220) true = box19929_14_gram4_right := by decide +kernel

private def box19929_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram4_left.bind (run row19929Orientation.signs 5 0xa087a083a8b0b0838073))).map Grid.toRows)
private def box19929_14_gram5_run0 : Option (Grid 12) := box19929_14_gram5_run0Rows.map Grid.ofRows
private theorem box19929_14_gram5_run0_eq : (box19929_14_gram4_left.bind (run row19929Orientation.signs 5 0xa087a083a8b0b0838073)) = box19929_14_gram5_run0 := by decide +kernel

private theorem box19929_14_gram5_run : box19929_14_gram4_left.bind (run row19929Orientation.signs 5 0xa087a083a8b0b0838073) = box19929_14_gram5_run0 :=
  box19929_14_gram5_run0_eq

def box19929_14_gram5 : Tree 12 := .close 5 0xa087a083a8b0b0838073
private theorem box19929_14_gram5_checked : box19929_14_gram5.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box19929_14_gram5_run (by decide +kernel)

private def box19929_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram4_right.bind (run row19929Orientation.signs 1 0x8073))).map Grid.toRows)
private def box19929_14_gram6_run0 : Option (Grid 12) := box19929_14_gram6_run0Rows.map Grid.ofRows
private theorem box19929_14_gram6_run0_eq : (box19929_14_gram4_right.bind (run row19929Orientation.signs 1 0x8073)) = box19929_14_gram6_run0 := by decide +kernel

private theorem box19929_14_gram6_run : box19929_14_gram4_right.bind (run row19929Orientation.signs 1 0x8073) = box19929_14_gram6_run0 :=
  box19929_14_gram6_run0_eq

private def box19929_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram6_run0 0 0 0 10 (-159463260825961) false).map Grid.toRows)
private def box19929_14_gram6_left : Option (Grid 12) := box19929_14_gram6_leftRows.map Grid.ofRows
private theorem box19929_14_gram6_left_eq : splitChild? row19929Orientation.signs box19929_14_gram6_run0 0 0 0 10 (-159463260825961) false = box19929_14_gram6_left := by decide +kernel

private def box19929_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram6_run0 0 0 0 10 (-159463260825961) true).map Grid.toRows)
private def box19929_14_gram6_right : Option (Grid 12) := box19929_14_gram6_rightRows.map Grid.ofRows
private theorem box19929_14_gram6_right_eq : splitChild? row19929Orientation.signs box19929_14_gram6_run0 0 0 0 10 (-159463260825961) true = box19929_14_gram6_right := by decide +kernel

private def box19929_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram6_left.bind (run row19929Orientation.signs 2 0xb084b4a0))).map Grid.toRows)
private def box19929_14_gram7_run0 : Option (Grid 12) := box19929_14_gram7_run0Rows.map Grid.ofRows
private theorem box19929_14_gram7_run0_eq : (box19929_14_gram6_left.bind (run row19929Orientation.signs 2 0xb084b4a0)) = box19929_14_gram7_run0 := by decide +kernel

private theorem box19929_14_gram7_run : box19929_14_gram6_left.bind (run row19929Orientation.signs 2 0xb084b4a0) = box19929_14_gram7_run0 :=
  box19929_14_gram7_run0_eq

def box19929_14_gram7 : Tree 12 := .close 2 0xb084b4a0
private theorem box19929_14_gram7_checked : box19929_14_gram7.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box19929_14_gram7_run (by decide +kernel)

private def box19929_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram6_right.bind (run row19929Orientation.signs 4 0xa8b0b4a0a180a840))).map Grid.toRows)
private def box19929_14_gram8_run0 : Option (Grid 12) := box19929_14_gram8_run0Rows.map Grid.ofRows
private theorem box19929_14_gram8_run0_eq : (box19929_14_gram6_right.bind (run row19929Orientation.signs 4 0xa8b0b4a0a180a840)) = box19929_14_gram8_run0 := by decide +kernel

private theorem box19929_14_gram8_run : box19929_14_gram6_right.bind (run row19929Orientation.signs 4 0xa8b0b4a0a180a840) = box19929_14_gram8_run0 :=
  box19929_14_gram8_run0_eq

private def box19929_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram8_run0 0 0 0 7 (189701553138329) false).map Grid.toRows)
private def box19929_14_gram8_left : Option (Grid 12) := box19929_14_gram8_leftRows.map Grid.ofRows
private theorem box19929_14_gram8_left_eq : splitChild? row19929Orientation.signs box19929_14_gram8_run0 0 0 0 7 (189701553138329) false = box19929_14_gram8_left := by decide +kernel

private def box19929_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram8_run0 0 0 0 7 (189701553138329) true).map Grid.toRows)
private def box19929_14_gram8_right : Option (Grid 12) := box19929_14_gram8_rightRows.map Grid.ofRows
private theorem box19929_14_gram8_right_eq : splitChild? row19929Orientation.signs box19929_14_gram8_run0 0 0 0 7 (189701553138329) true = box19929_14_gram8_right := by decide +kernel

private def box19929_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram8_left.bind (run row19929Orientation.signs 4 0xa087a8b0b0838073))).map Grid.toRows)
private def box19929_14_gram9_run0 : Option (Grid 12) := box19929_14_gram9_run0Rows.map Grid.ofRows
private theorem box19929_14_gram9_run0_eq : (box19929_14_gram8_left.bind (run row19929Orientation.signs 4 0xa087a8b0b0838073)) = box19929_14_gram9_run0 := by decide +kernel

private theorem box19929_14_gram9_run : box19929_14_gram8_left.bind (run row19929Orientation.signs 4 0xa087a8b0b0838073) = box19929_14_gram9_run0 :=
  box19929_14_gram9_run0_eq

def box19929_14_gram9 : Tree 12 := .close 4 0xa087a8b0b0838073
private theorem box19929_14_gram9_checked : box19929_14_gram9.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box19929_14_gram9_run (by decide +kernel)

private def box19929_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram8_right.bind (run row19929Orientation.signs 32 0x7192724142312130321074ba92a621a6a29642966194917492b3b2a393b26472617276a1a971423132b072a0b490b980a1809180a230213074bab3a8b0a8a38792a642a661949174a2b3b25390b26182a971a87164b092b082b032b076a0b4a0b480a180b940a23074ba43ba86b9b3a8b0a8a387a18792a64081a971a8718471a8b0b490a180b940a2308130b7a8b0a8a38790879174907482738073a253a87172a0a370817072307130))).map Grid.toRows)
private def box19929_14_gram10_run0 : Option (Grid 12) := box19929_14_gram10_run0Rows.map Grid.ofRows
private theorem box19929_14_gram10_run0_eq : (box19929_14_gram8_right.bind (run row19929Orientation.signs 32 0x7192724142312130321074ba92a621a6a29642966194917492b3b2a393b26472617276a1a971423132b072a0b490b980a1809180a230213074bab3a8b0a8a38792a642a661949174a2b3b25390b26182a971a87164b092b082b032b076a0b4a0b480a180b940a23074ba43ba86b9b3a8b0a8a387a18792a64081a971a8718471a8b0b490a180b940a2308130b7a8b0a8a38790879174907482738073a253a87172a0a370817072307130)) = box19929_14_gram10_run0 := by decide +kernel

private def box19929_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram10_run0.bind (run row19929Orientation.signs 32 0x7192724142312130321074ba92a621a6a29642966194917492b3b2a393b26472617276a1a971423132b072a0b490b980a1809180a230213074bab3a8b0a8a38792a642a661949174a2b3b25390b26182a971a87164b092b082b032b076a0b4a0b480a180b940a23074ba))).map Grid.toRows)
private def box19929_14_gram10_run32 : Option (Grid 12) := box19929_14_gram10_run32Rows.map Grid.ofRows
private theorem box19929_14_gram10_run32_eq : (box19929_14_gram10_run0.bind (run row19929Orientation.signs 32 0x7192724142312130321074ba92a621a6a29642966194917492b3b2a393b26472617276a1a971423132b072a0b490b980a1809180a230213074bab3a8b0a8a38792a642a661949174a2b3b25390b26182a971a87164b092b082b032b076a0b4a0b480a180b940a23074ba)) = box19929_14_gram10_run32 := by decide +kernel

private def box19929_14_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram10_run32.bind (run row19929Orientation.signs 21 0x7192724142312130321074ba92a621a6a29642966194917492b3b2a393b26472617276a1a971423132b0))).map Grid.toRows)
private def box19929_14_gram10_run64 : Option (Grid 12) := box19929_14_gram10_run64Rows.map Grid.ofRows
private theorem box19929_14_gram10_run64_eq : (box19929_14_gram10_run32.bind (run row19929Orientation.signs 21 0x7192724142312130321074ba92a621a6a29642966194917492b3b2a393b26472617276a1a971423132b0)) = box19929_14_gram10_run64 := by decide +kernel

private theorem box19929_14_gram10_run : box19929_14_gram8_right.bind (run row19929Orientation.signs 85 0x7192724142312130321074ba92a621a6a29642966194917492b3b2a393b26472617276a1a971423132b072a0b490b980a1809180a230213074bab3a8b0a8a38792a642a661949174a2b3b25390b26182a971a87164b092b082b032b076a0b4a0b480a180b940a23074ba43ba86b9b3a8b0a8a387a18792a64081a971a8718471a8b0b490a180b940a2308130b7a8b0a8a38790879174907482738073a253a87172a0a370817072307130) = box19929_14_gram10_run64 :=
  run_from_eq row19929Orientation.signs 32 53 0x7192724142312130321074ba92a621a6a29642966194917492b3b2a393b26472617276a1a971423132b072a0b490b980a1809180a230213074bab3a8b0a8a38792a642a661949174a2b3b25390b26182a971a87164b092b082b032b076a0b4a0b480a180b940a23074ba43ba86b9b3a8b0a8a387a18792a64081a971a8718471a8b0b490a180b940a2308130b7a8b0a8a38790879174907482738073a253a87172a0a370817072307130 box19929_14_gram10_run0_eq (run_from_eq row19929Orientation.signs 32 21 0x7192724142312130321074ba92a621a6a29642966194917492b3b2a393b26472617276a1a971423132b072a0b490b980a1809180a230213074bab3a8b0a8a38792a642a661949174a2b3b25390b26182a971a87164b092b082b032b076a0b4a0b480a180b940a23074ba box19929_14_gram10_run32_eq (box19929_14_gram10_run64_eq))

def box19929_14_gram10 : Tree 12 := .close 85 0x7192724142312130321074ba92a621a6a29642966194917492b3b2a393b26472617276a1a971423132b072a0b490b980a1809180a230213074bab3a8b0a8a38792a642a661949174a2b3b25390b26182a971a87164b092b082b032b076a0b4a0b480a180b940a23074ba43ba86b9b3a8b0a8a387a18792a64081a971a8718471a8b0b490a180b940a2308130b7a8b0a8a38790879174907482738073a253a87172a0a370817072307130
private theorem box19929_14_gram10_checked : box19929_14_gram10.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box19929_14_gram10_run (by decide +kernel)

def box19929_14_gram8 : Tree 12 := .split 4 0xa8b0b4a0a180a840 0 7 (189701553138329) box19929_14_gram9 box19929_14_gram10
private theorem box19929_14_gram8_checked : box19929_14_gram8.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box19929_14_gram8_run box19929_14_gram8_left_eq box19929_14_gram8_right_eq box19929_14_gram9_checked box19929_14_gram10_checked

def box19929_14_gram6 : Tree 12 := .split 1 0x8073 0 10 (-159463260825961) box19929_14_gram7 box19929_14_gram8
private theorem box19929_14_gram6_checked : box19929_14_gram6.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box19929_14_gram6_run box19929_14_gram6_left_eq box19929_14_gram6_right_eq box19929_14_gram7_checked box19929_14_gram8_checked

def box19929_14_gram4 : Tree 12 := .split 0 0x0 0 7 (169704248627220) box19929_14_gram5 box19929_14_gram6
theorem box19929_14_gram4_checked : box19929_14_gram4.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box19929_14_gram4_run box19929_14_gram4_left_eq box19929_14_gram4_right_eq box19929_14_gram5_checked box19929_14_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
