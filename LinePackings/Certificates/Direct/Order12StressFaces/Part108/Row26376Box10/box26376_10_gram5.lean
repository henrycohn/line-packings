module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.Bounds

/-! # Gram checks for row 26376 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram4_left.bind (run row26376Orientation.signs 11 0xb3a891b5b9a5a9b1ba51b041a1b5b1a5a395a9b1ba81))).map Grid.toRows)
private def box26376_10_gram5_run0 : Option (Grid 12) := box26376_10_gram5_run0Rows.map Grid.ofRows
private theorem box26376_10_gram5_run0_eq : (box26376_10_gram4_left.bind (run row26376Orientation.signs 11 0xb3a891b5b9a5a9b1ba51b041a1b5b1a5a395a9b1ba81)) = box26376_10_gram5_run0 := by decide +kernel

private theorem box26376_10_gram5_run : box26376_10_gram4_left.bind (run row26376Orientation.signs 11 0xb3a891b5b9a5a9b1ba51b041a1b5b1a5a395a9b1ba81) = box26376_10_gram5_run0 :=
  box26376_10_gram5_run0_eq

private def box26376_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram5_run0 0 0 3 11 (-58375441090770) false).map Grid.toRows)
private def box26376_10_gram5_left : Option (Grid 12) := box26376_10_gram5_leftRows.map Grid.ofRows
private theorem box26376_10_gram5_left_eq : splitChild? row26376Orientation.signs box26376_10_gram5_run0 0 0 3 11 (-58375441090770) false = box26376_10_gram5_left := by decide +kernel

private def box26376_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram5_run0 0 0 3 11 (-58375441090770) true).map Grid.toRows)
private def box26376_10_gram5_right : Option (Grid 12) := box26376_10_gram5_rightRows.map Grid.ofRows
private theorem box26376_10_gram5_right_eq : splitChild? row26376Orientation.signs box26376_10_gram5_run0 0 0 3 11 (-58375441090770) true = box26376_10_gram5_right := by decide +kernel

private theorem box26376_10_gram6_run : box26376_10_gram5_left.bind (run row26376Orientation.signs 0 0x0) = box26376_10_gram5_left :=
  run_from_zero row26376Orientation.signs 0 box26376_10_gram5_left

private def box26376_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram5_left 0 0 1 11 (67260316379887) false).map Grid.toRows)
private def box26376_10_gram6_left : Option (Grid 12) := box26376_10_gram6_leftRows.map Grid.ofRows
private theorem box26376_10_gram6_left_eq : splitChild? row26376Orientation.signs box26376_10_gram5_left 0 0 1 11 (67260316379887) false = box26376_10_gram6_left := by decide +kernel

private def box26376_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram5_left 0 0 1 11 (67260316379887) true).map Grid.toRows)
private def box26376_10_gram6_right : Option (Grid 12) := box26376_10_gram6_rightRows.map Grid.ofRows
private theorem box26376_10_gram6_right_eq : splitChild? row26376Orientation.signs box26376_10_gram5_left 0 0 1 11 (67260316379887) true = box26376_10_gram6_right := by decide +kernel

private def box26376_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram6_left.bind (run row26376Orientation.signs 5 0xb3a9a3b8b3a8ba81ba51))).map Grid.toRows)
private def box26376_10_gram7_run0 : Option (Grid 12) := box26376_10_gram7_run0Rows.map Grid.ofRows
private theorem box26376_10_gram7_run0_eq : (box26376_10_gram6_left.bind (run row26376Orientation.signs 5 0xb3a9a3b8b3a8ba81ba51)) = box26376_10_gram7_run0 := by decide +kernel

private theorem box26376_10_gram7_run : box26376_10_gram6_left.bind (run row26376Orientation.signs 5 0xb3a9a3b8b3a8ba81ba51) = box26376_10_gram7_run0 :=
  box26376_10_gram7_run0_eq

def box26376_10_gram7 : Tree 12 := .close 5 0xb3a9a3b8b3a8ba81ba51
private theorem box26376_10_gram7_checked : box26376_10_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_10_gram7_run (by decide +kernel)

private def box26376_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram6_right.bind (run row26376Orientation.signs 28 0xb9a898b3b9a3ba93ba83a95398ba93bab3a9a3b8a395ba93ba8393baa3b8b3a8b9a5a395ba83a95353b1ba51a3b8b3a8a1b5a39553b1ba51))).map Grid.toRows)
private def box26376_10_gram8_run0 : Option (Grid 12) := box26376_10_gram8_run0Rows.map Grid.ofRows
private theorem box26376_10_gram8_run0_eq : (box26376_10_gram6_right.bind (run row26376Orientation.signs 28 0xb9a898b3b9a3ba93ba83a95398ba93bab3a9a3b8a395ba93ba8393baa3b8b3a8b9a5a395ba83a95353b1ba51a3b8b3a8a1b5a39553b1ba51)) = box26376_10_gram8_run0 := by decide +kernel

private theorem box26376_10_gram8_run : box26376_10_gram6_right.bind (run row26376Orientation.signs 28 0xb9a898b3b9a3ba93ba83a95398ba93bab3a9a3b8a395ba93ba8393baa3b8b3a8b9a5a395ba83a95353b1ba51a3b8b3a8a1b5a39553b1ba51) = box26376_10_gram8_run0 :=
  box26376_10_gram8_run0_eq

def box26376_10_gram8 : Tree 12 := .close 28 0xb9a898b3b9a3ba93ba83a95398ba93bab3a9a3b8a395ba93ba8393baa3b8b3a8b9a5a395ba83a95353b1ba51a3b8b3a8a1b5a39553b1ba51
private theorem box26376_10_gram8_checked : box26376_10_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box26376_10_gram8_run (by decide +kernel)

def box26376_10_gram6 : Tree 12 := .split 0 0x0 1 11 (67260316379887) box26376_10_gram7 box26376_10_gram8
private theorem box26376_10_gram6_checked : box26376_10_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box26376_10_gram6_run box26376_10_gram6_left_eq box26376_10_gram6_right_eq box26376_10_gram7_checked box26376_10_gram8_checked

private def box26376_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram5_right.bind (run row26376Orientation.signs 3 0x63b4b493b431))).map Grid.toRows)
private def box26376_10_gram9_run0 : Option (Grid 12) := box26376_10_gram9_run0Rows.map Grid.ofRows
private theorem box26376_10_gram9_run0_eq : (box26376_10_gram5_right.bind (run row26376Orientation.signs 3 0x63b4b493b431)) = box26376_10_gram9_run0 := by decide +kernel

private theorem box26376_10_gram9_run : box26376_10_gram5_right.bind (run row26376Orientation.signs 3 0x63b4b493b431) = box26376_10_gram9_run0 :=
  box26376_10_gram9_run0_eq

private def box26376_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram9_run0 0 0 1 11 (67260316379887) false).map Grid.toRows)
private def box26376_10_gram9_left : Option (Grid 12) := box26376_10_gram9_leftRows.map Grid.ofRows
private theorem box26376_10_gram9_left_eq : splitChild? row26376Orientation.signs box26376_10_gram9_run0 0 0 1 11 (67260316379887) false = box26376_10_gram9_left := by decide +kernel

private def box26376_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram9_run0 0 0 1 11 (67260316379887) true).map Grid.toRows)
private def box26376_10_gram9_right : Option (Grid 12) := box26376_10_gram9_rightRows.map Grid.ofRows
private theorem box26376_10_gram9_right_eq : splitChild? row26376Orientation.signs box26376_10_gram9_run0 0 0 1 11 (67260316379887) true = box26376_10_gram9_right := by decide +kernel

private def box26376_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram9_left.bind (run row26376Orientation.signs 9 0xb3a9a3b893b4b394a9b193b1ba81ba51b431))).map Grid.toRows)
private def box26376_10_gram10_run0 : Option (Grid 12) := box26376_10_gram10_run0Rows.map Grid.ofRows
private theorem box26376_10_gram10_run0_eq : (box26376_10_gram9_left.bind (run row26376Orientation.signs 9 0xb3a9a3b893b4b394a9b193b1ba81ba51b431)) = box26376_10_gram10_run0 := by decide +kernel

private theorem box26376_10_gram10_run : box26376_10_gram9_left.bind (run row26376Orientation.signs 9 0xb3a9a3b893b4b394a9b193b1ba81ba51b431) = box26376_10_gram10_run0 :=
  box26376_10_gram10_run0_eq

def box26376_10_gram10 : Tree 12 := .close 9 0xb3a9a3b893b4b394a9b193b1ba81ba51b431
private theorem box26376_10_gram10_checked : box26376_10_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box26376_10_gram10_run (by decide +kernel)

private def box26376_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram9_right.bind (run row26376Orientation.signs 16 0xa297a2b192b1b26121402130321092a742b632b6a9b163b1b210b431b0312160))).map Grid.toRows)
private def box26376_10_gram11_run0 : Option (Grid 12) := box26376_10_gram11_run0Rows.map Grid.ofRows
private theorem box26376_10_gram11_run0_eq : (box26376_10_gram9_right.bind (run row26376Orientation.signs 16 0xa297a2b192b1b26121402130321092a742b632b6a9b163b1b210b431b0312160)) = box26376_10_gram11_run0 := by decide +kernel

private theorem box26376_10_gram11_run : box26376_10_gram9_right.bind (run row26376Orientation.signs 16 0xa297a2b192b1b26121402130321092a742b632b6a9b163b1b210b431b0312160) = box26376_10_gram11_run0 :=
  box26376_10_gram11_run0_eq

def box26376_10_gram11 : Tree 12 := .close 16 0xa297a2b192b1b26121402130321092a742b632b6a9b163b1b210b431b0312160
private theorem box26376_10_gram11_checked : box26376_10_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box26376_10_gram11_run (by decide +kernel)

def box26376_10_gram9 : Tree 12 := .split 3 0x63b4b493b431 1 11 (67260316379887) box26376_10_gram10 box26376_10_gram11
private theorem box26376_10_gram9_checked : box26376_10_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box26376_10_gram9_run box26376_10_gram9_left_eq box26376_10_gram9_right_eq box26376_10_gram10_checked box26376_10_gram11_checked

def box26376_10_gram5 : Tree 12 := .split 11 0xb3a891b5b9a5a9b1ba51b041a1b5b1a5a395a9b1ba81 3 11 (-58375441090770) box26376_10_gram6 box26376_10_gram9
theorem box26376_10_gram5_checked : box26376_10_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box26376_10_gram5_run box26376_10_gram5_left_eq box26376_10_gram5_right_eq box26376_10_gram6_checked box26376_10_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
