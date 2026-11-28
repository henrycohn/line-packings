module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box09.Bounds

/-! # Gram checks for row 26376 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram4_left.bind (run row26376Orientation.signs 13 0xb3a892a791b5b9a5a9b1ba51b041a1b591b5b1a5a395a9b1ba81))).map Grid.toRows)
private def box26376_9_gram5_run0 : Option (Grid 12) := box26376_9_gram5_run0Rows.map Grid.ofRows
private theorem box26376_9_gram5_run0_eq : (box26376_9_gram4_left.bind (run row26376Orientation.signs 13 0xb3a892a791b5b9a5a9b1ba51b041a1b591b5b1a5a395a9b1ba81)) = box26376_9_gram5_run0 := by decide +kernel

private theorem box26376_9_gram5_run : box26376_9_gram4_left.bind (run row26376Orientation.signs 13 0xb3a892a791b5b9a5a9b1ba51b041a1b591b5b1a5a395a9b1ba81) = box26376_9_gram5_run0 :=
  box26376_9_gram5_run0_eq

private def box26376_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram5_run0 0 0 3 11 (-55660534709033) false).map Grid.toRows)
private def box26376_9_gram5_left : Option (Grid 12) := box26376_9_gram5_leftRows.map Grid.ofRows
private theorem box26376_9_gram5_left_eq : splitChild? row26376Orientation.signs box26376_9_gram5_run0 0 0 3 11 (-55660534709033) false = box26376_9_gram5_left := by decide +kernel

private def box26376_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram5_run0 0 0 3 11 (-55660534709033) true).map Grid.toRows)
private def box26376_9_gram5_right : Option (Grid 12) := box26376_9_gram5_rightRows.map Grid.ofRows
private theorem box26376_9_gram5_right_eq : splitChild? row26376Orientation.signs box26376_9_gram5_run0 0 0 3 11 (-55660534709033) true = box26376_9_gram5_right := by decide +kernel

private theorem box26376_9_gram6_run : box26376_9_gram5_left.bind (run row26376Orientation.signs 0 0x0) = box26376_9_gram5_left :=
  run_from_zero row26376Orientation.signs 0 box26376_9_gram5_left

private def box26376_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram5_left 0 0 1 11 (68335782113372) false).map Grid.toRows)
private def box26376_9_gram6_left : Option (Grid 12) := box26376_9_gram6_leftRows.map Grid.ofRows
private theorem box26376_9_gram6_left_eq : splitChild? row26376Orientation.signs box26376_9_gram5_left 0 0 1 11 (68335782113372) false = box26376_9_gram6_left := by decide +kernel

private def box26376_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram5_left 0 0 1 11 (68335782113372) true).map Grid.toRows)
private def box26376_9_gram6_right : Option (Grid 12) := box26376_9_gram6_rightRows.map Grid.ofRows
private theorem box26376_9_gram6_right_eq : splitChild? row26376Orientation.signs box26376_9_gram5_left 0 0 1 11 (68335782113372) true = box26376_9_gram6_right := by decide +kernel

private def box26376_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram6_left.bind (run row26376Orientation.signs 4 0xb3a9a3b8b3a8ba51))).map Grid.toRows)
private def box26376_9_gram7_run0 : Option (Grid 12) := box26376_9_gram7_run0Rows.map Grid.ofRows
private theorem box26376_9_gram7_run0_eq : (box26376_9_gram6_left.bind (run row26376Orientation.signs 4 0xb3a9a3b8b3a8ba51)) = box26376_9_gram7_run0 := by decide +kernel

private theorem box26376_9_gram7_run : box26376_9_gram6_left.bind (run row26376Orientation.signs 4 0xb3a9a3b8b3a8ba51) = box26376_9_gram7_run0 :=
  box26376_9_gram7_run0_eq

def box26376_9_gram7 : Tree 12 := .close 4 0xb3a9a3b8b3a8ba51
private theorem box26376_9_gram7_checked : box26376_9_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_9_gram7_run (by decide +kernel)

private def box26376_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram6_right.bind (run row26376Orientation.signs 15 0xb3a9a3b8ba93ba83a95393bab3a8a395ba8353b1a3b8b3a8a39553b1ba51))).map Grid.toRows)
private def box26376_9_gram8_run0 : Option (Grid 12) := box26376_9_gram8_run0Rows.map Grid.ofRows
private theorem box26376_9_gram8_run0_eq : (box26376_9_gram6_right.bind (run row26376Orientation.signs 15 0xb3a9a3b8ba93ba83a95393bab3a8a395ba8353b1a3b8b3a8a39553b1ba51)) = box26376_9_gram8_run0 := by decide +kernel

private theorem box26376_9_gram8_run : box26376_9_gram6_right.bind (run row26376Orientation.signs 15 0xb3a9a3b8ba93ba83a95393bab3a8a395ba8353b1a3b8b3a8a39553b1ba51) = box26376_9_gram8_run0 :=
  box26376_9_gram8_run0_eq

def box26376_9_gram8 : Tree 12 := .close 15 0xb3a9a3b8ba93ba83a95393bab3a8a395ba8353b1a3b8b3a8a39553b1ba51
private theorem box26376_9_gram8_checked : box26376_9_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box26376_9_gram8_run (by decide +kernel)

def box26376_9_gram6 : Tree 12 := .split 0 0x0 1 11 (68335782113372) box26376_9_gram7 box26376_9_gram8
private theorem box26376_9_gram6_checked : box26376_9_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box26376_9_gram6_run box26376_9_gram6_left_eq box26376_9_gram6_right_eq box26376_9_gram7_checked box26376_9_gram8_checked

private def box26376_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram5_right.bind (run row26376Orientation.signs 17 0xa297a2b192b1b26121402130321042b632b6619496b363b1b21063b4b493b431b031))).map Grid.toRows)
private def box26376_9_gram9_run0 : Option (Grid 12) := box26376_9_gram9_run0Rows.map Grid.ofRows
private theorem box26376_9_gram9_run0_eq : (box26376_9_gram5_right.bind (run row26376Orientation.signs 17 0xa297a2b192b1b26121402130321042b632b6619496b363b1b21063b4b493b431b031)) = box26376_9_gram9_run0 := by decide +kernel

private theorem box26376_9_gram9_run : box26376_9_gram5_right.bind (run row26376Orientation.signs 17 0xa297a2b192b1b26121402130321042b632b6619496b363b1b21063b4b493b431b031) = box26376_9_gram9_run0 :=
  box26376_9_gram9_run0_eq

def box26376_9_gram9 : Tree 12 := .close 17 0xa297a2b192b1b26121402130321042b632b6619496b363b1b21063b4b493b431b031
private theorem box26376_9_gram9_checked : box26376_9_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box26376_9_gram9_run (by decide +kernel)

def box26376_9_gram5 : Tree 12 := .split 13 0xb3a892a791b5b9a5a9b1ba51b041a1b591b5b1a5a395a9b1ba81 3 11 (-55660534709033) box26376_9_gram6 box26376_9_gram9
theorem box26376_9_gram5_checked : box26376_9_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box26376_9_gram5_run box26376_9_gram5_left_eq box26376_9_gram5_right_eq box26376_9_gram6_checked box26376_9_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
