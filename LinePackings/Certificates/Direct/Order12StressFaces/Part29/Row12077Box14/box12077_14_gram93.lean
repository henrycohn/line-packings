module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.Bounds

/-! # Gram checks for row 12077 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram92_left.bind (run row12077Orientation.signs 12 0xa8b9a6b982b6ba92b2a992b6b28682b682b9b2a9a9b8a285))).map Grid.toRows)
private def box12077_14_gram93_run0 : Option (Grid 12) := box12077_14_gram93_run0Rows.map Grid.ofRows
private theorem box12077_14_gram93_run0_eq : (box12077_14_gram92_left.bind (run row12077Orientation.signs 12 0xa8b9a6b982b6ba92b2a992b6b28682b682b9b2a9a9b8a285)) = box12077_14_gram93_run0 := by decide +kernel

private theorem box12077_14_gram93_run : box12077_14_gram92_left.bind (run row12077Orientation.signs 12 0xa8b9a6b982b6ba92b2a992b6b28682b682b9b2a9a9b8a285) = box12077_14_gram93_run0 :=
  box12077_14_gram93_run0_eq

private def box12077_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram93_run0 0 0 10 11 (-77312727235414) false).map Grid.toRows)
private def box12077_14_gram93_left : Option (Grid 12) := box12077_14_gram93_leftRows.map Grid.ofRows
private theorem box12077_14_gram93_left_eq : splitChild? row12077Orientation.signs box12077_14_gram93_run0 0 0 10 11 (-77312727235414) false = box12077_14_gram93_left := by decide +kernel

private def box12077_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram93_run0 0 0 10 11 (-77312727235414) true).map Grid.toRows)
private def box12077_14_gram93_right : Option (Grid 12) := box12077_14_gram93_rightRows.map Grid.ofRows
private theorem box12077_14_gram93_right_eq : splitChild? row12077Orientation.signs box12077_14_gram93_run0 0 0 10 11 (-77312727235414) true = box12077_14_gram93_right := by decide +kernel

private def box12077_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram93_left.bind (run row12077Orientation.signs 13 0x82b6b2a992b6b2a992b6a295a6b9b2a9a9b892b6a8b9b2a9a9b8))).map Grid.toRows)
private def box12077_14_gram94_run0 : Option (Grid 12) := box12077_14_gram94_run0Rows.map Grid.ofRows
private theorem box12077_14_gram94_run0_eq : (box12077_14_gram93_left.bind (run row12077Orientation.signs 13 0x82b6b2a992b6b2a992b6a295a6b9b2a9a9b892b6a8b9b2a9a9b8)) = box12077_14_gram94_run0 := by decide +kernel

private theorem box12077_14_gram94_run : box12077_14_gram93_left.bind (run row12077Orientation.signs 13 0x82b6b2a992b6b2a992b6a295a6b9b2a9a9b892b6a8b9b2a9a9b8) = box12077_14_gram94_run0 :=
  box12077_14_gram94_run0_eq

private def box12077_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram94_run0 0 0 8 10 (-145761419652847) false).map Grid.toRows)
private def box12077_14_gram94_left : Option (Grid 12) := box12077_14_gram94_leftRows.map Grid.ofRows
private theorem box12077_14_gram94_left_eq : splitChild? row12077Orientation.signs box12077_14_gram94_run0 0 0 8 10 (-145761419652847) false = box12077_14_gram94_left := by decide +kernel

private def box12077_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram94_run0 0 0 8 10 (-145761419652847) true).map Grid.toRows)
private def box12077_14_gram94_right : Option (Grid 12) := box12077_14_gram94_rightRows.map Grid.ofRows
private theorem box12077_14_gram94_right_eq : splitChild? row12077Orientation.signs box12077_14_gram94_run0 0 0 8 10 (-145761419652847) true = box12077_14_gram94_right := by decide +kernel

private def box12077_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram94_left.bind (run row12077Orientation.signs 12 0xa68565a2658282baa8b9a6b9a2b9a9b8a9b6a685a2856582))).map Grid.toRows)
private def box12077_14_gram95_run0 : Option (Grid 12) := box12077_14_gram95_run0Rows.map Grid.ofRows
private theorem box12077_14_gram95_run0_eq : (box12077_14_gram94_left.bind (run row12077Orientation.signs 12 0xa68565a2658282baa8b9a6b9a2b9a9b8a9b6a685a2856582)) = box12077_14_gram95_run0 := by decide +kernel

private theorem box12077_14_gram95_run : box12077_14_gram94_left.bind (run row12077Orientation.signs 12 0xa68565a2658282baa8b9a6b9a2b9a9b8a9b6a685a2856582) = box12077_14_gram95_run0 :=
  box12077_14_gram95_run0_eq

def box12077_14_gram95 : Tree 12 := .close 12 0xa68565a2658282baa8b9a6b9a2b9a9b8a9b6a685a2856582
private theorem box12077_14_gram95_checked : box12077_14_gram95.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram94_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram95_run (by decide +kernel)

private def box12077_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram94_right.bind (run row12077Orientation.signs 4 0xb8a6ba86a6856582))).map Grid.toRows)
private def box12077_14_gram96_run0 : Option (Grid 12) := box12077_14_gram96_run0Rows.map Grid.ofRows
private theorem box12077_14_gram96_run0_eq : (box12077_14_gram94_right.bind (run row12077Orientation.signs 4 0xb8a6ba86a6856582)) = box12077_14_gram96_run0 := by decide +kernel

private theorem box12077_14_gram96_run : box12077_14_gram94_right.bind (run row12077Orientation.signs 4 0xb8a6ba86a6856582) = box12077_14_gram96_run0 :=
  box12077_14_gram96_run0_eq

def box12077_14_gram96 : Tree 12 := .close 4 0xb8a6ba86a6856582
private theorem box12077_14_gram96_checked : box12077_14_gram96.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram94_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram96_run (by decide +kernel)

def box12077_14_gram94 : Tree 12 := .split 13 0x82b6b2a992b6b2a992b6a295a6b9b2a9a9b892b6a8b9b2a9a9b8 8 10 (-145761419652847) box12077_14_gram95 box12077_14_gram96
private theorem box12077_14_gram94_checked : box12077_14_gram94.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram94_run box12077_14_gram94_left_eq box12077_14_gram94_right_eq box12077_14_gram95_checked box12077_14_gram96_checked

private def box12077_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram93_right.bind (run row12077Orientation.signs 9 0x62baa6b9a2b9b2a9a9b8a9b6a8b6a6856582))).map Grid.toRows)
private def box12077_14_gram97_run0 : Option (Grid 12) := box12077_14_gram97_run0Rows.map Grid.ofRows
private theorem box12077_14_gram97_run0_eq : (box12077_14_gram93_right.bind (run row12077Orientation.signs 9 0x62baa6b9a2b9b2a9a9b8a9b6a8b6a6856582)) = box12077_14_gram97_run0 := by decide +kernel

private theorem box12077_14_gram97_run : box12077_14_gram93_right.bind (run row12077Orientation.signs 9 0x62baa6b9a2b9b2a9a9b8a9b6a8b6a6856582) = box12077_14_gram97_run0 :=
  box12077_14_gram97_run0_eq

def box12077_14_gram97 : Tree 12 := .close 9 0x62baa6b9a2b9b2a9a9b8a9b6a8b6a6856582
private theorem box12077_14_gram97_checked : box12077_14_gram97.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram97_run (by decide +kernel)

def box12077_14_gram93 : Tree 12 := .split 12 0xa8b9a6b982b6ba92b2a992b6b28682b682b9b2a9a9b8a285 10 11 (-77312727235414) box12077_14_gram94 box12077_14_gram97
theorem box12077_14_gram93_checked : box12077_14_gram93.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram93_run box12077_14_gram93_left_eq box12077_14_gram93_right_eq box12077_14_gram94_checked box12077_14_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
