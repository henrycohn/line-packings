module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram650_right.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_22_gram676_run0 : Option (Grid 12) := box12112_22_gram676_run0Rows.map Grid.ofRows
private theorem box12112_22_gram676_run0_eq : (box12112_22_gram650_right.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_22_gram676_run0 := by decide +kernel

private theorem box12112_22_gram676_run : box12112_22_gram650_right.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_22_gram676_run0 :=
  box12112_22_gram676_run0_eq

private def box12112_22_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram676_run0 0 0 2 8 (-139583736444562) false).map Grid.toRows)
private def box12112_22_gram676_left : Option (Grid 12) := box12112_22_gram676_leftRows.map Grid.ofRows
private theorem box12112_22_gram676_left_eq : splitChild? row12112Orientation.signs box12112_22_gram676_run0 0 0 2 8 (-139583736444562) false = box12112_22_gram676_left := by decide +kernel

private def box12112_22_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram676_run0 0 0 2 8 (-139583736444562) true).map Grid.toRows)
private def box12112_22_gram676_right : Option (Grid 12) := box12112_22_gram676_rightRows.map Grid.ofRows
private theorem box12112_22_gram676_right_eq : splitChild? row12112Orientation.signs box12112_22_gram676_run0 0 0 2 8 (-139583736444562) true = box12112_22_gram676_right := by decide +kernel

private theorem box12112_22_gram677_run : box12112_22_gram676_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram676_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram676_left

private def box12112_22_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram676_left 0 0 2 3 (64717047700981) false).map Grid.toRows)
private def box12112_22_gram677_left : Option (Grid 12) := box12112_22_gram677_leftRows.map Grid.ofRows
private theorem box12112_22_gram677_left_eq : splitChild? row12112Orientation.signs box12112_22_gram676_left 0 0 2 3 (64717047700981) false = box12112_22_gram677_left := by decide +kernel

private def box12112_22_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram676_left 0 0 2 3 (64717047700981) true).map Grid.toRows)
private def box12112_22_gram677_right : Option (Grid 12) := box12112_22_gram677_rightRows.map Grid.ofRows
private theorem box12112_22_gram677_right_eq : splitChild? row12112Orientation.signs box12112_22_gram676_left 0 0 2 3 (64717047700981) true = box12112_22_gram677_right := by decide +kernel

private def box12112_22_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram677_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b37292717285b263752172857283b1628152813251322130))).map Grid.toRows)
private def box12112_22_gram678_run0 : Option (Grid 12) := box12112_22_gram678_run0Rows.map Grid.ofRows
private theorem box12112_22_gram678_run0_eq : (box12112_22_gram677_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b37292717285b263752172857283b1628152813251322130)) = box12112_22_gram678_run0 := by decide +kernel

private theorem box12112_22_gram678_run : box12112_22_gram677_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b37292717285b263752172857283b1628152813251322130) = box12112_22_gram678_run0 :=
  box12112_22_gram678_run0_eq

private def box12112_22_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram678_run0 0 0 3 6 (53975386756422) false).map Grid.toRows)
private def box12112_22_gram678_left : Option (Grid 12) := box12112_22_gram678_leftRows.map Grid.ofRows
private theorem box12112_22_gram678_left_eq : splitChild? row12112Orientation.signs box12112_22_gram678_run0 0 0 3 6 (53975386756422) false = box12112_22_gram678_left := by decide +kernel

private def box12112_22_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram678_run0 0 0 3 6 (53975386756422) true).map Grid.toRows)
private def box12112_22_gram678_right : Option (Grid 12) := box12112_22_gram678_rightRows.map Grid.ofRows
private theorem box12112_22_gram678_right_eq : splitChild? row12112Orientation.signs box12112_22_gram678_run0 0 0 3 6 (53975386756422) true = box12112_22_gram678_right := by decide +kernel

private def box12112_22_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram678_left.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b132))).map Grid.toRows)
private def box12112_22_gram679_run0 : Option (Grid 12) := box12112_22_gram679_run0Rows.map Grid.ofRows
private theorem box12112_22_gram679_run0_eq : (box12112_22_gram678_left.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b132)) = box12112_22_gram679_run0 := by decide +kernel

private theorem box12112_22_gram679_run : box12112_22_gram678_left.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b132) = box12112_22_gram679_run0 :=
  box12112_22_gram679_run0_eq

def box12112_22_gram679 : Tree 12 := .close 21 0xb1a2a152a2b1a25151bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b132
private theorem box12112_22_gram679_checked : box12112_22_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram678_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram679_run (by decide +kernel)

private def box12112_22_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram678_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3726532))).map Grid.toRows)
private def box12112_22_gram680_run0 : Option (Grid 12) := box12112_22_gram680_run0Rows.map Grid.ofRows
private theorem box12112_22_gram680_run0_eq : (box12112_22_gram678_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3726532)) = box12112_22_gram680_run0 := by decide +kernel

private theorem box12112_22_gram680_run : box12112_22_gram678_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3726532) = box12112_22_gram680_run0 :=
  box12112_22_gram680_run0_eq

private def box12112_22_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram680_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram680_left : Option (Grid 12) := box12112_22_gram680_leftRows.map Grid.ofRows
private theorem box12112_22_gram680_left_eq : splitChild? row12112Orientation.signs box12112_22_gram680_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram680_left := by decide +kernel

private def box12112_22_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram680_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram680_right : Option (Grid 12) := box12112_22_gram680_rightRows.map Grid.ofRows
private theorem box12112_22_gram680_right_eq : splitChild? row12112Orientation.signs box12112_22_gram680_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram680_right := by decide +kernel

private def box12112_22_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram680_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram681_run0 : Option (Grid 12) := box12112_22_gram681_run0Rows.map Grid.ofRows
private theorem box12112_22_gram681_run0_eq : (box12112_22_gram680_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram681_run0 := by decide +kernel

private theorem box12112_22_gram681_run : box12112_22_gram680_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram681_run0 :=
  box12112_22_gram681_run0_eq

def box12112_22_gram681 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram681_checked : box12112_22_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram680_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram681_run (by decide +kernel)

private def box12112_22_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram680_right.bind (run row12112Orientation.signs 23 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194b563b263b372b172917271327285))).map Grid.toRows)
private def box12112_22_gram682_run0 : Option (Grid 12) := box12112_22_gram682_run0Rows.map Grid.ofRows
private theorem box12112_22_gram682_run0_eq : (box12112_22_gram680_right.bind (run row12112Orientation.signs 23 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194b563b263b372b172917271327285)) = box12112_22_gram682_run0 := by decide +kernel

private theorem box12112_22_gram682_run : box12112_22_gram680_right.bind (run row12112Orientation.signs 23 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194b563b263b372b172917271327285) = box12112_22_gram682_run0 :=
  box12112_22_gram682_run0_eq

def box12112_22_gram682 : Tree 12 := .close 23 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194b563b263b372b172917271327285
private theorem box12112_22_gram682_checked : box12112_22_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram680_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram682_run (by decide +kernel)

def box12112_22_gram680 : Tree 12 := .split 7 0xb263b372b263b372b263b3726532 2 8 (-150992513048509) box12112_22_gram681 box12112_22_gram682
private theorem box12112_22_gram680_checked : box12112_22_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram678_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram680_run box12112_22_gram680_left_eq box12112_22_gram680_right_eq box12112_22_gram681_checked box12112_22_gram682_checked

def box12112_22_gram678 : Tree 12 := .split 17 0xb263b372b263b372b263b37292717285b263752172857283b1628152813251322130 3 6 (53975386756422) box12112_22_gram679 box12112_22_gram680
private theorem box12112_22_gram678_checked : box12112_22_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram677_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram678_run box12112_22_gram678_left_eq box12112_22_gram678_right_eq box12112_22_gram679_checked box12112_22_gram680_checked

private def box12112_22_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram677_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram683_run0 : Option (Grid 12) := box12112_22_gram683_run0Rows.map Grid.ofRows
private theorem box12112_22_gram683_run0_eq : (box12112_22_gram677_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram683_run0 := by decide +kernel

private theorem box12112_22_gram683_run : box12112_22_gram677_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram683_run0 :=
  box12112_22_gram683_run0_eq

def box12112_22_gram683 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram683_checked : box12112_22_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram677_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram683_run (by decide +kernel)

def box12112_22_gram677 : Tree 12 := .split 0 0x0 2 3 (64717047700981) box12112_22_gram678 box12112_22_gram683
private theorem box12112_22_gram677_checked : box12112_22_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram676_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram677_run box12112_22_gram677_left_eq box12112_22_gram677_right_eq box12112_22_gram678_checked box12112_22_gram683_checked

private def box12112_22_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram676_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_22_gram684_run0 : Option (Grid 12) := box12112_22_gram684_run0Rows.map Grid.ofRows
private theorem box12112_22_gram684_run0_eq : (box12112_22_gram676_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_22_gram684_run0 := by decide +kernel

private theorem box12112_22_gram684_run : box12112_22_gram676_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_22_gram684_run0 :=
  box12112_22_gram684_run0_eq

private def box12112_22_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram684_run0 0 0 2 3 (64717047700981) false).map Grid.toRows)
private def box12112_22_gram684_left : Option (Grid 12) := box12112_22_gram684_leftRows.map Grid.ofRows
private theorem box12112_22_gram684_left_eq : splitChild? row12112Orientation.signs box12112_22_gram684_run0 0 0 2 3 (64717047700981) false = box12112_22_gram684_left := by decide +kernel

private def box12112_22_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram684_run0 0 0 2 3 (64717047700981) true).map Grid.toRows)
private def box12112_22_gram684_right : Option (Grid 12) := box12112_22_gram684_rightRows.map Grid.ofRows
private theorem box12112_22_gram684_right_eq : splitChild? row12112Orientation.signs box12112_22_gram684_run0 0 0 2 3 (64717047700981) true = box12112_22_gram684_right := by decide +kernel

private def box12112_22_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram684_left.bind (run row12112Orientation.signs 3 0xb16292712130))).map Grid.toRows)
private def box12112_22_gram685_run0 : Option (Grid 12) := box12112_22_gram685_run0Rows.map Grid.ofRows
private theorem box12112_22_gram685_run0_eq : (box12112_22_gram684_left.bind (run row12112Orientation.signs 3 0xb16292712130)) = box12112_22_gram685_run0 := by decide +kernel

private theorem box12112_22_gram685_run : box12112_22_gram684_left.bind (run row12112Orientation.signs 3 0xb16292712130) = box12112_22_gram685_run0 :=
  box12112_22_gram685_run0_eq

private def box12112_22_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram685_run0 0 0 3 6 (53975386756422) false).map Grid.toRows)
private def box12112_22_gram685_left : Option (Grid 12) := box12112_22_gram685_leftRows.map Grid.ofRows
private theorem box12112_22_gram685_left_eq : splitChild? row12112Orientation.signs box12112_22_gram685_run0 0 0 3 6 (53975386756422) false = box12112_22_gram685_left := by decide +kernel

private def box12112_22_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram685_run0 0 0 3 6 (53975386756422) true).map Grid.toRows)
private def box12112_22_gram685_right : Option (Grid 12) := box12112_22_gram685_rightRows.map Grid.ofRows
private theorem box12112_22_gram685_right_eq : splitChild? row12112Orientation.signs box12112_22_gram685_run0 0 0 3 6 (53975386756422) true = box12112_22_gram685_right := by decide +kernel

private def box12112_22_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram685_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b37272857563a1947683b263916265326132))).map Grid.toRows)
private def box12112_22_gram686_run0 : Option (Grid 12) := box12112_22_gram686_run0Rows.map Grid.ofRows
private theorem box12112_22_gram686_run0_eq : (box12112_22_gram685_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b37272857563a1947683b263916265326132)) = box12112_22_gram686_run0 := by decide +kernel

private theorem box12112_22_gram686_run : box12112_22_gram685_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b37272857563a1947683b263916265326132) = box12112_22_gram686_run0 :=
  box12112_22_gram686_run0_eq

private def box12112_22_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram686_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram686_left : Option (Grid 12) := box12112_22_gram686_leftRows.map Grid.ofRows
private theorem box12112_22_gram686_left_eq : splitChild? row12112Orientation.signs box12112_22_gram686_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram686_left := by decide +kernel

private def box12112_22_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram686_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram686_right : Option (Grid 12) := box12112_22_gram686_rightRows.map Grid.ofRows
private theorem box12112_22_gram686_right_eq : splitChild? row12112Orientation.signs box12112_22_gram686_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram686_right := by decide +kernel

private def box12112_22_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram686_left.bind (run row12112Orientation.signs 12 0xb263b372b263b3727285b263b372753272857283b263b372))).map Grid.toRows)
private def box12112_22_gram687_run0 : Option (Grid 12) := box12112_22_gram687_run0Rows.map Grid.ofRows
private theorem box12112_22_gram687_run0_eq : (box12112_22_gram686_left.bind (run row12112Orientation.signs 12 0xb263b372b263b3727285b263b372753272857283b263b372)) = box12112_22_gram687_run0 := by decide +kernel

private theorem box12112_22_gram687_run : box12112_22_gram686_left.bind (run row12112Orientation.signs 12 0xb263b372b263b3727285b263b372753272857283b263b372) = box12112_22_gram687_run0 :=
  box12112_22_gram687_run0_eq

private def box12112_22_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram687_run0 0 0 2 3 (58180201485000) false).map Grid.toRows)
private def box12112_22_gram687_left : Option (Grid 12) := box12112_22_gram687_leftRows.map Grid.ofRows
private theorem box12112_22_gram687_left_eq : splitChild? row12112Orientation.signs box12112_22_gram687_run0 0 0 2 3 (58180201485000) false = box12112_22_gram687_left := by decide +kernel

private def box12112_22_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram687_run0 0 0 2 3 (58180201485000) true).map Grid.toRows)
private def box12112_22_gram687_right : Option (Grid 12) := box12112_22_gram687_rightRows.map Grid.ofRows
private theorem box12112_22_gram687_right_eq : splitChild? row12112Orientation.signs box12112_22_gram687_run0 0 0 2 3 (58180201485000) true = box12112_22_gram687_right := by decide +kernel

private def box12112_22_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram687_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563916265327132613251322130))).map Grid.toRows)
private def box12112_22_gram688_run0 : Option (Grid 12) := box12112_22_gram688_run0Rows.map Grid.ofRows
private theorem box12112_22_gram688_run0_eq : (box12112_22_gram687_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563916265327132613251322130)) = box12112_22_gram688_run0 := by decide +kernel

private theorem box12112_22_gram688_run : box12112_22_gram687_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563916265327132613251322130) = box12112_22_gram688_run0 :=
  box12112_22_gram688_run0_eq

def box12112_22_gram688 : Tree 12 := .close 11 0x21b7b1a5a1947283b563916265327132613251322130
private theorem box12112_22_gram688_checked : box12112_22_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram687_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram688_run (by decide +kernel)

private def box12112_22_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram687_right.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b37293626532b132813251322130))).map Grid.toRows)
private def box12112_22_gram689_run0 : Option (Grid 12) := box12112_22_gram689_run0Rows.map Grid.ofRows
private theorem box12112_22_gram689_run0_eq : (box12112_22_gram687_right.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b37293626532b132813251322130)) = box12112_22_gram689_run0 := by decide +kernel

private theorem box12112_22_gram689_run : box12112_22_gram687_right.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b37293626532b132813251322130) = box12112_22_gram689_run0 :=
  box12112_22_gram689_run0_eq

def box12112_22_gram689 : Tree 12 := .close 12 0x51bab1a5a1949183b563b37293626532b132813251322130
private theorem box12112_22_gram689_checked : box12112_22_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram687_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram689_run (by decide +kernel)

def box12112_22_gram687 : Tree 12 := .split 12 0xb263b372b263b3727285b263b372753272857283b263b372 2 3 (58180201485000) box12112_22_gram688 box12112_22_gram689
private theorem box12112_22_gram687_checked : box12112_22_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram686_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram687_run box12112_22_gram687_left_eq box12112_22_gram687_right_eq box12112_22_gram688_checked box12112_22_gram689_checked

private def box12112_22_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram686_right.bind (run row12112Orientation.signs 27 0x825151baa1b5b1a5b563b372a1526532b13281325132a2b85386a8b5b873b863b563b2638163b372863265327283b2635382b3728652))).map Grid.toRows)
private def box12112_22_gram690_run0 : Option (Grid 12) := box12112_22_gram690_run0Rows.map Grid.ofRows
private theorem box12112_22_gram690_run0_eq : (box12112_22_gram686_right.bind (run row12112Orientation.signs 27 0x825151baa1b5b1a5b563b372a1526532b13281325132a2b85386a8b5b873b863b563b2638163b372863265327283b2635382b3728652)) = box12112_22_gram690_run0 := by decide +kernel

private theorem box12112_22_gram690_run : box12112_22_gram686_right.bind (run row12112Orientation.signs 27 0x825151baa1b5b1a5b563b372a1526532b13281325132a2b85386a8b5b873b863b563b2638163b372863265327283b2635382b3728652) = box12112_22_gram690_run0 :=
  box12112_22_gram690_run0_eq

def box12112_22_gram690 : Tree 12 := .close 27 0x825151baa1b5b1a5b563b372a1526532b13281325132a2b85386a8b5b873b863b563b2638163b372863265327283b2635382b3728652
private theorem box12112_22_gram690_checked : box12112_22_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram686_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram690_run (by decide +kernel)

def box12112_22_gram686 : Tree 12 := .split 14 0xb263b372b263b372b263b37272857563a1947683b263916265326132 2 8 (-128174959840616) box12112_22_gram687 box12112_22_gram690
private theorem box12112_22_gram686_checked : box12112_22_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram685_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram686_run box12112_22_gram686_left_eq box12112_22_gram686_right_eq box12112_22_gram687_checked box12112_22_gram690_checked

private def box12112_22_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram685_right.bind (run row12112Orientation.signs 9 0x72857563b2637263a1947683916265326132))).map Grid.toRows)
private def box12112_22_gram691_run0 : Option (Grid 12) := box12112_22_gram691_run0Rows.map Grid.ofRows
private theorem box12112_22_gram691_run0_eq : (box12112_22_gram685_right.bind (run row12112Orientation.signs 9 0x72857563b2637263a1947683916265326132)) = box12112_22_gram691_run0 := by decide +kernel

private theorem box12112_22_gram691_run : box12112_22_gram685_right.bind (run row12112Orientation.signs 9 0x72857563b2637263a1947683916265326132) = box12112_22_gram691_run0 :=
  box12112_22_gram691_run0_eq

private def box12112_22_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram691_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram691_left : Option (Grid 12) := box12112_22_gram691_leftRows.map Grid.ofRows
private theorem box12112_22_gram691_left_eq : splitChild? row12112Orientation.signs box12112_22_gram691_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram691_left := by decide +kernel

private def box12112_22_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram691_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram691_right : Option (Grid 12) := box12112_22_gram691_rightRows.map Grid.ofRows
private theorem box12112_22_gram691_right_eq : splitChild? row12112Orientation.signs box12112_22_gram691_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram691_right := by decide +kernel

private def box12112_22_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram691_left.bind (run row12112Orientation.signs 7 0xb372b263b372b263b37272857283))).map Grid.toRows)
private def box12112_22_gram692_run0 : Option (Grid 12) := box12112_22_gram692_run0Rows.map Grid.ofRows
private theorem box12112_22_gram692_run0_eq : (box12112_22_gram691_left.bind (run row12112Orientation.signs 7 0xb372b263b372b263b37272857283)) = box12112_22_gram692_run0 := by decide +kernel

private theorem box12112_22_gram692_run : box12112_22_gram691_left.bind (run row12112Orientation.signs 7 0xb372b263b372b263b37272857283) = box12112_22_gram692_run0 :=
  box12112_22_gram692_run0_eq

private def box12112_22_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram692_run0 0 0 2 3 (58180201485000) false).map Grid.toRows)
private def box12112_22_gram692_left : Option (Grid 12) := box12112_22_gram692_leftRows.map Grid.ofRows
private theorem box12112_22_gram692_left_eq : splitChild? row12112Orientation.signs box12112_22_gram692_run0 0 0 2 3 (58180201485000) false = box12112_22_gram692_left := by decide +kernel

private def box12112_22_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram692_run0 0 0 2 3 (58180201485000) true).map Grid.toRows)
private def box12112_22_gram692_right : Option (Grid 12) := box12112_22_gram692_rightRows.map Grid.ofRows
private theorem box12112_22_gram692_right_eq : splitChild? row12112Orientation.signs box12112_22_gram692_run0 0 0 2 3 (58180201485000) true = box12112_22_gram692_right := by decide +kernel

private def box12112_22_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram692_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130))).map Grid.toRows)
private def box12112_22_gram693_run0 : Option (Grid 12) := box12112_22_gram693_run0Rows.map Grid.ofRows
private theorem box12112_22_gram693_run0_eq : (box12112_22_gram692_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130)) = box12112_22_gram693_run0 := by decide +kernel

private theorem box12112_22_gram693_run : box12112_22_gram692_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130) = box12112_22_gram693_run0 :=
  box12112_22_gram693_run0_eq

def box12112_22_gram693 : Tree 12 := .close 9 0xb1a5a194b56391626532b132613251322130
private theorem box12112_22_gram693_checked : box12112_22_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram692_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram693_run (by decide +kernel)

private def box12112_22_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram692_right.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130))).map Grid.toRows)
private def box12112_22_gram694_run0 : Option (Grid 12) := box12112_22_gram694_run0Rows.map Grid.ofRows
private theorem box12112_22_gram694_run0_eq : (box12112_22_gram692_right.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130)) = box12112_22_gram694_run0 := by decide +kernel

private theorem box12112_22_gram694_run : box12112_22_gram692_right.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130) = box12112_22_gram694_run0 :=
  box12112_22_gram694_run0_eq

def box12112_22_gram694 : Tree 12 := .close 10 0x51bab1a5a194b56391626532b132613251322130
private theorem box12112_22_gram694_checked : box12112_22_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram692_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram694_run (by decide +kernel)

def box12112_22_gram692 : Tree 12 := .split 7 0xb372b263b372b263b37272857283 2 3 (58180201485000) box12112_22_gram693 box12112_22_gram694
private theorem box12112_22_gram692_checked : box12112_22_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram691_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram692_run box12112_22_gram692_left_eq box12112_22_gram692_right_eq box12112_22_gram693_checked box12112_22_gram694_checked

private def box12112_22_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram691_right.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b3726532713251327283b2635382b372))).map Grid.toRows)
private def box12112_22_gram695_run0 : Option (Grid 12) := box12112_22_gram695_run0Rows.map Grid.ofRows
private theorem box12112_22_gram695_run0_eq : (box12112_22_gram691_right.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b3726532713251327283b2635382b372)) = box12112_22_gram695_run0 := by decide +kernel

private theorem box12112_22_gram695_run : box12112_22_gram691_right.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b3726532713251327283b2635382b372) = box12112_22_gram695_run0 :=
  box12112_22_gram695_run0_eq

def box12112_22_gram695 : Tree 12 := .close 12 0x21b7b1a5b563b263b3726532713251327283b2635382b372
private theorem box12112_22_gram695_checked : box12112_22_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram691_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram695_run (by decide +kernel)

def box12112_22_gram691 : Tree 12 := .split 9 0x72857563b2637263a1947683916265326132 2 8 (-128174959840616) box12112_22_gram692 box12112_22_gram695
private theorem box12112_22_gram691_checked : box12112_22_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram685_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram691_run box12112_22_gram691_left_eq box12112_22_gram691_right_eq box12112_22_gram692_checked box12112_22_gram695_checked

def box12112_22_gram685 : Tree 12 := .split 3 0xb16292712130 3 6 (53975386756422) box12112_22_gram686 box12112_22_gram691
private theorem box12112_22_gram685_checked : box12112_22_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram684_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram685_run box12112_22_gram685_left_eq box12112_22_gram685_right_eq box12112_22_gram686_checked box12112_22_gram691_checked

private def box12112_22_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram684_right.bind (run row12112Orientation.signs 12 0x7285752172857521728371834253b1628152813251322130))).map Grid.toRows)
private def box12112_22_gram696_run0 : Option (Grid 12) := box12112_22_gram696_run0Rows.map Grid.ofRows
private theorem box12112_22_gram696_run0_eq : (box12112_22_gram684_right.bind (run row12112Orientation.signs 12 0x7285752172857521728371834253b1628152813251322130)) = box12112_22_gram696_run0 := by decide +kernel

private theorem box12112_22_gram696_run : box12112_22_gram684_right.bind (run row12112Orientation.signs 12 0x7285752172857521728371834253b1628152813251322130) = box12112_22_gram696_run0 :=
  box12112_22_gram696_run0_eq

private def box12112_22_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram696_run0 0 0 3 6 (53975386756422) false).map Grid.toRows)
private def box12112_22_gram696_left : Option (Grid 12) := box12112_22_gram696_leftRows.map Grid.ofRows
private theorem box12112_22_gram696_left_eq : splitChild? row12112Orientation.signs box12112_22_gram696_run0 0 0 3 6 (53975386756422) false = box12112_22_gram696_left := by decide +kernel

private def box12112_22_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram696_run0 0 0 3 6 (53975386756422) true).map Grid.toRows)
private def box12112_22_gram696_right : Option (Grid 12) := box12112_22_gram696_rightRows.map Grid.ofRows
private theorem box12112_22_gram696_right_eq : splitChild? row12112Orientation.signs box12112_22_gram696_run0 0 0 3 6 (53975386756422) true = box12112_22_gram696_right := by decide +kernel

private def box12112_22_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram696_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b3724210b263b3724031b263b37243919183b263b372936292719183b263b37293629271b263653261326032))).map Grid.toRows)
private def box12112_22_gram697_run0 : Option (Grid 12) := box12112_22_gram697_run0Rows.map Grid.ofRows
private theorem box12112_22_gram697_run0_eq : (box12112_22_gram696_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b3724210b263b3724031b263b37243919183b263b372936292719183b263b37293629271b263653261326032)) = box12112_22_gram697_run0 := by decide +kernel

private theorem box12112_22_gram697_run : box12112_22_gram696_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b3724210b263b3724031b263b37243919183b263b372936292719183b263b37293629271b263653261326032) = box12112_22_gram697_run0 :=
  box12112_22_gram697_run0_eq

private def box12112_22_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram697_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram697_left : Option (Grid 12) := box12112_22_gram697_leftRows.map Grid.ofRows
private theorem box12112_22_gram697_left_eq : splitChild? row12112Orientation.signs box12112_22_gram697_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram697_left := by decide +kernel

private def box12112_22_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram697_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram697_right : Option (Grid 12) := box12112_22_gram697_rightRows.map Grid.ofRows
private theorem box12112_22_gram697_right_eq : splitChild? row12112Orientation.signs box12112_22_gram697_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram697_right := by decide +kernel

private def box12112_22_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram697_left.bind (run row12112Orientation.signs 32 0x321021b4b1a442b34263645343b2a142b43242b142514321421054ba4296b263b372b172b4326451403143216430421054bab563b263b372b432403143217285b263b372439175217285a194728391837183b263b37281528132))).map Grid.toRows)
private def box12112_22_gram698_run0 : Option (Grid 12) := box12112_22_gram698_run0Rows.map Grid.ofRows
private theorem box12112_22_gram698_run0_eq : (box12112_22_gram697_left.bind (run row12112Orientation.signs 32 0x321021b4b1a442b34263645343b2a142b43242b142514321421054ba4296b263b372b172b4326451403143216430421054bab563b263b372b432403143217285b263b372439175217285a194728391837183b263b37281528132)) = box12112_22_gram698_run0 := by decide +kernel

private def box12112_22_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram698_run0.bind (run row12112Orientation.signs 13 0x321021b4b1a442b34263645343b2a142b43242b1425143214210))).map Grid.toRows)
private def box12112_22_gram698_run32 : Option (Grid 12) := box12112_22_gram698_run32Rows.map Grid.ofRows
private theorem box12112_22_gram698_run32_eq : (box12112_22_gram698_run0.bind (run row12112Orientation.signs 13 0x321021b4b1a442b34263645343b2a142b43242b1425143214210)) = box12112_22_gram698_run32 := by decide +kernel

private theorem box12112_22_gram698_run : box12112_22_gram697_left.bind (run row12112Orientation.signs 45 0x321021b4b1a442b34263645343b2a142b43242b142514321421054ba4296b263b372b172b4326451403143216430421054bab563b263b372b432403143217285b263b372439175217285a194728391837183b263b37281528132) = box12112_22_gram698_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x321021b4b1a442b34263645343b2a142b43242b142514321421054ba4296b263b372b172b4326451403143216430421054bab563b263b372b432403143217285b263b372439175217285a194728391837183b263b37281528132 box12112_22_gram698_run0_eq (box12112_22_gram698_run32_eq)

def box12112_22_gram698 : Tree 12 := .close 45 0x321021b4b1a442b34263645343b2a142b43242b142514321421054ba4296b263b372b172b4326451403143216430421054bab563b263b372b432403143217285b263b372439175217285a194728391837183b263b37281528132
private theorem box12112_22_gram698_checked : box12112_22_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram697_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram698_run (by decide +kernel)

private def box12112_22_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram697_right.bind (run row12112Orientation.signs 3 0xb263b3727285))).map Grid.toRows)
private def box12112_22_gram699_run0 : Option (Grid 12) := box12112_22_gram699_run0Rows.map Grid.ofRows
private theorem box12112_22_gram699_run0_eq : (box12112_22_gram697_right.bind (run row12112Orientation.signs 3 0xb263b3727285)) = box12112_22_gram699_run0 := by decide +kernel

private theorem box12112_22_gram699_run : box12112_22_gram697_right.bind (run row12112Orientation.signs 3 0xb263b3727285) = box12112_22_gram699_run0 :=
  box12112_22_gram699_run0_eq

private def box12112_22_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram699_run0 0 0 2 3 (71253893916962) false).map Grid.toRows)
private def box12112_22_gram699_left : Option (Grid 12) := box12112_22_gram699_leftRows.map Grid.ofRows
private theorem box12112_22_gram699_left_eq : splitChild? row12112Orientation.signs box12112_22_gram699_run0 0 0 2 3 (71253893916962) false = box12112_22_gram699_left := by decide +kernel

private def box12112_22_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram699_run0 0 0 2 3 (71253893916962) true).map Grid.toRows)
private def box12112_22_gram699_right : Option (Grid 12) := box12112_22_gram699_rightRows.map Grid.ofRows
private theorem box12112_22_gram699_right_eq : splitChild? row12112Orientation.signs box12112_22_gram699_run0 0 0 2 3 (71253893916962) true = box12112_22_gram699_right := by decide +kernel

private def box12112_22_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram699_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b563b372b17293626532713251329271728353828132))).map Grid.toRows)
private def box12112_22_gram700_run0 : Option (Grid 12) := box12112_22_gram700_run0Rows.map Grid.ofRows
private theorem box12112_22_gram700_run0_eq : (box12112_22_gram699_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b563b372b17293626532713251329271728353828132)) = box12112_22_gram700_run0 := by decide +kernel

private theorem box12112_22_gram700_run : box12112_22_gram699_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b563b372b17293626532713251329271728353828132) = box12112_22_gram700_run0 :=
  box12112_22_gram700_run0_eq

def box12112_22_gram700 : Tree 12 := .close 14 0xb1a5a1949183b563b372b17293626532713251329271728353828132
private theorem box12112_22_gram700_checked : box12112_22_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram699_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram700_run (by decide +kernel)

private def box12112_22_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram699_right.bind (run row12112Orientation.signs 30 0x6194643242b14251432154bab1a5b5634253b372b172b432439154614210a194728391837183b2634253b37293628152653281326132513292712130))).map Grid.toRows)
private def box12112_22_gram701_run0 : Option (Grid 12) := box12112_22_gram701_run0Rows.map Grid.ofRows
private theorem box12112_22_gram701_run0_eq : (box12112_22_gram699_right.bind (run row12112Orientation.signs 30 0x6194643242b14251432154bab1a5b5634253b372b172b432439154614210a194728391837183b2634253b37293628152653281326132513292712130)) = box12112_22_gram701_run0 := by decide +kernel

private theorem box12112_22_gram701_run : box12112_22_gram699_right.bind (run row12112Orientation.signs 30 0x6194643242b14251432154bab1a5b5634253b372b172b432439154614210a194728391837183b2634253b37293628152653281326132513292712130) = box12112_22_gram701_run0 :=
  box12112_22_gram701_run0_eq

def box12112_22_gram701 : Tree 12 := .close 30 0x6194643242b14251432154bab1a5b5634253b372b172b432439154614210a194728391837183b2634253b37293628152653281326132513292712130
private theorem box12112_22_gram701_checked : box12112_22_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram699_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram701_run (by decide +kernel)

def box12112_22_gram699 : Tree 12 := .split 3 0xb263b3727285 2 3 (71253893916962) box12112_22_gram700 box12112_22_gram701
private theorem box12112_22_gram699_checked : box12112_22_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram697_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram699_run box12112_22_gram699_left_eq box12112_22_gram699_right_eq box12112_22_gram700_checked box12112_22_gram701_checked

def box12112_22_gram697 : Tree 12 := .split 27 0xb263b372b263b372b263b3724210b263b3724031b263b37243919183b263b372936292719183b263b37293629271b263653261326032 2 8 (-128174959840616) box12112_22_gram698 box12112_22_gram699
private theorem box12112_22_gram697_checked : box12112_22_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram696_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram697_run box12112_22_gram697_left_eq box12112_22_gram697_right_eq box12112_22_gram698_checked box12112_22_gram699_checked

private def box12112_22_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram696_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629271b263653261326032))).map Grid.toRows)
private def box12112_22_gram702_run0 : Option (Grid 12) := box12112_22_gram702_run0Rows.map Grid.ofRows
private theorem box12112_22_gram702_run0_eq : (box12112_22_gram696_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629271b263653261326032)) = box12112_22_gram702_run0 := by decide +kernel

private theorem box12112_22_gram702_run : box12112_22_gram696_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629271b263653261326032) = box12112_22_gram702_run0 :=
  box12112_22_gram702_run0_eq

private def box12112_22_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram702_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram702_left : Option (Grid 12) := box12112_22_gram702_leftRows.map Grid.ofRows
private theorem box12112_22_gram702_left_eq : splitChild? row12112Orientation.signs box12112_22_gram702_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram702_left := by decide +kernel

private def box12112_22_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram702_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram702_right : Option (Grid 12) := box12112_22_gram702_rightRows.map Grid.ofRows
private theorem box12112_22_gram702_right_eq : splitChild? row12112Orientation.signs box12112_22_gram702_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram702_right := by decide +kernel

private def box12112_22_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram702_left.bind (run row12112Orientation.signs 32 0xb1a4a152b432a2b143214296b1a4a152b432a2b164516430421054bab1a5a1949183b563b263b372b172b432439140314210b263b372936243919271403172859183b263b37293624391927175217285728391837183b263b37281528132))).map Grid.toRows)
private def box12112_22_gram703_run0 : Option (Grid 12) := box12112_22_gram703_run0Rows.map Grid.ofRows
private theorem box12112_22_gram703_run0_eq : (box12112_22_gram702_left.bind (run row12112Orientation.signs 32 0xb1a4a152b432a2b143214296b1a4a152b432a2b164516430421054bab1a5a1949183b563b263b372b172b432439140314210b263b372936243919271403172859183b263b37293624391927175217285728391837183b263b37281528132)) = box12112_22_gram703_run0 := by decide +kernel

private def box12112_22_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram703_run0.bind (run row12112Orientation.signs 15 0xb1a4a152b432a2b143214296b1a4a152b432a2b164516430421054bab1a5))).map Grid.toRows)
private def box12112_22_gram703_run32 : Option (Grid 12) := box12112_22_gram703_run32Rows.map Grid.ofRows
private theorem box12112_22_gram703_run32_eq : (box12112_22_gram703_run0.bind (run row12112Orientation.signs 15 0xb1a4a152b432a2b143214296b1a4a152b432a2b164516430421054bab1a5)) = box12112_22_gram703_run32 := by decide +kernel

private theorem box12112_22_gram703_run : box12112_22_gram702_left.bind (run row12112Orientation.signs 47 0xb1a4a152b432a2b143214296b1a4a152b432a2b164516430421054bab1a5a1949183b563b263b372b172b432439140314210b263b372936243919271403172859183b263b37293624391927175217285728391837183b263b37281528132) = box12112_22_gram703_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a4a152b432a2b143214296b1a4a152b432a2b164516430421054bab1a5a1949183b563b263b372b172b432439140314210b263b372936243919271403172859183b263b37293624391927175217285728391837183b263b37281528132 box12112_22_gram703_run0_eq (box12112_22_gram703_run32_eq)

def box12112_22_gram703 : Tree 12 := .close 47 0xb1a4a152b432a2b143214296b1a4a152b432a2b164516430421054bab1a5a1949183b563b263b372b172b432439140314210b263b372936243919271403172859183b263b37293624391927175217285728391837183b263b37281528132
private theorem box12112_22_gram703_checked : box12112_22_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram702_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram703_run (by decide +kernel)

private def box12112_22_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram702_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b372752172857183b263b37281528132))).map Grid.toRows)
private def box12112_22_gram704_run0 : Option (Grid 12) := box12112_22_gram704_run0Rows.map Grid.ofRows
private theorem box12112_22_gram704_run0_eq : (box12112_22_gram702_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b372752172857183b263b37281528132)) = box12112_22_gram704_run0 := by decide +kernel

private theorem box12112_22_gram704_run : box12112_22_gram702_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b372752172857183b263b37281528132) = box12112_22_gram704_run0 :=
  box12112_22_gram704_run0_eq

private def box12112_22_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram704_run0 0 0 2 3 (71253893916962) false).map Grid.toRows)
private def box12112_22_gram704_left : Option (Grid 12) := box12112_22_gram704_leftRows.map Grid.ofRows
private theorem box12112_22_gram704_left_eq : splitChild? row12112Orientation.signs box12112_22_gram704_run0 0 0 2 3 (71253893916962) false = box12112_22_gram704_left := by decide +kernel

private def box12112_22_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram704_run0 0 0 2 3 (71253893916962) true).map Grid.toRows)
private def box12112_22_gram704_right : Option (Grid 12) := box12112_22_gram704_rightRows.map Grid.ofRows
private theorem box12112_22_gram704_right_eq : splitChild? row12112Orientation.signs box12112_22_gram704_run0 0 0 2 3 (71253893916962) true = box12112_22_gram704_right := by decide +kernel

private def box12112_22_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram704_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a194b563b263b37291626532b132613251322130))).map Grid.toRows)
private def box12112_22_gram705_run0 : Option (Grid 12) := box12112_22_gram705_run0Rows.map Grid.ofRows
private theorem box12112_22_gram705_run0_eq : (box12112_22_gram704_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a194b563b263b37291626532b132613251322130)) = box12112_22_gram705_run0 := by decide +kernel

private theorem box12112_22_gram705_run : box12112_22_gram704_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a194b563b263b37291626532b132613251322130) = box12112_22_gram705_run0 :=
  box12112_22_gram705_run0_eq

def box12112_22_gram705 : Tree 12 := .close 16 0xb1a2a152a2b1a25151bab1a5a194b563b263b37291626532b132613251322130
private theorem box12112_22_gram705_checked : box12112_22_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram704_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram705_run (by decide +kernel)

private def box12112_22_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram704_right.bind (run row12112Orientation.signs 32 0xb142b43242b14351425154ba51bab1a4a194b563a982b372b172a152b432a2b1439192715461a2514210b1a57285a19472837183b563b2634253b3729362916281526532b132813261325132927175212130))).map Grid.toRows)
private def box12112_22_gram706_run0 : Option (Grid 12) := box12112_22_gram706_run0Rows.map Grid.ofRows
private theorem box12112_22_gram706_run0_eq : (box12112_22_gram704_right.bind (run row12112Orientation.signs 32 0xb142b43242b14351425154ba51bab1a4a194b563a982b372b172a152b432a2b1439192715461a2514210b1a57285a19472837183b563b2634253b3729362916281526532b132813261325132927175212130)) = box12112_22_gram706_run0 := by decide +kernel

private def box12112_22_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram706_run0.bind (run row12112Orientation.signs 9 0xb142b43242b14351425154ba51bab1a4a194))).map Grid.toRows)
private def box12112_22_gram706_run32 : Option (Grid 12) := box12112_22_gram706_run32Rows.map Grid.ofRows
private theorem box12112_22_gram706_run32_eq : (box12112_22_gram706_run0.bind (run row12112Orientation.signs 9 0xb142b43242b14351425154ba51bab1a4a194)) = box12112_22_gram706_run32 := by decide +kernel

private theorem box12112_22_gram706_run : box12112_22_gram704_right.bind (run row12112Orientation.signs 41 0xb142b43242b14351425154ba51bab1a4a194b563a982b372b172a152b432a2b1439192715461a2514210b1a57285a19472837183b563b2634253b3729362916281526532b132813261325132927175212130) = box12112_22_gram706_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb142b43242b14351425154ba51bab1a4a194b563a982b372b172a152b432a2b1439192715461a2514210b1a57285a19472837183b563b2634253b3729362916281526532b132813261325132927175212130 box12112_22_gram706_run0_eq (box12112_22_gram706_run32_eq)

def box12112_22_gram706 : Tree 12 := .close 41 0xb142b43242b14351425154ba51bab1a4a194b563a982b372b172a152b432a2b1439192715461a2514210b1a57285a19472837183b563b2634253b3729362916281526532b132813261325132927175212130
private theorem box12112_22_gram706_checked : box12112_22_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram704_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram706_run (by decide +kernel)

def box12112_22_gram704 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b3727285b263b372752172857183b263b37281528132 2 3 (71253893916962) box12112_22_gram705 box12112_22_gram706
private theorem box12112_22_gram704_checked : box12112_22_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram702_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram704_run box12112_22_gram704_left_eq box12112_22_gram704_right_eq box12112_22_gram705_checked box12112_22_gram706_checked

def box12112_22_gram702 : Tree 12 := .split 12 0xb263b372b263b372b263b37293629271b263653261326032 2 8 (-128174959840616) box12112_22_gram703 box12112_22_gram704
private theorem box12112_22_gram702_checked : box12112_22_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram696_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram702_run box12112_22_gram702_left_eq box12112_22_gram702_right_eq box12112_22_gram703_checked box12112_22_gram704_checked

def box12112_22_gram696 : Tree 12 := .split 12 0x7285752172857521728371834253b1628152813251322130 3 6 (53975386756422) box12112_22_gram697 box12112_22_gram702
private theorem box12112_22_gram696_checked : box12112_22_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram684_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram696_run box12112_22_gram696_left_eq box12112_22_gram696_right_eq box12112_22_gram697_checked box12112_22_gram702_checked

def box12112_22_gram684 : Tree 12 := .split 2 0x91727285 2 3 (64717047700981) box12112_22_gram685 box12112_22_gram696
private theorem box12112_22_gram684_checked : box12112_22_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram676_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram684_run box12112_22_gram684_left_eq box12112_22_gram684_right_eq box12112_22_gram685_checked box12112_22_gram696_checked

def box12112_22_gram676 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-139583736444562) box12112_22_gram677 box12112_22_gram684
theorem box12112_22_gram676_checked : box12112_22_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram650_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram676_run box12112_22_gram676_left_eq box12112_22_gram676_right_eq box12112_22_gram677_checked box12112_22_gram684_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
