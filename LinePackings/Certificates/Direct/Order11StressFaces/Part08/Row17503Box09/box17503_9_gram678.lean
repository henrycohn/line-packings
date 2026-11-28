module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram678_run : box17503_9_gram677_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram677_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram677_left

private def box17503_9_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram677_left 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram678_left : Option (Grid 11) := box17503_9_gram678_leftRows.map Grid.ofRows
private theorem box17503_9_gram678_left_eq : splitChild? row17503Orientation.signs box17503_9_gram677_left 0 0 8 10 (-123071375937893) false = box17503_9_gram678_left := by decide +kernel

private def box17503_9_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram677_left 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram678_right : Option (Grid 11) := box17503_9_gram678_rightRows.map Grid.ofRows
private theorem box17503_9_gram678_right_eq : splitChild? row17503Orientation.signs box17503_9_gram677_left 0 0 8 10 (-123071375937893) true = box17503_9_gram678_right := by decide +kernel

private def box17503_9_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram678_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1))).map Grid.toRows)
private def box17503_9_gram679_run0 : Option (Grid 11) := box17503_9_gram679_run0Rows.map Grid.ofRows
private theorem box17503_9_gram679_run0_eq : (box17503_9_gram678_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1)) = box17503_9_gram679_run0 := by decide +kernel

private theorem box17503_9_gram679_run : box17503_9_gram678_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1) = box17503_9_gram679_run0 :=
  box17503_9_gram679_run0_eq

private def box17503_9_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram679_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram679_left : Option (Grid 11) := box17503_9_gram679_leftRows.map Grid.ofRows
private theorem box17503_9_gram679_left_eq : splitChild? row17503Orientation.signs box17503_9_gram679_run0 0 0 1 8 (125347651575098) false = box17503_9_gram679_left := by decide +kernel

private def box17503_9_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram679_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram679_right : Option (Grid 11) := box17503_9_gram679_rightRows.map Grid.ofRows
private theorem box17503_9_gram679_right_eq : splitChild? row17503Orientation.signs box17503_9_gram679_run0 0 0 1 8 (125347651575098) true = box17503_9_gram679_right := by decide +kernel

private def box17503_9_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram679_left.bind (run row17503Orientation.signs 3 0xa04140818031))).map Grid.toRows)
private def box17503_9_gram680_run0 : Option (Grid 11) := box17503_9_gram680_run0Rows.map Grid.ofRows
private theorem box17503_9_gram680_run0_eq : (box17503_9_gram679_left.bind (run row17503Orientation.signs 3 0xa04140818031)) = box17503_9_gram680_run0 := by decide +kernel

private theorem box17503_9_gram680_run : box17503_9_gram679_left.bind (run row17503Orientation.signs 3 0xa04140818031) = box17503_9_gram680_run0 :=
  box17503_9_gram680_run0_eq

private def box17503_9_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram680_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram680_left : Option (Grid 11) := box17503_9_gram680_leftRows.map Grid.ofRows
private theorem box17503_9_gram680_left_eq : splitChild? row17503Orientation.signs box17503_9_gram680_run0 0 0 1 10 (110497207829156) false = box17503_9_gram680_left := by decide +kernel

private def box17503_9_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram680_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram680_right : Option (Grid 11) := box17503_9_gram680_rightRows.map Grid.ofRows
private theorem box17503_9_gram680_right_eq : splitChild? row17503Orientation.signs box17503_9_gram680_run0 0 0 1 10 (110497207829156) true = box17503_9_gram680_right := by decide +kernel

private def box17503_9_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram680_left.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_9_gram681_run0 : Option (Grid 11) := box17503_9_gram681_run0Rows.map Grid.ofRows
private theorem box17503_9_gram681_run0_eq : (box17503_9_gram680_left.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_9_gram681_run0 := by decide +kernel

private theorem box17503_9_gram681_run : box17503_9_gram680_left.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_9_gram681_run0 :=
  box17503_9_gram681_run0_eq

private def box17503_9_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram681_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram681_left : Option (Grid 11) := box17503_9_gram681_leftRows.map Grid.ofRows
private theorem box17503_9_gram681_left_eq : splitChild? row17503Orientation.signs box17503_9_gram681_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram681_left := by decide +kernel

private def box17503_9_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram681_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram681_right : Option (Grid 11) := box17503_9_gram681_rightRows.map Grid.ofRows
private theorem box17503_9_gram681_right_eq : splitChild? row17503Orientation.signs box17503_9_gram681_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram681_right := by decide +kernel

private def box17503_9_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram681_left.bind (run row17503Orientation.signs 8 0x97a1a9809184904184a075a851a882a5a28587a1a081))).map Grid.toRows)
private def box17503_9_gram682_run0 : Option (Grid 11) := box17503_9_gram682_run0Rows.map Grid.ofRows
private theorem box17503_9_gram682_run0_eq : (box17503_9_gram681_left.bind (run row17503Orientation.signs 8 0x97a1a9809184904184a075a851a882a5a28587a1a081)) = box17503_9_gram682_run0 := by decide +kernel

private def box17503_9_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram682_run0.bind (run row17503Orientation.signs 3 0x97a1a9809184))).map Grid.toRows)
private def box17503_9_gram682_run8 : Option (Grid 11) := box17503_9_gram682_run8Rows.map Grid.ofRows
private theorem box17503_9_gram682_run8_eq : (box17503_9_gram682_run0.bind (run row17503Orientation.signs 3 0x97a1a9809184)) = box17503_9_gram682_run8 := by decide +kernel

private theorem box17503_9_gram682_run : box17503_9_gram681_left.bind (run row17503Orientation.signs 11 0x97a1a9809184904184a075a851a882a5a28587a1a081) = box17503_9_gram682_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x97a1a9809184904184a075a851a882a5a28587a1a081 box17503_9_gram682_run0_eq (box17503_9_gram682_run8_eq)

private def box17503_9_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram682_run8 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram682_left : Option (Grid 11) := box17503_9_gram682_leftRows.map Grid.ofRows
private theorem box17503_9_gram682_left_eq : splitChild? row17503Orientation.signs box17503_9_gram682_run8 0 0 1 8 (113152862739230) false = box17503_9_gram682_left := by decide +kernel

private def box17503_9_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram682_run8 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram682_right : Option (Grid 11) := box17503_9_gram682_rightRows.map Grid.ofRows
private theorem box17503_9_gram682_right_eq : splitChild? row17503Orientation.signs box17503_9_gram682_run8 0 0 1 8 (113152862739230) true = box17503_9_gram682_right := by decide +kernel

private def box17503_9_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram682_left.bind (run row17503Orientation.signs 8 0x219821a772969276a285918484a192a182a172a1a2818271a2512180))).map Grid.toRows)
private def box17503_9_gram683_run0 : Option (Grid 11) := box17503_9_gram683_run0Rows.map Grid.ofRows
private theorem box17503_9_gram683_run0_eq : (box17503_9_gram682_left.bind (run row17503Orientation.signs 8 0x219821a772969276a285918484a192a182a172a1a2818271a2512180)) = box17503_9_gram683_run0 := by decide +kernel

private def box17503_9_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram683_run0.bind (run row17503Orientation.signs 6 0x219821a772969276a2859184))).map Grid.toRows)
private def box17503_9_gram683_run8 : Option (Grid 11) := box17503_9_gram683_run8Rows.map Grid.ofRows
private theorem box17503_9_gram683_run8_eq : (box17503_9_gram683_run0.bind (run row17503Orientation.signs 6 0x219821a772969276a2859184)) = box17503_9_gram683_run8 := by decide +kernel

private theorem box17503_9_gram683_run : box17503_9_gram682_left.bind (run row17503Orientation.signs 14 0x219821a772969276a285918484a192a182a172a1a2818271a2512180) = box17503_9_gram683_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x219821a772969276a285918484a192a182a172a1a2818271a2512180 box17503_9_gram683_run0_eq (box17503_9_gram683_run8_eq)

def box17503_9_gram683 : Tree 11 := .close 14 0x219821a772969276a285918484a192a182a172a1a2818271a2512180
private theorem box17503_9_gram683_checked : box17503_9_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram682_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram683_run (by decide +kernel)

private def box17503_9_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram682_right.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a89184908484a190a1a0818031))).map Grid.toRows)
private def box17503_9_gram684_run0 : Option (Grid 11) := box17503_9_gram684_run0Rows.map Grid.ofRows
private theorem box17503_9_gram684_run0_eq : (box17503_9_gram682_right.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a89184908484a190a1a0818031)) = box17503_9_gram684_run0 := by decide +kernel

private def box17503_9_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram684_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a98021802150))).map Grid.toRows)
private def box17503_9_gram684_run8 : Option (Grid 11) := box17503_9_gram684_run8Rows.map Grid.ofRows
private theorem box17503_9_gram684_run8_eq : (box17503_9_gram684_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a98021802150)) = box17503_9_gram684_run8 := by decide +kernel

private def box17503_9_gram684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram684_run8.bind (run row17503Orientation.signs 3 0x927672a5a285))).map Grid.toRows)
private def box17503_9_gram684_run16 : Option (Grid 11) := box17503_9_gram684_run16Rows.map Grid.ofRows
private theorem box17503_9_gram684_run16_eq : (box17503_9_gram684_run8.bind (run row17503Orientation.signs 3 0x927672a5a285)) = box17503_9_gram684_run16 := by decide +kernel

private theorem box17503_9_gram684_run : box17503_9_gram682_right.bind (run row17503Orientation.signs 19 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a89184908484a190a1a0818031) = box17503_9_gram684_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a89184908484a190a1a0818031 box17503_9_gram684_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927672a5a28597a175a192a1a25182a0a98021802150 box17503_9_gram684_run8_eq (box17503_9_gram684_run16_eq))

def box17503_9_gram684 : Tree 11 := .close 19 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a89184908484a190a1a0818031
private theorem box17503_9_gram684_checked : box17503_9_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram682_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram684_run (by decide +kernel)

def box17503_9_gram682 : Tree 11 := .split 11 0x97a1a9809184904184a075a851a882a5a28587a1a081 1 8 (113152862739230) box17503_9_gram683 box17503_9_gram684
private theorem box17503_9_gram682_checked : box17503_9_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram681_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram682_run box17503_9_gram682_left_eq box17503_9_gram682_right_eq box17503_9_gram683_checked box17503_9_gram684_checked

private def box17503_9_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram681_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a0918475a1a251873184a075a851a887a184a1a081))).map Grid.toRows)
private def box17503_9_gram685_run0 : Option (Grid 11) := box17503_9_gram685_run0Rows.map Grid.ofRows
private theorem box17503_9_gram685_run0_eq : (box17503_9_gram681_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a0918475a1a251873184a075a851a887a184a1a081)) = box17503_9_gram685_run0 := by decide +kernel

private def box17503_9_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram685_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a0918475a1))).map Grid.toRows)
private def box17503_9_gram685_run8 : Option (Grid 11) := box17503_9_gram685_run8Rows.map Grid.ofRows
private theorem box17503_9_gram685_run8_eq : (box17503_9_gram685_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a0918475a1)) = box17503_9_gram685_run8 := by decide +kernel

private def box17503_9_gram685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram685_run8.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_9_gram685_run16 : Option (Grid 11) := box17503_9_gram685_run16Rows.map Grid.ofRows
private theorem box17503_9_gram685_run16_eq : (box17503_9_gram685_run8.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_9_gram685_run16 := by decide +kernel

private theorem box17503_9_gram685_run : box17503_9_gram681_right.bind (run row17503Orientation.signs 18 0xa21021a99276a2857285a981978182a0918475a1a251873184a075a851a887a184a1a081) = box17503_9_gram685_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a2857285a981978182a0918475a1a251873184a075a851a887a184a1a081 box17503_9_gram685_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a2857285a981978182a0918475a1 box17503_9_gram685_run8_eq (box17503_9_gram685_run16_eq))

def box17503_9_gram685 : Tree 11 := .close 18 0xa21021a99276a2857285a981978182a0918475a1a251873184a075a851a887a184a1a081
private theorem box17503_9_gram685_checked : box17503_9_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram681_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram685_run (by decide +kernel)

def box17503_9_gram681 : Tree 11 := .split 2 0x408184a1 8 10 (-135645544046629) box17503_9_gram682 box17503_9_gram685
private theorem box17503_9_gram681_checked : box17503_9_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram680_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram681_run box17503_9_gram681_left_eq box17503_9_gram681_right_eq box17503_9_gram682_checked box17503_9_gram685_checked

private def box17503_9_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram680_right.bind (run row17503Orientation.signs 5 0x9041408191a451a484a1))).map Grid.toRows)
private def box17503_9_gram686_run0 : Option (Grid 11) := box17503_9_gram686_run0Rows.map Grid.ofRows
private theorem box17503_9_gram686_run0_eq : (box17503_9_gram680_right.bind (run row17503Orientation.signs 5 0x9041408191a451a484a1)) = box17503_9_gram686_run0 := by decide +kernel

private theorem box17503_9_gram686_run : box17503_9_gram680_right.bind (run row17503Orientation.signs 5 0x9041408191a451a484a1) = box17503_9_gram686_run0 :=
  box17503_9_gram686_run0_eq

private def box17503_9_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram686_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram686_left : Option (Grid 11) := box17503_9_gram686_leftRows.map Grid.ofRows
private theorem box17503_9_gram686_left_eq : splitChild? row17503Orientation.signs box17503_9_gram686_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram686_left := by decide +kernel

private def box17503_9_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram686_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram686_right : Option (Grid 11) := box17503_9_gram686_rightRows.map Grid.ofRows
private theorem box17503_9_gram686_right_eq : splitChild? row17503Orientation.signs box17503_9_gram686_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram686_right := by decide +kernel

private def box17503_9_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram686_left.bind (run row17503Orientation.signs 8 0xa98090a1a98051a851839062605253a891a850a882a5a285a381a081))).map Grid.toRows)
private def box17503_9_gram687_run0 : Option (Grid 11) := box17503_9_gram687_run0Rows.map Grid.ofRows
private theorem box17503_9_gram687_run0_eq : (box17503_9_gram686_left.bind (run row17503Orientation.signs 8 0xa98090a1a98051a851839062605253a891a850a882a5a285a381a081)) = box17503_9_gram687_run0 := by decide +kernel

private def box17503_9_gram687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram687_run0.bind (run row17503Orientation.signs 6 0xa98090a1a98051a851839062))).map Grid.toRows)
private def box17503_9_gram687_run8 : Option (Grid 11) := box17503_9_gram687_run8Rows.map Grid.ofRows
private theorem box17503_9_gram687_run8_eq : (box17503_9_gram687_run0.bind (run row17503Orientation.signs 6 0xa98090a1a98051a851839062)) = box17503_9_gram687_run8 := by decide +kernel

private theorem box17503_9_gram687_run : box17503_9_gram686_left.bind (run row17503Orientation.signs 14 0xa98090a1a98051a851839062605253a891a850a882a5a285a381a081) = box17503_9_gram687_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa98090a1a98051a851839062605253a891a850a882a5a285a381a081 box17503_9_gram687_run0_eq (box17503_9_gram687_run8_eq)

private def box17503_9_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram687_run8 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram687_left : Option (Grid 11) := box17503_9_gram687_leftRows.map Grid.ofRows
private theorem box17503_9_gram687_left_eq : splitChild? row17503Orientation.signs box17503_9_gram687_run8 0 0 1 8 (113152862739230) false = box17503_9_gram687_left := by decide +kernel

private def box17503_9_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram687_run8 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram687_right : Option (Grid 11) := box17503_9_gram687_rightRows.map Grid.ofRows
private theorem box17503_9_gram687_right_eq : splitChild? row17503Orientation.signs box17503_9_gram687_run8 0 0 1 8 (113152862739230) true = box17503_9_gram687_right := by decide +kernel

private def box17503_9_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram687_left.bind (run row17503Orientation.signs 8 0xa852a29182a021a0a980a280a920a28591849084a08284a192a182a1a081a25180312180))).map Grid.toRows)
private def box17503_9_gram688_run0 : Option (Grid 11) := box17503_9_gram688_run0Rows.map Grid.ofRows
private theorem box17503_9_gram688_run0_eq : (box17503_9_gram687_left.bind (run row17503Orientation.signs 8 0xa852a29182a021a0a980a280a920a28591849084a08284a192a182a1a081a25180312180)) = box17503_9_gram688_run0 := by decide +kernel

private def box17503_9_gram688_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram688_run0.bind (run row17503Orientation.signs 8 0xa852a29182a021a0a980a280a920a28591849084))).map Grid.toRows)
private def box17503_9_gram688_run8 : Option (Grid 11) := box17503_9_gram688_run8Rows.map Grid.ofRows
private theorem box17503_9_gram688_run8_eq : (box17503_9_gram688_run0.bind (run row17503Orientation.signs 8 0xa852a29182a021a0a980a280a920a28591849084)) = box17503_9_gram688_run8 := by decide +kernel

private def box17503_9_gram688_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram688_run8.bind (run row17503Orientation.signs 2 0xa852a291))).map Grid.toRows)
private def box17503_9_gram688_run16 : Option (Grid 11) := box17503_9_gram688_run16Rows.map Grid.ofRows
private theorem box17503_9_gram688_run16_eq : (box17503_9_gram688_run8.bind (run row17503Orientation.signs 2 0xa852a291)) = box17503_9_gram688_run16 := by decide +kernel

private theorem box17503_9_gram688_run : box17503_9_gram687_left.bind (run row17503Orientation.signs 18 0xa852a29182a021a0a980a280a920a28591849084a08284a192a182a1a081a25180312180) = box17503_9_gram688_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa852a29182a021a0a980a280a920a28591849084a08284a192a182a1a081a25180312180 box17503_9_gram688_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa852a29182a021a0a980a280a920a28591849084 box17503_9_gram688_run8_eq (box17503_9_gram688_run16_eq))

def box17503_9_gram688 : Tree 11 := .close 18 0xa852a29182a021a0a980a280a920a28591849084a08284a192a182a1a081a25180312180
private theorem box17503_9_gram688_checked : box17503_9_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram687_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram688_run (by decide +kernel)

private def box17503_9_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram687_right.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592a142a14081a25182a042a064802180215051a884a1a08140818031))).map Grid.toRows)
private def box17503_9_gram689_run0 : Option (Grid 11) := box17503_9_gram689_run0Rows.map Grid.ofRows
private theorem box17503_9_gram689_run0_eq : (box17503_9_gram687_right.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592a142a14081a25182a042a064802180215051a884a1a08140818031)) = box17503_9_gram689_run0 := by decide +kernel

private def box17503_9_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram689_run0.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592a142a14081a25182a042a0))).map Grid.toRows)
private def box17503_9_gram689_run8 : Option (Grid 11) := box17503_9_gram689_run8Rows.map Grid.ofRows
private theorem box17503_9_gram689_run8_eq : (box17503_9_gram689_run0.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592a142a14081a25182a042a0)) = box17503_9_gram689_run8 := by decide +kernel

private def box17503_9_gram689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram689_run8.bind (run row17503Orientation.signs 4 0xa241218082408420))).map Grid.toRows)
private def box17503_9_gram689_run16 : Option (Grid 11) := box17503_9_gram689_run16Rows.map Grid.ofRows
private theorem box17503_9_gram689_run16_eq : (box17503_9_gram689_run8.bind (run row17503Orientation.signs 4 0xa241218082408420)) = box17503_9_gram689_run16 := by decide +kernel

private theorem box17503_9_gram689_run : box17503_9_gram687_right.bind (run row17503Orientation.signs 20 0xa2412180824084204296a28592a142a14081a25182a042a064802180215051a884a1a08140818031) = box17503_9_gram689_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa2412180824084204296a28592a142a14081a25182a042a064802180215051a884a1a08140818031 box17503_9_gram689_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa2412180824084204296a28592a142a14081a25182a042a0 box17503_9_gram689_run8_eq (box17503_9_gram689_run16_eq))

def box17503_9_gram689 : Tree 11 := .close 20 0xa2412180824084204296a28592a142a14081a25182a042a064802180215051a884a1a08140818031
private theorem box17503_9_gram689_checked : box17503_9_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram687_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram689_run (by decide +kernel)

def box17503_9_gram687 : Tree 11 := .split 14 0xa98090a1a98051a851839062605253a891a850a882a5a285a381a081 1 8 (113152862739230) box17503_9_gram688 box17503_9_gram689
private theorem box17503_9_gram687_checked : box17503_9_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram686_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram687_run box17503_9_gram687_left_eq box17503_9_gram687_right_eq box17503_9_gram688_checked box17503_9_gram689_checked

private def box17503_9_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram686_right.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a082905292a190a182a0a9802180213032a8a2859184954393814381904184a082a0918454a14081a25184a053a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_9_gram690_run0 : Option (Grid 11) := box17503_9_gram690_run0Rows.map Grid.ofRows
private theorem box17503_9_gram690_run0_eq : (box17503_9_gram686_right.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a082905292a190a182a0a9802180213032a8a2859184954393814381904184a082a0918454a14081a25184a053a851a850a884a1a381a081)) = box17503_9_gram690_run0 := by decide +kernel

private def box17503_9_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram690_run0.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a082905292a190a182a0a9802180213032a8a2859184954393814381904184a082a0918454a14081))).map Grid.toRows)
private def box17503_9_gram690_run8 : Option (Grid 11) := box17503_9_gram690_run8Rows.map Grid.ofRows
private theorem box17503_9_gram690_run8_eq : (box17503_9_gram690_run0.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a082905292a190a182a0a9802180213032a8a2859184954393814381904184a082a0918454a14081)) = box17503_9_gram690_run8 := by decide +kernel

private def box17503_9_gram690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram690_run8.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a082905292a190a182a0a9802180213032a8a28591849543))).map Grid.toRows)
private def box17503_9_gram690_run16 : Option (Grid 11) := box17503_9_gram690_run16Rows.map Grid.ofRows
private theorem box17503_9_gram690_run16_eq : (box17503_9_gram690_run8.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a082905292a190a182a0a9802180213032a8a28591849543)) = box17503_9_gram690_run16 := by decide +kernel

private def box17503_9_gram690_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram690_run16.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a082905292a190a1))).map Grid.toRows)
private def box17503_9_gram690_run24 : Option (Grid 11) := box17503_9_gram690_run24Rows.map Grid.ofRows
private theorem box17503_9_gram690_run24_eq : (box17503_9_gram690_run16.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a082905292a190a1)) = box17503_9_gram690_run24 := by decide +kernel

private def box17503_9_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram690_run24.bind (run row17503Orientation.signs 1 0xa940))).map Grid.toRows)
private def box17503_9_gram690_run32 : Option (Grid 11) := box17503_9_gram690_run32Rows.map Grid.ofRows
private theorem box17503_9_gram690_run32_eq : (box17503_9_gram690_run24.bind (run row17503Orientation.signs 1 0xa940)) = box17503_9_gram690_run32 := by decide +kernel

private theorem box17503_9_gram690_run : box17503_9_gram686_right.bind (run row17503Orientation.signs 33 0xa940a920a285908490a2a082905292a190a182a0a9802180213032a8a2859184954393814381904184a082a0918454a14081a25184a053a851a850a884a1a381a081) = box17503_9_gram690_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa940a920a285908490a2a082905292a190a182a0a9802180213032a8a2859184954393814381904184a082a0918454a14081a25184a053a851a850a884a1a381a081 box17503_9_gram690_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa940a920a285908490a2a082905292a190a182a0a9802180213032a8a2859184954393814381904184a082a0918454a14081 box17503_9_gram690_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa940a920a285908490a2a082905292a190a182a0a9802180213032a8a28591849543 box17503_9_gram690_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa940a920a285908490a2a082905292a190a1 box17503_9_gram690_run24_eq (box17503_9_gram690_run32_eq))))

def box17503_9_gram690 : Tree 11 := .close 33 0xa940a920a285908490a2a082905292a190a182a0a9802180213032a8a2859184954393814381904184a082a0918454a14081a25184a053a851a850a884a1a381a081
private theorem box17503_9_gram690_checked : box17503_9_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram686_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram690_run (by decide +kernel)

def box17503_9_gram686 : Tree 11 := .split 5 0x9041408191a451a484a1 8 10 (-135645544046629) box17503_9_gram687 box17503_9_gram690
private theorem box17503_9_gram686_checked : box17503_9_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram680_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram686_run box17503_9_gram686_left_eq box17503_9_gram686_right_eq box17503_9_gram687_checked box17503_9_gram690_checked

def box17503_9_gram680 : Tree 11 := .split 3 0xa04140818031 1 10 (110497207829156) box17503_9_gram681 box17503_9_gram686
private theorem box17503_9_gram680_checked : box17503_9_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram679_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram680_run box17503_9_gram680_left_eq box17503_9_gram680_right_eq box17503_9_gram681_checked box17503_9_gram686_checked

private def box17503_9_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram679_right.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_9_gram691_run0 : Option (Grid 11) := box17503_9_gram691_run0Rows.map Grid.ofRows
private theorem box17503_9_gram691_run0_eq : (box17503_9_gram679_right.bind (run row17503Orientation.signs 1 0x9381)) = box17503_9_gram691_run0 := by decide +kernel

private theorem box17503_9_gram691_run : box17503_9_gram679_right.bind (run row17503Orientation.signs 1 0x9381) = box17503_9_gram691_run0 :=
  box17503_9_gram691_run0_eq

private def box17503_9_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram691_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram691_left : Option (Grid 11) := box17503_9_gram691_leftRows.map Grid.ofRows
private theorem box17503_9_gram691_left_eq : splitChild? row17503Orientation.signs box17503_9_gram691_run0 0 0 1 10 (110497207829156) false = box17503_9_gram691_left := by decide +kernel

private def box17503_9_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram691_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram691_right : Option (Grid 11) := box17503_9_gram691_rightRows.map Grid.ofRows
private theorem box17503_9_gram691_right_eq : splitChild? row17503Orientation.signs box17503_9_gram691_run0 0 0 1 10 (110497207829156) true = box17503_9_gram691_right := by decide +kernel

private def box17503_9_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram691_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_9_gram692_run0 : Option (Grid 11) := box17503_9_gram692_run0Rows.map Grid.ofRows
private theorem box17503_9_gram692_run0_eq : (box17503_9_gram691_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_9_gram692_run0 := by decide +kernel

private theorem box17503_9_gram692_run : box17503_9_gram691_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_9_gram692_run0 :=
  box17503_9_gram692_run0_eq

private def box17503_9_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram692_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram692_left : Option (Grid 11) := box17503_9_gram692_leftRows.map Grid.ofRows
private theorem box17503_9_gram692_left_eq : splitChild? row17503Orientation.signs box17503_9_gram692_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram692_left := by decide +kernel

private def box17503_9_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram692_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram692_right : Option (Grid 11) := box17503_9_gram692_rightRows.map Grid.ofRows
private theorem box17503_9_gram692_right_eq : splitChild? row17503Orientation.signs box17503_9_gram692_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram692_right := by decide +kernel

private def box17503_9_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram692_left.bind (run row17503Orientation.signs 4 0x903191a882a5a285))).map Grid.toRows)
private def box17503_9_gram693_run0 : Option (Grid 11) := box17503_9_gram693_run0Rows.map Grid.ofRows
private theorem box17503_9_gram693_run0_eq : (box17503_9_gram692_left.bind (run row17503Orientation.signs 4 0x903191a882a5a285)) = box17503_9_gram693_run0 := by decide +kernel

private theorem box17503_9_gram693_run : box17503_9_gram692_left.bind (run row17503Orientation.signs 4 0x903191a882a5a285) = box17503_9_gram693_run0 :=
  box17503_9_gram693_run0_eq

private def box17503_9_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram693_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram693_left : Option (Grid 11) := box17503_9_gram693_leftRows.map Grid.ofRows
private theorem box17503_9_gram693_left_eq : splitChild? row17503Orientation.signs box17503_9_gram693_run0 0 0 1 8 (137542440410966) false = box17503_9_gram693_left := by decide +kernel

private def box17503_9_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram693_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram693_right : Option (Grid 11) := box17503_9_gram693_rightRows.map Grid.ofRows
private theorem box17503_9_gram693_right_eq : splitChild? row17503Orientation.signs box17503_9_gram693_run0 0 0 1 8 (137542440410966) true = box17503_9_gram693_right := by decide +kernel

private def box17503_9_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram693_left.bind (run row17503Orientation.signs 8 0x809490a29276a285a082905297a192a172a14081a25182a0a98095802180215051a850a8908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_9_gram694_run0 : Option (Grid 11) := box17503_9_gram694_run0Rows.map Grid.ofRows
private theorem box17503_9_gram694_run0_eq : (box17503_9_gram693_left.bind (run row17503Orientation.signs 8 0x809490a29276a285a082905297a192a172a14081a25182a0a98095802180215051a850a8908484a190a140a1a981a0818031)) = box17503_9_gram694_run0 := by decide +kernel

private def box17503_9_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram694_run0.bind (run row17503Orientation.signs 8 0x809490a29276a285a082905297a192a172a14081a25182a0a98095802180215051a8))).map Grid.toRows)
private def box17503_9_gram694_run8 : Option (Grid 11) := box17503_9_gram694_run8Rows.map Grid.ofRows
private theorem box17503_9_gram694_run8_eq : (box17503_9_gram694_run0.bind (run row17503Orientation.signs 8 0x809490a29276a285a082905297a192a172a14081a25182a0a98095802180215051a8)) = box17503_9_gram694_run8 := by decide +kernel

private def box17503_9_gram694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram694_run8.bind (run row17503Orientation.signs 8 0x809490a29276a285a082905297a192a172a1))).map Grid.toRows)
private def box17503_9_gram694_run16 : Option (Grid 11) := box17503_9_gram694_run16Rows.map Grid.ofRows
private theorem box17503_9_gram694_run16_eq : (box17503_9_gram694_run8.bind (run row17503Orientation.signs 8 0x809490a29276a285a082905297a192a172a1)) = box17503_9_gram694_run16 := by decide +kernel

private def box17503_9_gram694_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram694_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram694_run24 : Option (Grid 11) := box17503_9_gram694_run24Rows.map Grid.ofRows
private theorem box17503_9_gram694_run24_eq : (box17503_9_gram694_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram694_run24 := by decide +kernel

private theorem box17503_9_gram694_run : box17503_9_gram693_left.bind (run row17503Orientation.signs 25 0x809490a29276a285a082905297a192a172a14081a25182a0a98095802180215051a850a8908484a190a140a1a981a0818031) = box17503_9_gram694_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a29276a285a082905297a192a172a14081a25182a0a98095802180215051a850a8908484a190a140a1a981a0818031 box17503_9_gram694_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a29276a285a082905297a192a172a14081a25182a0a98095802180215051a8 box17503_9_gram694_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a29276a285a082905297a192a172a1 box17503_9_gram694_run16_eq (box17503_9_gram694_run24_eq)))

def box17503_9_gram694 : Tree 11 := .close 25 0x809490a29276a285a082905297a192a172a14081a25182a0a98095802180215051a850a8908484a190a140a1a981a0818031
private theorem box17503_9_gram694_checked : box17503_9_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram693_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram694_run (by decide +kernel)

private def box17503_9_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram693_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182a02130321032a87296a28597a175a192a182a021a051a851987183954354a193814381a081a941a03153a891a851a887a184a1a3818031))).map Grid.toRows)
private def box17503_9_gram695_run0 : Option (Grid 11) := box17503_9_gram695_run0Rows.map Grid.ofRows
private theorem box17503_9_gram695_run0_eq : (box17503_9_gram693_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182a02130321032a87296a28597a175a192a182a021a051a851987183954354a193814381a081a941a03153a891a851a887a184a1a3818031)) = box17503_9_gram695_run0 := by decide +kernel

private def box17503_9_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram695_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182a02130321032a87296a28597a175a192a182a021a051a851987183954354a193814381a081a941))).map Grid.toRows)
private def box17503_9_gram695_run8 : Option (Grid 11) := box17503_9_gram695_run8Rows.map Grid.ofRows
private theorem box17503_9_gram695_run8_eq : (box17503_9_gram695_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182a02130321032a87296a28597a175a192a182a021a051a851987183954354a193814381a081a941)) = box17503_9_gram695_run8 := by decide +kernel

private def box17503_9_gram695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram695_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182a02130321032a87296a28597a175a192a182a021a051a8))).map Grid.toRows)
private def box17503_9_gram695_run16 : Option (Grid 11) := box17503_9_gram695_run16Rows.map Grid.ofRows
private theorem box17503_9_gram695_run16_eq : (box17503_9_gram695_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182a02130321032a87296a28597a175a192a182a021a051a8)) = box17503_9_gram695_run16 := by decide +kernel

private def box17503_9_gram695_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram695_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182a02130321032a8))).map Grid.toRows)
private def box17503_9_gram695_run24 : Option (Grid 11) := box17503_9_gram695_run24Rows.map Grid.ofRows
private theorem box17503_9_gram695_run24_eq : (box17503_9_gram695_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1725182a02130321032a8)) = box17503_9_gram695_run24 := by decide +kernel

private def box17503_9_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram695_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_9_gram695_run32 : Option (Grid 11) := box17503_9_gram695_run32Rows.map Grid.ofRows
private theorem box17503_9_gram695_run32_eq : (box17503_9_gram695_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_9_gram695_run32 := by decide +kernel

private theorem box17503_9_gram695_run : box17503_9_gram693_right.bind (run row17503Orientation.signs 36 0x21a7219772969276a285976292a1725182a02130321032a87296a28597a175a192a182a021a051a851987183954354a193814381a081a941a03153a891a851a887a184a1a3818031) = box17503_9_gram695_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276a285976292a1725182a02130321032a87296a28597a175a192a182a021a051a851987183954354a193814381a081a941a03153a891a851a887a184a1a3818031 box17503_9_gram695_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a285976292a1725182a02130321032a87296a28597a175a192a182a021a051a851987183954354a193814381a081a941 box17503_9_gram695_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a285976292a1725182a02130321032a87296a28597a175a192a182a021a051a8 box17503_9_gram695_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a285976292a1725182a02130321032a8 box17503_9_gram695_run24_eq (box17503_9_gram695_run32_eq))))

def box17503_9_gram695 : Tree 11 := .close 36 0x21a7219772969276a285976292a1725182a02130321032a87296a28597a175a192a182a021a051a851987183954354a193814381a081a941a03153a891a851a887a184a1a3818031
private theorem box17503_9_gram695_checked : box17503_9_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram693_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram695_run (by decide +kernel)

def box17503_9_gram693 : Tree 11 := .split 4 0x903191a882a5a285 1 8 (137542440410966) box17503_9_gram694 box17503_9_gram695
private theorem box17503_9_gram693_checked : box17503_9_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram692_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram693_run box17503_9_gram693_left_eq box17503_9_gram693_right_eq box17503_9_gram694_checked box17503_9_gram695_checked

private def box17503_9_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram692_right.bind (run row17503Orientation.signs 4 0x9041408191a884a1))).map Grid.toRows)
private def box17503_9_gram696_run0 : Option (Grid 11) := box17503_9_gram696_run0Rows.map Grid.ofRows
private theorem box17503_9_gram696_run0_eq : (box17503_9_gram692_right.bind (run row17503Orientation.signs 4 0x9041408191a884a1)) = box17503_9_gram696_run0 := by decide +kernel

private theorem box17503_9_gram696_run : box17503_9_gram692_right.bind (run row17503Orientation.signs 4 0x9041408191a884a1) = box17503_9_gram696_run0 :=
  box17503_9_gram696_run0_eq

private def box17503_9_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram696_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram696_left : Option (Grid 11) := box17503_9_gram696_leftRows.map Grid.ofRows
private theorem box17503_9_gram696_left_eq : splitChild? row17503Orientation.signs box17503_9_gram696_run0 0 0 1 8 (137542440410966) false = box17503_9_gram696_left := by decide +kernel

private def box17503_9_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram696_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram696_right : Option (Grid 11) := box17503_9_gram696_rightRows.map Grid.ofRows
private theorem box17503_9_gram696_right_eq : splitChild? row17503Orientation.signs box17503_9_gram696_run0 0 0 1 8 (137542440410966) true = box17503_9_gram696_right := by decide +kernel

private def box17503_9_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram696_left.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927672a5a28597a175a192a1a981a25182a0215075a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram697_run0 : Option (Grid 11) := box17503_9_gram697_run0Rows.map Grid.ofRows
private theorem box17503_9_gram697_run0_eq : (box17503_9_gram696_left.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927672a5a28597a175a192a1a981a25182a0215075a851a850a8918484a1a381a0818031)) = box17503_9_gram697_run0 := by decide +kernel

private def box17503_9_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram697_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927672a5a28597a175a192a1a981a25182a02150))).map Grid.toRows)
private def box17503_9_gram697_run8 : Option (Grid 11) := box17503_9_gram697_run8Rows.map Grid.ofRows
private theorem box17503_9_gram697_run8_eq : (box17503_9_gram697_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927672a5a28597a175a192a1a981a25182a02150)) = box17503_9_gram697_run8 := by decide +kernel

private def box17503_9_gram697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram697_run8.bind (run row17503Orientation.signs 7 0x321021a932a821a77296927672a5))).map Grid.toRows)
private def box17503_9_gram697_run16 : Option (Grid 11) := box17503_9_gram697_run16Rows.map Grid.ofRows
private theorem box17503_9_gram697_run16_eq : (box17503_9_gram697_run8.bind (run row17503Orientation.signs 7 0x321021a932a821a77296927672a5)) = box17503_9_gram697_run16 := by decide +kernel

private theorem box17503_9_gram697_run : box17503_9_gram696_left.bind (run row17503Orientation.signs 23 0x321021a932a821a77296927672a5a28597a175a192a1a981a25182a0215075a851a850a8918484a1a381a0818031) = box17503_9_gram697_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321021a932a821a77296927672a5a28597a175a192a1a981a25182a0215075a851a850a8918484a1a381a0818031 box17503_9_gram697_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a932a821a77296927672a5a28597a175a192a1a981a25182a02150 box17503_9_gram697_run8_eq (box17503_9_gram697_run16_eq))

def box17503_9_gram697 : Tree 11 := .close 23 0x321021a932a821a77296927672a5a28597a175a192a1a981a25182a0215075a851a850a8918484a1a381a0818031
private theorem box17503_9_gram697_checked : box17503_9_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram696_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram697_run (by decide +kernel)

private def box17503_9_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram696_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a28582a0a9809184908484a190a1a981a0818031))).map Grid.toRows)
private def box17503_9_gram698_run0 : Option (Grid 11) := box17503_9_gram698_run0Rows.map Grid.ofRows
private theorem box17503_9_gram698_run0_eq : (box17503_9_gram696_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a28582a0a9809184908484a190a1a981a0818031)) = box17503_9_gram698_run0 := by decide +kernel

private def box17503_9_gram698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram698_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a28582a0))).map Grid.toRows)
private def box17503_9_gram698_run8 : Option (Grid 11) := box17503_9_gram698_run8Rows.map Grid.ofRows
private theorem box17503_9_gram698_run8_eq : (box17503_9_gram698_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a28582a0)) = box17503_9_gram698_run8 := by decide +kernel

private def box17503_9_gram698_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram698_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_9_gram698_run16 : Option (Grid 11) := box17503_9_gram698_run16Rows.map Grid.ofRows
private theorem box17503_9_gram698_run16_eq : (box17503_9_gram698_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_9_gram698_run16 := by decide +kernel

private theorem box17503_9_gram698_run : box17503_9_gram696_right.bind (run row17503Orientation.signs 17 0x21a77296a28597a192a182a021a0a28582a0a9809184908484a190a1a981a0818031) = box17503_9_gram698_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28597a192a182a021a0a28582a0a9809184908484a190a1a981a0818031 box17503_9_gram698_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28597a192a182a021a0a28582a0 box17503_9_gram698_run8_eq (box17503_9_gram698_run16_eq))

def box17503_9_gram698 : Tree 11 := .close 17 0x21a77296a28597a192a182a021a0a28582a0a9809184908484a190a1a981a0818031
private theorem box17503_9_gram698_checked : box17503_9_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram696_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram698_run (by decide +kernel)

def box17503_9_gram696 : Tree 11 := .split 4 0x9041408191a884a1 1 8 (137542440410966) box17503_9_gram697 box17503_9_gram698
private theorem box17503_9_gram696_checked : box17503_9_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram692_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram696_run box17503_9_gram696_left_eq box17503_9_gram696_right_eq box17503_9_gram697_checked box17503_9_gram698_checked

def box17503_9_gram692 : Tree 11 := .split 3 0xa041408184a1 8 10 (-135645544046629) box17503_9_gram693 box17503_9_gram696
private theorem box17503_9_gram692_checked : box17503_9_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram691_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram692_run box17503_9_gram692_left_eq box17503_9_gram692_right_eq box17503_9_gram693_checked box17503_9_gram696_checked

private def box17503_9_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram691_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_9_gram699_run0 : Option (Grid 11) := box17503_9_gram699_run0Rows.map Grid.ofRows
private theorem box17503_9_gram699_run0_eq : (box17503_9_gram691_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_9_gram699_run0 := by decide +kernel

private theorem box17503_9_gram699_run : box17503_9_gram691_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_9_gram699_run0 :=
  box17503_9_gram699_run0_eq

private def box17503_9_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram699_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram699_left : Option (Grid 11) := box17503_9_gram699_leftRows.map Grid.ofRows
private theorem box17503_9_gram699_left_eq : splitChild? row17503Orientation.signs box17503_9_gram699_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram699_left := by decide +kernel

private def box17503_9_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram699_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram699_right : Option (Grid 11) := box17503_9_gram699_rightRows.map Grid.ofRows
private theorem box17503_9_gram699_right_eq : splitChild? row17503Orientation.signs box17503_9_gram699_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram699_right := by decide +kernel

private def box17503_9_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram699_left.bind (run row17503Orientation.signs 8 0x53a8748354a190a14381a371a941903191a851a882a5a28587a184a1a081))).map Grid.toRows)
private def box17503_9_gram700_run0 : Option (Grid 11) := box17503_9_gram700_run0Rows.map Grid.ofRows
private theorem box17503_9_gram700_run0_eq : (box17503_9_gram699_left.bind (run row17503Orientation.signs 8 0x53a8748354a190a14381a371a941903191a851a882a5a28587a184a1a081)) = box17503_9_gram700_run0 := by decide +kernel

private def box17503_9_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram700_run0.bind (run row17503Orientation.signs 7 0x53a8748354a190a14381a371a941))).map Grid.toRows)
private def box17503_9_gram700_run8 : Option (Grid 11) := box17503_9_gram700_run8Rows.map Grid.ofRows
private theorem box17503_9_gram700_run8_eq : (box17503_9_gram700_run0.bind (run row17503Orientation.signs 7 0x53a8748354a190a14381a371a941)) = box17503_9_gram700_run8 := by decide +kernel

private theorem box17503_9_gram700_run : box17503_9_gram699_left.bind (run row17503Orientation.signs 15 0x53a8748354a190a14381a371a941903191a851a882a5a28587a184a1a081) = box17503_9_gram700_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x53a8748354a190a14381a371a941903191a851a882a5a28587a184a1a081 box17503_9_gram700_run0_eq (box17503_9_gram700_run8_eq)

private def box17503_9_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram700_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram700_left : Option (Grid 11) := box17503_9_gram700_leftRows.map Grid.ofRows
private theorem box17503_9_gram700_left_eq : splitChild? row17503Orientation.signs box17503_9_gram700_run8 0 0 1 8 (137542440410966) false = box17503_9_gram700_left := by decide +kernel

private def box17503_9_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram700_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram700_right : Option (Grid 11) := box17503_9_gram700_rightRows.map Grid.ofRows
private theorem box17503_9_gram700_right_eq : splitChild? row17503Orientation.signs box17503_9_gram700_run8 0 0 1 8 (137542440410966) true = box17503_9_gram700_right := by decide +kernel

private def box17503_9_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram700_left.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a285615254a192a1a25182a0a9802180215051a850a85198954397a14381a081a03153a8718387a184a1a381938190818031))).map Grid.toRows)
private def box17503_9_gram701_run0 : Option (Grid 11) := box17503_9_gram701_run0Rows.map Grid.ofRows
private theorem box17503_9_gram701_run0_eq : (box17503_9_gram700_left.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a285615254a192a1a25182a0a9802180215051a850a85198954397a14381a081a03153a8718387a184a1a381938190818031)) = box17503_9_gram701_run0 := by decide +kernel

private def box17503_9_gram701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram701_run0.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a285615254a192a1a25182a0a9802180215051a850a85198954397a14381a081a031))).map Grid.toRows)
private def box17503_9_gram701_run8 : Option (Grid 11) := box17503_9_gram701_run8Rows.map Grid.ofRows
private theorem box17503_9_gram701_run8_eq : (box17503_9_gram701_run0.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a285615254a192a1a25182a0a9802180215051a850a85198954397a14381a081a031)) = box17503_9_gram701_run8 := by decide +kernel

private def box17503_9_gram701_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram701_run8.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a285615254a192a1a25182a0a98021802150))).map Grid.toRows)
private def box17503_9_gram701_run16 : Option (Grid 11) := box17503_9_gram701_run16Rows.map Grid.ofRows
private theorem box17503_9_gram701_run16_eq : (box17503_9_gram701_run8.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a285615254a192a1a25182a0a98021802150)) = box17503_9_gram701_run16 := by decide +kernel

private def box17503_9_gram701_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram701_run16.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a285))).map Grid.toRows)
private def box17503_9_gram701_run24 : Option (Grid 11) := box17503_9_gram701_run24Rows.map Grid.ofRows
private theorem box17503_9_gram701_run24_eq : (box17503_9_gram701_run16.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a285)) = box17503_9_gram701_run24 := by decide +kernel

private def box17503_9_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram701_run24.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172))).map Grid.toRows)
private def box17503_9_gram701_run32 : Option (Grid 11) := box17503_9_gram701_run32Rows.map Grid.ofRows
private theorem box17503_9_gram701_run32_eq : (box17503_9_gram701_run24.bind (run row17503Orientation.signs 8 0x217661947183645387a2659263729172)) = box17503_9_gram701_run32 := by decide +kernel

private theorem box17503_9_gram701_run : box17503_9_gram700_left.bind (run row17503Orientation.signs 40 0x217661947183645387a2659263729172976292a172a12180321032a87296a285615254a192a1a25182a0a9802180215051a850a85198954397a14381a081a03153a8718387a184a1a381938190818031) = box17503_9_gram701_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x217661947183645387a2659263729172976292a172a12180321032a87296a285615254a192a1a25182a0a9802180215051a850a85198954397a14381a081a03153a8718387a184a1a381938190818031 box17503_9_gram701_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x217661947183645387a2659263729172976292a172a12180321032a87296a285615254a192a1a25182a0a9802180215051a850a85198954397a14381a081a031 box17503_9_gram701_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x217661947183645387a2659263729172976292a172a12180321032a87296a285615254a192a1a25182a0a98021802150 box17503_9_gram701_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x217661947183645387a2659263729172976292a172a12180321032a87296a285 box17503_9_gram701_run24_eq (box17503_9_gram701_run32_eq))))

def box17503_9_gram701 : Tree 11 := .close 40 0x217661947183645387a2659263729172976292a172a12180321032a87296a285615254a192a1a25182a0a9802180215051a850a85198954397a14381a081a03153a8718387a184a1a381938190818031
private theorem box17503_9_gram701_checked : box17503_9_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram700_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram701_run (by decide +kernel)

private def box17503_9_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram700_right.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a79543605297a174a154a19781938143814081703153a891a851a890a850a8a09871837083504387a184a1a381a081908140818031))).map Grid.toRows)
private def box17503_9_gram702_run0 : Option (Grid 11) := box17503_9_gram702_run0Rows.map Grid.ofRows
private theorem box17503_9_gram702_run0_eq : (box17503_9_gram700_right.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a79543605297a174a154a19781938143814081703153a891a851a890a850a8a09871837083504387a184a1a381a081908140818031)) = box17503_9_gram702_run0 := by decide +kernel

private def box17503_9_gram702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram702_run0.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a79543605297a174a154a19781938143814081703153a891a851a890a850a8a09871837083))).map Grid.toRows)
private def box17503_9_gram702_run8 : Option (Grid 11) := box17503_9_gram702_run8Rows.map Grid.ofRows
private theorem box17503_9_gram702_run8_eq : (box17503_9_gram702_run0.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a79543605297a174a154a19781938143814081703153a891a851a890a850a8a09871837083)) = box17503_9_gram702_run8 := by decide +kernel

private def box17503_9_gram702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram702_run8.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a79543605297a174a154a197819381438140817031))).map Grid.toRows)
private def box17503_9_gram702_run16 : Option (Grid 11) := box17503_9_gram702_run16Rows.map Grid.ofRows
private theorem box17503_9_gram702_run16_eq : (box17503_9_gram702_run8.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a79543605297a174a154a197819381438140817031)) = box17503_9_gram702_run16 := by decide +kernel

private def box17503_9_gram702_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram702_run16.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a795436052))).map Grid.toRows)
private def box17503_9_gram702_run24 : Option (Grid 11) := box17503_9_gram702_run24Rows.map Grid.ofRows
private theorem box17503_9_gram702_run24_eq : (box17503_9_gram702_run16.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a795436052)) = box17503_9_gram702_run24 := by decide +kernel

private def box17503_9_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram702_run24.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a1))).map Grid.toRows)
private def box17503_9_gram702_run32 : Option (Grid 11) := box17503_9_gram702_run32Rows.map Grid.ofRows
private theorem box17503_9_gram702_run32_eq : (box17503_9_gram702_run24.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a1)) = box17503_9_gram702_run32 := by decide +kernel

private def box17503_9_gram702_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram702_run32.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a165716480612051989543605275a1))).map Grid.toRows)
private def box17503_9_gram702_run40 : Option (Grid 11) := box17503_9_gram702_run40Rows.map Grid.ofRows
private theorem box17503_9_gram702_run40_eq : (box17503_9_gram702_run32.bind (run row17503Orientation.signs 8 0x50626081657186906120509890766194605275a165716480612051989543605275a1)) = box17503_9_gram702_run40 := by decide +kernel

private def box17503_9_gram702_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram702_run40.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052))).map Grid.toRows)
private def box17503_9_gram702_run48 : Option (Grid 11) := box17503_9_gram702_run48Rows.map Grid.ofRows
private theorem box17503_9_gram702_run48_eq : (box17503_9_gram702_run40.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052)) = box17503_9_gram702_run48 := by decide +kernel

private def box17503_9_gram702_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram702_run48.bind (run row17503Orientation.signs 1 0x5062))).map Grid.toRows)
private def box17503_9_gram702_run56 : Option (Grid 11) := box17503_9_gram702_run56Rows.map Grid.ofRows
private theorem box17503_9_gram702_run56_eq : (box17503_9_gram702_run48.bind (run row17503Orientation.signs 1 0x5062)) = box17503_9_gram702_run56 := by decide +kernel

private theorem box17503_9_gram702_run : box17503_9_gram700_right.bind (run row17503Orientation.signs 57 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a79543605297a174a154a19781938143814081703153a891a851a890a850a8a09871837083504387a184a1a381a081908140818031) = box17503_9_gram702_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a79543605297a174a154a19781938143814081703153a891a851a890a850a8a09871837083504387a184a1a381a081908140818031 box17503_9_gram702_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a79543605297a174a154a19781938143814081703153a891a851a890a850a8a09871837083 box17503_9_gram702_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a79543605297a174a154a197819381438140817031 box17503_9_gram702_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a795436052 box17503_9_gram702_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a1 box17503_9_gram702_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x50626081657186906120509890766194605275a165716480612051989543605275a1 box17503_9_gram702_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x506260816571869061205098907661946052 box17503_9_gram702_run48_eq (box17503_9_gram702_run56_eq)))))))

def box17503_9_gram702 : Tree 11 := .close 57 0x50626081657186906120509890766194605275a165716480612051989543605275a154a18671657151986194954375a154a14381403184906120519864a79543605297a174a154a19781938143814081703153a891a851a890a850a8a09871837083504387a184a1a381a081908140818031
private theorem box17503_9_gram702_checked : box17503_9_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram700_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram702_run (by decide +kernel)

def box17503_9_gram700 : Tree 11 := .split 15 0x53a8748354a190a14381a371a941903191a851a882a5a28587a184a1a081 1 8 (137542440410966) box17503_9_gram701 box17503_9_gram702
private theorem box17503_9_gram700_checked : box17503_9_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram699_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram700_run box17503_9_gram700_left_eq box17503_9_gram700_right_eq box17503_9_gram701_checked box17503_9_gram702_checked

private def box17503_9_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram699_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381))).map Grid.toRows)
private def box17503_9_gram703_run0 : Option (Grid 11) := box17503_9_gram703_run0Rows.map Grid.ofRows
private theorem box17503_9_gram703_run0_eq : (box17503_9_gram699_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381)) = box17503_9_gram703_run0 := by decide +kernel

private theorem box17503_9_gram703_run : box17503_9_gram699_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381) = box17503_9_gram703_run0 :=
  box17503_9_gram703_run0_eq

private def box17503_9_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram703_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram703_left : Option (Grid 11) := box17503_9_gram703_leftRows.map Grid.ofRows
private theorem box17503_9_gram703_left_eq : splitChild? row17503Orientation.signs box17503_9_gram703_run0 0 0 1 8 (137542440410966) false = box17503_9_gram703_left := by decide +kernel

private def box17503_9_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram703_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram703_right : Option (Grid 11) := box17503_9_gram703_rightRows.map Grid.ofRows
private theorem box17503_9_gram703_right_eq : splitChild? row17503Orientation.signs box17503_9_gram703_run0 0 0 1 8 (137542440410966) true = box17503_9_gram703_right := by decide +kernel

private def box17503_9_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram703_left.bind (run row17503Orientation.signs 8 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a980a2859084954354a182a053a851a850a884a190a140a1a981a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram704_run0 : Option (Grid 11) := box17503_9_gram704_run0Rows.map Grid.ofRows
private theorem box17503_9_gram704_run0_eq : (box17503_9_gram703_left.bind (run row17503Orientation.signs 8 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a980a2859084954354a182a053a851a850a884a190a140a1a981a3814381a0818031)) = box17503_9_gram704_run0 := by decide +kernel

private def box17503_9_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram704_run0.bind (run row17503Orientation.signs 8 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a980a2859084954354a182a053a851a850a8))).map Grid.toRows)
private def box17503_9_gram704_run8 : Option (Grid 11) := box17503_9_gram704_run8Rows.map Grid.ofRows
private theorem box17503_9_gram704_run8_eq : (box17503_9_gram704_run0.bind (run row17503Orientation.signs 8 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a980a2859084954354a182a053a851a850a8)) = box17503_9_gram704_run8 := by decide +kernel

private def box17503_9_gram704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram704_run8.bind (run row17503Orientation.signs 8 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a980))).map Grid.toRows)
private def box17503_9_gram704_run16 : Option (Grid 11) := box17503_9_gram704_run16Rows.map Grid.ofRows
private theorem box17503_9_gram704_run16_eq : (box17503_9_gram704_run8.bind (run row17503Orientation.signs 8 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a980)) = box17503_9_gram704_run16 := by decide +kernel

private def box17503_9_gram704_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram704_run16.bind (run row17503Orientation.signs 7 0x90a2a941a0419041a98091404098))).map Grid.toRows)
private def box17503_9_gram704_run24 : Option (Grid 11) := box17503_9_gram704_run24Rows.map Grid.ofRows
private theorem box17503_9_gram704_run24_eq : (box17503_9_gram704_run16.bind (run row17503Orientation.signs 7 0x90a2a941a0419041a98091404098)) = box17503_9_gram704_run24 := by decide +kernel

private theorem box17503_9_gram704_run : box17503_9_gram703_left.bind (run row17503Orientation.signs 31 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a980a2859084954354a182a053a851a850a884a190a140a1a981a3814381a0818031) = box17503_9_gram704_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a980a2859084954354a182a053a851a850a884a190a140a1a981a3814381a0818031 box17503_9_gram704_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a980a2859084954354a182a053a851a850a8 box17503_9_gram704_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a980 box17503_9_gram704_run16_eq (box17503_9_gram704_run24_eq)))

def box17503_9_gram704 : Tree 11 := .close 31 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a980a2859084954354a182a053a851a850a884a190a140a1a981a3814381a0818031
private theorem box17503_9_gram704_checked : box17503_9_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram703_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram704_run (by decide +kernel)

private def box17503_9_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram703_right.bind (run row17503Orientation.signs 8 0x972121a772969276976292a172a121807296a28597a192a182a021a0a980a2857183908182a091a887a190a1a981a0818031))).map Grid.toRows)
private def box17503_9_gram705_run0 : Option (Grid 11) := box17503_9_gram705_run0Rows.map Grid.ofRows
private theorem box17503_9_gram705_run0_eq : (box17503_9_gram703_right.bind (run row17503Orientation.signs 8 0x972121a772969276976292a172a121807296a28597a192a182a021a0a980a2857183908182a091a887a190a1a981a0818031)) = box17503_9_gram705_run0 := by decide +kernel

private def box17503_9_gram705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram705_run0.bind (run row17503Orientation.signs 8 0x972121a772969276976292a172a121807296a28597a192a182a021a0a980a2857183))).map Grid.toRows)
private def box17503_9_gram705_run8 : Option (Grid 11) := box17503_9_gram705_run8Rows.map Grid.ofRows
private theorem box17503_9_gram705_run8_eq : (box17503_9_gram705_run0.bind (run row17503Orientation.signs 8 0x972121a772969276976292a172a121807296a28597a192a182a021a0a980a2857183)) = box17503_9_gram705_run8 := by decide +kernel

private def box17503_9_gram705_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram705_run8.bind (run row17503Orientation.signs 8 0x972121a772969276976292a172a121807296))).map Grid.toRows)
private def box17503_9_gram705_run16 : Option (Grid 11) := box17503_9_gram705_run16Rows.map Grid.ofRows
private theorem box17503_9_gram705_run16_eq : (box17503_9_gram705_run8.bind (run row17503Orientation.signs 8 0x972121a772969276976292a172a121807296)) = box17503_9_gram705_run16 := by decide +kernel

private def box17503_9_gram705_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram705_run16.bind (run row17503Orientation.signs 1 0x9721))).map Grid.toRows)
private def box17503_9_gram705_run24 : Option (Grid 11) := box17503_9_gram705_run24Rows.map Grid.ofRows
private theorem box17503_9_gram705_run24_eq : (box17503_9_gram705_run16.bind (run row17503Orientation.signs 1 0x9721)) = box17503_9_gram705_run24 := by decide +kernel

private theorem box17503_9_gram705_run : box17503_9_gram703_right.bind (run row17503Orientation.signs 25 0x972121a772969276976292a172a121807296a28597a192a182a021a0a980a2857183908182a091a887a190a1a981a0818031) = box17503_9_gram705_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x972121a772969276976292a172a121807296a28597a192a182a021a0a980a2857183908182a091a887a190a1a981a0818031 box17503_9_gram705_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x972121a772969276976292a172a121807296a28597a192a182a021a0a980a2857183 box17503_9_gram705_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x972121a772969276976292a172a121807296 box17503_9_gram705_run16_eq (box17503_9_gram705_run24_eq)))

def box17503_9_gram705 : Tree 11 := .close 25 0x972121a772969276976292a172a121807296a28597a192a182a021a0a980a2857183908182a091a887a190a1a981a0818031
private theorem box17503_9_gram705_checked : box17503_9_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram703_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram705_run (by decide +kernel)

def box17503_9_gram703 : Tree 11 := .split 4 0xa031903191a8a381 1 8 (137542440410966) box17503_9_gram704 box17503_9_gram705
private theorem box17503_9_gram703_checked : box17503_9_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram699_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram703_run box17503_9_gram703_left_eq box17503_9_gram703_right_eq box17503_9_gram704_checked box17503_9_gram705_checked

def box17503_9_gram699 : Tree 11 := .split 2 0x91a451a4 8 10 (-135645544046629) box17503_9_gram700 box17503_9_gram703
private theorem box17503_9_gram699_checked : box17503_9_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram691_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram699_run box17503_9_gram699_left_eq box17503_9_gram699_right_eq box17503_9_gram700_checked box17503_9_gram703_checked

def box17503_9_gram691 : Tree 11 := .split 1 0x9381 1 10 (110497207829156) box17503_9_gram692 box17503_9_gram699
private theorem box17503_9_gram691_checked : box17503_9_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram679_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram691_run box17503_9_gram691_left_eq box17503_9_gram691_right_eq box17503_9_gram692_checked box17503_9_gram699_checked

def box17503_9_gram679 : Tree 11 := .split 3 0x82a5a28584a1 1 8 (125347651575098) box17503_9_gram680 box17503_9_gram691
private theorem box17503_9_gram679_checked : box17503_9_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram678_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram679_run box17503_9_gram679_left_eq box17503_9_gram679_right_eq box17503_9_gram680_checked box17503_9_gram691_checked

private theorem box17503_9_gram706_run : box17503_9_gram678_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram678_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram678_right

private def box17503_9_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram678_right 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram706_left : Option (Grid 11) := box17503_9_gram706_leftRows.map Grid.ofRows
private theorem box17503_9_gram706_left_eq : splitChild? row17503Orientation.signs box17503_9_gram678_right 0 0 1 8 (125347651575098) false = box17503_9_gram706_left := by decide +kernel

private def box17503_9_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram678_right 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram706_right : Option (Grid 11) := box17503_9_gram706_rightRows.map Grid.ofRows
private theorem box17503_9_gram706_right_eq : splitChild? row17503Orientation.signs box17503_9_gram678_right 0 0 1 8 (125347651575098) true = box17503_9_gram706_right := by decide +kernel

private def box17503_9_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram706_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_9_gram707_run0 : Option (Grid 11) := box17503_9_gram707_run0Rows.map Grid.ofRows
private theorem box17503_9_gram707_run0_eq : (box17503_9_gram706_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_9_gram707_run0 := by decide +kernel

private theorem box17503_9_gram707_run : box17503_9_gram706_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_9_gram707_run0 :=
  box17503_9_gram707_run0_eq

private def box17503_9_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram707_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram707_left : Option (Grid 11) := box17503_9_gram707_leftRows.map Grid.ofRows
private theorem box17503_9_gram707_left_eq : splitChild? row17503Orientation.signs box17503_9_gram707_run0 0 0 1 10 (110497207829156) false = box17503_9_gram707_left := by decide +kernel

private def box17503_9_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram707_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram707_right : Option (Grid 11) := box17503_9_gram707_rightRows.map Grid.ofRows
private theorem box17503_9_gram707_right_eq : splitChild? row17503Orientation.signs box17503_9_gram707_run0 0 0 1 10 (110497207829156) true = box17503_9_gram707_right := by decide +kernel

private def box17503_9_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram707_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285728582a0a087a28575a182a1a9819781a2518731703170a851879184718387a175a184a075a851a887a384a1a381a0814081))).map Grid.toRows)
private def box17503_9_gram708_run0 : Option (Grid 11) := box17503_9_gram708_run0Rows.map Grid.ofRows
private theorem box17503_9_gram708_run0_eq : (box17503_9_gram707_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285728582a0a087a28575a182a1a9819781a2518731703170a851879184718387a175a184a075a851a887a384a1a381a0814081)) = box17503_9_gram708_run0 := by decide +kernel

private def box17503_9_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram708_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728582a0a087a28575a182a1a9819781a2518731703170a851879184718387a175a1))).map Grid.toRows)
private def box17503_9_gram708_run8 : Option (Grid 11) := box17503_9_gram708_run8Rows.map Grid.ofRows
private theorem box17503_9_gram708_run8_eq : (box17503_9_gram708_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728582a0a087a28575a182a1a9819781a2518731703170a851879184718387a175a1)) = box17503_9_gram708_run8 := by decide +kernel

private def box17503_9_gram708_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram708_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285728582a0a087a28575a182a1a9819781a251))).map Grid.toRows)
private def box17503_9_gram708_run16 : Option (Grid 11) := box17503_9_gram708_run16Rows.map Grid.ofRows
private theorem box17503_9_gram708_run16_eq : (box17503_9_gram708_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285728582a0a087a28575a182a1a9819781a251)) = box17503_9_gram708_run16 := by decide +kernel

private def box17503_9_gram708_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram708_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285))).map Grid.toRows)
private def box17503_9_gram708_run24 : Option (Grid 11) := box17503_9_gram708_run24Rows.map Grid.ofRows
private theorem box17503_9_gram708_run24_eq : (box17503_9_gram708_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285)) = box17503_9_gram708_run24 := by decide +kernel

private theorem box17503_9_gram708_run : box17503_9_gram707_left.bind (run row17503Orientation.signs 29 0xa21021a99276a285728582a0a087a28575a182a1a9819781a2518731703170a851879184718387a175a184a075a851a887a384a1a381a0814081) = box17503_9_gram708_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa21021a99276a285728582a0a087a28575a182a1a9819781a2518731703170a851879184718387a175a184a075a851a887a384a1a381a0814081 box17503_9_gram708_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a285728582a0a087a28575a182a1a9819781a2518731703170a851879184718387a175a1 box17503_9_gram708_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a285728582a0a087a28575a182a1a9819781a251 box17503_9_gram708_run16_eq (box17503_9_gram708_run24_eq)))

def box17503_9_gram708 : Tree 11 := .close 29 0xa21021a99276a285728582a0a087a28575a182a1a9819781a2518731703170a851879184718387a175a184a075a851a887a384a1a381a0814081
private theorem box17503_9_gram708_checked : box17503_9_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram707_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram708_run (by decide +kernel)

private def box17503_9_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram707_right.bind (run row17503Orientation.signs 4 0x408151a484a1a041))).map Grid.toRows)
private def box17503_9_gram709_run0 : Option (Grid 11) := box17503_9_gram709_run0Rows.map Grid.ofRows
private theorem box17503_9_gram709_run0_eq : (box17503_9_gram707_right.bind (run row17503Orientation.signs 4 0x408151a484a1a041)) = box17503_9_gram709_run0 := by decide +kernel

private theorem box17503_9_gram709_run : box17503_9_gram707_right.bind (run row17503Orientation.signs 4 0x408151a484a1a041) = box17503_9_gram709_run0 :=
  box17503_9_gram709_run0_eq

private def box17503_9_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram709_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram709_left : Option (Grid 11) := box17503_9_gram709_leftRows.map Grid.ofRows
private theorem box17503_9_gram709_left_eq : splitChild? row17503Orientation.signs box17503_9_gram709_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram709_left := by decide +kernel

private def box17503_9_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram709_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram709_right : Option (Grid 11) := box17503_9_gram709_rightRows.map Grid.ofRows
private theorem box17503_9_gram709_right_eq : splitChild? row17503Orientation.signs box17503_9_gram709_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram709_right := by decide +kernel

private def box17503_9_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram709_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285728575a1a9819781873182a082a59184718387a1a25184a075a851a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_9_gram710_run0 : Option (Grid 11) := box17503_9_gram710_run0Rows.map Grid.ofRows
private theorem box17503_9_gram710_run0_eq : (box17503_9_gram709_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285728575a1a9819781873182a082a59184718387a1a25184a075a851a887a3a381a081408184a0)) = box17503_9_gram710_run0 := by decide +kernel

private def box17503_9_gram710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram710_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285728575a1a9819781873182a082a59184718387a1a251))).map Grid.toRows)
private def box17503_9_gram710_run8 : Option (Grid 11) := box17503_9_gram710_run8Rows.map Grid.ofRows
private theorem box17503_9_gram710_run8_eq : (box17503_9_gram710_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285728575a1a9819781873182a082a59184718387a1a251)) = box17503_9_gram710_run8 := by decide +kernel

private def box17503_9_gram710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram710_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285728575a1a981))).map Grid.toRows)
private def box17503_9_gram710_run16 : Option (Grid 11) := box17503_9_gram710_run16Rows.map Grid.ofRows
private theorem box17503_9_gram710_run16_eq : (box17503_9_gram710_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285728575a1a981)) = box17503_9_gram710_run16 := by decide +kernel

private def box17503_9_gram710_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram710_run16.bind (run row17503Orientation.signs 2 0x21802130))).map Grid.toRows)
private def box17503_9_gram710_run24 : Option (Grid 11) := box17503_9_gram710_run24Rows.map Grid.ofRows
private theorem box17503_9_gram710_run24_eq : (box17503_9_gram710_run16.bind (run row17503Orientation.signs 2 0x21802130)) = box17503_9_gram710_run24 := by decide +kernel

private theorem box17503_9_gram710_run : box17503_9_gram709_left.bind (run row17503Orientation.signs 26 0x218021308210321021a99276a285728575a1a9819781873182a082a59184718387a1a25184a075a851a887a3a381a081408184a0) = box17503_9_gram710_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x218021308210321021a99276a285728575a1a9819781873182a082a59184718387a1a25184a075a851a887a3a381a081408184a0 box17503_9_gram710_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x218021308210321021a99276a285728575a1a9819781873182a082a59184718387a1a251 box17503_9_gram710_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x218021308210321021a99276a285728575a1a981 box17503_9_gram710_run16_eq (box17503_9_gram710_run24_eq)))

def box17503_9_gram710 : Tree 11 := .close 26 0x218021308210321021a99276a285728575a1a9819781873182a082a59184718387a1a25184a075a851a887a3a381a081408184a0
private theorem box17503_9_gram710_checked : box17503_9_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram709_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram710_run (by decide +kernel)

private def box17503_9_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram709_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849543978193814381873184a082a09184718387a175a154a14081a25184a075a853a851a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_9_gram711_run0 : Option (Grid 11) := box17503_9_gram711_run0Rows.map Grid.ofRows
private theorem box17503_9_gram711_run0_eq : (box17503_9_gram709_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849543978193814381873184a082a09184718387a175a154a14081a25184a075a853a851a887a3a381a081408184a0)) = box17503_9_gram711_run0 := by decide +kernel

private def box17503_9_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram711_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849543978193814381873184a082a09184718387a175a154a14081a25184a0))).map Grid.toRows)
private def box17503_9_gram711_run8 : Option (Grid 11) := box17503_9_gram711_run8Rows.map Grid.ofRows
private theorem box17503_9_gram711_run8_eq : (box17503_9_gram711_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849543978193814381873184a082a09184718387a175a154a14081a25184a0)) = box17503_9_gram711_run8 := by decide +kernel

private def box17503_9_gram711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram711_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849543978193814381873184a082a0))).map Grid.toRows)
private def box17503_9_gram711_run16 : Option (Grid 11) := box17503_9_gram711_run16Rows.map Grid.ofRows
private theorem box17503_9_gram711_run16_eq : (box17503_9_gram711_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849543978193814381873184a082a0)) = box17503_9_gram711_run16 := by decide +kernel

private def box17503_9_gram711_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram711_run16.bind (run row17503Orientation.signs 7 0x21a7219772969276a28592857285))).map Grid.toRows)
private def box17503_9_gram711_run24 : Option (Grid 11) := box17503_9_gram711_run24Rows.map Grid.ofRows
private theorem box17503_9_gram711_run24_eq : (box17503_9_gram711_run16.bind (run row17503Orientation.signs 7 0x21a7219772969276a28592857285)) = box17503_9_gram711_run24 := by decide +kernel

private theorem box17503_9_gram711_run : box17503_9_gram709_right.bind (run row17503Orientation.signs 31 0x21a7219772969276a2859285728591849543978193814381873184a082a09184718387a175a154a14081a25184a075a853a851a887a3a381a081408184a0) = box17503_9_gram711_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a7219772969276a2859285728591849543978193814381873184a082a09184718387a175a154a14081a25184a075a853a851a887a3a381a081408184a0 box17503_9_gram711_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276a2859285728591849543978193814381873184a082a09184718387a175a154a14081a25184a0 box17503_9_gram711_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276a2859285728591849543978193814381873184a082a0 box17503_9_gram711_run16_eq (box17503_9_gram711_run24_eq)))

def box17503_9_gram711 : Tree 11 := .close 31 0x21a7219772969276a2859285728591849543978193814381873184a082a09184718387a175a154a14081a25184a075a853a851a887a3a381a081408184a0
private theorem box17503_9_gram711_checked : box17503_9_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram709_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram711_run (by decide +kernel)

def box17503_9_gram709 : Tree 11 := .split 4 0x408151a484a1a041 8 10 (-110497207829158) box17503_9_gram710 box17503_9_gram711
private theorem box17503_9_gram709_checked : box17503_9_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram707_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram709_run box17503_9_gram709_left_eq box17503_9_gram709_right_eq box17503_9_gram710_checked box17503_9_gram711_checked

def box17503_9_gram707 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (110497207829156) box17503_9_gram708 box17503_9_gram709
private theorem box17503_9_gram707_checked : box17503_9_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram706_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram707_run box17503_9_gram707_left_eq box17503_9_gram707_right_eq box17503_9_gram708_checked box17503_9_gram709_checked

private def box17503_9_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram706_right.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_9_gram712_run0 : Option (Grid 11) := box17503_9_gram712_run0Rows.map Grid.ofRows
private theorem box17503_9_gram712_run0_eq : (box17503_9_gram706_right.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_9_gram712_run0 := by decide +kernel

private theorem box17503_9_gram712_run : box17503_9_gram706_right.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_9_gram712_run0 :=
  box17503_9_gram712_run0_eq

private def box17503_9_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram712_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram712_left : Option (Grid 11) := box17503_9_gram712_leftRows.map Grid.ofRows
private theorem box17503_9_gram712_left_eq : splitChild? row17503Orientation.signs box17503_9_gram712_run0 0 0 1 10 (110497207829156) false = box17503_9_gram712_left := by decide +kernel

private def box17503_9_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram712_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram712_right : Option (Grid 11) := box17503_9_gram712_rightRows.map Grid.ofRows
private theorem box17503_9_gram712_right_eq : splitChild? row17503Orientation.signs box17503_9_gram712_run0 0 0 1 10 (110497207829156) true = box17503_9_gram712_right := by decide +kernel

private theorem box17503_9_gram713_run : box17503_9_gram712_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram712_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram712_left

private def box17503_9_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram712_left 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram713_left : Option (Grid 11) := box17503_9_gram713_leftRows.map Grid.ofRows
private theorem box17503_9_gram713_left_eq : splitChild? row17503Orientation.signs box17503_9_gram712_left 0 0 8 10 (-110497207829158) false = box17503_9_gram713_left := by decide +kernel

private def box17503_9_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram712_left 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram713_right : Option (Grid 11) := box17503_9_gram713_rightRows.map Grid.ofRows
private theorem box17503_9_gram713_right_eq : splitChild? row17503Orientation.signs box17503_9_gram712_left 0 0 8 10 (-110497207829158) true = box17503_9_gram713_right := by decide +kernel

private def box17503_9_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram713_left.bind (run row17503Orientation.signs 8 0x9084409390a2a9429342a04292a142a190a19381a94142989276a28591a292a172a182a021a0a28582a042a0a980a285904182a082a543814081a25151a8918484a1a081))).map Grid.toRows)
private def box17503_9_gram714_run0 : Option (Grid 11) := box17503_9_gram714_run0Rows.map Grid.ofRows
private theorem box17503_9_gram714_run0_eq : (box17503_9_gram713_left.bind (run row17503Orientation.signs 8 0x9084409390a2a9429342a04292a142a190a19381a94142989276a28591a292a172a182a021a0a28582a042a0a980a285904182a082a543814081a25151a8918484a1a081)) = box17503_9_gram714_run0 := by decide +kernel

private def box17503_9_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram714_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a9429342a04292a142a190a19381a94142989276a28591a292a172a182a021a0a28582a042a0a980a285904182a0))).map Grid.toRows)
private def box17503_9_gram714_run8 : Option (Grid 11) := box17503_9_gram714_run8Rows.map Grid.ofRows
private theorem box17503_9_gram714_run8_eq : (box17503_9_gram714_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a9429342a04292a142a190a19381a94142989276a28591a292a172a182a021a0a28582a042a0a980a285904182a0)) = box17503_9_gram714_run8 := by decide +kernel

private def box17503_9_gram714_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram714_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a9429342a04292a142a190a19381a94142989276a28591a292a172a182a0))).map Grid.toRows)
private def box17503_9_gram714_run16 : Option (Grid 11) := box17503_9_gram714_run16Rows.map Grid.ofRows
private theorem box17503_9_gram714_run16_eq : (box17503_9_gram714_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a9429342a04292a142a190a19381a94142989276a28591a292a172a182a0)) = box17503_9_gram714_run16 := by decide +kernel

private def box17503_9_gram714_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram714_run16.bind (run row17503Orientation.signs 8 0x9084409390a2a9429342a04292a142a190a19381))).map Grid.toRows)
private def box17503_9_gram714_run24 : Option (Grid 11) := box17503_9_gram714_run24Rows.map Grid.ofRows
private theorem box17503_9_gram714_run24_eq : (box17503_9_gram714_run16.bind (run row17503Orientation.signs 8 0x9084409390a2a9429342a04292a142a190a19381)) = box17503_9_gram714_run24 := by decide +kernel

private def box17503_9_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram714_run24.bind (run row17503Orientation.signs 2 0x90844093))).map Grid.toRows)
private def box17503_9_gram714_run32 : Option (Grid 11) := box17503_9_gram714_run32Rows.map Grid.ofRows
private theorem box17503_9_gram714_run32_eq : (box17503_9_gram714_run24.bind (run row17503Orientation.signs 2 0x90844093)) = box17503_9_gram714_run32 := by decide +kernel

private theorem box17503_9_gram714_run : box17503_9_gram713_left.bind (run row17503Orientation.signs 34 0x9084409390a2a9429342a04292a142a190a19381a94142989276a28591a292a172a182a021a0a28582a042a0a980a285904182a082a543814081a25151a8918484a1a081) = box17503_9_gram714_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9084409390a2a9429342a04292a142a190a19381a94142989276a28591a292a172a182a021a0a28582a042a0a980a285904182a082a543814081a25151a8918484a1a081 box17503_9_gram714_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9084409390a2a9429342a04292a142a190a19381a94142989276a28591a292a172a182a021a0a28582a042a0a980a285904182a0 box17503_9_gram714_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9084409390a2a9429342a04292a142a190a19381a94142989276a28591a292a172a182a0 box17503_9_gram714_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9084409390a2a9429342a04292a142a190a19381 box17503_9_gram714_run24_eq (box17503_9_gram714_run32_eq))))

def box17503_9_gram714 : Tree 11 := .close 34 0x9084409390a2a9429342a04292a142a190a19381a94142989276a28591a292a172a182a021a0a28582a042a0a980a285904182a082a543814081a25151a8918484a1a081
private theorem box17503_9_gram714_checked : box17503_9_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram713_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram714_run (by decide +kernel)

private def box17503_9_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram713_right.bind (run row17503Orientation.signs 8 0xa421429821a772969276a28592a172a1a981978182a042a021a0a285918484a082a087a14081a25151a887a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram715_run0 : Option (Grid 11) := box17503_9_gram715_run0Rows.map Grid.ofRows
private theorem box17503_9_gram715_run0_eq : (box17503_9_gram713_right.bind (run row17503Orientation.signs 8 0xa421429821a772969276a28592a172a1a981978182a042a021a0a285918484a082a087a14081a25151a887a384a1a381a081)) = box17503_9_gram715_run0 := by decide +kernel

private def box17503_9_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram715_run0.bind (run row17503Orientation.signs 8 0xa421429821a772969276a28592a172a1a981978182a042a021a0a285918484a082a0))).map Grid.toRows)
private def box17503_9_gram715_run8 : Option (Grid 11) := box17503_9_gram715_run8Rows.map Grid.ofRows
private theorem box17503_9_gram715_run8_eq : (box17503_9_gram715_run0.bind (run row17503Orientation.signs 8 0xa421429821a772969276a28592a172a1a981978182a042a021a0a285918484a082a0)) = box17503_9_gram715_run8 := by decide +kernel

private def box17503_9_gram715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram715_run8.bind (run row17503Orientation.signs 8 0xa421429821a772969276a28592a172a1a981))).map Grid.toRows)
private def box17503_9_gram715_run16 : Option (Grid 11) := box17503_9_gram715_run16Rows.map Grid.ofRows
private theorem box17503_9_gram715_run16_eq : (box17503_9_gram715_run8.bind (run row17503Orientation.signs 8 0xa421429821a772969276a28592a172a1a981)) = box17503_9_gram715_run16 := by decide +kernel

private def box17503_9_gram715_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram715_run16.bind (run row17503Orientation.signs 1 0xa421))).map Grid.toRows)
private def box17503_9_gram715_run24 : Option (Grid 11) := box17503_9_gram715_run24Rows.map Grid.ofRows
private theorem box17503_9_gram715_run24_eq : (box17503_9_gram715_run16.bind (run row17503Orientation.signs 1 0xa421)) = box17503_9_gram715_run24 := by decide +kernel

private theorem box17503_9_gram715_run : box17503_9_gram713_right.bind (run row17503Orientation.signs 25 0xa421429821a772969276a28592a172a1a981978182a042a021a0a285918484a082a087a14081a25151a887a384a1a381a081) = box17503_9_gram715_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa421429821a772969276a28592a172a1a981978182a042a021a0a285918484a082a087a14081a25151a887a384a1a381a081 box17503_9_gram715_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa421429821a772969276a28592a172a1a981978182a042a021a0a285918484a082a0 box17503_9_gram715_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa421429821a772969276a28592a172a1a981 box17503_9_gram715_run16_eq (box17503_9_gram715_run24_eq)))

def box17503_9_gram715 : Tree 11 := .close 25 0xa421429821a772969276a28592a172a1a981978182a042a021a0a285918484a082a087a14081a25151a887a384a1a381a081
private theorem box17503_9_gram715_checked : box17503_9_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram713_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram715_run (by decide +kernel)

def box17503_9_gram713 : Tree 11 := .split 0 0x0 8 10 (-110497207829158) box17503_9_gram714 box17503_9_gram715
private theorem box17503_9_gram713_checked : box17503_9_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram712_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram713_run box17503_9_gram713_left_eq box17503_9_gram713_right_eq box17503_9_gram714_checked box17503_9_gram715_checked

private def box17503_9_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram712_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_9_gram716_run0 : Option (Grid 11) := box17503_9_gram716_run0Rows.map Grid.ofRows
private theorem box17503_9_gram716_run0_eq : (box17503_9_gram712_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_9_gram716_run0 := by decide +kernel

private theorem box17503_9_gram716_run : box17503_9_gram712_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_9_gram716_run0 :=
  box17503_9_gram716_run0_eq

private def box17503_9_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram716_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram716_left : Option (Grid 11) := box17503_9_gram716_leftRows.map Grid.ofRows
private theorem box17503_9_gram716_left_eq : splitChild? row17503Orientation.signs box17503_9_gram716_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram716_left := by decide +kernel

private def box17503_9_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram716_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram716_right : Option (Grid 11) := box17503_9_gram716_rightRows.map Grid.ofRows
private theorem box17503_9_gram716_right_eq : splitChild? row17503Orientation.signs box17503_9_gram716_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram716_right := by decide +kernel

private def box17503_9_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram716_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a8a081))).map Grid.toRows)
private def box17503_9_gram717_run0 : Option (Grid 11) := box17503_9_gram717_run0Rows.map Grid.ofRows
private theorem box17503_9_gram717_run0_eq : (box17503_9_gram716_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a8a081)) = box17503_9_gram717_run0 := by decide +kernel

private def box17503_9_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram717_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859031))).map Grid.toRows)
private def box17503_9_gram717_run8 : Option (Grid 11) := box17503_9_gram717_run8Rows.map Grid.ofRows
private theorem box17503_9_gram717_run8_eq : (box17503_9_gram717_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859031)) = box17503_9_gram717_run8 := by decide +kernel

private theorem box17503_9_gram717_run : box17503_9_gram716_left.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a8a081) = box17503_9_gram717_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a8a081 box17503_9_gram717_run0_eq (box17503_9_gram717_run8_eq)

private def box17503_9_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram717_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram717_left : Option (Grid 11) := box17503_9_gram717_leftRows.map Grid.ofRows
private theorem box17503_9_gram717_left_eq : splitChild? row17503Orientation.signs box17503_9_gram717_run8 0 0 1 8 (137542440410966) false = box17503_9_gram717_left := by decide +kernel

private def box17503_9_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram717_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram717_right : Option (Grid 11) := box17503_9_gram717_rightRows.map Grid.ofRows
private theorem box17503_9_gram717_right_eq : splitChild? row17503Orientation.signs box17503_9_gram717_run8 0 0 1 8 (137542440410966) true = box17503_9_gram717_right := by decide +kernel

private def box17503_9_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram717_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a98050a890849083954384a193814381a08140818031))).map Grid.toRows)
private def box17503_9_gram718_run0 : Option (Grid 11) := box17503_9_gram718_run0Rows.map Grid.ofRows
private theorem box17503_9_gram718_run0_eq : (box17503_9_gram717_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a98050a890849083954384a193814381a08140818031)) = box17503_9_gram718_run0 := by decide +kernel

private def box17503_9_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram718_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a98050a89084))).map Grid.toRows)
private def box17503_9_gram718_run8 : Option (Grid 11) := box17503_9_gram718_run8Rows.map Grid.ofRows
private theorem box17503_9_gram718_run8_eq : (box17503_9_gram718_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a98050a89084)) = box17503_9_gram718_run8 := by decide +kernel

private def box17503_9_gram718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram718_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram718_run16 : Option (Grid 11) := box17503_9_gram718_run16Rows.map Grid.ofRows
private theorem box17503_9_gram718_run16_eq : (box17503_9_gram718_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram718_run16 := by decide +kernel

private theorem box17503_9_gram718_run : box17503_9_gram717_left.bind (run row17503Orientation.signs 17 0x809490a2905292a1408121a0a98050a890849083954384a193814381a08140818031) = box17503_9_gram718_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1408121a0a98050a890849083954384a193814381a08140818031 box17503_9_gram718_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1408121a0a98050a89084 box17503_9_gram718_run8_eq (box17503_9_gram718_run16_eq))

def box17503_9_gram718 : Tree 11 := .close 17 0x809490a2905292a1408121a0a98050a890849083954384a193814381a08140818031
private theorem box17503_9_gram718_checked : box17503_9_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram717_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram718_run (by decide +kernel)

private def box17503_9_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram717_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1408121a0a98050a89084954384a190a140a1a98193814381a0818031))).map Grid.toRows)
private def box17503_9_gram719_run0 : Option (Grid 11) := box17503_9_gram719_run0Rows.map Grid.ofRows
private theorem box17503_9_gram719_run0_eq : (box17503_9_gram717_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1408121a0a98050a89084954384a190a140a1a98193814381a0818031)) = box17503_9_gram719_run0 := by decide +kernel

private def box17503_9_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram719_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1408121a0a98050a890849543))).map Grid.toRows)
private def box17503_9_gram719_run8 : Option (Grid 11) := box17503_9_gram719_run8Rows.map Grid.ofRows
private theorem box17503_9_gram719_run8_eq : (box17503_9_gram719_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1408121a0a98050a890849543)) = box17503_9_gram719_run8 := by decide +kernel

private def box17503_9_gram719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram719_run8.bind (run row17503Orientation.signs 2 0x409890a2))).map Grid.toRows)
private def box17503_9_gram719_run16 : Option (Grid 11) := box17503_9_gram719_run16Rows.map Grid.ofRows
private theorem box17503_9_gram719_run16_eq : (box17503_9_gram719_run8.bind (run row17503Orientation.signs 2 0x409890a2)) = box17503_9_gram719_run16 := by decide +kernel

private theorem box17503_9_gram719_run : box17503_9_gram717_right.bind (run row17503Orientation.signs 18 0x409890a2905292a1408121a0a98050a89084954384a190a140a1a98193814381a0818031) = box17503_9_gram719_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x409890a2905292a1408121a0a98050a89084954384a190a140a1a98193814381a0818031 box17503_9_gram719_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x409890a2905292a1408121a0a98050a890849543 box17503_9_gram719_run8_eq (box17503_9_gram719_run16_eq))

def box17503_9_gram719 : Tree 11 := .close 18 0x409890a2905292a1408121a0a98050a89084954384a190a140a1a98193814381a0818031
private theorem box17503_9_gram719_checked : box17503_9_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram717_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram719_run (by decide +kernel)

def box17503_9_gram717 : Tree 11 := .split 14 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a8a081 1 8 (137542440410966) box17503_9_gram718 box17503_9_gram719
private theorem box17503_9_gram717_checked : box17503_9_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram716_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram717_run box17503_9_gram717_left_eq box17503_9_gram717_right_eq box17503_9_gram718_checked box17503_9_gram719_checked

private def box17503_9_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram716_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a2a941927691a272a19276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a8918484a1a081))).map Grid.toRows)
private def box17503_9_gram720_run0 : Option (Grid 11) := box17503_9_gram720_run0Rows.map Grid.ofRows
private theorem box17503_9_gram720_run0_eq : (box17503_9_gram716_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a2a941927691a272a19276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a8918484a1a081)) = box17503_9_gram720_run0 := by decide +kernel

private def box17503_9_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram720_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a2a941927691a272a19276a28572a182a021a0a28582a0a980a2859041))).map Grid.toRows)
private def box17503_9_gram720_run8 : Option (Grid 11) := box17503_9_gram720_run8Rows.map Grid.ofRows
private theorem box17503_9_gram720_run8_eq : (box17503_9_gram720_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a2a941927691a272a19276a28572a182a021a0a28582a0a980a2859041)) = box17503_9_gram720_run8 := by decide +kernel

private def box17503_9_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram720_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a2a941927691a272a19276a285))).map Grid.toRows)
private def box17503_9_gram720_run16 : Option (Grid 11) := box17503_9_gram720_run16Rows.map Grid.ofRows
private theorem box17503_9_gram720_run16_eq : (box17503_9_gram720_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94191a2a941927691a272a19276a285)) = box17503_9_gram720_run16 := by decide +kernel

private def box17503_9_gram720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram720_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_9_gram720_run24 : Option (Grid 11) := box17503_9_gram720_run24Rows.map Grid.ofRows
private theorem box17503_9_gram720_run24_eq : (box17503_9_gram720_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_9_gram720_run24 := by decide +kernel

private theorem box17503_9_gram720_run : box17503_9_gram716_right.bind (run row17503Orientation.signs 28 0x809490a2905292a1a94191a2a941927691a272a19276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a8918484a1a081) = box17503_9_gram720_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a2905292a1a94191a2a941927691a272a19276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a8918484a1a081 box17503_9_gram720_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a1a94191a2a941927691a272a19276a28572a182a021a0a28582a0a980a2859041 box17503_9_gram720_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a1a94191a2a941927691a272a19276a285 box17503_9_gram720_run16_eq (box17503_9_gram720_run24_eq)))

def box17503_9_gram720 : Tree 11 := .close 28 0x809490a2905292a1a94191a2a941927691a272a19276a28572a182a021a0a28582a0a980a285904182a04081a25151a850a8918484a1a081
private theorem box17503_9_gram720_checked : box17503_9_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram716_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram720_run (by decide +kernel)

def box17503_9_gram716 : Tree 11 := .split 2 0x91a451a4 8 10 (-110497207829158) box17503_9_gram717 box17503_9_gram720
private theorem box17503_9_gram716_checked : box17503_9_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram712_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram716_run box17503_9_gram716_left_eq box17503_9_gram716_right_eq box17503_9_gram717_checked box17503_9_gram720_checked

def box17503_9_gram712 : Tree 11 := .split 4 0xa041408184a18031 1 10 (110497207829156) box17503_9_gram713 box17503_9_gram716
private theorem box17503_9_gram712_checked : box17503_9_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram706_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram712_run box17503_9_gram712_left_eq box17503_9_gram712_right_eq box17503_9_gram713_checked box17503_9_gram716_checked

def box17503_9_gram706 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram707 box17503_9_gram712
private theorem box17503_9_gram706_checked : box17503_9_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram678_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram706_run box17503_9_gram706_left_eq box17503_9_gram706_right_eq box17503_9_gram707_checked box17503_9_gram712_checked

def box17503_9_gram678 : Tree 11 := .split 0 0x0 8 10 (-123071375937893) box17503_9_gram679 box17503_9_gram706
theorem box17503_9_gram678_checked : box17503_9_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram677_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram678_run box17503_9_gram678_left_eq box17503_9_gram678_right_eq box17503_9_gram679_checked box17503_9_gram706_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
