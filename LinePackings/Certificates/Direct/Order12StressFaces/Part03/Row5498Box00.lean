module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5498 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5498_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5498Pattern row5498Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box5498_0_start : Option (Grid 12) := box5498_0_startRows.map Grid.ofRows
private theorem box5498_0_start_eq : (some (angleStart row5498Pattern row5498Cuts (203787883138514, 204157319045446))) = box5498_0_start := by decide +kernel

private def box5498_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_start.bind (run row5498Orientation.signs 8 0xb163716332612130321076b3326121303210b37676b3326140312130))).map Grid.toRows)
private def box5498_0_gram0_run0 : Option (Grid 12) := box5498_0_gram0_run0Rows.map Grid.ofRows
private theorem box5498_0_gram0_run0_eq : (box5498_0_start.bind (run row5498Orientation.signs 8 0xb163716332612130321076b3326121303210b37676b3326140312130)) = box5498_0_gram0_run0 := by decide +kernel

private def box5498_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram0_run0.bind (run row5498Orientation.signs 6 0xb163716332612130321076b3))).map Grid.toRows)
private def box5498_0_gram0_run8 : Option (Grid 12) := box5498_0_gram0_run8Rows.map Grid.ofRows
private theorem box5498_0_gram0_run8_eq : (box5498_0_gram0_run0.bind (run row5498Orientation.signs 6 0xb163716332612130321076b3)) = box5498_0_gram0_run8 := by decide +kernel

private theorem box5498_0_gram0_run : box5498_0_start.bind (run row5498Orientation.signs 14 0xb163716332612130321076b3326121303210b37676b3326140312130) = box5498_0_gram0_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0xb163716332612130321076b3326121303210b37676b3326140312130 box5498_0_gram0_run0_eq (box5498_0_gram0_run8_eq)

private def box5498_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram0_run8 0 0 2 8 (-108883598559678) false).map Grid.toRows)
private def box5498_0_gram0_left : Option (Grid 12) := box5498_0_gram0_leftRows.map Grid.ofRows
private theorem box5498_0_gram0_left_eq : splitChild? row5498Orientation.signs box5498_0_gram0_run8 0 0 2 8 (-108883598559678) false = box5498_0_gram0_left := by decide +kernel

private def box5498_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram0_run8 0 0 2 8 (-108883598559678) true).map Grid.toRows)
private def box5498_0_gram0_right : Option (Grid 12) := box5498_0_gram0_rightRows.map Grid.ofRows
private theorem box5498_0_gram0_right_eq : splitChild? row5498Orientation.signs box5498_0_gram0_run8 0 0 2 8 (-108883598559678) true = box5498_0_gram0_right := by decide +kernel

private def box5498_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram0_left.bind (run row5498Orientation.signs 8 0x726350623210213032103261213032106032326121303210326121303210))).map Grid.toRows)
private def box5498_0_gram1_run0 : Option (Grid 12) := box5498_0_gram1_run0Rows.map Grid.ofRows
private theorem box5498_0_gram1_run0_eq : (box5498_0_gram0_left.bind (run row5498Orientation.signs 8 0x726350623210213032103261213032106032326121303210326121303210)) = box5498_0_gram1_run0 := by decide +kernel

private def box5498_0_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram1_run0.bind (run row5498Orientation.signs 7 0x7263506232102130321032612130))).map Grid.toRows)
private def box5498_0_gram1_run8 : Option (Grid 12) := box5498_0_gram1_run8Rows.map Grid.ofRows
private theorem box5498_0_gram1_run8_eq : (box5498_0_gram1_run0.bind (run row5498Orientation.signs 7 0x7263506232102130321032612130)) = box5498_0_gram1_run8 := by decide +kernel

private theorem box5498_0_gram1_run : box5498_0_gram0_left.bind (run row5498Orientation.signs 15 0x726350623210213032103261213032106032326121303210326121303210) = box5498_0_gram1_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x726350623210213032103261213032106032326121303210326121303210 box5498_0_gram1_run0_eq (box5498_0_gram1_run8_eq)

private def box5498_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram1_run8 0 0 3 8 (108883598559678) false).map Grid.toRows)
private def box5498_0_gram1_left : Option (Grid 12) := box5498_0_gram1_leftRows.map Grid.ofRows
private theorem box5498_0_gram1_left_eq : splitChild? row5498Orientation.signs box5498_0_gram1_run8 0 0 3 8 (108883598559678) false = box5498_0_gram1_left := by decide +kernel

private def box5498_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram1_run8 0 0 3 8 (108883598559678) true).map Grid.toRows)
private def box5498_0_gram1_right : Option (Grid 12) := box5498_0_gram1_rightRows.map Grid.ofRows
private theorem box5498_0_gram1_right_eq : splitChild? row5498Orientation.signs box5498_0_gram1_run8 0 0 3 8 (108883598559678) true = box5498_0_gram1_right := by decide +kernel

private theorem box5498_0_gram2_run : box5498_0_gram1_left.bind (run row5498Orientation.signs 0 0x0) = box5498_0_gram1_left :=
  run_from_zero row5498Orientation.signs 0 box5498_0_gram1_left

private def box5498_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram1_left 0 0 2 8 (-156520458802562) false).map Grid.toRows)
private def box5498_0_gram2_left : Option (Grid 12) := box5498_0_gram2_leftRows.map Grid.ofRows
private theorem box5498_0_gram2_left_eq : splitChild? row5498Orientation.signs box5498_0_gram1_left 0 0 2 8 (-156520458802562) false = box5498_0_gram2_left := by decide +kernel

private def box5498_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram1_left 0 0 2 8 (-156520458802562) true).map Grid.toRows)
private def box5498_0_gram2_right : Option (Grid 12) := box5498_0_gram2_rightRows.map Grid.ofRows
private theorem box5498_0_gram2_right_eq : splitChild? row5498Orientation.signs box5498_0_gram1_left 0 0 2 8 (-156520458802562) true = box5498_0_gram2_right := by decide +kernel

private def box5498_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652))).map Grid.toRows)
private def box5498_0_gram3_run0 : Option (Grid 12) := box5498_0_gram3_run0Rows.map Grid.ofRows
private theorem box5498_0_gram3_run0_eq : (box5498_0_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652)) = box5498_0_gram3_run0 := by decide +kernel

private theorem box5498_0_gram3_run : box5498_0_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652) = box5498_0_gram3_run0 :=
  box5498_0_gram3_run0_eq

private def box5498_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram3_run0 0 0 3 8 (61246738316794) false).map Grid.toRows)
private def box5498_0_gram3_left : Option (Grid 12) := box5498_0_gram3_leftRows.map Grid.ofRows
private theorem box5498_0_gram3_left_eq : splitChild? row5498Orientation.signs box5498_0_gram3_run0 0 0 3 8 (61246738316794) false = box5498_0_gram3_left := by decide +kernel

private def box5498_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram3_run0 0 0 3 8 (61246738316794) true).map Grid.toRows)
private def box5498_0_gram3_right : Option (Grid 12) := box5498_0_gram3_rightRows.map Grid.ofRows
private theorem box5498_0_gram3_right_eq : splitChild? row5498Orientation.signs box5498_0_gram3_run0 0 0 3 8 (61246738316794) true = box5498_0_gram3_right := by decide +kernel

private def box5498_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram3_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_0_gram4_run0 : Option (Grid 12) := box5498_0_gram4_run0Rows.map Grid.ofRows
private theorem box5498_0_gram4_run0_eq : (box5498_0_gram3_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_0_gram4_run0 := by decide +kernel

private theorem box5498_0_gram4_run : box5498_0_gram3_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_0_gram4_run0 :=
  box5498_0_gram4_run0_eq

private def box5498_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram4_run0 0 0 2 3 (76634094997703) false).map Grid.toRows)
private def box5498_0_gram4_left : Option (Grid 12) := box5498_0_gram4_leftRows.map Grid.ofRows
private theorem box5498_0_gram4_left_eq : splitChild? row5498Orientation.signs box5498_0_gram4_run0 0 0 2 3 (76634094997703) false = box5498_0_gram4_left := by decide +kernel

private def box5498_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram4_run0 0 0 2 3 (76634094997703) true).map Grid.toRows)
private def box5498_0_gram4_right : Option (Grid 12) := box5498_0_gram4_rightRows.map Grid.ofRows
private theorem box5498_0_gram4_right_eq : splitChild? row5498Orientation.signs box5498_0_gram4_run0 0 0 2 3 (76634094997703) true = box5498_0_gram4_right := by decide +kernel

private def box5498_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram4_left.bind (run row5498Orientation.signs 3 0x532050626032))).map Grid.toRows)
private def box5498_0_gram5_run0 : Option (Grid 12) := box5498_0_gram5_run0Rows.map Grid.ofRows
private theorem box5498_0_gram5_run0_eq : (box5498_0_gram4_left.bind (run row5498Orientation.signs 3 0x532050626032)) = box5498_0_gram5_run0 := by decide +kernel

private theorem box5498_0_gram5_run : box5498_0_gram4_left.bind (run row5498Orientation.signs 3 0x532050626032) = box5498_0_gram5_run0 :=
  box5498_0_gram5_run0_eq

private def box5498_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram5_run0 0 0 2 8 (-180338888924004) false).map Grid.toRows)
private def box5498_0_gram5_left : Option (Grid 12) := box5498_0_gram5_leftRows.map Grid.ofRows
private theorem box5498_0_gram5_left_eq : splitChild? row5498Orientation.signs box5498_0_gram5_run0 0 0 2 8 (-180338888924004) false = box5498_0_gram5_left := by decide +kernel

private def box5498_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram5_run0 0 0 2 8 (-180338888924004) true).map Grid.toRows)
private def box5498_0_gram5_right : Option (Grid 12) := box5498_0_gram5_rightRows.map Grid.ofRows
private theorem box5498_0_gram5_right_eq : splitChild? row5498Orientation.signs box5498_0_gram5_run0 0 0 2 8 (-180338888924004) true = box5498_0_gram5_right := by decide +kernel

private def box5498_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram5_left.bind (run row5498Orientation.signs 8 0x8275758372835382835272313285718353828132))).map Grid.toRows)
private def box5498_0_gram6_run0 : Option (Grid 12) := box5498_0_gram6_run0Rows.map Grid.ofRows
private theorem box5498_0_gram6_run0_eq : (box5498_0_gram5_left.bind (run row5498Orientation.signs 8 0x8275758372835382835272313285718353828132)) = box5498_0_gram6_run0 := by decide +kernel

private def box5498_0_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram6_run0.bind (run row5498Orientation.signs 2 0x82757583))).map Grid.toRows)
private def box5498_0_gram6_run8 : Option (Grid 12) := box5498_0_gram6_run8Rows.map Grid.ofRows
private theorem box5498_0_gram6_run8_eq : (box5498_0_gram6_run0.bind (run row5498Orientation.signs 2 0x82757583)) = box5498_0_gram6_run8 := by decide +kernel

private theorem box5498_0_gram6_run : box5498_0_gram5_left.bind (run row5498Orientation.signs 10 0x8275758372835382835272313285718353828132) = box5498_0_gram6_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x8275758372835382835272313285718353828132 box5498_0_gram6_run0_eq (box5498_0_gram6_run8_eq)

def box5498_0_gram6 : Tree 12 := .close 10 0x8275758372835382835272313285718353828132
private theorem box5498_0_gram6_checked : box5498_0_gram6.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box5498_0_gram6_run (by decide +kernel)

private def box5498_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram5_right.bind (run row5498Orientation.signs 8 0x72312130728532857583718353828132))).map Grid.toRows)
private def box5498_0_gram7_run0 : Option (Grid 12) := box5498_0_gram7_run0Rows.map Grid.ofRows
private theorem box5498_0_gram7_run0_eq : (box5498_0_gram5_right.bind (run row5498Orientation.signs 8 0x72312130728532857583718353828132)) = box5498_0_gram7_run0 := by decide +kernel

private theorem box5498_0_gram7_run : box5498_0_gram5_right.bind (run row5498Orientation.signs 8 0x72312130728532857583718353828132) = box5498_0_gram7_run0 :=
  box5498_0_gram7_run0_eq

def box5498_0_gram7 : Tree 12 := .close 8 0x72312130728532857583718353828132
private theorem box5498_0_gram7_checked : box5498_0_gram7.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram7_run (by decide +kernel)

def box5498_0_gram5 : Tree 12 := .split 3 0x532050626032 2 8 (-180338888924004) box5498_0_gram6 box5498_0_gram7
private theorem box5498_0_gram5_checked : box5498_0_gram5.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram5_run box5498_0_gram5_left_eq box5498_0_gram5_right_eq box5498_0_gram6_checked box5498_0_gram7_checked

private def box5498_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram4_right.bind (run row5498Orientation.signs 8 0x403143815320321050628132603221303210213032102130))).map Grid.toRows)
private def box5498_0_gram8_run0 : Option (Grid 12) := box5498_0_gram8_run0Rows.map Grid.ofRows
private theorem box5498_0_gram8_run0_eq : (box5498_0_gram4_right.bind (run row5498Orientation.signs 8 0x403143815320321050628132603221303210213032102130)) = box5498_0_gram8_run0 := by decide +kernel

private def box5498_0_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram8_run0.bind (run row5498Orientation.signs 4 0x4031438153203210))).map Grid.toRows)
private def box5498_0_gram8_run8 : Option (Grid 12) := box5498_0_gram8_run8Rows.map Grid.ofRows
private theorem box5498_0_gram8_run8_eq : (box5498_0_gram8_run0.bind (run row5498Orientation.signs 4 0x4031438153203210)) = box5498_0_gram8_run8 := by decide +kernel

private theorem box5498_0_gram8_run : box5498_0_gram4_right.bind (run row5498Orientation.signs 12 0x403143815320321050628132603221303210213032102130) = box5498_0_gram8_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x403143815320321050628132603221303210213032102130 box5498_0_gram8_run0_eq (box5498_0_gram8_run8_eq)

private def box5498_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram8_run8 0 0 2 8 (-180338888924004) false).map Grid.toRows)
private def box5498_0_gram8_left : Option (Grid 12) := box5498_0_gram8_leftRows.map Grid.ofRows
private theorem box5498_0_gram8_left_eq : splitChild? row5498Orientation.signs box5498_0_gram8_run8 0 0 2 8 (-180338888924004) false = box5498_0_gram8_left := by decide +kernel

private def box5498_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram8_run8 0 0 2 8 (-180338888924004) true).map Grid.toRows)
private def box5498_0_gram8_right : Option (Grid 12) := box5498_0_gram8_rightRows.map Grid.ofRows
private theorem box5498_0_gram8_right_eq : splitChild? row5498Orientation.signs box5498_0_gram8_run8 0 0 2 8 (-180338888924004) true = box5498_0_gram8_right := by decide +kernel

private def box5498_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram8_left.bind (run row5498Orientation.signs 8 0xb261b2414230b1848143b1624321b47042834031432142b8b285b4707483b582b062b2854285b582))).map Grid.toRows)
private def box5498_0_gram9_run0 : Option (Grid 12) := box5498_0_gram9_run0Rows.map Grid.ofRows
private theorem box5498_0_gram9_run0_eq : (box5498_0_gram8_left.bind (run row5498Orientation.signs 8 0xb261b2414230b1848143b1624321b47042834031432142b8b285b4707483b582b062b2854285b582)) = box5498_0_gram9_run0 := by decide +kernel

private def box5498_0_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram9_run0.bind (run row5498Orientation.signs 8 0xb261b2414230b1848143b1624321b47042834031432142b8))).map Grid.toRows)
private def box5498_0_gram9_run8 : Option (Grid 12) := box5498_0_gram9_run8Rows.map Grid.ofRows
private theorem box5498_0_gram9_run8_eq : (box5498_0_gram9_run0.bind (run row5498Orientation.signs 8 0xb261b2414230b1848143b1624321b47042834031432142b8)) = box5498_0_gram9_run8 := by decide +kernel

private def box5498_0_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram9_run8.bind (run row5498Orientation.signs 4 0xb261b2414230b184))).map Grid.toRows)
private def box5498_0_gram9_run16 : Option (Grid 12) := box5498_0_gram9_run16Rows.map Grid.ofRows
private theorem box5498_0_gram9_run16_eq : (box5498_0_gram9_run8.bind (run row5498Orientation.signs 4 0xb261b2414230b184)) = box5498_0_gram9_run16 := by decide +kernel

private theorem box5498_0_gram9_run : box5498_0_gram8_left.bind (run row5498Orientation.signs 20 0xb261b2414230b1848143b1624321b47042834031432142b8b285b4707483b582b062b2854285b582) = box5498_0_gram9_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0xb261b2414230b1848143b1624321b47042834031432142b8b285b4707483b582b062b2854285b582 box5498_0_gram9_run0_eq (run_from_eq row5498Orientation.signs 8 4 0xb261b2414230b1848143b1624321b47042834031432142b8 box5498_0_gram9_run8_eq (box5498_0_gram9_run16_eq))

def box5498_0_gram9 : Tree 12 := .close 20 0xb261b2414230b1848143b1624321b47042834031432142b8b285b4707483b582b062b2854285b582
private theorem box5498_0_gram9_checked : box5498_0_gram9.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box5498_0_gram9_run (by decide +kernel)

private def box5498_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram8_right.bind (run row5498Orientation.signs 8 0x21737132723172857583718353828132))).map Grid.toRows)
private def box5498_0_gram10_run0 : Option (Grid 12) := box5498_0_gram10_run0Rows.map Grid.ofRows
private theorem box5498_0_gram10_run0_eq : (box5498_0_gram8_right.bind (run row5498Orientation.signs 8 0x21737132723172857583718353828132)) = box5498_0_gram10_run0 := by decide +kernel

private theorem box5498_0_gram10_run : box5498_0_gram8_right.bind (run row5498Orientation.signs 8 0x21737132723172857583718353828132) = box5498_0_gram10_run0 :=
  box5498_0_gram10_run0_eq

def box5498_0_gram10 : Tree 12 := .close 8 0x21737132723172857583718353828132
private theorem box5498_0_gram10_checked : box5498_0_gram10.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram10_run (by decide +kernel)

def box5498_0_gram8 : Tree 12 := .split 12 0x403143815320321050628132603221303210213032102130 2 8 (-180338888924004) box5498_0_gram9 box5498_0_gram10
private theorem box5498_0_gram8_checked : box5498_0_gram8.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box5498_0_gram8_run box5498_0_gram8_left_eq box5498_0_gram8_right_eq box5498_0_gram9_checked box5498_0_gram10_checked

def box5498_0_gram4 : Tree 12 := .split 1 0x5387 2 3 (76634094997703) box5498_0_gram5 box5498_0_gram8
private theorem box5498_0_gram4_checked : box5498_0_gram4.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram4_run box5498_0_gram4_left_eq box5498_0_gram4_right_eq box5498_0_gram5_checked box5498_0_gram8_checked

private def box5498_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram3_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_0_gram11_run0 : Option (Grid 12) := box5498_0_gram11_run0Rows.map Grid.ofRows
private theorem box5498_0_gram11_run0_eq : (box5498_0_gram3_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_0_gram11_run0 := by decide +kernel

private theorem box5498_0_gram11_run : box5498_0_gram3_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_0_gram11_run0 :=
  box5498_0_gram11_run0_eq

private def box5498_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram11_run0 0 0 2 3 (76634094997703) false).map Grid.toRows)
private def box5498_0_gram11_left : Option (Grid 12) := box5498_0_gram11_leftRows.map Grid.ofRows
private theorem box5498_0_gram11_left_eq : splitChild? row5498Orientation.signs box5498_0_gram11_run0 0 0 2 3 (76634094997703) false = box5498_0_gram11_left := by decide +kernel

private def box5498_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram11_run0 0 0 2 3 (76634094997703) true).map Grid.toRows)
private def box5498_0_gram11_right : Option (Grid 12) := box5498_0_gram11_rightRows.map Grid.ofRows
private theorem box5498_0_gram11_right_eq : splitChild? row5498Orientation.signs box5498_0_gram11_run0 0 0 2 3 (76634094997703) true = box5498_0_gram11_right := by decide +kernel

private def box5498_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram11_left.bind (run row5498Orientation.signs 3 0x603232612130))).map Grid.toRows)
private def box5498_0_gram12_run0 : Option (Grid 12) := box5498_0_gram12_run0Rows.map Grid.ofRows
private theorem box5498_0_gram12_run0_eq : (box5498_0_gram11_left.bind (run row5498Orientation.signs 3 0x603232612130)) = box5498_0_gram12_run0 := by decide +kernel

private theorem box5498_0_gram12_run : box5498_0_gram11_left.bind (run row5498Orientation.signs 3 0x603232612130) = box5498_0_gram12_run0 :=
  box5498_0_gram12_run0_eq

private def box5498_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram12_run0 0 0 2 8 (-180338888924004) false).map Grid.toRows)
private def box5498_0_gram12_left : Option (Grid 12) := box5498_0_gram12_leftRows.map Grid.ofRows
private theorem box5498_0_gram12_left_eq : splitChild? row5498Orientation.signs box5498_0_gram12_run0 0 0 2 8 (-180338888924004) false = box5498_0_gram12_left := by decide +kernel

private def box5498_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram12_run0 0 0 2 8 (-180338888924004) true).map Grid.toRows)
private def box5498_0_gram12_right : Option (Grid 12) := box5498_0_gram12_rightRows.map Grid.ofRows
private theorem box5498_0_gram12_right_eq : splitChild? row5498Orientation.signs box5498_0_gram12_run0 0 0 2 8 (-180338888924004) true = box5498_0_gram12_right := by decide +kernel

private def box5498_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram12_left.bind (run row5498Orientation.signs 8 0x50325387328550635382835275b05387b58275b0b285b58253825362b0625062b285b582658286528632))).map Grid.toRows)
private def box5498_0_gram13_run0 : Option (Grid 12) := box5498_0_gram13_run0Rows.map Grid.ofRows
private theorem box5498_0_gram13_run0_eq : (box5498_0_gram12_left.bind (run row5498Orientation.signs 8 0x50325387328550635382835275b05387b58275b0b285b58253825362b0625062b285b582658286528632)) = box5498_0_gram13_run0 := by decide +kernel

private def box5498_0_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram13_run0.bind (run row5498Orientation.signs 8 0x50325387328550635382835275b05387b58275b0b285b5825382))).map Grid.toRows)
private def box5498_0_gram13_run8 : Option (Grid 12) := box5498_0_gram13_run8Rows.map Grid.ofRows
private theorem box5498_0_gram13_run8_eq : (box5498_0_gram13_run0.bind (run row5498Orientation.signs 8 0x50325387328550635382835275b05387b58275b0b285b5825382)) = box5498_0_gram13_run8 := by decide +kernel

private def box5498_0_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram13_run8.bind (run row5498Orientation.signs 5 0x50325387328550635382))).map Grid.toRows)
private def box5498_0_gram13_run16 : Option (Grid 12) := box5498_0_gram13_run16Rows.map Grid.ofRows
private theorem box5498_0_gram13_run16_eq : (box5498_0_gram13_run8.bind (run row5498Orientation.signs 5 0x50325387328550635382)) = box5498_0_gram13_run16 := by decide +kernel

private theorem box5498_0_gram13_run : box5498_0_gram12_left.bind (run row5498Orientation.signs 21 0x50325387328550635382835275b05387b58275b0b285b58253825362b0625062b285b582658286528632) = box5498_0_gram13_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x50325387328550635382835275b05387b58275b0b285b58253825362b0625062b285b582658286528632 box5498_0_gram13_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x50325387328550635382835275b05387b58275b0b285b5825382 box5498_0_gram13_run8_eq (box5498_0_gram13_run16_eq))

def box5498_0_gram13 : Tree 12 := .close 21 0x50325387328550635382835275b05387b58275b0b285b58253825362b0625062b285b582658286528632
private theorem box5498_0_gram13_checked : box5498_0_gram13.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box5498_0_gram13_run (by decide +kernel)

private def box5498_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram12_right.bind (run row5498Orientation.signs 8 0x8532538732855382536275b8b5826582))).map Grid.toRows)
private def box5498_0_gram14_run0 : Option (Grid 12) := box5498_0_gram14_run0Rows.map Grid.ofRows
private theorem box5498_0_gram14_run0_eq : (box5498_0_gram12_right.bind (run row5498Orientation.signs 8 0x8532538732855382536275b8b5826582)) = box5498_0_gram14_run0 := by decide +kernel

private theorem box5498_0_gram14_run : box5498_0_gram12_right.bind (run row5498Orientation.signs 8 0x8532538732855382536275b8b5826582) = box5498_0_gram14_run0 :=
  box5498_0_gram14_run0_eq

def box5498_0_gram14 : Tree 12 := .close 8 0x8532538732855382536275b8b5826582
private theorem box5498_0_gram14_checked : box5498_0_gram14.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram14_run (by decide +kernel)

def box5498_0_gram12 : Tree 12 := .split 3 0x603232612130 2 8 (-180338888924004) box5498_0_gram13 box5498_0_gram14
private theorem box5498_0_gram12_checked : box5498_0_gram12.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram12_run box5498_0_gram12_left_eq box5498_0_gram12_right_eq box5498_0_gram13_checked box5498_0_gram14_checked

private def box5498_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram11_right.bind (run row5498Orientation.signs 8 0x603232102130321021303210213032102130))).map Grid.toRows)
private def box5498_0_gram15_run0 : Option (Grid 12) := box5498_0_gram15_run0Rows.map Grid.ofRows
private theorem box5498_0_gram15_run0_eq : (box5498_0_gram11_right.bind (run row5498Orientation.signs 8 0x603232102130321021303210213032102130)) = box5498_0_gram15_run0 := by decide +kernel

private def box5498_0_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram15_run0.bind (run row5498Orientation.signs 1 0x6032))).map Grid.toRows)
private def box5498_0_gram15_run8 : Option (Grid 12) := box5498_0_gram15_run8Rows.map Grid.ofRows
private theorem box5498_0_gram15_run8_eq : (box5498_0_gram15_run0.bind (run row5498Orientation.signs 1 0x6032)) = box5498_0_gram15_run8 := by decide +kernel

private theorem box5498_0_gram15_run : box5498_0_gram11_right.bind (run row5498Orientation.signs 9 0x603232102130321021303210213032102130) = box5498_0_gram15_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x603232102130321021303210213032102130 box5498_0_gram15_run0_eq (box5498_0_gram15_run8_eq)

private def box5498_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram15_run8 0 0 2 8 (-180338888924004) false).map Grid.toRows)
private def box5498_0_gram15_left : Option (Grid 12) := box5498_0_gram15_leftRows.map Grid.ofRows
private theorem box5498_0_gram15_left_eq : splitChild? row5498Orientation.signs box5498_0_gram15_run8 0 0 2 8 (-180338888924004) false = box5498_0_gram15_left := by decide +kernel

private def box5498_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram15_run8 0 0 2 8 (-180338888924004) true).map Grid.toRows)
private def box5498_0_gram15_right : Option (Grid 12) := box5498_0_gram15_rightRows.map Grid.ofRows
private theorem box5498_0_gram15_right_eq : splitChild? row5498Orientation.signs box5498_0_gram15_run8 0 0 2 8 (-180338888924004) true = box5498_0_gram15_right := by decide +kernel

private def box5498_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram15_left.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062645283528152615260526532513250324351425153205120538750635062653275b0532053875063b582b06275b05387b285b582b062403175b8b285b582536250624381b285b5826582816286528632))).map Grid.toRows)
private def box5498_0_gram16_run0 : Option (Grid 12) := box5498_0_gram16_run0Rows.map Grid.ofRows
private theorem box5498_0_gram16_run0_eq : (box5498_0_gram15_left.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062645283528152615260526532513250324351425153205120538750635062653275b0532053875063b582b06275b05387b285b582b062403175b8b285b582536250624381b285b5826582816286528632)) = box5498_0_gram16_run0 := by decide +kernel

private def box5498_0_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram16_run0.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062645283528152615260526532513250324351425153205120538750635062653275b0532053875063b582b06275b05387b285b582b062403175b8b285b5825362))).map Grid.toRows)
private def box5498_0_gram16_run8 : Option (Grid 12) := box5498_0_gram16_run8Rows.map Grid.ofRows
private theorem box5498_0_gram16_run8_eq : (box5498_0_gram16_run0.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062645283528152615260526532513250324351425153205120538750635062653275b0532053875063b582b06275b05387b285b582b062403175b8b285b5825362)) = box5498_0_gram16_run8 := by decide +kernel

private def box5498_0_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram16_run8.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062645283528152615260526532513250324351425153205120538750635062653275b0532053875063b582b06275b05387))).map Grid.toRows)
private def box5498_0_gram16_run16 : Option (Grid 12) := box5498_0_gram16_run16Rows.map Grid.ofRows
private theorem box5498_0_gram16_run16_eq : (box5498_0_gram16_run8.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062645283528152615260526532513250324351425153205120538750635062653275b0532053875063b582b06275b05387)) = box5498_0_gram16_run16 := by decide +kernel

private def box5498_0_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram16_run16.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b06250626452835281526152605265325132503243514251532051205387506350626532))).map Grid.toRows)
private def box5498_0_gram16_run24 : Option (Grid 12) := box5498_0_gram16_run24Rows.map Grid.ofRows
private theorem box5498_0_gram16_run24_eq : (box5498_0_gram16_run16.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b06250626452835281526152605265325132503243514251532051205387506350626532)) = box5498_0_gram16_run24 := by decide +kernel

private def box5498_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram16_run24.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b062506264528352815261526052653251325032))).map Grid.toRows)
private def box5498_0_gram16_run32 : Option (Grid 12) := box5498_0_gram16_run32Rows.map Grid.ofRows
private theorem box5498_0_gram16_run32_eq : (box5498_0_gram16_run24.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b062506264528352815261526052653251325032)) = box5498_0_gram16_run32 := by decide +kernel

private def box5498_0_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram16_run32.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062))).map Grid.toRows)
private def box5498_0_gram16_run40 : Option (Grid 12) := box5498_0_gram16_run40Rows.map Grid.ofRows
private theorem box5498_0_gram16_run40_eq : (box5498_0_gram16_run32.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062)) = box5498_0_gram16_run40 := by decide +kernel

private def box5498_0_gram16_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram16_run40.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8))).map Grid.toRows)
private def box5498_0_gram16_run48 : Option (Grid 12) := box5498_0_gram16_run48Rows.map Grid.ofRows
private theorem box5498_0_gram16_run48_eq : (box5498_0_gram16_run40.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8)) = box5498_0_gram16_run48 := by decide +kernel

private def box5498_0_gram16_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram16_run48.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541))).map Grid.toRows)
private def box5498_0_gram16_run56 : Option (Grid 12) := box5498_0_gram16_run56Rows.map Grid.ofRows
private theorem box5498_0_gram16_run56_eq : (box5498_0_gram16_run48.bind (run row5498Orientation.signs 8 0xb542b4325461b26142616451b2514251b541)) = box5498_0_gram16_run56 := by decide +kernel

private def box5498_0_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram16_run56.bind (run row5498Orientation.signs 1 0xb542))).map Grid.toRows)
private def box5498_0_gram16_run64 : Option (Grid 12) := box5498_0_gram16_run64Rows.map Grid.ofRows
private theorem box5498_0_gram16_run64_eq : (box5498_0_gram16_run56.bind (run row5498Orientation.signs 1 0xb542)) = box5498_0_gram16_run64 := by decide +kernel

private theorem box5498_0_gram16_run : box5498_0_gram15_left.bind (run row5498Orientation.signs 65 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062645283528152615260526532513250324351425153205120538750635062653275b0532053875063b582b06275b05387b285b582b062403175b8b285b582536250624381b285b5826582816286528632) = box5498_0_gram16_run64 :=
  run_from_eq row5498Orientation.signs 8 57 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062645283528152615260526532513250324351425153205120538750635062653275b0532053875063b582b06275b05387b285b582b062403175b8b285b582536250624381b285b5826582816286528632 box5498_0_gram16_run0_eq (run_from_eq row5498Orientation.signs 8 49 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062645283528152615260526532513250324351425153205120538750635062653275b0532053875063b582b06275b05387b285b582b062403175b8b285b5825362 box5498_0_gram16_run8_eq (run_from_eq row5498Orientation.signs 8 41 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062645283528152615260526532513250324351425153205120538750635062653275b0532053875063b582b06275b05387 box5498_0_gram16_run16_eq (run_from_eq row5498Orientation.signs 8 33 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b06250626452835281526152605265325132503243514251532051205387506350626532 box5498_0_gram16_run24_eq (run_from_eq row5498Orientation.signs 8 25 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b062506264528352815261526052653251325032 box5498_0_gram16_run32_eq (run_from_eq row5498Orientation.signs 8 17 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062 box5498_0_gram16_run40_eq (run_from_eq row5498Orientation.signs 8 9 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8 box5498_0_gram16_run48_eq (run_from_eq row5498Orientation.signs 8 1 0xb542b4325461b26142616451b2514251b541 box5498_0_gram16_run56_eq (box5498_0_gram16_run64_eq))))))))

def box5498_0_gram16 : Tree 12 := .close 65 0xb542b4325461b26142616451b2514251b541652154214321b4706130512064b842b8b365b18474838653b453b162b0625062645283528152615260526532513250324351425153205120538750635062653275b0532053875063b582b06275b05387b285b582b062403175b8b285b582536250624381b285b5826582816286528632
private theorem box5498_0_gram16_checked : box5498_0_gram16.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box5498_0_gram16_run (by decide +kernel)

private def box5498_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram15_right.bind (run row5498Orientation.signs 8 0x748374537543538283524352534243214230421042b853874031b47075407483b06243814031b285b5825362506281324381658281628632))).map Grid.toRows)
private def box5498_0_gram17_run0 : Option (Grid 12) := box5498_0_gram17_run0Rows.map Grid.ofRows
private theorem box5498_0_gram17_run0_eq : (box5498_0_gram15_right.bind (run row5498Orientation.signs 8 0x748374537543538283524352534243214230421042b853874031b47075407483b06243814031b285b5825362506281324381658281628632)) = box5498_0_gram17_run0 := by decide +kernel

private def box5498_0_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram17_run0.bind (run row5498Orientation.signs 8 0x748374537543538283524352534243214230421042b853874031b47075407483b06243814031b285))).map Grid.toRows)
private def box5498_0_gram17_run8 : Option (Grid 12) := box5498_0_gram17_run8Rows.map Grid.ofRows
private theorem box5498_0_gram17_run8_eq : (box5498_0_gram17_run0.bind (run row5498Orientation.signs 8 0x748374537543538283524352534243214230421042b853874031b47075407483b06243814031b285)) = box5498_0_gram17_run8 := by decide +kernel

private def box5498_0_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram17_run8.bind (run row5498Orientation.signs 8 0x748374537543538283524352534243214230421042b85387))).map Grid.toRows)
private def box5498_0_gram17_run16 : Option (Grid 12) := box5498_0_gram17_run16Rows.map Grid.ofRows
private theorem box5498_0_gram17_run16_eq : (box5498_0_gram17_run8.bind (run row5498Orientation.signs 8 0x748374537543538283524352534243214230421042b85387)) = box5498_0_gram17_run16 := by decide +kernel

private def box5498_0_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram17_run16.bind (run row5498Orientation.signs 4 0x7483745375435382))).map Grid.toRows)
private def box5498_0_gram17_run24 : Option (Grid 12) := box5498_0_gram17_run24Rows.map Grid.ofRows
private theorem box5498_0_gram17_run24_eq : (box5498_0_gram17_run16.bind (run row5498Orientation.signs 4 0x7483745375435382)) = box5498_0_gram17_run24 := by decide +kernel

private theorem box5498_0_gram17_run : box5498_0_gram15_right.bind (run row5498Orientation.signs 28 0x748374537543538283524352534243214230421042b853874031b47075407483b06243814031b285b5825362506281324381658281628632) = box5498_0_gram17_run24 :=
  run_from_eq row5498Orientation.signs 8 20 0x748374537543538283524352534243214230421042b853874031b47075407483b06243814031b285b5825362506281324381658281628632 box5498_0_gram17_run0_eq (run_from_eq row5498Orientation.signs 8 12 0x748374537543538283524352534243214230421042b853874031b47075407483b06243814031b285 box5498_0_gram17_run8_eq (run_from_eq row5498Orientation.signs 8 4 0x748374537543538283524352534243214230421042b85387 box5498_0_gram17_run16_eq (box5498_0_gram17_run24_eq)))

def box5498_0_gram17 : Tree 12 := .close 28 0x748374537543538283524352534243214230421042b853874031b47075407483b06243814031b285b5825362506281324381658281628632
private theorem box5498_0_gram17_checked : box5498_0_gram17.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram17_run (by decide +kernel)

def box5498_0_gram15 : Tree 12 := .split 9 0x603232102130321021303210213032102130 2 8 (-180338888924004) box5498_0_gram16 box5498_0_gram17
private theorem box5498_0_gram15_checked : box5498_0_gram15.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box5498_0_gram15_run box5498_0_gram15_left_eq box5498_0_gram15_right_eq box5498_0_gram16_checked box5498_0_gram17_checked

def box5498_0_gram11 : Tree 12 := .split 1 0x5387 2 3 (76634094997703) box5498_0_gram12 box5498_0_gram15
private theorem box5498_0_gram11_checked : box5498_0_gram11.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box5498_0_gram11_run box5498_0_gram11_left_eq box5498_0_gram11_right_eq box5498_0_gram12_checked box5498_0_gram15_checked

def box5498_0_gram3 : Tree 12 := .split 3 0xb28565828652 3 8 (61246738316794) box5498_0_gram4 box5498_0_gram11
private theorem box5498_0_gram3_checked : box5498_0_gram3.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram3_run box5498_0_gram3_left_eq box5498_0_gram3_right_eq box5498_0_gram4_checked box5498_0_gram11_checked

private def box5498_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram2_right.bind (run row5498Orientation.signs 1 0x8162))).map Grid.toRows)
private def box5498_0_gram18_run0 : Option (Grid 12) := box5498_0_gram18_run0Rows.map Grid.ofRows
private theorem box5498_0_gram18_run0_eq : (box5498_0_gram2_right.bind (run row5498Orientation.signs 1 0x8162)) = box5498_0_gram18_run0 := by decide +kernel

private theorem box5498_0_gram18_run : box5498_0_gram2_right.bind (run row5498Orientation.signs 1 0x8162) = box5498_0_gram18_run0 :=
  box5498_0_gram18_run0_eq

private def box5498_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram18_run0 0 0 3 8 (61246738316794) false).map Grid.toRows)
private def box5498_0_gram18_left : Option (Grid 12) := box5498_0_gram18_leftRows.map Grid.ofRows
private theorem box5498_0_gram18_left_eq : splitChild? row5498Orientation.signs box5498_0_gram18_run0 0 0 3 8 (61246738316794) false = box5498_0_gram18_left := by decide +kernel

private def box5498_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram18_run0 0 0 3 8 (61246738316794) true).map Grid.toRows)
private def box5498_0_gram18_right : Option (Grid 12) := box5498_0_gram18_rightRows.map Grid.ofRows
private theorem box5498_0_gram18_right_eq : splitChild? row5498Orientation.signs box5498_0_gram18_run0 0 0 3 8 (61246738316794) true = box5498_0_gram18_right := by decide +kernel

private def box5498_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram18_left.bind (run row5498Orientation.signs 5 0x40314381538780738132))).map Grid.toRows)
private def box5498_0_gram19_run0 : Option (Grid 12) := box5498_0_gram19_run0Rows.map Grid.ofRows
private theorem box5498_0_gram19_run0_eq : (box5498_0_gram18_left.bind (run row5498Orientation.signs 5 0x40314381538780738132)) = box5498_0_gram19_run0 := by decide +kernel

private theorem box5498_0_gram19_run : box5498_0_gram18_left.bind (run row5498Orientation.signs 5 0x40314381538780738132) = box5498_0_gram19_run0 :=
  box5498_0_gram19_run0_eq

private def box5498_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram19_run0 0 0 2 3 (76634094997703) false).map Grid.toRows)
private def box5498_0_gram19_left : Option (Grid 12) := box5498_0_gram19_leftRows.map Grid.ofRows
private theorem box5498_0_gram19_left_eq : splitChild? row5498Orientation.signs box5498_0_gram19_run0 0 0 2 3 (76634094997703) false = box5498_0_gram19_left := by decide +kernel

private def box5498_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram19_run0 0 0 2 3 (76634094997703) true).map Grid.toRows)
private def box5498_0_gram19_right : Option (Grid 12) := box5498_0_gram19_rightRows.map Grid.ofRows
private theorem box5498_0_gram19_right_eq : splitChild? row5498Orientation.signs box5498_0_gram19_run0 0 0 2 3 (76634094997703) true = box5498_0_gram19_right := by decide +kernel

private def box5498_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram19_left.bind (run row5498Orientation.signs 5 0x72315320718350626032))).map Grid.toRows)
private def box5498_0_gram20_run0 : Option (Grid 12) := box5498_0_gram20_run0Rows.map Grid.ofRows
private theorem box5498_0_gram20_run0_eq : (box5498_0_gram19_left.bind (run row5498Orientation.signs 5 0x72315320718350626032)) = box5498_0_gram20_run0 := by decide +kernel

private theorem box5498_0_gram20_run : box5498_0_gram19_left.bind (run row5498Orientation.signs 5 0x72315320718350626032) = box5498_0_gram20_run0 :=
  box5498_0_gram20_run0_eq

private def box5498_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram20_run0 0 0 2 8 (-132702028681120) false).map Grid.toRows)
private def box5498_0_gram20_left : Option (Grid 12) := box5498_0_gram20_leftRows.map Grid.ofRows
private theorem box5498_0_gram20_left_eq : splitChild? row5498Orientation.signs box5498_0_gram20_run0 0 0 2 8 (-132702028681120) false = box5498_0_gram20_left := by decide +kernel

private def box5498_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram20_run0 0 0 2 8 (-132702028681120) true).map Grid.toRows)
private def box5498_0_gram20_right : Option (Grid 12) := box5498_0_gram20_rightRows.map Grid.ofRows
private theorem box5498_0_gram20_right_eq : splitChild? row5498Orientation.signs box5498_0_gram20_run0 0 0 2 8 (-132702028681120) true = box5498_0_gram20_right := by decide +kernel

private def box5498_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram20_left.bind (run row5498Orientation.signs 3 0x728575835382))).map Grid.toRows)
private def box5498_0_gram21_run0 : Option (Grid 12) := box5498_0_gram21_run0Rows.map Grid.ofRows
private theorem box5498_0_gram21_run0_eq : (box5498_0_gram20_left.bind (run row5498Orientation.signs 3 0x728575835382)) = box5498_0_gram21_run0 := by decide +kernel

private theorem box5498_0_gram21_run : box5498_0_gram20_left.bind (run row5498Orientation.signs 3 0x728575835382) = box5498_0_gram21_run0 :=
  box5498_0_gram21_run0_eq

def box5498_0_gram21 : Tree 12 := .close 3 0x728575835382
private theorem box5498_0_gram21_checked : box5498_0_gram21.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box5498_0_gram21_run (by decide +kernel)

private def box5498_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram20_right.bind (run row5498Orientation.signs 3 0x728575835382))).map Grid.toRows)
private def box5498_0_gram22_run0 : Option (Grid 12) := box5498_0_gram22_run0Rows.map Grid.ofRows
private theorem box5498_0_gram22_run0_eq : (box5498_0_gram20_right.bind (run row5498Orientation.signs 3 0x728575835382)) = box5498_0_gram22_run0 := by decide +kernel

private theorem box5498_0_gram22_run : box5498_0_gram20_right.bind (run row5498Orientation.signs 3 0x728575835382) = box5498_0_gram22_run0 :=
  box5498_0_gram22_run0_eq

def box5498_0_gram22 : Tree 12 := .close 3 0x728575835382
private theorem box5498_0_gram22_checked : box5498_0_gram22.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram22_run (by decide +kernel)

def box5498_0_gram20 : Tree 12 := .split 5 0x72315320718350626032 2 8 (-132702028681120) box5498_0_gram21 box5498_0_gram22
private theorem box5498_0_gram20_checked : box5498_0_gram20.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram20_run box5498_0_gram20_left_eq box5498_0_gram20_right_eq box5498_0_gram21_checked box5498_0_gram22_checked

private def box5498_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram19_right.bind (run row5498Orientation.signs 8 0x75437582538274807280823083205320708380327231213032107183806281322130))).map Grid.toRows)
private def box5498_0_gram23_run0 : Option (Grid 12) := box5498_0_gram23_run0Rows.map Grid.ofRows
private theorem box5498_0_gram23_run0_eq : (box5498_0_gram19_right.bind (run row5498Orientation.signs 8 0x75437582538274807280823083205320708380327231213032107183806281322130)) = box5498_0_gram23_run0 := by decide +kernel

private def box5498_0_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram23_run0.bind (run row5498Orientation.signs 8 0x754375825382748072808230832053207083))).map Grid.toRows)
private def box5498_0_gram23_run8 : Option (Grid 12) := box5498_0_gram23_run8Rows.map Grid.ofRows
private theorem box5498_0_gram23_run8_eq : (box5498_0_gram23_run0.bind (run row5498Orientation.signs 8 0x754375825382748072808230832053207083)) = box5498_0_gram23_run8 := by decide +kernel

private def box5498_0_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram23_run8.bind (run row5498Orientation.signs 1 0x7543))).map Grid.toRows)
private def box5498_0_gram23_run16 : Option (Grid 12) := box5498_0_gram23_run16Rows.map Grid.ofRows
private theorem box5498_0_gram23_run16_eq : (box5498_0_gram23_run8.bind (run row5498Orientation.signs 1 0x7543)) = box5498_0_gram23_run16 := by decide +kernel

private theorem box5498_0_gram23_run : box5498_0_gram19_right.bind (run row5498Orientation.signs 17 0x75437582538274807280823083205320708380327231213032107183806281322130) = box5498_0_gram23_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x75437582538274807280823083205320708380327231213032107183806281322130 box5498_0_gram23_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x754375825382748072808230832053207083 box5498_0_gram23_run8_eq (box5498_0_gram23_run16_eq))

def box5498_0_gram23 : Tree 12 := .close 17 0x75437582538274807280823083205320708380327231213032107183806281322130
private theorem box5498_0_gram23_checked : box5498_0_gram23.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram23_run (by decide +kernel)

def box5498_0_gram19 : Tree 12 := .split 5 0x40314381538780738132 2 3 (76634094997703) box5498_0_gram20 box5498_0_gram23
private theorem box5498_0_gram19_checked : box5498_0_gram19.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram19_run box5498_0_gram19_left_eq box5498_0_gram19_right_eq box5498_0_gram20_checked box5498_0_gram23_checked

private theorem box5498_0_gram24_run : box5498_0_gram18_right.bind (run row5498Orientation.signs 0 0x0) = box5498_0_gram18_right :=
  run_from_zero row5498Orientation.signs 0 box5498_0_gram18_right

private def box5498_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram18_right 0 0 2 3 (76634094997703) false).map Grid.toRows)
private def box5498_0_gram24_left : Option (Grid 12) := box5498_0_gram24_leftRows.map Grid.ofRows
private theorem box5498_0_gram24_left_eq : splitChild? row5498Orientation.signs box5498_0_gram18_right 0 0 2 3 (76634094997703) false = box5498_0_gram24_left := by decide +kernel

private def box5498_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram18_right 0 0 2 3 (76634094997703) true).map Grid.toRows)
private def box5498_0_gram24_right : Option (Grid 12) := box5498_0_gram24_rightRows.map Grid.ofRows
private theorem box5498_0_gram24_right_eq : splitChild? row5498Orientation.signs box5498_0_gram18_right 0 0 2 3 (76634094997703) true = box5498_0_gram24_right := by decide +kernel

private def box5498_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram24_left.bind (run row5498Orientation.signs 8 0x32877285754074835062603240314381723121307183658286328132))).map Grid.toRows)
private def box5498_0_gram25_run0 : Option (Grid 12) := box5498_0_gram25_run0Rows.map Grid.ofRows
private theorem box5498_0_gram25_run0_eq : (box5498_0_gram24_left.bind (run row5498Orientation.signs 8 0x32877285754074835062603240314381723121307183658286328132)) = box5498_0_gram25_run0 := by decide +kernel

private def box5498_0_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram25_run0.bind (run row5498Orientation.signs 6 0x328772857540748350626032))).map Grid.toRows)
private def box5498_0_gram25_run8 : Option (Grid 12) := box5498_0_gram25_run8Rows.map Grid.ofRows
private theorem box5498_0_gram25_run8_eq : (box5498_0_gram25_run0.bind (run row5498Orientation.signs 6 0x328772857540748350626032)) = box5498_0_gram25_run8 := by decide +kernel

private theorem box5498_0_gram25_run : box5498_0_gram24_left.bind (run row5498Orientation.signs 14 0x32877285754074835062603240314381723121307183658286328132) = box5498_0_gram25_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x32877285754074835062603240314381723121307183658286328132 box5498_0_gram25_run0_eq (box5498_0_gram25_run8_eq)

def box5498_0_gram25 : Tree 12 := .close 14 0x32877285754074835062603240314381723121307183658286328132
private theorem box5498_0_gram25_checked : box5498_0_gram25.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box5498_0_gram25_run (by decide +kernel)

private def box5498_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram24_right.bind (run row5498Orientation.signs 8 0x74324321748042704230213042b832877285408380328231723180314031b470754074837183b0638062506281326032438140314210321065828632813243812130321081322130))).map Grid.toRows)
private def box5498_0_gram26_run0 : Option (Grid 12) := box5498_0_gram26_run0Rows.map Grid.ofRows
private theorem box5498_0_gram26_run0_eq : (box5498_0_gram24_right.bind (run row5498Orientation.signs 8 0x74324321748042704230213042b832877285408380328231723180314031b470754074837183b0638062506281326032438140314210321065828632813243812130321081322130)) = box5498_0_gram26_run0 := by decide +kernel

private def box5498_0_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram26_run0.bind (run row5498Orientation.signs 8 0x74324321748042704230213042b832877285408380328231723180314031b470754074837183b06380625062813260324381403142103210))).map Grid.toRows)
private def box5498_0_gram26_run8 : Option (Grid 12) := box5498_0_gram26_run8Rows.map Grid.ofRows
private theorem box5498_0_gram26_run8_eq : (box5498_0_gram26_run0.bind (run row5498Orientation.signs 8 0x74324321748042704230213042b832877285408380328231723180314031b470754074837183b06380625062813260324381403142103210)) = box5498_0_gram26_run8 := by decide +kernel

private def box5498_0_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram26_run8.bind (run row5498Orientation.signs 8 0x74324321748042704230213042b832877285408380328231723180314031b470754074837183b063))).map Grid.toRows)
private def box5498_0_gram26_run16 : Option (Grid 12) := box5498_0_gram26_run16Rows.map Grid.ofRows
private theorem box5498_0_gram26_run16_eq : (box5498_0_gram26_run8.bind (run row5498Orientation.signs 8 0x74324321748042704230213042b832877285408380328231723180314031b470754074837183b063)) = box5498_0_gram26_run16 := by decide +kernel

private def box5498_0_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram26_run16.bind (run row5498Orientation.signs 8 0x74324321748042704230213042b832877285408380328231))).map Grid.toRows)
private def box5498_0_gram26_run24 : Option (Grid 12) := box5498_0_gram26_run24Rows.map Grid.ofRows
private theorem box5498_0_gram26_run24_eq : (box5498_0_gram26_run16.bind (run row5498Orientation.signs 8 0x74324321748042704230213042b832877285408380328231)) = box5498_0_gram26_run24 := by decide +kernel

private def box5498_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram26_run24.bind (run row5498Orientation.signs 4 0x7432432174804270))).map Grid.toRows)
private def box5498_0_gram26_run32 : Option (Grid 12) := box5498_0_gram26_run32Rows.map Grid.ofRows
private theorem box5498_0_gram26_run32_eq : (box5498_0_gram26_run24.bind (run row5498Orientation.signs 4 0x7432432174804270)) = box5498_0_gram26_run32 := by decide +kernel

private theorem box5498_0_gram26_run : box5498_0_gram24_right.bind (run row5498Orientation.signs 36 0x74324321748042704230213042b832877285408380328231723180314031b470754074837183b0638062506281326032438140314210321065828632813243812130321081322130) = box5498_0_gram26_run32 :=
  run_from_eq row5498Orientation.signs 8 28 0x74324321748042704230213042b832877285408380328231723180314031b470754074837183b0638062506281326032438140314210321065828632813243812130321081322130 box5498_0_gram26_run0_eq (run_from_eq row5498Orientation.signs 8 20 0x74324321748042704230213042b832877285408380328231723180314031b470754074837183b06380625062813260324381403142103210 box5498_0_gram26_run8_eq (run_from_eq row5498Orientation.signs 8 12 0x74324321748042704230213042b832877285408380328231723180314031b470754074837183b063 box5498_0_gram26_run16_eq (run_from_eq row5498Orientation.signs 8 4 0x74324321748042704230213042b832877285408380328231 box5498_0_gram26_run24_eq (box5498_0_gram26_run32_eq))))

def box5498_0_gram26 : Tree 12 := .close 36 0x74324321748042704230213042b832877285408380328231723180314031b470754074837183b0638062506281326032438140314210321065828632813243812130321081322130
private theorem box5498_0_gram26_checked : box5498_0_gram26.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram26_run (by decide +kernel)

def box5498_0_gram24 : Tree 12 := .split 0 0x0 2 3 (76634094997703) box5498_0_gram25 box5498_0_gram26
private theorem box5498_0_gram24_checked : box5498_0_gram24.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box5498_0_gram24_run box5498_0_gram24_left_eq box5498_0_gram24_right_eq box5498_0_gram25_checked box5498_0_gram26_checked

def box5498_0_gram18 : Tree 12 := .split 1 0x8162 3 8 (61246738316794) box5498_0_gram19 box5498_0_gram24
private theorem box5498_0_gram18_checked : box5498_0_gram18.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box5498_0_gram18_run box5498_0_gram18_left_eq box5498_0_gram18_right_eq box5498_0_gram19_checked box5498_0_gram24_checked

def box5498_0_gram2 : Tree 12 := .split 0 0x0 2 8 (-156520458802562) box5498_0_gram3 box5498_0_gram18
private theorem box5498_0_gram2_checked : box5498_0_gram2.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram2_run box5498_0_gram2_left_eq box5498_0_gram2_right_eq box5498_0_gram3_checked box5498_0_gram18_checked

private def box5498_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram1_right.bind (run row5498Orientation.signs 1 0x8673))).map Grid.toRows)
private def box5498_0_gram27_run0 : Option (Grid 12) := box5498_0_gram27_run0Rows.map Grid.ofRows
private theorem box5498_0_gram27_run0_eq : (box5498_0_gram1_right.bind (run row5498Orientation.signs 1 0x8673)) = box5498_0_gram27_run0 := by decide +kernel

private theorem box5498_0_gram27_run : box5498_0_gram1_right.bind (run row5498Orientation.signs 1 0x8673) = box5498_0_gram27_run0 :=
  box5498_0_gram27_run0_eq

private def box5498_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram27_run0 0 0 2 8 (-156520458802562) false).map Grid.toRows)
private def box5498_0_gram27_left : Option (Grid 12) := box5498_0_gram27_leftRows.map Grid.ofRows
private theorem box5498_0_gram27_left_eq : splitChild? row5498Orientation.signs box5498_0_gram27_run0 0 0 2 8 (-156520458802562) false = box5498_0_gram27_left := by decide +kernel

private def box5498_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram27_run0 0 0 2 8 (-156520458802562) true).map Grid.toRows)
private def box5498_0_gram27_right : Option (Grid 12) := box5498_0_gram27_rightRows.map Grid.ofRows
private theorem box5498_0_gram27_right_eq : splitChild? row5498Orientation.signs box5498_0_gram27_run0 0 0 2 8 (-156520458802562) true = box5498_0_gram27_right := by decide +kernel

private def box5498_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram27_left.bind (run row5498Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box5498_0_gram28_run0 : Option (Grid 12) := box5498_0_gram28_run0Rows.map Grid.ofRows
private theorem box5498_0_gram28_run0_eq : (box5498_0_gram27_left.bind (run row5498Orientation.signs 2 0x42858652)) = box5498_0_gram28_run0 := by decide +kernel

private theorem box5498_0_gram28_run : box5498_0_gram27_left.bind (run row5498Orientation.signs 2 0x42858652) = box5498_0_gram28_run0 :=
  box5498_0_gram28_run0_eq

private def box5498_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram28_run0 0 0 3 8 (156520458802562) false).map Grid.toRows)
private def box5498_0_gram28_left : Option (Grid 12) := box5498_0_gram28_leftRows.map Grid.ofRows
private theorem box5498_0_gram28_left_eq : splitChild? row5498Orientation.signs box5498_0_gram28_run0 0 0 3 8 (156520458802562) false = box5498_0_gram28_left := by decide +kernel

private def box5498_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram28_run0 0 0 3 8 (156520458802562) true).map Grid.toRows)
private def box5498_0_gram28_right : Option (Grid 12) := box5498_0_gram28_rightRows.map Grid.ofRows
private theorem box5498_0_gram28_right_eq : splitChild? row5498Orientation.signs box5498_0_gram28_run0 0 0 3 8 (156520458802562) true = box5498_0_gram28_right := by decide +kernel

private theorem box5498_0_gram29_run : box5498_0_gram28_left.bind (run row5498Orientation.signs 0 0x0) = box5498_0_gram28_left :=
  run_from_zero row5498Orientation.signs 0 box5498_0_gram28_left

private def box5498_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram28_left 0 0 2 3 (76634094997703) false).map Grid.toRows)
private def box5498_0_gram29_left : Option (Grid 12) := box5498_0_gram29_leftRows.map Grid.ofRows
private theorem box5498_0_gram29_left_eq : splitChild? row5498Orientation.signs box5498_0_gram28_left 0 0 2 3 (76634094997703) false = box5498_0_gram29_left := by decide +kernel

private def box5498_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram28_left 0 0 2 3 (76634094997703) true).map Grid.toRows)
private def box5498_0_gram29_right : Option (Grid 12) := box5498_0_gram29_rightRows.map Grid.ofRows
private theorem box5498_0_gram29_right_eq : splitChild? row5498Orientation.signs box5498_0_gram28_left 0 0 2 3 (76634094997703) true = box5498_0_gram29_right := by decide +kernel

private def box5498_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram29_left.bind (run row5498Orientation.signs 4 0x3261613021306032))).map Grid.toRows)
private def box5498_0_gram30_run0 : Option (Grid 12) := box5498_0_gram30_run0Rows.map Grid.ofRows
private theorem box5498_0_gram30_run0_eq : (box5498_0_gram29_left.bind (run row5498Orientation.signs 4 0x3261613021306032)) = box5498_0_gram30_run0 := by decide +kernel

private theorem box5498_0_gram30_run : box5498_0_gram29_left.bind (run row5498Orientation.signs 4 0x3261613021306032) = box5498_0_gram30_run0 :=
  box5498_0_gram30_run0_eq

private def box5498_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram30_run0 0 0 2 8 (-180338888924004) false).map Grid.toRows)
private def box5498_0_gram30_left : Option (Grid 12) := box5498_0_gram30_leftRows.map Grid.ofRows
private theorem box5498_0_gram30_left_eq : splitChild? row5498Orientation.signs box5498_0_gram30_run0 0 0 2 8 (-180338888924004) false = box5498_0_gram30_left := by decide +kernel

private def box5498_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram30_run0 0 0 2 8 (-180338888924004) true).map Grid.toRows)
private def box5498_0_gram30_right : Option (Grid 12) := box5498_0_gram30_rightRows.map Grid.ofRows
private theorem box5498_0_gram30_right_eq : splitChild? row5498Orientation.signs box5498_0_gram30_run0 0 0 2 8 (-180338888924004) true = box5498_0_gram30_right := by decide +kernel

private def box5498_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram30_left.bind (run row5498Orientation.signs 8 0x60525032653053205063538775b0b5825362b0625062b283658286528632))).map Grid.toRows)
private def box5498_0_gram31_run0 : Option (Grid 12) := box5498_0_gram31_run0Rows.map Grid.ofRows
private theorem box5498_0_gram31_run0_eq : (box5498_0_gram30_left.bind (run row5498Orientation.signs 8 0x60525032653053205063538775b0b5825362b0625062b283658286528632)) = box5498_0_gram31_run0 := by decide +kernel

private def box5498_0_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram31_run0.bind (run row5498Orientation.signs 7 0x60525032653053205063538775b0))).map Grid.toRows)
private def box5498_0_gram31_run8 : Option (Grid 12) := box5498_0_gram31_run8Rows.map Grid.ofRows
private theorem box5498_0_gram31_run8_eq : (box5498_0_gram31_run0.bind (run row5498Orientation.signs 7 0x60525032653053205063538775b0)) = box5498_0_gram31_run8 := by decide +kernel

private theorem box5498_0_gram31_run : box5498_0_gram30_left.bind (run row5498Orientation.signs 15 0x60525032653053205063538775b0b5825362b0625062b283658286528632) = box5498_0_gram31_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x60525032653053205063538775b0b5825362b0625062b283658286528632 box5498_0_gram31_run0_eq (box5498_0_gram31_run8_eq)

def box5498_0_gram31 : Tree 12 := .close 15 0x60525032653053205063538775b0b5825362b0625062b283658286528632
private theorem box5498_0_gram31_checked : box5498_0_gram31.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box5498_0_gram31_run (by decide +kernel)

private def box5498_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram30_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28565828632))).map Grid.toRows)
private def box5498_0_gram32_run0 : Option (Grid 12) := box5498_0_gram32_run0Rows.map Grid.ofRows
private theorem box5498_0_gram32_run0_eq : (box5498_0_gram30_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28565828632)) = box5498_0_gram32_run0 := by decide +kernel

private theorem box5498_0_gram32_run : box5498_0_gram30_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28565828632) = box5498_0_gram32_run0 :=
  box5498_0_gram32_run0_eq

private def box5498_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram32_run0 0 0 3 8 (132702028681120) false).map Grid.toRows)
private def box5498_0_gram32_left : Option (Grid 12) := box5498_0_gram32_leftRows.map Grid.ofRows
private theorem box5498_0_gram32_left_eq : splitChild? row5498Orientation.signs box5498_0_gram32_run0 0 0 3 8 (132702028681120) false = box5498_0_gram32_left := by decide +kernel

private def box5498_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram32_run0 0 0 3 8 (132702028681120) true).map Grid.toRows)
private def box5498_0_gram32_right : Option (Grid 12) := box5498_0_gram32_rightRows.map Grid.ofRows
private theorem box5498_0_gram32_right_eq : splitChild? row5498Orientation.signs box5498_0_gram32_run0 0 0 3 8 (132702028681120) true = box5498_0_gram32_right := by decide +kernel

private def box5498_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram32_left.bind (run row5498Orientation.signs 3 0x853232855382))).map Grid.toRows)
private def box5498_0_gram33_run0 : Option (Grid 12) := box5498_0_gram33_run0Rows.map Grid.ofRows
private theorem box5498_0_gram33_run0_eq : (box5498_0_gram32_left.bind (run row5498Orientation.signs 3 0x853232855382)) = box5498_0_gram33_run0 := by decide +kernel

private theorem box5498_0_gram33_run : box5498_0_gram32_left.bind (run row5498Orientation.signs 3 0x853232855382) = box5498_0_gram33_run0 :=
  box5498_0_gram33_run0_eq

def box5498_0_gram33 : Tree 12 := .close 3 0x853232855382
private theorem box5498_0_gram33_checked : box5498_0_gram33.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box5498_0_gram33_run (by decide +kernel)

private def box5498_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram32_right.bind (run row5498Orientation.signs 8 0x21b721b67285b184b47075407483b162b06250624381723140314387b283718381628632))).map Grid.toRows)
private def box5498_0_gram34_run0 : Option (Grid 12) := box5498_0_gram34_run0Rows.map Grid.ofRows
private theorem box5498_0_gram34_run0_eq : (box5498_0_gram32_right.bind (run row5498Orientation.signs 8 0x21b721b67285b184b47075407483b162b06250624381723140314387b283718381628632)) = box5498_0_gram34_run0 := by decide +kernel

private def box5498_0_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram34_run0.bind (run row5498Orientation.signs 8 0x21b721b67285b184b47075407483b162b0625062))).map Grid.toRows)
private def box5498_0_gram34_run8 : Option (Grid 12) := box5498_0_gram34_run8Rows.map Grid.ofRows
private theorem box5498_0_gram34_run8_eq : (box5498_0_gram34_run0.bind (run row5498Orientation.signs 8 0x21b721b67285b184b47075407483b162b0625062)) = box5498_0_gram34_run8 := by decide +kernel

private def box5498_0_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram34_run8.bind (run row5498Orientation.signs 2 0x21b721b6))).map Grid.toRows)
private def box5498_0_gram34_run16 : Option (Grid 12) := box5498_0_gram34_run16Rows.map Grid.ofRows
private theorem box5498_0_gram34_run16_eq : (box5498_0_gram34_run8.bind (run row5498Orientation.signs 2 0x21b721b6)) = box5498_0_gram34_run16 := by decide +kernel

private theorem box5498_0_gram34_run : box5498_0_gram32_right.bind (run row5498Orientation.signs 18 0x21b721b67285b184b47075407483b162b06250624381723140314387b283718381628632) = box5498_0_gram34_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x21b721b67285b184b47075407483b162b06250624381723140314387b283718381628632 box5498_0_gram34_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x21b721b67285b184b47075407483b162b0625062 box5498_0_gram34_run8_eq (box5498_0_gram34_run16_eq))

def box5498_0_gram34 : Tree 12 := .close 18 0x21b721b67285b184b47075407483b162b06250624381723140314387b283718381628632
private theorem box5498_0_gram34_checked : box5498_0_gram34.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram34_run (by decide +kernel)

def box5498_0_gram32 : Tree 12 := .split 7 0x538775b8b5825362b28565828632 3 8 (132702028681120) box5498_0_gram33 box5498_0_gram34
private theorem box5498_0_gram32_checked : box5498_0_gram32.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box5498_0_gram32_run box5498_0_gram32_left_eq box5498_0_gram32_right_eq box5498_0_gram33_checked box5498_0_gram34_checked

def box5498_0_gram30 : Tree 12 := .split 4 0x3261613021306032 2 8 (-180338888924004) box5498_0_gram31 box5498_0_gram32
private theorem box5498_0_gram30_checked : box5498_0_gram30.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram30_run box5498_0_gram30_left_eq box5498_0_gram30_right_eq box5498_0_gram31_checked box5498_0_gram32_checked

private def box5498_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram29_right.bind (run row5498Orientation.signs 8 0x3210b062613260322130321021303210b2832130))).map Grid.toRows)
private def box5498_0_gram35_run0 : Option (Grid 12) := box5498_0_gram35_run0Rows.map Grid.ofRows
private theorem box5498_0_gram35_run0_eq : (box5498_0_gram29_right.bind (run row5498Orientation.signs 8 0x3210b062613260322130321021303210b2832130)) = box5498_0_gram35_run0 := by decide +kernel

private def box5498_0_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram35_run0.bind (run row5498Orientation.signs 2 0x3210b062))).map Grid.toRows)
private def box5498_0_gram35_run8 : Option (Grid 12) := box5498_0_gram35_run8Rows.map Grid.ofRows
private theorem box5498_0_gram35_run8_eq : (box5498_0_gram35_run0.bind (run row5498Orientation.signs 2 0x3210b062)) = box5498_0_gram35_run8 := by decide +kernel

private theorem box5498_0_gram35_run : box5498_0_gram29_right.bind (run row5498Orientation.signs 10 0x3210b062613260322130321021303210b2832130) = box5498_0_gram35_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x3210b062613260322130321021303210b2832130 box5498_0_gram35_run0_eq (box5498_0_gram35_run8_eq)

private def box5498_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram35_run8 0 0 2 8 (-180338888924004) false).map Grid.toRows)
private def box5498_0_gram35_left : Option (Grid 12) := box5498_0_gram35_leftRows.map Grid.ofRows
private theorem box5498_0_gram35_left_eq : splitChild? row5498Orientation.signs box5498_0_gram35_run8 0 0 2 8 (-180338888924004) false = box5498_0_gram35_left := by decide +kernel

private def box5498_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram35_run8 0 0 2 8 (-180338888924004) true).map Grid.toRows)
private def box5498_0_gram35_right : Option (Grid 12) := box5498_0_gram35_rightRows.map Grid.ofRows
private theorem box5498_0_gram35_right_eq : splitChild? row5498Orientation.signs box5498_0_gram35_run8 0 0 2 8 (-180338888924004) true = box5498_0_gram35_right := by decide +kernel

private def box5498_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram35_left.bind (run row5498Orientation.signs 8 0x543242514321512042b85387508775b0b4707483b582b06250624381b28365828162806286528632))).map Grid.toRows)
private def box5498_0_gram36_run0 : Option (Grid 12) := box5498_0_gram36_run0Rows.map Grid.ofRows
private theorem box5498_0_gram36_run0_eq : (box5498_0_gram35_left.bind (run row5498Orientation.signs 8 0x543242514321512042b85387508775b0b4707483b582b06250624381b28365828162806286528632)) = box5498_0_gram36_run0 := by decide +kernel

private def box5498_0_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram36_run0.bind (run row5498Orientation.signs 8 0x543242514321512042b85387508775b0b4707483b582b062))).map Grid.toRows)
private def box5498_0_gram36_run8 : Option (Grid 12) := box5498_0_gram36_run8Rows.map Grid.ofRows
private theorem box5498_0_gram36_run8_eq : (box5498_0_gram36_run0.bind (run row5498Orientation.signs 8 0x543242514321512042b85387508775b0b4707483b582b062)) = box5498_0_gram36_run8 := by decide +kernel

private def box5498_0_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram36_run8.bind (run row5498Orientation.signs 4 0x5432425143215120))).map Grid.toRows)
private def box5498_0_gram36_run16 : Option (Grid 12) := box5498_0_gram36_run16Rows.map Grid.ofRows
private theorem box5498_0_gram36_run16_eq : (box5498_0_gram36_run8.bind (run row5498Orientation.signs 4 0x5432425143215120)) = box5498_0_gram36_run16 := by decide +kernel

private theorem box5498_0_gram36_run : box5498_0_gram35_left.bind (run row5498Orientation.signs 20 0x543242514321512042b85387508775b0b4707483b582b06250624381b28365828162806286528632) = box5498_0_gram36_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x543242514321512042b85387508775b0b4707483b582b06250624381b28365828162806286528632 box5498_0_gram36_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x543242514321512042b85387508775b0b4707483b582b062 box5498_0_gram36_run8_eq (box5498_0_gram36_run16_eq))

def box5498_0_gram36 : Tree 12 := .close 20 0x543242514321512042b85387508775b0b4707483b582b06250624381b28365828162806286528632
private theorem box5498_0_gram36_checked : box5498_0_gram36.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram35_left = true :=
  Tree.checkToFrom_close_eq box5498_0_gram36_run (by decide +kernel)

private def box5498_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram35_right.bind (run row5498Orientation.signs 8 0x214343524321423042b8b285b574537474834031432142b85387b47040317483438175b8b58281628632))).map Grid.toRows)
private def box5498_0_gram37_run0 : Option (Grid 12) := box5498_0_gram37_run0Rows.map Grid.ofRows
private theorem box5498_0_gram37_run0_eq : (box5498_0_gram35_right.bind (run row5498Orientation.signs 8 0x214343524321423042b8b285b574537474834031432142b85387b47040317483438175b8b58281628632)) = box5498_0_gram37_run0 := by decide +kernel

private def box5498_0_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram37_run0.bind (run row5498Orientation.signs 8 0x214343524321423042b8b285b574537474834031432142b85387))).map Grid.toRows)
private def box5498_0_gram37_run8 : Option (Grid 12) := box5498_0_gram37_run8Rows.map Grid.ofRows
private theorem box5498_0_gram37_run8_eq : (box5498_0_gram37_run0.bind (run row5498Orientation.signs 8 0x214343524321423042b8b285b574537474834031432142b85387)) = box5498_0_gram37_run8 := by decide +kernel

private def box5498_0_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram37_run8.bind (run row5498Orientation.signs 5 0x214343524321423042b8))).map Grid.toRows)
private def box5498_0_gram37_run16 : Option (Grid 12) := box5498_0_gram37_run16Rows.map Grid.ofRows
private theorem box5498_0_gram37_run16_eq : (box5498_0_gram37_run8.bind (run row5498Orientation.signs 5 0x214343524321423042b8)) = box5498_0_gram37_run16 := by decide +kernel

private theorem box5498_0_gram37_run : box5498_0_gram35_right.bind (run row5498Orientation.signs 21 0x214343524321423042b8b285b574537474834031432142b85387b47040317483438175b8b58281628632) = box5498_0_gram37_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x214343524321423042b8b285b574537474834031432142b85387b47040317483438175b8b58281628632 box5498_0_gram37_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x214343524321423042b8b285b574537474834031432142b85387 box5498_0_gram37_run8_eq (box5498_0_gram37_run16_eq))

def box5498_0_gram37 : Tree 12 := .close 21 0x214343524321423042b8b285b574537474834031432142b85387b47040317483438175b8b58281628632
private theorem box5498_0_gram37_checked : box5498_0_gram37.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram37_run (by decide +kernel)

def box5498_0_gram35 : Tree 12 := .split 10 0x3210b062613260322130321021303210b2832130 2 8 (-180338888924004) box5498_0_gram36 box5498_0_gram37
private theorem box5498_0_gram35_checked : box5498_0_gram35.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box5498_0_gram35_run box5498_0_gram35_left_eq box5498_0_gram35_right_eq box5498_0_gram36_checked box5498_0_gram37_checked

def box5498_0_gram29 : Tree 12 := .split 0 0x0 2 3 (76634094997703) box5498_0_gram30 box5498_0_gram35
private theorem box5498_0_gram29_checked : box5498_0_gram29.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram29_run box5498_0_gram29_left_eq box5498_0_gram29_right_eq box5498_0_gram30_checked box5498_0_gram35_checked

private def box5498_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram28_right.bind (run row5498Orientation.signs 8 0x718474b0b06240314387b28371838163))).map Grid.toRows)
private def box5498_0_gram38_run0 : Option (Grid 12) := box5498_0_gram38_run0Rows.map Grid.ofRows
private theorem box5498_0_gram38_run0_eq : (box5498_0_gram28_right.bind (run row5498Orientation.signs 8 0x718474b0b06240314387b28371838163)) = box5498_0_gram38_run0 := by decide +kernel

private theorem box5498_0_gram38_run : box5498_0_gram28_right.bind (run row5498Orientation.signs 8 0x718474b0b06240314387b28371838163) = box5498_0_gram38_run0 :=
  box5498_0_gram38_run0_eq

def box5498_0_gram38 : Tree 12 := .close 8 0x718474b0b06240314387b28371838163
private theorem box5498_0_gram38_checked : box5498_0_gram38.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram38_run (by decide +kernel)

def box5498_0_gram28 : Tree 12 := .split 2 0x42858652 3 8 (156520458802562) box5498_0_gram29 box5498_0_gram38
private theorem box5498_0_gram28_checked : box5498_0_gram28.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram28_run box5498_0_gram28_left_eq box5498_0_gram28_right_eq box5498_0_gram29_checked box5498_0_gram38_checked

private def box5498_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram27_right.bind (run row5498Orientation.signs 2 0x42858162))).map Grid.toRows)
private def box5498_0_gram39_run0 : Option (Grid 12) := box5498_0_gram39_run0Rows.map Grid.ofRows
private theorem box5498_0_gram39_run0_eq : (box5498_0_gram27_right.bind (run row5498Orientation.signs 2 0x42858162)) = box5498_0_gram39_run0 := by decide +kernel

private theorem box5498_0_gram39_run : box5498_0_gram27_right.bind (run row5498Orientation.signs 2 0x42858162) = box5498_0_gram39_run0 :=
  box5498_0_gram39_run0_eq

private def box5498_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram39_run0 0 0 3 8 (156520458802562) false).map Grid.toRows)
private def box5498_0_gram39_left : Option (Grid 12) := box5498_0_gram39_leftRows.map Grid.ofRows
private theorem box5498_0_gram39_left_eq : splitChild? row5498Orientation.signs box5498_0_gram39_run0 0 0 3 8 (156520458802562) false = box5498_0_gram39_left := by decide +kernel

private def box5498_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram39_run0 0 0 3 8 (156520458802562) true).map Grid.toRows)
private def box5498_0_gram39_right : Option (Grid 12) := box5498_0_gram39_rightRows.map Grid.ofRows
private theorem box5498_0_gram39_right_eq : splitChild? row5498Orientation.signs box5498_0_gram39_run0 0 0 3 8 (156520458802562) true = box5498_0_gram39_right := by decide +kernel

private def box5498_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram39_left.bind (run row5498Orientation.signs 1 0x7183))).map Grid.toRows)
private def box5498_0_gram40_run0 : Option (Grid 12) := box5498_0_gram40_run0Rows.map Grid.ofRows
private theorem box5498_0_gram40_run0_eq : (box5498_0_gram39_left.bind (run row5498Orientation.signs 1 0x7183)) = box5498_0_gram40_run0 := by decide +kernel

private theorem box5498_0_gram40_run : box5498_0_gram39_left.bind (run row5498Orientation.signs 1 0x7183) = box5498_0_gram40_run0 :=
  box5498_0_gram40_run0_eq

private def box5498_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram40_run0 0 0 2 3 (76634094997703) false).map Grid.toRows)
private def box5498_0_gram40_left : Option (Grid 12) := box5498_0_gram40_leftRows.map Grid.ofRows
private theorem box5498_0_gram40_left_eq : splitChild? row5498Orientation.signs box5498_0_gram40_run0 0 0 2 3 (76634094997703) false = box5498_0_gram40_left := by decide +kernel

private def box5498_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram40_run0 0 0 2 3 (76634094997703) true).map Grid.toRows)
private def box5498_0_gram40_right : Option (Grid 12) := box5498_0_gram40_rightRows.map Grid.ofRows
private theorem box5498_0_gram40_right_eq : splitChild? row5498Orientation.signs box5498_0_gram40_run0 0 0 2 3 (76634094997703) true = box5498_0_gram40_right := by decide +kernel

private def box5498_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram40_left.bind (run row5498Orientation.signs 8 0x716271326132213076203287728572317540748350626032403143816582863281322130))).map Grid.toRows)
private def box5498_0_gram41_run0 : Option (Grid 12) := box5498_0_gram41_run0Rows.map Grid.ofRows
private theorem box5498_0_gram41_run0_eq : (box5498_0_gram40_left.bind (run row5498Orientation.signs 8 0x716271326132213076203287728572317540748350626032403143816582863281322130)) = box5498_0_gram41_run0 := by decide +kernel

private def box5498_0_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram41_run0.bind (run row5498Orientation.signs 8 0x7162713261322130762032877285723175407483))).map Grid.toRows)
private def box5498_0_gram41_run8 : Option (Grid 12) := box5498_0_gram41_run8Rows.map Grid.ofRows
private theorem box5498_0_gram41_run8_eq : (box5498_0_gram41_run0.bind (run row5498Orientation.signs 8 0x7162713261322130762032877285723175407483)) = box5498_0_gram41_run8 := by decide +kernel

private def box5498_0_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram41_run8.bind (run row5498Orientation.signs 2 0x71627132))).map Grid.toRows)
private def box5498_0_gram41_run16 : Option (Grid 12) := box5498_0_gram41_run16Rows.map Grid.ofRows
private theorem box5498_0_gram41_run16_eq : (box5498_0_gram41_run8.bind (run row5498Orientation.signs 2 0x71627132)) = box5498_0_gram41_run16 := by decide +kernel

private theorem box5498_0_gram41_run : box5498_0_gram40_left.bind (run row5498Orientation.signs 18 0x716271326132213076203287728572317540748350626032403143816582863281322130) = box5498_0_gram41_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x716271326132213076203287728572317540748350626032403143816582863281322130 box5498_0_gram41_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x7162713261322130762032877285723175407483 box5498_0_gram41_run8_eq (box5498_0_gram41_run16_eq))

def box5498_0_gram41 : Tree 12 := .close 18 0x716271326132213076203287728572317540748350626032403143816582863281322130
private theorem box5498_0_gram41_checked : box5498_0_gram41.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram40_left = true :=
  Tree.checkToFrom_close_eq box5498_0_gram41_run (by decide +kernel)

private def box5498_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram40_right.bind (run row5498Orientation.signs 8 0x217672858273617372637543713272617621432174802130532042103210538772855074806250628632613260324381803140317480754021303210748365828162806250628632603243818031403121303210658281628632438121303210816286322130))).map Grid.toRows)
private def box5498_0_gram42_run0 : Option (Grid 12) := box5498_0_gram42_run0Rows.map Grid.ofRows
private theorem box5498_0_gram42_run0_eq : (box5498_0_gram40_right.bind (run row5498Orientation.signs 8 0x217672858273617372637543713272617621432174802130532042103210538772855074806250628632613260324381803140317480754021303210748365828162806250628632603243818031403121303210658281628632438121303210816286322130)) = box5498_0_gram42_run0 := by decide +kernel

private def box5498_0_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram42_run0.bind (run row5498Orientation.signs 8 0x2176728582736173726375437132726176214321748021305320421032105387728550748062506286326132603243818031403174807540213032107483658281628062506286326032438180314031213032106582))).map Grid.toRows)
private def box5498_0_gram42_run8 : Option (Grid 12) := box5498_0_gram42_run8Rows.map Grid.ofRows
private theorem box5498_0_gram42_run8_eq : (box5498_0_gram42_run0.bind (run row5498Orientation.signs 8 0x2176728582736173726375437132726176214321748021305320421032105387728550748062506286326132603243818031403174807540213032107483658281628062506286326032438180314031213032106582)) = box5498_0_gram42_run8 := by decide +kernel

private def box5498_0_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram42_run8.bind (run row5498Orientation.signs 8 0x21767285827361737263754371327261762143217480213053204210321053877285507480625062863261326032438180314031748075402130321074836582816280625062))).map Grid.toRows)
private def box5498_0_gram42_run16 : Option (Grid 12) := box5498_0_gram42_run16Rows.map Grid.ofRows
private theorem box5498_0_gram42_run16_eq : (box5498_0_gram42_run8.bind (run row5498Orientation.signs 8 0x21767285827361737263754371327261762143217480213053204210321053877285507480625062863261326032438180314031748075402130321074836582816280625062)) = box5498_0_gram42_run16 := by decide +kernel

private def box5498_0_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram42_run16.bind (run row5498Orientation.signs 8 0x217672858273617372637543713272617621432174802130532042103210538772855074806250628632613260324381803140317480))).map Grid.toRows)
private def box5498_0_gram42_run24 : Option (Grid 12) := box5498_0_gram42_run24Rows.map Grid.ofRows
private theorem box5498_0_gram42_run24_eq : (box5498_0_gram42_run16.bind (run row5498Orientation.signs 8 0x217672858273617372637543713272617621432174802130532042103210538772855074806250628632613260324381803140317480)) = box5498_0_gram42_run24 := by decide +kernel

private def box5498_0_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram42_run24.bind (run row5498Orientation.signs 8 0x2176728582736173726375437132726176214321748021305320421032105387728550748062))).map Grid.toRows)
private def box5498_0_gram42_run32 : Option (Grid 12) := box5498_0_gram42_run32Rows.map Grid.ofRows
private theorem box5498_0_gram42_run32_eq : (box5498_0_gram42_run24.bind (run row5498Orientation.signs 8 0x2176728582736173726375437132726176214321748021305320421032105387728550748062)) = box5498_0_gram42_run32 := by decide +kernel

private def box5498_0_gram42_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram42_run32.bind (run row5498Orientation.signs 8 0x21767285827361737263754371327261762143217480))).map Grid.toRows)
private def box5498_0_gram42_run40 : Option (Grid 12) := box5498_0_gram42_run40Rows.map Grid.ofRows
private theorem box5498_0_gram42_run40_eq : (box5498_0_gram42_run32.bind (run row5498Orientation.signs 8 0x21767285827361737263754371327261762143217480)) = box5498_0_gram42_run40 := by decide +kernel

private def box5498_0_gram42_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram42_run40.bind (run row5498Orientation.signs 3 0x217672858273))).map Grid.toRows)
private def box5498_0_gram42_run48 : Option (Grid 12) := box5498_0_gram42_run48Rows.map Grid.ofRows
private theorem box5498_0_gram42_run48_eq : (box5498_0_gram42_run40.bind (run row5498Orientation.signs 3 0x217672858273)) = box5498_0_gram42_run48 := by decide +kernel

private theorem box5498_0_gram42_run : box5498_0_gram40_right.bind (run row5498Orientation.signs 51 0x217672858273617372637543713272617621432174802130532042103210538772855074806250628632613260324381803140317480754021303210748365828162806250628632603243818031403121303210658281628632438121303210816286322130) = box5498_0_gram42_run48 :=
  run_from_eq row5498Orientation.signs 8 43 0x217672858273617372637543713272617621432174802130532042103210538772855074806250628632613260324381803140317480754021303210748365828162806250628632603243818031403121303210658281628632438121303210816286322130 box5498_0_gram42_run0_eq (run_from_eq row5498Orientation.signs 8 35 0x2176728582736173726375437132726176214321748021305320421032105387728550748062506286326132603243818031403174807540213032107483658281628062506286326032438180314031213032106582 box5498_0_gram42_run8_eq (run_from_eq row5498Orientation.signs 8 27 0x21767285827361737263754371327261762143217480213053204210321053877285507480625062863261326032438180314031748075402130321074836582816280625062 box5498_0_gram42_run16_eq (run_from_eq row5498Orientation.signs 8 19 0x217672858273617372637543713272617621432174802130532042103210538772855074806250628632613260324381803140317480 box5498_0_gram42_run24_eq (run_from_eq row5498Orientation.signs 8 11 0x2176728582736173726375437132726176214321748021305320421032105387728550748062 box5498_0_gram42_run32_eq (run_from_eq row5498Orientation.signs 8 3 0x21767285827361737263754371327261762143217480 box5498_0_gram42_run40_eq (box5498_0_gram42_run48_eq))))))

def box5498_0_gram42 : Tree 12 := .close 51 0x217672858273617372637543713272617621432174802130532042103210538772855074806250628632613260324381803140317480754021303210748365828162806250628632603243818031403121303210658281628632438121303210816286322130
private theorem box5498_0_gram42_checked : box5498_0_gram42.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram40_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram42_run (by decide +kernel)

def box5498_0_gram40 : Tree 12 := .split 1 0x7183 2 3 (76634094997703) box5498_0_gram41 box5498_0_gram42
private theorem box5498_0_gram40_checked : box5498_0_gram40.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram39_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram40_run box5498_0_gram40_left_eq box5498_0_gram40_right_eq box5498_0_gram41_checked box5498_0_gram42_checked

private def box5498_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram39_right.bind (run row5498Orientation.signs 8 0x7240423074204320421042b87285748372614031b47075404310b06240314387b2837183))).map Grid.toRows)
private def box5498_0_gram43_run0 : Option (Grid 12) := box5498_0_gram43_run0Rows.map Grid.ofRows
private theorem box5498_0_gram43_run0_eq : (box5498_0_gram39_right.bind (run row5498Orientation.signs 8 0x7240423074204320421042b87285748372614031b47075404310b06240314387b2837183)) = box5498_0_gram43_run0 := by decide +kernel

private def box5498_0_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram43_run0.bind (run row5498Orientation.signs 8 0x7240423074204320421042b87285748372614031))).map Grid.toRows)
private def box5498_0_gram43_run8 : Option (Grid 12) := box5498_0_gram43_run8Rows.map Grid.ofRows
private theorem box5498_0_gram43_run8_eq : (box5498_0_gram43_run0.bind (run row5498Orientation.signs 8 0x7240423074204320421042b87285748372614031)) = box5498_0_gram43_run8 := by decide +kernel

private def box5498_0_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram43_run8.bind (run row5498Orientation.signs 2 0x72404230))).map Grid.toRows)
private def box5498_0_gram43_run16 : Option (Grid 12) := box5498_0_gram43_run16Rows.map Grid.ofRows
private theorem box5498_0_gram43_run16_eq : (box5498_0_gram43_run8.bind (run row5498Orientation.signs 2 0x72404230)) = box5498_0_gram43_run16 := by decide +kernel

private theorem box5498_0_gram43_run : box5498_0_gram39_right.bind (run row5498Orientation.signs 18 0x7240423074204320421042b87285748372614031b47075404310b06240314387b2837183) = box5498_0_gram43_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x7240423074204320421042b87285748372614031b47075404310b06240314387b2837183 box5498_0_gram43_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x7240423074204320421042b87285748372614031 box5498_0_gram43_run8_eq (box5498_0_gram43_run16_eq))

def box5498_0_gram43 : Tree 12 := .close 18 0x7240423074204320421042b87285748372614031b47075404310b06240314387b2837183
private theorem box5498_0_gram43_checked : box5498_0_gram43.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram43_run (by decide +kernel)

def box5498_0_gram39 : Tree 12 := .split 2 0x42858162 3 8 (156520458802562) box5498_0_gram40 box5498_0_gram43
private theorem box5498_0_gram39_checked : box5498_0_gram39.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram27_right = true :=
  Tree.checkToFrom_split_eq box5498_0_gram39_run box5498_0_gram39_left_eq box5498_0_gram39_right_eq box5498_0_gram40_checked box5498_0_gram43_checked

def box5498_0_gram27 : Tree 12 := .split 1 0x8673 2 8 (-156520458802562) box5498_0_gram28 box5498_0_gram39
private theorem box5498_0_gram27_checked : box5498_0_gram27.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_0_gram27_run box5498_0_gram27_left_eq box5498_0_gram27_right_eq box5498_0_gram28_checked box5498_0_gram39_checked

def box5498_0_gram1 : Tree 12 := .split 15 0x726350623210213032103261213032106032326121303210326121303210 3 8 (108883598559678) box5498_0_gram2 box5498_0_gram27
private theorem box5498_0_gram1_checked : box5498_0_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram1_run box5498_0_gram1_left_eq box5498_0_gram1_right_eq box5498_0_gram2_checked box5498_0_gram27_checked

private def box5498_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram0_right.bind (run row5498Orientation.signs 8 0x3210726350626032213032103261213032104285326121303210))).map Grid.toRows)
private def box5498_0_gram44_run0 : Option (Grid 12) := box5498_0_gram44_run0Rows.map Grid.ofRows
private theorem box5498_0_gram44_run0_eq : (box5498_0_gram0_right.bind (run row5498Orientation.signs 8 0x3210726350626032213032103261213032104285326121303210)) = box5498_0_gram44_run0 := by decide +kernel

private def box5498_0_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram44_run0.bind (run row5498Orientation.signs 5 0x32107263506260322130))).map Grid.toRows)
private def box5498_0_gram44_run8 : Option (Grid 12) := box5498_0_gram44_run8Rows.map Grid.ofRows
private theorem box5498_0_gram44_run8_eq : (box5498_0_gram44_run0.bind (run row5498Orientation.signs 5 0x32107263506260322130)) = box5498_0_gram44_run8 := by decide +kernel

private theorem box5498_0_gram44_run : box5498_0_gram0_right.bind (run row5498Orientation.signs 13 0x3210726350626032213032103261213032104285326121303210) = box5498_0_gram44_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x3210726350626032213032103261213032104285326121303210 box5498_0_gram44_run0_eq (box5498_0_gram44_run8_eq)

private def box5498_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram44_run8 0 0 3 8 (108883598559678) false).map Grid.toRows)
private def box5498_0_gram44_left : Option (Grid 12) := box5498_0_gram44_leftRows.map Grid.ofRows
private theorem box5498_0_gram44_left_eq : splitChild? row5498Orientation.signs box5498_0_gram44_run8 0 0 3 8 (108883598559678) false = box5498_0_gram44_left := by decide +kernel

private def box5498_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram44_run8 0 0 3 8 (108883598559678) true).map Grid.toRows)
private def box5498_0_gram44_right : Option (Grid 12) := box5498_0_gram44_rightRows.map Grid.ofRows
private theorem box5498_0_gram44_right_eq : splitChild? row5498Orientation.signs box5498_0_gram44_run8 0 0 3 8 (108883598559678) true = box5498_0_gram44_right := by decide +kernel

private def box5498_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram44_left.bind (run row5498Orientation.signs 1 0x8132))).map Grid.toRows)
private def box5498_0_gram45_run0 : Option (Grid 12) := box5498_0_gram45_run0Rows.map Grid.ofRows
private theorem box5498_0_gram45_run0_eq : (box5498_0_gram44_left.bind (run row5498Orientation.signs 1 0x8132)) = box5498_0_gram45_run0 := by decide +kernel

private theorem box5498_0_gram45_run : box5498_0_gram44_left.bind (run row5498Orientation.signs 1 0x8132) = box5498_0_gram45_run0 :=
  box5498_0_gram45_run0_eq

private def box5498_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram45_run0 0 0 2 8 (-61246738316794) false).map Grid.toRows)
private def box5498_0_gram45_left : Option (Grid 12) := box5498_0_gram45_leftRows.map Grid.ofRows
private theorem box5498_0_gram45_left_eq : splitChild? row5498Orientation.signs box5498_0_gram45_run0 0 0 2 8 (-61246738316794) false = box5498_0_gram45_left := by decide +kernel

private def box5498_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram45_run0 0 0 2 8 (-61246738316794) true).map Grid.toRows)
private def box5498_0_gram45_right : Option (Grid 12) := box5498_0_gram45_rightRows.map Grid.ofRows
private theorem box5498_0_gram45_right_eq : splitChild? row5498Orientation.signs box5498_0_gram45_run0 0 0 2 8 (-61246738316794) true = box5498_0_gram45_right := by decide +kernel

private def box5498_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram45_left.bind (run row5498Orientation.signs 1 0x8062))).map Grid.toRows)
private def box5498_0_gram46_run0 : Option (Grid 12) := box5498_0_gram46_run0Rows.map Grid.ofRows
private theorem box5498_0_gram46_run0_eq : (box5498_0_gram45_left.bind (run row5498Orientation.signs 1 0x8062)) = box5498_0_gram46_run0 := by decide +kernel

private theorem box5498_0_gram46_run : box5498_0_gram45_left.bind (run row5498Orientation.signs 1 0x8062) = box5498_0_gram46_run0 :=
  box5498_0_gram46_run0_eq

private def box5498_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram46_run0 0 0 3 8 (61246738316794) false).map Grid.toRows)
private def box5498_0_gram46_left : Option (Grid 12) := box5498_0_gram46_leftRows.map Grid.ofRows
private theorem box5498_0_gram46_left_eq : splitChild? row5498Orientation.signs box5498_0_gram46_run0 0 0 3 8 (61246738316794) false = box5498_0_gram46_left := by decide +kernel

private def box5498_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram46_run0 0 0 3 8 (61246738316794) true).map Grid.toRows)
private def box5498_0_gram46_right : Option (Grid 12) := box5498_0_gram46_rightRows.map Grid.ofRows
private theorem box5498_0_gram46_right_eq : splitChild? row5498Orientation.signs box5498_0_gram46_run0 0 0 3 8 (61246738316794) true = box5498_0_gram46_right := by decide +kernel

private def box5498_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram46_left.bind (run row5498Orientation.signs 8 0x807280628632723132808230728571838073))).map Grid.toRows)
private def box5498_0_gram47_run0 : Option (Grid 12) := box5498_0_gram47_run0Rows.map Grid.ofRows
private theorem box5498_0_gram47_run0_eq : (box5498_0_gram46_left.bind (run row5498Orientation.signs 8 0x807280628632723132808230728571838073)) = box5498_0_gram47_run0 := by decide +kernel

private def box5498_0_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram47_run0.bind (run row5498Orientation.signs 1 0x8072))).map Grid.toRows)
private def box5498_0_gram47_run8 : Option (Grid 12) := box5498_0_gram47_run8Rows.map Grid.ofRows
private theorem box5498_0_gram47_run8_eq : (box5498_0_gram47_run0.bind (run row5498Orientation.signs 1 0x8072)) = box5498_0_gram47_run8 := by decide +kernel

private theorem box5498_0_gram47_run : box5498_0_gram46_left.bind (run row5498Orientation.signs 9 0x807280628632723132808230728571838073) = box5498_0_gram47_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x807280628632723132808230728571838073 box5498_0_gram47_run0_eq (box5498_0_gram47_run8_eq)

def box5498_0_gram47 : Tree 12 := .close 9 0x807280628632723132808230728571838073
private theorem box5498_0_gram47_checked : box5498_0_gram47.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram46_left = true :=
  Tree.checkToFrom_close_eq box5498_0_gram47_run (by decide +kernel)

private def box5498_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram46_right.bind (run row5498Orientation.signs 8 0x6032328132418321213042833241428343818132))).map Grid.toRows)
private def box5498_0_gram48_run0 : Option (Grid 12) := box5498_0_gram48_run0Rows.map Grid.ofRows
private theorem box5498_0_gram48_run0_eq : (box5498_0_gram46_right.bind (run row5498Orientation.signs 8 0x6032328132418321213042833241428343818132)) = box5498_0_gram48_run0 := by decide +kernel

private def box5498_0_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram48_run0.bind (run row5498Orientation.signs 2 0x60323281))).map Grid.toRows)
private def box5498_0_gram48_run8 : Option (Grid 12) := box5498_0_gram48_run8Rows.map Grid.ofRows
private theorem box5498_0_gram48_run8_eq : (box5498_0_gram48_run0.bind (run row5498Orientation.signs 2 0x60323281)) = box5498_0_gram48_run8 := by decide +kernel

private theorem box5498_0_gram48_run : box5498_0_gram46_right.bind (run row5498Orientation.signs 10 0x6032328132418321213042833241428343818132) = box5498_0_gram48_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x6032328132418321213042833241428343818132 box5498_0_gram48_run0_eq (box5498_0_gram48_run8_eq)

def box5498_0_gram48 : Tree 12 := .close 10 0x6032328132418321213042833241428343818132
private theorem box5498_0_gram48_checked : box5498_0_gram48.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram48_run (by decide +kernel)

def box5498_0_gram46 : Tree 12 := .split 1 0x8062 3 8 (61246738316794) box5498_0_gram47 box5498_0_gram48
private theorem box5498_0_gram46_checked : box5498_0_gram46.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram45_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram46_run box5498_0_gram46_left_eq box5498_0_gram46_right_eq box5498_0_gram47_checked box5498_0_gram48_checked

private def box5498_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram45_right.bind (run row5498Orientation.signs 8 0x5087708575828062506286327231328072857183807365828052813286218321))).map Grid.toRows)
private def box5498_0_gram49_run0 : Option (Grid 12) := box5498_0_gram49_run0Rows.map Grid.ofRows
private theorem box5498_0_gram49_run0_eq : (box5498_0_gram45_right.bind (run row5498Orientation.signs 8 0x5087708575828062506286327231328072857183807365828052813286218321)) = box5498_0_gram49_run0 := by decide +kernel

private def box5498_0_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram49_run0.bind (run row5498Orientation.signs 8 0x50877085758280625062863272313280))).map Grid.toRows)
private def box5498_0_gram49_run8 : Option (Grid 12) := box5498_0_gram49_run8Rows.map Grid.ofRows
private theorem box5498_0_gram49_run8_eq : (box5498_0_gram49_run0.bind (run row5498Orientation.signs 8 0x50877085758280625062863272313280)) = box5498_0_gram49_run8 := by decide +kernel

private theorem box5498_0_gram49_run : box5498_0_gram45_right.bind (run row5498Orientation.signs 16 0x5087708575828062506286327231328072857183807365828052813286218321) = box5498_0_gram49_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x5087708575828062506286327231328072857183807365828052813286218321 box5498_0_gram49_run0_eq (box5498_0_gram49_run8_eq)

def box5498_0_gram49 : Tree 12 := .close 16 0x5087708575828062506286327231328072857183807365828052813286218321
private theorem box5498_0_gram49_checked : box5498_0_gram49.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram45_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram49_run (by decide +kernel)

def box5498_0_gram45 : Tree 12 := .split 1 0x8132 2 8 (-61246738316794) box5498_0_gram46 box5498_0_gram49
private theorem box5498_0_gram45_checked : box5498_0_gram45.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram44_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram45_run box5498_0_gram45_left_eq box5498_0_gram45_right_eq box5498_0_gram46_checked box5498_0_gram49_checked

private def box5498_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram44_right.bind (run row5498Orientation.signs 1 0x8173))).map Grid.toRows)
private def box5498_0_gram50_run0 : Option (Grid 12) := box5498_0_gram50_run0Rows.map Grid.ofRows
private theorem box5498_0_gram50_run0_eq : (box5498_0_gram44_right.bind (run row5498Orientation.signs 1 0x8173)) = box5498_0_gram50_run0 := by decide +kernel

private theorem box5498_0_gram50_run : box5498_0_gram44_right.bind (run row5498Orientation.signs 1 0x8173) = box5498_0_gram50_run0 :=
  box5498_0_gram50_run0_eq

private def box5498_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram50_run0 0 0 2 8 (-61246738316794) false).map Grid.toRows)
private def box5498_0_gram50_left : Option (Grid 12) := box5498_0_gram50_leftRows.map Grid.ofRows
private theorem box5498_0_gram50_left_eq : splitChild? row5498Orientation.signs box5498_0_gram50_run0 0 0 2 8 (-61246738316794) false = box5498_0_gram50_left := by decide +kernel

private def box5498_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram50_run0 0 0 2 8 (-61246738316794) true).map Grid.toRows)
private def box5498_0_gram50_right : Option (Grid 12) := box5498_0_gram50_rightRows.map Grid.ofRows
private theorem box5498_0_gram50_right_eq : splitChild? row5498Orientation.signs box5498_0_gram50_run0 0 0 2 8 (-61246738316794) true = box5498_0_gram50_right := by decide +kernel

private def box5498_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram50_left.bind (run row5498Orientation.signs 4 0x7285816280628632))).map Grid.toRows)
private def box5498_0_gram51_run0 : Option (Grid 12) := box5498_0_gram51_run0Rows.map Grid.ofRows
private theorem box5498_0_gram51_run0_eq : (box5498_0_gram50_left.bind (run row5498Orientation.signs 4 0x7285816280628632)) = box5498_0_gram51_run0 := by decide +kernel

private theorem box5498_0_gram51_run : box5498_0_gram50_left.bind (run row5498Orientation.signs 4 0x7285816280628632) = box5498_0_gram51_run0 :=
  box5498_0_gram51_run0_eq

private def box5498_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram51_run0 0 0 3 8 (156520458802562) false).map Grid.toRows)
private def box5498_0_gram51_left : Option (Grid 12) := box5498_0_gram51_leftRows.map Grid.ofRows
private theorem box5498_0_gram51_left_eq : splitChild? row5498Orientation.signs box5498_0_gram51_run0 0 0 3 8 (156520458802562) false = box5498_0_gram51_left := by decide +kernel

private def box5498_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_0_gram51_run0 0 0 3 8 (156520458802562) true).map Grid.toRows)
private def box5498_0_gram51_right : Option (Grid 12) := box5498_0_gram51_rightRows.map Grid.ofRows
private theorem box5498_0_gram51_right_eq : splitChild? row5498Orientation.signs box5498_0_gram51_run0 0 0 3 8 (156520458802562) true = box5498_0_gram51_right := by decide +kernel

private def box5498_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram51_left.bind (run row5498Orientation.signs 8 0x814242814271425174217480213051204210321032877285758450747183806251428632813272618231403183214321748021304210321032878062813272614031863021303287748343817261803171838132))).map Grid.toRows)
private def box5498_0_gram52_run0 : Option (Grid 12) := box5498_0_gram52_run0Rows.map Grid.ofRows
private theorem box5498_0_gram52_run0_eq : (box5498_0_gram51_left.bind (run row5498Orientation.signs 8 0x814242814271425174217480213051204210321032877285758450747183806251428632813272618231403183214321748021304210321032878062813272614031863021303287748343817261803171838132)) = box5498_0_gram52_run0 := by decide +kernel

private def box5498_0_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram52_run0.bind (run row5498Orientation.signs 8 0x8142428142714251742174802130512042103210328772857584507471838062514286328132726182314031832143217480213042103210328780628132726140318630))).map Grid.toRows)
private def box5498_0_gram52_run8 : Option (Grid 12) := box5498_0_gram52_run8Rows.map Grid.ofRows
private theorem box5498_0_gram52_run8_eq : (box5498_0_gram52_run0.bind (run row5498Orientation.signs 8 0x8142428142714251742174802130512042103210328772857584507471838062514286328132726182314031832143217480213042103210328780628132726140318630)) = box5498_0_gram52_run8 := by decide +kernel

private def box5498_0_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram52_run8.bind (run row5498Orientation.signs 8 0x81424281427142517421748021305120421032103287728575845074718380625142863281327261823140318321432174802130))).map Grid.toRows)
private def box5498_0_gram52_run16 : Option (Grid 12) := box5498_0_gram52_run16Rows.map Grid.ofRows
private theorem box5498_0_gram52_run16_eq : (box5498_0_gram52_run8.bind (run row5498Orientation.signs 8 0x81424281427142517421748021305120421032103287728575845074718380625142863281327261823140318321432174802130)) = box5498_0_gram52_run16 := by decide +kernel

private def box5498_0_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram52_run16.bind (run row5498Orientation.signs 8 0x814242814271425174217480213051204210321032877285758450747183806251428632))).map Grid.toRows)
private def box5498_0_gram52_run24 : Option (Grid 12) := box5498_0_gram52_run24Rows.map Grid.ofRows
private theorem box5498_0_gram52_run24_eq : (box5498_0_gram52_run16.bind (run row5498Orientation.signs 8 0x814242814271425174217480213051204210321032877285758450747183806251428632)) = box5498_0_gram52_run24 := by decide +kernel

private def box5498_0_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram52_run24.bind (run row5498Orientation.signs 8 0x8142428142714251742174802130512042103210))).map Grid.toRows)
private def box5498_0_gram52_run32 : Option (Grid 12) := box5498_0_gram52_run32Rows.map Grid.ofRows
private theorem box5498_0_gram52_run32_eq : (box5498_0_gram52_run24.bind (run row5498Orientation.signs 8 0x8142428142714251742174802130512042103210)) = box5498_0_gram52_run32 := by decide +kernel

private def box5498_0_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram52_run32.bind (run row5498Orientation.signs 2 0x81424281))).map Grid.toRows)
private def box5498_0_gram52_run40 : Option (Grid 12) := box5498_0_gram52_run40Rows.map Grid.ofRows
private theorem box5498_0_gram52_run40_eq : (box5498_0_gram52_run32.bind (run row5498Orientation.signs 2 0x81424281)) = box5498_0_gram52_run40 := by decide +kernel

private theorem box5498_0_gram52_run : box5498_0_gram51_left.bind (run row5498Orientation.signs 42 0x814242814271425174217480213051204210321032877285758450747183806251428632813272618231403183214321748021304210321032878062813272614031863021303287748343817261803171838132) = box5498_0_gram52_run40 :=
  run_from_eq row5498Orientation.signs 8 34 0x814242814271425174217480213051204210321032877285758450747183806251428632813272618231403183214321748021304210321032878062813272614031863021303287748343817261803171838132 box5498_0_gram52_run0_eq (run_from_eq row5498Orientation.signs 8 26 0x8142428142714251742174802130512042103210328772857584507471838062514286328132726182314031832143217480213042103210328780628132726140318630 box5498_0_gram52_run8_eq (run_from_eq row5498Orientation.signs 8 18 0x81424281427142517421748021305120421032103287728575845074718380625142863281327261823140318321432174802130 box5498_0_gram52_run16_eq (run_from_eq row5498Orientation.signs 8 10 0x814242814271425174217480213051204210321032877285758450747183806251428632 box5498_0_gram52_run24_eq (run_from_eq row5498Orientation.signs 8 2 0x8142428142714251742174802130512042103210 box5498_0_gram52_run32_eq (box5498_0_gram52_run40_eq)))))

def box5498_0_gram52 : Tree 12 := .close 42 0x814242814271425174217480213051204210321032877285758450747183806251428632813272618231403183214321748021304210321032878062813272614031863021303287748343817261803171838132
private theorem box5498_0_gram52_checked : box5498_0_gram52.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram51_left = true :=
  Tree.checkToFrom_close_eq box5498_0_gram52_run (by decide +kernel)

private def box5498_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram51_right.bind (run row5498Orientation.signs 8 0x7240423074204320421042b872857584b473748143814081b27180314031b3874387b194918471847183816280628631))).map Grid.toRows)
private def box5498_0_gram53_run0 : Option (Grid 12) := box5498_0_gram53_run0Rows.map Grid.ofRows
private theorem box5498_0_gram53_run0_eq : (box5498_0_gram51_right.bind (run row5498Orientation.signs 8 0x7240423074204320421042b872857584b473748143814081b27180314031b3874387b194918471847183816280628631)) = box5498_0_gram53_run0 := by decide +kernel

private def box5498_0_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram53_run0.bind (run row5498Orientation.signs 8 0x7240423074204320421042b872857584b473748143814081b27180314031b387))).map Grid.toRows)
private def box5498_0_gram53_run8 : Option (Grid 12) := box5498_0_gram53_run8Rows.map Grid.ofRows
private theorem box5498_0_gram53_run8_eq : (box5498_0_gram53_run0.bind (run row5498Orientation.signs 8 0x7240423074204320421042b872857584b473748143814081b27180314031b387)) = box5498_0_gram53_run8 := by decide +kernel

private def box5498_0_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram53_run8.bind (run row5498Orientation.signs 8 0x7240423074204320421042b872857584))).map Grid.toRows)
private def box5498_0_gram53_run16 : Option (Grid 12) := box5498_0_gram53_run16Rows.map Grid.ofRows
private theorem box5498_0_gram53_run16_eq : (box5498_0_gram53_run8.bind (run row5498Orientation.signs 8 0x7240423074204320421042b872857584)) = box5498_0_gram53_run16 := by decide +kernel

private theorem box5498_0_gram53_run : box5498_0_gram51_right.bind (run row5498Orientation.signs 24 0x7240423074204320421042b872857584b473748143814081b27180314031b3874387b194918471847183816280628631) = box5498_0_gram53_run16 :=
  run_from_eq row5498Orientation.signs 8 16 0x7240423074204320421042b872857584b473748143814081b27180314031b3874387b194918471847183816280628631 box5498_0_gram53_run0_eq (run_from_eq row5498Orientation.signs 8 8 0x7240423074204320421042b872857584b473748143814081b27180314031b387 box5498_0_gram53_run8_eq (box5498_0_gram53_run16_eq))

def box5498_0_gram53 : Tree 12 := .close 24 0x7240423074204320421042b872857584b473748143814081b27180314031b3874387b194918471847183816280628631
private theorem box5498_0_gram53_checked : box5498_0_gram53.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram51_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram53_run (by decide +kernel)

def box5498_0_gram51 : Tree 12 := .split 4 0x7285816280628632 3 8 (156520458802562) box5498_0_gram52 box5498_0_gram53
private theorem box5498_0_gram51_checked : box5498_0_gram51.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram50_left = true :=
  Tree.checkToFrom_split_eq box5498_0_gram51_run box5498_0_gram51_left_eq box5498_0_gram51_right_eq box5498_0_gram52_checked box5498_0_gram53_checked

private def box5498_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_0_gram50_right.bind (run row5498Orientation.signs 8 0x32103287728521838362816286328621))).map Grid.toRows)
private def box5498_0_gram54_run0 : Option (Grid 12) := box5498_0_gram54_run0Rows.map Grid.ofRows
private theorem box5498_0_gram54_run0_eq : (box5498_0_gram50_right.bind (run row5498Orientation.signs 8 0x32103287728521838362816286328621)) = box5498_0_gram54_run0 := by decide +kernel

private theorem box5498_0_gram54_run : box5498_0_gram50_right.bind (run row5498Orientation.signs 8 0x32103287728521838362816286328621) = box5498_0_gram54_run0 :=
  box5498_0_gram54_run0_eq

def box5498_0_gram54 : Tree 12 := .close 8 0x32103287728521838362816286328621
private theorem box5498_0_gram54_checked : box5498_0_gram54.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram50_right = true :=
  Tree.checkToFrom_close_eq box5498_0_gram54_run (by decide +kernel)

def box5498_0_gram50 : Tree 12 := .split 1 0x8173 2 8 (-61246738316794) box5498_0_gram51 box5498_0_gram54
private theorem box5498_0_gram50_checked : box5498_0_gram50.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram44_right = true :=
  Tree.checkToFrom_split_eq box5498_0_gram50_run box5498_0_gram50_left_eq box5498_0_gram50_right_eq box5498_0_gram51_checked box5498_0_gram54_checked

def box5498_0_gram44 : Tree 12 := .split 13 0x3210726350626032213032103261213032104285326121303210 3 8 (108883598559678) box5498_0_gram45 box5498_0_gram50
private theorem box5498_0_gram44_checked : box5498_0_gram44.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_0_gram44_run box5498_0_gram44_left_eq box5498_0_gram44_right_eq box5498_0_gram45_checked box5498_0_gram50_checked

def box5498_0_gram0 : Tree 12 := .split 14 0xb163716332612130321076b3326121303210b37676b3326140312130 2 8 (-108883598559678) box5498_0_gram1 box5498_0_gram44
private theorem box5498_0_gram0_checked : box5498_0_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_0_start = true :=
  Tree.checkToFrom_split_eq box5498_0_gram0_run box5498_0_gram0_left_eq box5498_0_gram0_right_eq box5498_0_gram1_checked box5498_0_gram44_checked

def box5498_0 : CoherenceTree 12 := .box box5498_0_gram0

theorem box5498_0_checked : box5498_0.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box5498_0_gram0)
    box5498_0_start_eq box5498_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
