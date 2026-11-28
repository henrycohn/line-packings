module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12898 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12898_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12898Pattern row12898Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12898_6_start : Option (Grid 12) := box12898_6_startRows.map Grid.ofRows
private theorem box12898_6_start_eq : (some (angleStart row12898Pattern row12898Cuts (206004498580110, 206373934487043))) = box12898_6_start := by decide +kernel

private def box12898_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_start.bind (run row12898Orientation.signs 8 0x213060323260b295a0639062a9426032))).map Grid.toRows)
private def box12898_6_gram0_run0 : Option (Grid 12) := box12898_6_gram0_run0Rows.map Grid.ofRows
private theorem box12898_6_gram0_run0_eq : (box12898_6_start.bind (run row12898Orientation.signs 8 0x213060323260b295a0639062a9426032)) = box12898_6_gram0_run0 := by decide +kernel

private theorem box12898_6_gram0_run : box12898_6_start.bind (run row12898Orientation.signs 8 0x213060323260b295a0639062a9426032) = box12898_6_gram0_run0 :=
  box12898_6_gram0_run0_eq

private def box12898_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram0_run0 0 0 6 7 (113219021286510) false).map Grid.toRows)
private def box12898_6_gram0_left : Option (Grid 12) := box12898_6_gram0_leftRows.map Grid.ofRows
private theorem box12898_6_gram0_left_eq : splitChild? row12898Orientation.signs box12898_6_gram0_run0 0 0 6 7 (113219021286510) false = box12898_6_gram0_left := by decide +kernel

private def box12898_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram0_run0 0 0 6 7 (113219021286510) true).map Grid.toRows)
private def box12898_6_gram0_right : Option (Grid 12) := box12898_6_gram0_rightRows.map Grid.ofRows
private theorem box12898_6_gram0_right_eq : splitChild? row12898Orientation.signs box12898_6_gram0_run0 0 0 6 7 (113219021286510) true = box12898_6_gram0_right := by decide +kernel

private theorem box12898_6_gram1_run : box12898_6_gram0_left.bind (run row12898Orientation.signs 0 0x0) = box12898_6_gram0_left :=
  run_from_zero row12898Orientation.signs 0 box12898_6_gram0_left

private def box12898_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram0_left 0 0 7 8 (122477953856427) false).map Grid.toRows)
private def box12898_6_gram1_left : Option (Grid 12) := box12898_6_gram1_leftRows.map Grid.ofRows
private theorem box12898_6_gram1_left_eq : splitChild? row12898Orientation.signs box12898_6_gram0_left 0 0 7 8 (122477953856427) false = box12898_6_gram1_left := by decide +kernel

private def box12898_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram0_left 0 0 7 8 (122477953856427) true).map Grid.toRows)
private def box12898_6_gram1_right : Option (Grid 12) := box12898_6_gram1_rightRows.map Grid.ofRows
private theorem box12898_6_gram1_right_eq : splitChild? row12898Orientation.signs box12898_6_gram0_left 0 0 7 8 (122477953856427) true = box12898_6_gram1_right := by decide +kernel

private def box12898_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173))).map Grid.toRows)
private def box12898_6_gram2_run0 : Option (Grid 12) := box12898_6_gram2_run0Rows.map Grid.ofRows
private theorem box12898_6_gram2_run0_eq : (box12898_6_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173)) = box12898_6_gram2_run0 := by decide +kernel

private theorem box12898_6_gram2_run : box12898_6_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173) = box12898_6_gram2_run0 :=
  box12898_6_gram2_run0_eq

private def box12898_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram2_run0 0 0 6 7 (66641564686244) false).map Grid.toRows)
private def box12898_6_gram2_left : Option (Grid 12) := box12898_6_gram2_leftRows.map Grid.ofRows
private theorem box12898_6_gram2_left_eq : splitChild? row12898Orientation.signs box12898_6_gram2_run0 0 0 6 7 (66641564686244) false = box12898_6_gram2_left := by decide +kernel

private def box12898_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram2_run0 0 0 6 7 (66641564686244) true).map Grid.toRows)
private def box12898_6_gram2_right : Option (Grid 12) := box12898_6_gram2_rightRows.map Grid.ofRows
private theorem box12898_6_gram2_right_eq : splitChild? row12898Orientation.signs box12898_6_gram2_run0 0 0 6 7 (66641564686244) true = box12898_6_gram2_right := by decide +kernel

private theorem box12898_6_gram3_run : box12898_6_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_6_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_6_gram2_left

private def box12898_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram2_left 0 0 7 8 (83737760092823) false).map Grid.toRows)
private def box12898_6_gram3_left : Option (Grid 12) := box12898_6_gram3_leftRows.map Grid.ofRows
private theorem box12898_6_gram3_left_eq : splitChild? row12898Orientation.signs box12898_6_gram2_left 0 0 7 8 (83737760092823) false = box12898_6_gram3_left := by decide +kernel

private def box12898_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram2_left 0 0 7 8 (83737760092823) true).map Grid.toRows)
private def box12898_6_gram3_right : Option (Grid 12) := box12898_6_gram3_rightRows.map Grid.ofRows
private theorem box12898_6_gram3_right_eq : splitChild? row12898Orientation.signs box12898_6_gram2_left 0 0 7 8 (83737760092823) true = box12898_6_gram3_right := by decide +kernel

private def box12898_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram3_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a871))).map Grid.toRows)
private def box12898_6_gram4_run0 : Option (Grid 12) := box12898_6_gram4_run0Rows.map Grid.ofRows
private theorem box12898_6_gram4_run0_eq : (box12898_6_gram3_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a871)) = box12898_6_gram4_run0 := by decide +kernel

private theorem box12898_6_gram4_run : box12898_6_gram3_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a871) = box12898_6_gram4_run0 :=
  box12898_6_gram4_run0_eq

def box12898_6_gram4 : Tree 12 := .close 4 0x71a881a7a187a871
private theorem box12898_6_gram4_checked : box12898_6_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_6_gram4_run (by decide +kernel)

private def box12898_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram3_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_6_gram5_run0 : Option (Grid 12) := box12898_6_gram5_run0Rows.map Grid.ofRows
private theorem box12898_6_gram5_run0_eq : (box12898_6_gram3_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_6_gram5_run0 := by decide +kernel

private theorem box12898_6_gram5_run : box12898_6_gram3_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_6_gram5_run0 :=
  box12898_6_gram5_run0_eq

private def box12898_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram5_run0 0 0 6 7 (43352836386111) false).map Grid.toRows)
private def box12898_6_gram5_left : Option (Grid 12) := box12898_6_gram5_leftRows.map Grid.ofRows
private theorem box12898_6_gram5_left_eq : splitChild? row12898Orientation.signs box12898_6_gram5_run0 0 0 6 7 (43352836386111) false = box12898_6_gram5_left := by decide +kernel

private def box12898_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram5_run0 0 0 6 7 (43352836386111) true).map Grid.toRows)
private def box12898_6_gram5_right : Option (Grid 12) := box12898_6_gram5_rightRows.map Grid.ofRows
private theorem box12898_6_gram5_right_eq : splitChild? row12898Orientation.signs box12898_6_gram5_run0 0 0 6 7 (43352836386111) true = box12898_6_gram5_right := by decide +kernel

private def box12898_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram5_left.bind (run row12898Orientation.signs 1 0xb673))).map Grid.toRows)
private def box12898_6_gram6_run0 : Option (Grid 12) := box12898_6_gram6_run0Rows.map Grid.ofRows
private theorem box12898_6_gram6_run0_eq : (box12898_6_gram5_left.bind (run row12898Orientation.signs 1 0xb673)) = box12898_6_gram6_run0 := by decide +kernel

private theorem box12898_6_gram6_run : box12898_6_gram5_left.bind (run row12898Orientation.signs 1 0xb673) = box12898_6_gram6_run0 :=
  box12898_6_gram6_run0_eq

private def box12898_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram6_run0 0 0 7 8 (103107856974625) false).map Grid.toRows)
private def box12898_6_gram6_left : Option (Grid 12) := box12898_6_gram6_leftRows.map Grid.ofRows
private theorem box12898_6_gram6_left_eq : splitChild? row12898Orientation.signs box12898_6_gram6_run0 0 0 7 8 (103107856974625) false = box12898_6_gram6_left := by decide +kernel

private def box12898_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram6_run0 0 0 7 8 (103107856974625) true).map Grid.toRows)
private def box12898_6_gram6_right : Option (Grid 12) := box12898_6_gram6_rightRows.map Grid.ofRows
private theorem box12898_6_gram6_right_eq : splitChild? row12898Orientation.signs box12898_6_gram6_run0 0 0 7 8 (103107856974625) true = box12898_6_gram6_right := by decide +kernel

private def box12898_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram6_left.bind (run row12898Orientation.signs 30 0x763272b176a1b2a172a1a24172312130321021b9b1a871a861a891a781a7ba87a1876187a896ba76a976b183718363b8619881a7b687b38797869783))).map Grid.toRows)
private def box12898_6_gram7_run0 : Option (Grid 12) := box12898_6_gram7_run0Rows.map Grid.ofRows
private theorem box12898_6_gram7_run0_eq : (box12898_6_gram6_left.bind (run row12898Orientation.signs 30 0x763272b176a1b2a172a1a24172312130321021b9b1a871a861a891a781a7ba87a1876187a896ba76a976b183718363b8619881a7b687b38797869783)) = box12898_6_gram7_run0 := by decide +kernel

private theorem box12898_6_gram7_run : box12898_6_gram6_left.bind (run row12898Orientation.signs 30 0x763272b176a1b2a172a1a24172312130321021b9b1a871a861a891a781a7ba87a1876187a896ba76a976b183718363b8619881a7b687b38797869783) = box12898_6_gram7_run0 :=
  box12898_6_gram7_run0_eq

def box12898_6_gram7 : Tree 12 := .close 30 0x763272b176a1b2a172a1a24172312130321021b9b1a871a861a891a781a7ba87a1876187a896ba76a976b183718363b8619881a7b687b38797869783
private theorem box12898_6_gram7_checked : box12898_6_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box12898_6_gram7_run (by decide +kernel)

private def box12898_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram6_right.bind (run row12898Orientation.signs 32 0x95323291932191b0938021305320321053b932b921b950b953b7937690766073b16391b290b2b0626130213032b963b893769076b183b673b0736073706375b963b8b687b38797869783))).map Grid.toRows)
private def box12898_6_gram8_run0 : Option (Grid 12) := box12898_6_gram8_run0Rows.map Grid.ofRows
private theorem box12898_6_gram8_run0_eq : (box12898_6_gram6_right.bind (run row12898Orientation.signs 32 0x95323291932191b0938021305320321053b932b921b950b953b7937690766073b16391b290b2b0626130213032b963b893769076b183b673b0736073706375b963b8b687b38797869783)) = box12898_6_gram8_run0 := by decide +kernel

private def box12898_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram8_run0.bind (run row12898Orientation.signs 5 0x95323291932191b09380))).map Grid.toRows)
private def box12898_6_gram8_run32 : Option (Grid 12) := box12898_6_gram8_run32Rows.map Grid.ofRows
private theorem box12898_6_gram8_run32_eq : (box12898_6_gram8_run0.bind (run row12898Orientation.signs 5 0x95323291932191b09380)) = box12898_6_gram8_run32 := by decide +kernel

private theorem box12898_6_gram8_run : box12898_6_gram6_right.bind (run row12898Orientation.signs 37 0x95323291932191b0938021305320321053b932b921b950b953b7937690766073b16391b290b2b0626130213032b963b893769076b183b673b0736073706375b963b8b687b38797869783) = box12898_6_gram8_run32 :=
  run_from_eq row12898Orientation.signs 32 5 0x95323291932191b0938021305320321053b932b921b950b953b7937690766073b16391b290b2b0626130213032b963b893769076b183b673b0736073706375b963b8b687b38797869783 box12898_6_gram8_run0_eq (box12898_6_gram8_run32_eq)

def box12898_6_gram8 : Tree 12 := .close 37 0x95323291932191b0938021305320321053b932b921b950b953b7937690766073b16391b290b2b0626130213032b963b893769076b183b673b0736073706375b963b8b687b38797869783
private theorem box12898_6_gram8_checked : box12898_6_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box12898_6_gram8_run (by decide +kernel)

def box12898_6_gram6 : Tree 12 := .split 1 0xb673 7 8 (103107856974625) box12898_6_gram7 box12898_6_gram8
private theorem box12898_6_gram6_checked : box12898_6_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box12898_6_gram6_run box12898_6_gram6_left_eq box12898_6_gram6_right_eq box12898_6_gram7_checked box12898_6_gram8_checked

private theorem box12898_6_gram9_run : box12898_6_gram5_right.bind (run row12898Orientation.signs 0 0x0) = box12898_6_gram5_right :=
  run_from_zero row12898Orientation.signs 0 box12898_6_gram5_right

private def box12898_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram5_right 0 0 7 8 (103107856974625) false).map Grid.toRows)
private def box12898_6_gram9_left : Option (Grid 12) := box12898_6_gram9_leftRows.map Grid.ofRows
private theorem box12898_6_gram9_left_eq : splitChild? row12898Orientation.signs box12898_6_gram5_right 0 0 7 8 (103107856974625) false = box12898_6_gram9_left := by decide +kernel

private def box12898_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram5_right 0 0 7 8 (103107856974625) true).map Grid.toRows)
private def box12898_6_gram9_right : Option (Grid 12) := box12898_6_gram9_rightRows.map Grid.ofRows
private theorem box12898_6_gram9_right_eq : splitChild? row12898Orientation.signs box12898_6_gram5_right 0 0 7 8 (103107856974625) true = box12898_6_gram9_right := by decide +kernel

private def box12898_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram9_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a876))).map Grid.toRows)
private def box12898_6_gram10_run0 : Option (Grid 12) := box12898_6_gram10_run0Rows.map Grid.ofRows
private theorem box12898_6_gram10_run0_eq : (box12898_6_gram9_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a876)) = box12898_6_gram10_run0 := by decide +kernel

private theorem box12898_6_gram10_run : box12898_6_gram9_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a876) = box12898_6_gram10_run0 :=
  box12898_6_gram10_run0_eq

def box12898_6_gram10 : Tree 12 := .close 4 0x71a881a7a187a876
private theorem box12898_6_gram10_checked : box12898_6_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box12898_6_gram10_run (by decide +kernel)

private def box12898_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram9_right.bind (run row12898Orientation.signs 5 0x91b29783b18393b8b387))).map Grid.toRows)
private def box12898_6_gram11_run0 : Option (Grid 12) := box12898_6_gram11_run0Rows.map Grid.ofRows
private theorem box12898_6_gram11_run0_eq : (box12898_6_gram9_right.bind (run row12898Orientation.signs 5 0x91b29783b18393b8b387)) = box12898_6_gram11_run0 := by decide +kernel

private theorem box12898_6_gram11_run : box12898_6_gram9_right.bind (run row12898Orientation.signs 5 0x91b29783b18393b8b387) = box12898_6_gram11_run0 :=
  box12898_6_gram11_run0_eq

private def box12898_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram11_run0 0 0 6 7 (54997200536177) false).map Grid.toRows)
private def box12898_6_gram11_left : Option (Grid 12) := box12898_6_gram11_leftRows.map Grid.ofRows
private theorem box12898_6_gram11_left_eq : splitChild? row12898Orientation.signs box12898_6_gram11_run0 0 0 6 7 (54997200536177) false = box12898_6_gram11_left := by decide +kernel

private def box12898_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram11_run0 0 0 6 7 (54997200536177) true).map Grid.toRows)
private def box12898_6_gram11_right : Option (Grid 12) := box12898_6_gram11_rightRows.map Grid.ofRows
private theorem box12898_6_gram11_right_eq : splitChild? row12898Orientation.signs box12898_6_gram11_run0 0 0 6 7 (54997200536177) true = box12898_6_gram11_right := by decide +kernel

private def box12898_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram11_left.bind (run row12898Orientation.signs 5 0x968797a6a9869786a876))).map Grid.toRows)
private def box12898_6_gram12_run0 : Option (Grid 12) := box12898_6_gram12_run0Rows.map Grid.ofRows
private theorem box12898_6_gram12_run0_eq : (box12898_6_gram11_left.bind (run row12898Orientation.signs 5 0x968797a6a9869786a876)) = box12898_6_gram12_run0 := by decide +kernel

private theorem box12898_6_gram12_run : box12898_6_gram11_left.bind (run row12898Orientation.signs 5 0x968797a6a9869786a876) = box12898_6_gram12_run0 :=
  box12898_6_gram12_run0_eq

def box12898_6_gram12 : Tree 12 := .close 5 0x968797a6a9869786a876
private theorem box12898_6_gram12_checked : box12898_6_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box12898_6_gram12_run (by decide +kernel)

private def box12898_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram11_right.bind (run row12898Orientation.signs 28 0x80b780a7708680736073a0637063b0626032703160316130321021b963b871a86198b687b18781a370a3b673b073a031a3876387a376a076))).map Grid.toRows)
private def box12898_6_gram13_run0 : Option (Grid 12) := box12898_6_gram13_run0Rows.map Grid.ofRows
private theorem box12898_6_gram13_run0_eq : (box12898_6_gram11_right.bind (run row12898Orientation.signs 28 0x80b780a7708680736073a0637063b0626032703160316130321021b963b871a86198b687b18781a370a3b673b073a031a3876387a376a076)) = box12898_6_gram13_run0 := by decide +kernel

private theorem box12898_6_gram13_run : box12898_6_gram11_right.bind (run row12898Orientation.signs 28 0x80b780a7708680736073a0637063b0626032703160316130321021b963b871a86198b687b18781a370a3b673b073a031a3876387a376a076) = box12898_6_gram13_run0 :=
  box12898_6_gram13_run0_eq

def box12898_6_gram13 : Tree 12 := .close 28 0x80b780a7708680736073a0637063b0626032703160316130321021b963b871a86198b687b18781a370a3b673b073a031a3876387a376a076
private theorem box12898_6_gram13_checked : box12898_6_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box12898_6_gram13_run (by decide +kernel)

def box12898_6_gram11 : Tree 12 := .split 5 0x91b29783b18393b8b387 6 7 (54997200536177) box12898_6_gram12 box12898_6_gram13
private theorem box12898_6_gram11_checked : box12898_6_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box12898_6_gram11_run box12898_6_gram11_left_eq box12898_6_gram11_right_eq box12898_6_gram12_checked box12898_6_gram13_checked

def box12898_6_gram9 : Tree 12 := .split 0 0x0 7 8 (103107856974625) box12898_6_gram10 box12898_6_gram11
private theorem box12898_6_gram9_checked : box12898_6_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box12898_6_gram9_run box12898_6_gram9_left_eq box12898_6_gram9_right_eq box12898_6_gram10_checked box12898_6_gram11_checked

def box12898_6_gram5 : Tree 12 := .split 1 0xb387 6 7 (43352836386111) box12898_6_gram6 box12898_6_gram9
private theorem box12898_6_gram5_checked : box12898_6_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_6_gram5_run box12898_6_gram5_left_eq box12898_6_gram5_right_eq box12898_6_gram6_checked box12898_6_gram9_checked

def box12898_6_gram3 : Tree 12 := .split 0 0x0 7 8 (83737760092823) box12898_6_gram4 box12898_6_gram5
private theorem box12898_6_gram3_checked : box12898_6_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_6_gram3_run box12898_6_gram3_left_eq box12898_6_gram3_right_eq box12898_6_gram4_checked box12898_6_gram5_checked

private def box12898_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram2_right.bind (run row12898Orientation.signs 2 0x61737263))).map Grid.toRows)
private def box12898_6_gram14_run0 : Option (Grid 12) := box12898_6_gram14_run0Rows.map Grid.ofRows
private theorem box12898_6_gram14_run0_eq : (box12898_6_gram2_right.bind (run row12898Orientation.signs 2 0x61737263)) = box12898_6_gram14_run0 := by decide +kernel

private theorem box12898_6_gram14_run : box12898_6_gram2_right.bind (run row12898Orientation.signs 2 0x61737263) = box12898_6_gram14_run0 :=
  box12898_6_gram14_run0_eq

private def box12898_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram14_run0 0 0 7 8 (83737760092823) false).map Grid.toRows)
private def box12898_6_gram14_left : Option (Grid 12) := box12898_6_gram14_leftRows.map Grid.ofRows
private theorem box12898_6_gram14_left_eq : splitChild? row12898Orientation.signs box12898_6_gram14_run0 0 0 7 8 (83737760092823) false = box12898_6_gram14_left := by decide +kernel

private def box12898_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram14_run0 0 0 7 8 (83737760092823) true).map Grid.toRows)
private def box12898_6_gram14_right : Option (Grid 12) := box12898_6_gram14_rightRows.map Grid.ofRows
private theorem box12898_6_gram14_right_eq : splitChild? row12898Orientation.signs box12898_6_gram14_run0 0 0 7 8 (83737760092823) true = box12898_6_gram14_right := by decide +kernel

private def box12898_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram14_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a871))).map Grid.toRows)
private def box12898_6_gram15_run0 : Option (Grid 12) := box12898_6_gram15_run0Rows.map Grid.ofRows
private theorem box12898_6_gram15_run0_eq : (box12898_6_gram14_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a871)) = box12898_6_gram15_run0 := by decide +kernel

private theorem box12898_6_gram15_run : box12898_6_gram14_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a871) = box12898_6_gram15_run0 :=
  box12898_6_gram15_run0_eq

def box12898_6_gram15 : Tree 12 := .close 4 0x71a881a7a187a871
private theorem box12898_6_gram15_checked : box12898_6_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box12898_6_gram15_run (by decide +kernel)

private def box12898_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram14_right.bind (run row12898Orientation.signs 2 0xb3879783))).map Grid.toRows)
private def box12898_6_gram16_run0 : Option (Grid 12) := box12898_6_gram16_run0Rows.map Grid.ofRows
private theorem box12898_6_gram16_run0_eq : (box12898_6_gram14_right.bind (run row12898Orientation.signs 2 0xb3879783)) = box12898_6_gram16_run0 := by decide +kernel

private theorem box12898_6_gram16_run : box12898_6_gram14_right.bind (run row12898Orientation.signs 2 0xb3879783) = box12898_6_gram16_run0 :=
  box12898_6_gram16_run0_eq

private def box12898_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram16_run0 0 0 6 7 (89930292986377) false).map Grid.toRows)
private def box12898_6_gram16_left : Option (Grid 12) := box12898_6_gram16_leftRows.map Grid.ofRows
private theorem box12898_6_gram16_left_eq : splitChild? row12898Orientation.signs box12898_6_gram16_run0 0 0 6 7 (89930292986377) false = box12898_6_gram16_left := by decide +kernel

private def box12898_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram16_run0 0 0 6 7 (89930292986377) true).map Grid.toRows)
private def box12898_6_gram16_right : Option (Grid 12) := box12898_6_gram16_rightRows.map Grid.ofRows
private theorem box12898_6_gram16_right_eq : splitChild? row12898Orientation.signs box12898_6_gram16_run0 0 0 6 7 (89930292986377) true = box12898_6_gram16_right := by decide +kernel

private def box12898_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram16_left.bind (run row12898Orientation.signs 17 0x3120217672633210217672b961a797a6a942a230619891b2a031b183a08181a3a376))).map Grid.toRows)
private def box12898_6_gram17_run0 : Option (Grid 12) := box12898_6_gram17_run0Rows.map Grid.ofRows
private theorem box12898_6_gram17_run0_eq : (box12898_6_gram16_left.bind (run row12898Orientation.signs 17 0x3120217672633210217672b961a797a6a942a230619891b2a031b183a08181a3a376)) = box12898_6_gram17_run0 := by decide +kernel

private theorem box12898_6_gram17_run : box12898_6_gram16_left.bind (run row12898Orientation.signs 17 0x3120217672633210217672b961a797a6a942a230619891b2a031b183a08181a3a376) = box12898_6_gram17_run0 :=
  box12898_6_gram17_run0_eq

def box12898_6_gram17 : Tree 12 := .close 17 0x3120217672633210217672b961a797a6a942a230619891b2a031b183a08181a3a376
private theorem box12898_6_gram17_checked : box12898_6_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box12898_6_gram17_run (by decide +kernel)

private def box12898_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram16_right.bind (run row12898Orientation.signs 17 0x621061a721767263716363716031326061a776a16031619891b2b18381a3a3766173))).map Grid.toRows)
private def box12898_6_gram18_run0 : Option (Grid 12) := box12898_6_gram18_run0Rows.map Grid.ofRows
private theorem box12898_6_gram18_run0_eq : (box12898_6_gram16_right.bind (run row12898Orientation.signs 17 0x621061a721767263716363716031326061a776a16031619891b2b18381a3a3766173)) = box12898_6_gram18_run0 := by decide +kernel

private theorem box12898_6_gram18_run : box12898_6_gram16_right.bind (run row12898Orientation.signs 17 0x621061a721767263716363716031326061a776a16031619891b2b18381a3a3766173) = box12898_6_gram18_run0 :=
  box12898_6_gram18_run0_eq

def box12898_6_gram18 : Tree 12 := .close 17 0x621061a721767263716363716031326061a776a16031619891b2b18381a3a3766173
private theorem box12898_6_gram18_checked : box12898_6_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box12898_6_gram18_run (by decide +kernel)

def box12898_6_gram16 : Tree 12 := .split 2 0xb3879783 6 7 (89930292986377) box12898_6_gram17 box12898_6_gram18
private theorem box12898_6_gram16_checked : box12898_6_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box12898_6_gram16_run box12898_6_gram16_left_eq box12898_6_gram16_right_eq box12898_6_gram17_checked box12898_6_gram18_checked

def box12898_6_gram14 : Tree 12 := .split 2 0x61737263 7 8 (83737760092823) box12898_6_gram15 box12898_6_gram16
private theorem box12898_6_gram14_checked : box12898_6_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_6_gram14_run box12898_6_gram14_left_eq box12898_6_gram14_right_eq box12898_6_gram15_checked box12898_6_gram16_checked

def box12898_6_gram2 : Tree 12 := .split 3 0x87a170838173 6 7 (66641564686244) box12898_6_gram3 box12898_6_gram14
private theorem box12898_6_gram2_checked : box12898_6_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_6_gram2_run box12898_6_gram2_left_eq box12898_6_gram2_right_eq box12898_6_gram3_checked box12898_6_gram14_checked

private theorem box12898_6_gram19_run : box12898_6_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_6_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_6_gram1_right

private def box12898_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram1_right 0 0 6 7 (66641564686244) false).map Grid.toRows)
private def box12898_6_gram19_left : Option (Grid 12) := box12898_6_gram19_leftRows.map Grid.ofRows
private theorem box12898_6_gram19_left_eq : splitChild? row12898Orientation.signs box12898_6_gram1_right 0 0 6 7 (66641564686244) false = box12898_6_gram19_left := by decide +kernel

private def box12898_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram1_right 0 0 6 7 (66641564686244) true).map Grid.toRows)
private def box12898_6_gram19_right : Option (Grid 12) := box12898_6_gram19_rightRows.map Grid.ofRows
private theorem box12898_6_gram19_right_eq : splitChild? row12898Orientation.signs box12898_6_gram1_right 0 0 6 7 (66641564686244) true = box12898_6_gram19_right := by decide +kernel

private theorem box12898_6_gram20_run : box12898_6_gram19_left.bind (run row12898Orientation.signs 0 0x0) = box12898_6_gram19_left :=
  run_from_zero row12898Orientation.signs 0 box12898_6_gram19_left

private def box12898_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram19_left 0 0 7 8 (164425944171735) false).map Grid.toRows)
private def box12898_6_gram20_left : Option (Grid 12) := box12898_6_gram20_leftRows.map Grid.ofRows
private theorem box12898_6_gram20_left_eq : splitChild? row12898Orientation.signs box12898_6_gram19_left 0 0 7 8 (164425944171735) false = box12898_6_gram20_left := by decide +kernel

private def box12898_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram19_left 0 0 7 8 (164425944171735) true).map Grid.toRows)
private def box12898_6_gram20_right : Option (Grid 12) := box12898_6_gram20_rightRows.map Grid.ofRows
private theorem box12898_6_gram20_right_eq : splitChild? row12898Orientation.signs box12898_6_gram19_left 0 0 7 8 (164425944171735) true = box12898_6_gram20_right := by decide +kernel

private def box12898_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram20_left.bind (run row12898Orientation.signs 1 0x8173))).map Grid.toRows)
private def box12898_6_gram21_run0 : Option (Grid 12) := box12898_6_gram21_run0Rows.map Grid.ofRows
private theorem box12898_6_gram21_run0_eq : (box12898_6_gram20_left.bind (run row12898Orientation.signs 1 0x8173)) = box12898_6_gram21_run0 := by decide +kernel

private theorem box12898_6_gram21_run : box12898_6_gram20_left.bind (run row12898Orientation.signs 1 0x8173) = box12898_6_gram21_run0 :=
  box12898_6_gram21_run0_eq

private def box12898_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram21_run0 0 0 6 7 (43352836386111) false).map Grid.toRows)
private def box12898_6_gram21_left : Option (Grid 12) := box12898_6_gram21_leftRows.map Grid.ofRows
private theorem box12898_6_gram21_left_eq : splitChild? row12898Orientation.signs box12898_6_gram21_run0 0 0 6 7 (43352836386111) false = box12898_6_gram21_left := by decide +kernel

private def box12898_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram21_run0 0 0 6 7 (43352836386111) true).map Grid.toRows)
private def box12898_6_gram21_right : Option (Grid 12) := box12898_6_gram21_rightRows.map Grid.ofRows
private theorem box12898_6_gram21_right_eq : splitChild? row12898Orientation.signs box12898_6_gram21_run0 0 0 6 7 (43352836386111) true = box12898_6_gram21_right := by decide +kernel

private def box12898_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram21_left.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_6_gram22_run0 : Option (Grid 12) := box12898_6_gram22_run0Rows.map Grid.ofRows
private theorem box12898_6_gram22_run0_eq : (box12898_6_gram21_left.bind (run row12898Orientation.signs 1 0x7263)) = box12898_6_gram22_run0 := by decide +kernel

private theorem box12898_6_gram22_run : box12898_6_gram21_left.bind (run row12898Orientation.signs 1 0x7263) = box12898_6_gram22_run0 :=
  box12898_6_gram22_run0_eq

private def box12898_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram22_run0 0 0 7 8 (143451949014081) false).map Grid.toRows)
private def box12898_6_gram22_left : Option (Grid 12) := box12898_6_gram22_leftRows.map Grid.ofRows
private theorem box12898_6_gram22_left_eq : splitChild? row12898Orientation.signs box12898_6_gram22_run0 0 0 7 8 (143451949014081) false = box12898_6_gram22_left := by decide +kernel

private def box12898_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram22_run0 0 0 7 8 (143451949014081) true).map Grid.toRows)
private def box12898_6_gram22_right : Option (Grid 12) := box12898_6_gram22_rightRows.map Grid.ofRows
private theorem box12898_6_gram22_right_eq : splitChild? row12898Orientation.signs box12898_6_gram22_run0 0 0 7 8 (143451949014081) true = box12898_6_gram22_right := by decide +kernel

private def box12898_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram22_left.bind (run row12898Orientation.signs 5 0x75b99786978393b8b387))).map Grid.toRows)
private def box12898_6_gram23_run0 : Option (Grid 12) := box12898_6_gram23_run0Rows.map Grid.ofRows
private theorem box12898_6_gram23_run0_eq : (box12898_6_gram22_left.bind (run row12898Orientation.signs 5 0x75b99786978393b8b387)) = box12898_6_gram23_run0 := by decide +kernel

private theorem box12898_6_gram23_run : box12898_6_gram22_left.bind (run row12898Orientation.signs 5 0x75b99786978393b8b387) = box12898_6_gram23_run0 :=
  box12898_6_gram23_run0_eq

private def box12898_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram23_run0 0 0 6 7 (31708472236044) false).map Grid.toRows)
private def box12898_6_gram23_left : Option (Grid 12) := box12898_6_gram23_leftRows.map Grid.ofRows
private theorem box12898_6_gram23_left_eq : splitChild? row12898Orientation.signs box12898_6_gram23_run0 0 0 6 7 (31708472236044) false = box12898_6_gram23_left := by decide +kernel

private def box12898_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram23_run0 0 0 6 7 (31708472236044) true).map Grid.toRows)
private def box12898_6_gram23_right : Option (Grid 12) := box12898_6_gram23_rightRows.map Grid.ofRows
private theorem box12898_6_gram23_right_eq : splitChild? row12898Orientation.signs box12898_6_gram23_run0 0 0 6 7 (31708472236044) true = box12898_6_gram23_right := by decide +kernel

private def box12898_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram23_left.bind (run row12898Orientation.signs 9 0x3120219732767295726363b8b6879786b673))).map Grid.toRows)
private def box12898_6_gram24_run0 : Option (Grid 12) := box12898_6_gram24_run0Rows.map Grid.ofRows
private theorem box12898_6_gram24_run0_eq : (box12898_6_gram23_left.bind (run row12898Orientation.signs 9 0x3120219732767295726363b8b6879786b673)) = box12898_6_gram24_run0 := by decide +kernel

private theorem box12898_6_gram24_run : box12898_6_gram23_left.bind (run row12898Orientation.signs 9 0x3120219732767295726363b8b6879786b673) = box12898_6_gram24_run0 :=
  box12898_6_gram24_run0_eq

def box12898_6_gram24 : Tree 12 := .close 9 0x3120219732767295726363b8b6879786b673
private theorem box12898_6_gram24_checked : box12898_6_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box12898_6_gram24_run (by decide +kernel)

private def box12898_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram23_right.bind (run row12898Orientation.signs 15 0x82b782b6b28682737263321072b963b82197b68797a6a9767295b6737263))).map Grid.toRows)
private def box12898_6_gram25_run0 : Option (Grid 12) := box12898_6_gram25_run0Rows.map Grid.ofRows
private theorem box12898_6_gram25_run0_eq : (box12898_6_gram23_right.bind (run row12898Orientation.signs 15 0x82b782b6b28682737263321072b963b82197b68797a6a9767295b6737263)) = box12898_6_gram25_run0 := by decide +kernel

private theorem box12898_6_gram25_run : box12898_6_gram23_right.bind (run row12898Orientation.signs 15 0x82b782b6b28682737263321072b963b82197b68797a6a9767295b6737263) = box12898_6_gram25_run0 :=
  box12898_6_gram25_run0_eq

def box12898_6_gram25 : Tree 12 := .close 15 0x82b782b6b28682737263321072b963b82197b68797a6a9767295b6737263
private theorem box12898_6_gram25_checked : box12898_6_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box12898_6_gram25_run (by decide +kernel)

def box12898_6_gram23 : Tree 12 := .split 5 0x75b99786978393b8b387 6 7 (31708472236044) box12898_6_gram24 box12898_6_gram25
private theorem box12898_6_gram23_checked : box12898_6_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box12898_6_gram23_run box12898_6_gram23_left_eq box12898_6_gram23_right_eq box12898_6_gram24_checked box12898_6_gram25_checked

private def box12898_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram22_right.bind (run row12898Orientation.signs 6 0x72b99376978393b8b3879786))).map Grid.toRows)
private def box12898_6_gram26_run0 : Option (Grid 12) := box12898_6_gram26_run0Rows.map Grid.ofRows
private theorem box12898_6_gram26_run0_eq : (box12898_6_gram22_right.bind (run row12898Orientation.signs 6 0x72b99376978393b8b3879786)) = box12898_6_gram26_run0 := by decide +kernel

private theorem box12898_6_gram26_run : box12898_6_gram22_right.bind (run row12898Orientation.signs 6 0x72b99376978393b8b3879786) = box12898_6_gram26_run0 :=
  box12898_6_gram26_run0_eq

private def box12898_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram26_run0 0 0 6 7 (31708472236044) false).map Grid.toRows)
private def box12898_6_gram26_left : Option (Grid 12) := box12898_6_gram26_leftRows.map Grid.ofRows
private theorem box12898_6_gram26_left_eq : splitChild? row12898Orientation.signs box12898_6_gram26_run0 0 0 6 7 (31708472236044) false = box12898_6_gram26_left := by decide +kernel

private def box12898_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram26_run0 0 0 6 7 (31708472236044) true).map Grid.toRows)
private def box12898_6_gram26_right : Option (Grid 12) := box12898_6_gram26_rightRows.map Grid.ofRows
private theorem box12898_6_gram26_right_eq : splitChild? row12898Orientation.signs box12898_6_gram26_run0 0 0 6 7 (31708472236044) true = box12898_6_gram26_right := by decide +kernel

private def box12898_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram26_left.bind (run row12898Orientation.signs 8 0x32b7327672633210219772a697869783))).map Grid.toRows)
private def box12898_6_gram27_run0 : Option (Grid 12) := box12898_6_gram27_run0Rows.map Grid.ofRows
private theorem box12898_6_gram27_run0_eq : (box12898_6_gram26_left.bind (run row12898Orientation.signs 8 0x32b7327672633210219772a697869783)) = box12898_6_gram27_run0 := by decide +kernel

private theorem box12898_6_gram27_run : box12898_6_gram26_left.bind (run row12898Orientation.signs 8 0x32b7327672633210219772a697869783) = box12898_6_gram27_run0 :=
  box12898_6_gram27_run0_eq

def box12898_6_gram27 : Tree 12 := .close 8 0x32b7327672633210219772a697869783
private theorem box12898_6_gram27_checked : box12898_6_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box12898_6_gram27_run (by decide +kernel)

private def box12898_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram26_right.bind (run row12898Orientation.signs 13 0x3120219732767263321072b9219797839376978372a697869376))).map Grid.toRows)
private def box12898_6_gram28_run0 : Option (Grid 12) := box12898_6_gram28_run0Rows.map Grid.ofRows
private theorem box12898_6_gram28_run0_eq : (box12898_6_gram26_right.bind (run row12898Orientation.signs 13 0x3120219732767263321072b9219797839376978372a697869376)) = box12898_6_gram28_run0 := by decide +kernel

private theorem box12898_6_gram28_run : box12898_6_gram26_right.bind (run row12898Orientation.signs 13 0x3120219732767263321072b9219797839376978372a697869376) = box12898_6_gram28_run0 :=
  box12898_6_gram28_run0_eq

def box12898_6_gram28 : Tree 12 := .close 13 0x3120219732767263321072b9219797839376978372a697869376
private theorem box12898_6_gram28_checked : box12898_6_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box12898_6_gram28_run (by decide +kernel)

def box12898_6_gram26 : Tree 12 := .split 6 0x72b99376978393b8b3879786 6 7 (31708472236044) box12898_6_gram27 box12898_6_gram28
private theorem box12898_6_gram26_checked : box12898_6_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box12898_6_gram26_run box12898_6_gram26_left_eq box12898_6_gram26_right_eq box12898_6_gram27_checked box12898_6_gram28_checked

def box12898_6_gram22 : Tree 12 := .split 1 0x7263 7 8 (143451949014081) box12898_6_gram23 box12898_6_gram26
private theorem box12898_6_gram22_checked : box12898_6_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box12898_6_gram22_run box12898_6_gram22_left_eq box12898_6_gram22_right_eq box12898_6_gram23_checked box12898_6_gram26_checked

private def box12898_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram21_right.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_6_gram29_run0 : Option (Grid 12) := box12898_6_gram29_run0Rows.map Grid.ofRows
private theorem box12898_6_gram29_run0_eq : (box12898_6_gram21_right.bind (run row12898Orientation.signs 1 0x7263)) = box12898_6_gram29_run0 := by decide +kernel

private theorem box12898_6_gram29_run : box12898_6_gram21_right.bind (run row12898Orientation.signs 1 0x7263) = box12898_6_gram29_run0 :=
  box12898_6_gram29_run0_eq

private def box12898_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram29_run0 0 0 7 8 (143451949014081) false).map Grid.toRows)
private def box12898_6_gram29_left : Option (Grid 12) := box12898_6_gram29_leftRows.map Grid.ofRows
private theorem box12898_6_gram29_left_eq : splitChild? row12898Orientation.signs box12898_6_gram29_run0 0 0 7 8 (143451949014081) false = box12898_6_gram29_left := by decide +kernel

private def box12898_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram29_run0 0 0 7 8 (143451949014081) true).map Grid.toRows)
private def box12898_6_gram29_right : Option (Grid 12) := box12898_6_gram29_rightRows.map Grid.ofRows
private theorem box12898_6_gram29_right_eq : splitChild? row12898Orientation.signs box12898_6_gram29_run0 0 0 7 8 (143451949014081) true = box12898_6_gram29_right := by decide +kernel

private def box12898_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram29_left.bind (run row12898Orientation.signs 6 0x91b29783b18393b8b3878173))).map Grid.toRows)
private def box12898_6_gram30_run0 : Option (Grid 12) := box12898_6_gram30_run0Rows.map Grid.ofRows
private theorem box12898_6_gram30_run0_eq : (box12898_6_gram29_left.bind (run row12898Orientation.signs 6 0x91b29783b18393b8b3878173)) = box12898_6_gram30_run0 := by decide +kernel

private theorem box12898_6_gram30_run : box12898_6_gram29_left.bind (run row12898Orientation.signs 6 0x91b29783b18393b8b3878173) = box12898_6_gram30_run0 :=
  box12898_6_gram30_run0_eq

private def box12898_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram30_run0 0 0 6 7 (54997200536177) false).map Grid.toRows)
private def box12898_6_gram30_left : Option (Grid 12) := box12898_6_gram30_leftRows.map Grid.ofRows
private theorem box12898_6_gram30_left_eq : splitChild? row12898Orientation.signs box12898_6_gram30_run0 0 0 6 7 (54997200536177) false = box12898_6_gram30_left := by decide +kernel

private def box12898_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram30_run0 0 0 6 7 (54997200536177) true).map Grid.toRows)
private def box12898_6_gram30_right : Option (Grid 12) := box12898_6_gram30_rightRows.map Grid.ofRows
private theorem box12898_6_gram30_right_eq : splitChild? row12898Orientation.signs box12898_6_gram30_run0 0 0 6 7 (54997200536177) true = box12898_6_gram30_right := by decide +kernel

private def box12898_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram30_left.bind (run row12898Orientation.signs 8 0x619891b2b18781a372b99786a3767263))).map Grid.toRows)
private def box12898_6_gram31_run0 : Option (Grid 12) := box12898_6_gram31_run0Rows.map Grid.ofRows
private theorem box12898_6_gram31_run0_eq : (box12898_6_gram30_left.bind (run row12898Orientation.signs 8 0x619891b2b18781a372b99786a3767263)) = box12898_6_gram31_run0 := by decide +kernel

private theorem box12898_6_gram31_run : box12898_6_gram30_left.bind (run row12898Orientation.signs 8 0x619891b2b18781a372b99786a3767263) = box12898_6_gram31_run0 :=
  box12898_6_gram31_run0_eq

private def box12898_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram31_run0 0 0 7 8 (132964951435254) false).map Grid.toRows)
private def box12898_6_gram31_left : Option (Grid 12) := box12898_6_gram31_leftRows.map Grid.ofRows
private theorem box12898_6_gram31_left_eq : splitChild? row12898Orientation.signs box12898_6_gram31_run0 0 0 7 8 (132964951435254) false = box12898_6_gram31_left := by decide +kernel

private def box12898_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram31_run0 0 0 7 8 (132964951435254) true).map Grid.toRows)
private def box12898_6_gram31_right : Option (Grid 12) := box12898_6_gram31_rightRows.map Grid.ofRows
private theorem box12898_6_gram31_right_eq : splitChild? row12898Orientation.signs box12898_6_gram31_run0 0 0 7 8 (132964951435254) true = box12898_6_gram31_right := by decide +kernel

private def box12898_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram31_left.bind (run row12898Orientation.signs 12 0x41929142913242a1a2312130321032b993b72197b3879786))).map Grid.toRows)
private def box12898_6_gram32_run0 : Option (Grid 12) := box12898_6_gram32_run0Rows.map Grid.ofRows
private theorem box12898_6_gram32_run0_eq : (box12898_6_gram31_left.bind (run row12898Orientation.signs 12 0x41929142913242a1a2312130321032b993b72197b3879786)) = box12898_6_gram32_run0 := by decide +kernel

private theorem box12898_6_gram32_run : box12898_6_gram31_left.bind (run row12898Orientation.signs 12 0x41929142913242a1a2312130321032b993b72197b3879786) = box12898_6_gram32_run0 :=
  box12898_6_gram32_run0_eq

def box12898_6_gram32 : Tree 12 := .close 12 0x41929142913242a1a2312130321032b993b72197b3879786
private theorem box12898_6_gram32_checked : box12898_6_gram32.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box12898_6_gram32_run (by decide +kernel)

private def box12898_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram31_right.bind (run row12898Orientation.signs 13 0x32103276217672632130321072b9619721979786978393b79786))).map Grid.toRows)
private def box12898_6_gram33_run0 : Option (Grid 12) := box12898_6_gram33_run0Rows.map Grid.ofRows
private theorem box12898_6_gram33_run0_eq : (box12898_6_gram31_right.bind (run row12898Orientation.signs 13 0x32103276217672632130321072b9619721979786978393b79786)) = box12898_6_gram33_run0 := by decide +kernel

private theorem box12898_6_gram33_run : box12898_6_gram31_right.bind (run row12898Orientation.signs 13 0x32103276217672632130321072b9619721979786978393b79786) = box12898_6_gram33_run0 :=
  box12898_6_gram33_run0_eq

def box12898_6_gram33 : Tree 12 := .close 13 0x32103276217672632130321072b9619721979786978393b79786
private theorem box12898_6_gram33_checked : box12898_6_gram33.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box12898_6_gram33_run (by decide +kernel)

def box12898_6_gram31 : Tree 12 := .split 8 0x619891b2b18781a372b99786a3767263 7 8 (132964951435254) box12898_6_gram32 box12898_6_gram33
private theorem box12898_6_gram31_checked : box12898_6_gram31.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box12898_6_gram31_run box12898_6_gram31_left_eq box12898_6_gram31_right_eq box12898_6_gram32_checked box12898_6_gram33_checked

private def box12898_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram30_right.bind (run row12898Orientation.signs 16 0x72637261213061203210217672633260603161a7619881a372b99786a3766173))).map Grid.toRows)
private def box12898_6_gram34_run0 : Option (Grid 12) := box12898_6_gram34_run0Rows.map Grid.ofRows
private theorem box12898_6_gram34_run0_eq : (box12898_6_gram30_right.bind (run row12898Orientation.signs 16 0x72637261213061203210217672633260603161a7619881a372b99786a3766173)) = box12898_6_gram34_run0 := by decide +kernel

private theorem box12898_6_gram34_run : box12898_6_gram30_right.bind (run row12898Orientation.signs 16 0x72637261213061203210217672633260603161a7619881a372b99786a3766173) = box12898_6_gram34_run0 :=
  box12898_6_gram34_run0_eq

def box12898_6_gram34 : Tree 12 := .close 16 0x72637261213061203210217672633260603161a7619881a372b99786a3766173
private theorem box12898_6_gram34_checked : box12898_6_gram34.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box12898_6_gram34_run (by decide +kernel)

def box12898_6_gram30 : Tree 12 := .split 6 0x91b29783b18393b8b3878173 6 7 (54997200536177) box12898_6_gram31 box12898_6_gram34
private theorem box12898_6_gram30_checked : box12898_6_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box12898_6_gram30_run box12898_6_gram30_left_eq box12898_6_gram30_right_eq box12898_6_gram31_checked box12898_6_gram34_checked

private def box12898_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram29_right.bind (run row12898Orientation.signs 3 0x978393b8b387))).map Grid.toRows)
private def box12898_6_gram35_run0 : Option (Grid 12) := box12898_6_gram35_run0Rows.map Grid.ofRows
private theorem box12898_6_gram35_run0_eq : (box12898_6_gram29_right.bind (run row12898Orientation.signs 3 0x978393b8b387)) = box12898_6_gram35_run0 := by decide +kernel

private theorem box12898_6_gram35_run : box12898_6_gram29_right.bind (run row12898Orientation.signs 3 0x978393b8b387) = box12898_6_gram35_run0 :=
  box12898_6_gram35_run0_eq

private def box12898_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram35_run0 0 0 6 7 (54997200536177) false).map Grid.toRows)
private def box12898_6_gram35_left : Option (Grid 12) := box12898_6_gram35_leftRows.map Grid.ofRows
private theorem box12898_6_gram35_left_eq : splitChild? row12898Orientation.signs box12898_6_gram35_run0 0 0 6 7 (54997200536177) false = box12898_6_gram35_left := by decide +kernel

private def box12898_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram35_run0 0 0 6 7 (54997200536177) true).map Grid.toRows)
private def box12898_6_gram35_right : Option (Grid 12) := box12898_6_gram35_rightRows.map Grid.ofRows
private theorem box12898_6_gram35_right_eq : splitChild? row12898Orientation.signs box12898_6_gram35_run0 0 0 6 7 (54997200536177) true = box12898_6_gram35_right := by decide +kernel

private def box12898_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram35_left.bind (run row12898Orientation.signs 20 0x3120327621767263321072b9619721979175978372b9619851979376917581a375b99786a3767263))).map Grid.toRows)
private def box12898_6_gram36_run0 : Option (Grid 12) := box12898_6_gram36_run0Rows.map Grid.ofRows
private theorem box12898_6_gram36_run0_eq : (box12898_6_gram35_left.bind (run row12898Orientation.signs 20 0x3120327621767263321072b9619721979175978372b9619851979376917581a375b99786a3767263)) = box12898_6_gram36_run0 := by decide +kernel

private theorem box12898_6_gram36_run : box12898_6_gram35_left.bind (run row12898Orientation.signs 20 0x3120327621767263321072b9619721979175978372b9619851979376917581a375b99786a3767263) = box12898_6_gram36_run0 :=
  box12898_6_gram36_run0_eq

def box12898_6_gram36 : Tree 12 := .close 20 0x3120327621767263321072b9619721979175978372b9619851979376917581a375b99786a3767263
private theorem box12898_6_gram36_checked : box12898_6_gram36.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box12898_6_gram36_run (by decide +kernel)

private def box12898_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram35_right.bind (run row12898Orientation.signs 12 0x32102197927632767263321021977295978375b993b79786))).map Grid.toRows)
private def box12898_6_gram37_run0 : Option (Grid 12) := box12898_6_gram37_run0Rows.map Grid.ofRows
private theorem box12898_6_gram37_run0_eq : (box12898_6_gram35_right.bind (run row12898Orientation.signs 12 0x32102197927632767263321021977295978375b993b79786)) = box12898_6_gram37_run0 := by decide +kernel

private theorem box12898_6_gram37_run : box12898_6_gram35_right.bind (run row12898Orientation.signs 12 0x32102197927632767263321021977295978375b993b79786) = box12898_6_gram37_run0 :=
  box12898_6_gram37_run0_eq

def box12898_6_gram37 : Tree 12 := .close 12 0x32102197927632767263321021977295978375b993b79786
private theorem box12898_6_gram37_checked : box12898_6_gram37.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box12898_6_gram37_run (by decide +kernel)

def box12898_6_gram35 : Tree 12 := .split 3 0x978393b8b387 6 7 (54997200536177) box12898_6_gram36 box12898_6_gram37
private theorem box12898_6_gram35_checked : box12898_6_gram35.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box12898_6_gram35_run box12898_6_gram35_left_eq box12898_6_gram35_right_eq box12898_6_gram36_checked box12898_6_gram37_checked

def box12898_6_gram29 : Tree 12 := .split 1 0x7263 7 8 (143451949014081) box12898_6_gram30 box12898_6_gram35
private theorem box12898_6_gram29_checked : box12898_6_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box12898_6_gram29_run box12898_6_gram29_left_eq box12898_6_gram29_right_eq box12898_6_gram30_checked box12898_6_gram35_checked

def box12898_6_gram21 : Tree 12 := .split 1 0x8173 6 7 (43352836386111) box12898_6_gram22 box12898_6_gram29
private theorem box12898_6_gram21_checked : box12898_6_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box12898_6_gram21_run box12898_6_gram21_left_eq box12898_6_gram21_right_eq box12898_6_gram22_checked box12898_6_gram29_checked

private def box12898_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram20_right.bind (run row12898Orientation.signs 2 0x93b8b387))).map Grid.toRows)
private def box12898_6_gram38_run0 : Option (Grid 12) := box12898_6_gram38_run0Rows.map Grid.ofRows
private theorem box12898_6_gram38_run0_eq : (box12898_6_gram20_right.bind (run row12898Orientation.signs 2 0x93b8b387)) = box12898_6_gram38_run0 := by decide +kernel

private theorem box12898_6_gram38_run : box12898_6_gram20_right.bind (run row12898Orientation.signs 2 0x93b8b387) = box12898_6_gram38_run0 :=
  box12898_6_gram38_run0_eq

private def box12898_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram38_run0 0 0 6 7 (43352836386111) false).map Grid.toRows)
private def box12898_6_gram38_left : Option (Grid 12) := box12898_6_gram38_leftRows.map Grid.ofRows
private theorem box12898_6_gram38_left_eq : splitChild? row12898Orientation.signs box12898_6_gram38_run0 0 0 6 7 (43352836386111) false = box12898_6_gram38_left := by decide +kernel

private def box12898_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram38_run0 0 0 6 7 (43352836386111) true).map Grid.toRows)
private def box12898_6_gram38_right : Option (Grid 12) := box12898_6_gram38_rightRows.map Grid.ofRows
private theorem box12898_6_gram38_right_eq : splitChild? row12898Orientation.signs box12898_6_gram38_run0 0 0 6 7 (43352836386111) true = box12898_6_gram38_right := by decide +kernel

private def box12898_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram38_left.bind (run row12898Orientation.signs 4 0x61a79786a8767263))).map Grid.toRows)
private def box12898_6_gram39_run0 : Option (Grid 12) := box12898_6_gram39_run0Rows.map Grid.ofRows
private theorem box12898_6_gram39_run0_eq : (box12898_6_gram38_left.bind (run row12898Orientation.signs 4 0x61a79786a8767263)) = box12898_6_gram39_run0 := by decide +kernel

private theorem box12898_6_gram39_run : box12898_6_gram38_left.bind (run row12898Orientation.signs 4 0x61a79786a8767263) = box12898_6_gram39_run0 :=
  box12898_6_gram39_run0_eq

private def box12898_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram39_run0 0 0 7 8 (185399939329389) false).map Grid.toRows)
private def box12898_6_gram39_left : Option (Grid 12) := box12898_6_gram39_leftRows.map Grid.ofRows
private theorem box12898_6_gram39_left_eq : splitChild? row12898Orientation.signs box12898_6_gram39_run0 0 0 7 8 (185399939329389) false = box12898_6_gram39_left := by decide +kernel

private def box12898_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram39_run0 0 0 7 8 (185399939329389) true).map Grid.toRows)
private def box12898_6_gram39_right : Option (Grid 12) := box12898_6_gram39_rightRows.map Grid.ofRows
private theorem box12898_6_gram39_right_eq : splitChild? row12898Orientation.signs box12898_6_gram39_run0 0 0 7 8 (185399939329389) true = box12898_6_gram39_right := by decide +kernel

private def box12898_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram39_left.bind (run row12898Orientation.signs 32 0x32103276217672637261321021a66197a276917561949783213075b972b932b964a864985197849693769175978375b964a8849693769783759272b993b864a8b3879783))).map Grid.toRows)
private def box12898_6_gram40_run0 : Option (Grid 12) := box12898_6_gram40_run0Rows.map Grid.ofRows
private theorem box12898_6_gram40_run0_eq : (box12898_6_gram39_left.bind (run row12898Orientation.signs 32 0x32103276217672637261321021a66197a276917561949783213075b972b932b964a864985197849693769175978375b964a8849693769783759272b993b864a8b3879783)) = box12898_6_gram40_run0 := by decide +kernel

private def box12898_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram40_run0.bind (run row12898Orientation.signs 2 0x32103276))).map Grid.toRows)
private def box12898_6_gram40_run32 : Option (Grid 12) := box12898_6_gram40_run32Rows.map Grid.ofRows
private theorem box12898_6_gram40_run32_eq : (box12898_6_gram40_run0.bind (run row12898Orientation.signs 2 0x32103276)) = box12898_6_gram40_run32 := by decide +kernel

private theorem box12898_6_gram40_run : box12898_6_gram39_left.bind (run row12898Orientation.signs 34 0x32103276217672637261321021a66197a276917561949783213075b972b932b964a864985197849693769175978375b964a8849693769783759272b993b864a8b3879783) = box12898_6_gram40_run32 :=
  run_from_eq row12898Orientation.signs 32 2 0x32103276217672637261321021a66197a276917561949783213075b972b932b964a864985197849693769175978375b964a8849693769783759272b993b864a8b3879783 box12898_6_gram40_run0_eq (box12898_6_gram40_run32_eq)

def box12898_6_gram40 : Tree 12 := .close 34 0x32103276217672637261321021a66197a276917561949783213075b972b932b964a864985197849693769175978375b964a8849693769783759272b993b864a8b3879783
private theorem box12898_6_gram40_checked : box12898_6_gram40.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box12898_6_gram40_run (by decide +kernel)

private def box12898_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram39_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_6_gram41_run0 : Option (Grid 12) := box12898_6_gram41_run0Rows.map Grid.ofRows
private theorem box12898_6_gram41_run0_eq : (box12898_6_gram39_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_6_gram41_run0 := by decide +kernel

private theorem box12898_6_gram41_run : box12898_6_gram39_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_6_gram41_run0 :=
  box12898_6_gram41_run0_eq

def box12898_6_gram41 : Tree 12 := .close 1 0x8076
private theorem box12898_6_gram41_checked : box12898_6_gram41.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box12898_6_gram41_run (by decide +kernel)

def box12898_6_gram39 : Tree 12 := .split 4 0x61a79786a8767263 7 8 (185399939329389) box12898_6_gram40 box12898_6_gram41
private theorem box12898_6_gram39_checked : box12898_6_gram39.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box12898_6_gram39_run box12898_6_gram39_left_eq box12898_6_gram39_right_eq box12898_6_gram40_checked box12898_6_gram41_checked

private def box12898_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram38_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_6_gram42_run0 : Option (Grid 12) := box12898_6_gram42_run0Rows.map Grid.ofRows
private theorem box12898_6_gram42_run0_eq : (box12898_6_gram38_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_6_gram42_run0 := by decide +kernel

private theorem box12898_6_gram42_run : box12898_6_gram38_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_6_gram42_run0 :=
  box12898_6_gram42_run0_eq

def box12898_6_gram42 : Tree 12 := .close 1 0x8076
private theorem box12898_6_gram42_checked : box12898_6_gram42.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box12898_6_gram42_run (by decide +kernel)

def box12898_6_gram38 : Tree 12 := .split 2 0x93b8b387 6 7 (43352836386111) box12898_6_gram39 box12898_6_gram42
private theorem box12898_6_gram38_checked : box12898_6_gram38.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box12898_6_gram38_run box12898_6_gram38_left_eq box12898_6_gram38_right_eq box12898_6_gram39_checked box12898_6_gram42_checked

def box12898_6_gram20 : Tree 12 := .split 0 0x0 7 8 (164425944171735) box12898_6_gram21 box12898_6_gram38
private theorem box12898_6_gram20_checked : box12898_6_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box12898_6_gram20_run box12898_6_gram20_left_eq box12898_6_gram20_right_eq box12898_6_gram21_checked box12898_6_gram38_checked

private def box12898_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram19_right.bind (run row12898Orientation.signs 2 0x61737263))).map Grid.toRows)
private def box12898_6_gram43_run0 : Option (Grid 12) := box12898_6_gram43_run0Rows.map Grid.ofRows
private theorem box12898_6_gram43_run0_eq : (box12898_6_gram19_right.bind (run row12898Orientation.signs 2 0x61737263)) = box12898_6_gram43_run0 := by decide +kernel

private theorem box12898_6_gram43_run : box12898_6_gram19_right.bind (run row12898Orientation.signs 2 0x61737263) = box12898_6_gram43_run0 :=
  box12898_6_gram43_run0_eq

private def box12898_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram43_run0 0 0 7 8 (148927308752290) false).map Grid.toRows)
private def box12898_6_gram43_left : Option (Grid 12) := box12898_6_gram43_leftRows.map Grid.ofRows
private theorem box12898_6_gram43_left_eq : splitChild? row12898Orientation.signs box12898_6_gram43_run0 0 0 7 8 (148927308752290) false = box12898_6_gram43_left := by decide +kernel

private def box12898_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram43_run0 0 0 7 8 (148927308752290) true).map Grid.toRows)
private def box12898_6_gram43_right : Option (Grid 12) := box12898_6_gram43_rightRows.map Grid.ofRows
private theorem box12898_6_gram43_right_eq : splitChild? row12898Orientation.signs box12898_6_gram43_run0 0 0 7 8 (148927308752290) true = box12898_6_gram43_right := by decide +kernel

private def box12898_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram43_left.bind (run row12898Orientation.signs 3 0xb183b3878173))).map Grid.toRows)
private def box12898_6_gram44_run0 : Option (Grid 12) := box12898_6_gram44_run0Rows.map Grid.ofRows
private theorem box12898_6_gram44_run0_eq : (box12898_6_gram43_left.bind (run row12898Orientation.signs 3 0xb183b3878173)) = box12898_6_gram44_run0 := by decide +kernel

private theorem box12898_6_gram44_run : box12898_6_gram43_left.bind (run row12898Orientation.signs 3 0xb183b3878173) = box12898_6_gram44_run0 :=
  box12898_6_gram44_run0_eq

private def box12898_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram44_run0 0 0 6 7 (89930292986377) false).map Grid.toRows)
private def box12898_6_gram44_left : Option (Grid 12) := box12898_6_gram44_leftRows.map Grid.ofRows
private theorem box12898_6_gram44_left_eq : splitChild? row12898Orientation.signs box12898_6_gram44_run0 0 0 6 7 (89930292986377) false = box12898_6_gram44_left := by decide +kernel

private def box12898_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_6_gram44_run0 0 0 6 7 (89930292986377) true).map Grid.toRows)
private def box12898_6_gram44_right : Option (Grid 12) := box12898_6_gram44_rightRows.map Grid.ofRows
private theorem box12898_6_gram44_right_eq : splitChild? row12898Orientation.signs box12898_6_gram44_run0 0 0 6 7 (89930292986377) true = box12898_6_gram44_right := by decide +kernel

private def box12898_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram44_left.bind (run row12898Orientation.signs 22 0x1063617260727062603272612130612032102176603161a772b96198978391b2b18793b681a3b6879786a376))).map Grid.toRows)
private def box12898_6_gram45_run0 : Option (Grid 12) := box12898_6_gram45_run0Rows.map Grid.ofRows
private theorem box12898_6_gram45_run0_eq : (box12898_6_gram44_left.bind (run row12898Orientation.signs 22 0x1063617260727062603272612130612032102176603161a772b96198978391b2b18793b681a3b6879786a376)) = box12898_6_gram45_run0 := by decide +kernel

private theorem box12898_6_gram45_run : box12898_6_gram44_left.bind (run row12898Orientation.signs 22 0x1063617260727062603272612130612032102176603161a772b96198978391b2b18793b681a3b6879786a376) = box12898_6_gram45_run0 :=
  box12898_6_gram45_run0_eq

def box12898_6_gram45 : Tree 12 := .close 22 0x1063617260727062603272612130612032102176603161a772b96198978391b2b18793b681a3b6879786a376
private theorem box12898_6_gram45_checked : box12898_6_gram45.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box12898_6_gram45_run (by decide +kernel)

private def box12898_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram44_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_6_gram46_run0 : Option (Grid 12) := box12898_6_gram46_run0Rows.map Grid.ofRows
private theorem box12898_6_gram46_run0_eq : (box12898_6_gram44_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_6_gram46_run0 := by decide +kernel

private theorem box12898_6_gram46_run : box12898_6_gram44_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_6_gram46_run0 :=
  box12898_6_gram46_run0_eq

def box12898_6_gram46 : Tree 12 := .close 1 0x8076
private theorem box12898_6_gram46_checked : box12898_6_gram46.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box12898_6_gram46_run (by decide +kernel)

def box12898_6_gram44 : Tree 12 := .split 3 0xb183b3878173 6 7 (89930292986377) box12898_6_gram45 box12898_6_gram46
private theorem box12898_6_gram44_checked : box12898_6_gram44.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box12898_6_gram44_run box12898_6_gram44_left_eq box12898_6_gram44_right_eq box12898_6_gram45_checked box12898_6_gram46_checked

private def box12898_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram43_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_6_gram47_run0 : Option (Grid 12) := box12898_6_gram47_run0Rows.map Grid.ofRows
private theorem box12898_6_gram47_run0_eq : (box12898_6_gram43_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_6_gram47_run0 := by decide +kernel

private theorem box12898_6_gram47_run : box12898_6_gram43_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_6_gram47_run0 :=
  box12898_6_gram47_run0_eq

def box12898_6_gram47 : Tree 12 := .close 1 0x8076
private theorem box12898_6_gram47_checked : box12898_6_gram47.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box12898_6_gram47_run (by decide +kernel)

def box12898_6_gram43 : Tree 12 := .split 2 0x61737263 7 8 (148927308752290) box12898_6_gram44 box12898_6_gram47
private theorem box12898_6_gram43_checked : box12898_6_gram43.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box12898_6_gram43_run box12898_6_gram43_left_eq box12898_6_gram43_right_eq box12898_6_gram44_checked box12898_6_gram47_checked

def box12898_6_gram19 : Tree 12 := .split 0 0x0 6 7 (66641564686244) box12898_6_gram20 box12898_6_gram43
private theorem box12898_6_gram19_checked : box12898_6_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_6_gram19_run box12898_6_gram19_left_eq box12898_6_gram19_right_eq box12898_6_gram20_checked box12898_6_gram43_checked

def box12898_6_gram1 : Tree 12 := .split 0 0x0 7 8 (122477953856427) box12898_6_gram2 box12898_6_gram19
private theorem box12898_6_gram1_checked : box12898_6_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_6_gram1_run box12898_6_gram1_left_eq box12898_6_gram1_right_eq box12898_6_gram2_checked box12898_6_gram19_checked

private def box12898_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_6_gram0_right.bind (run row12898Orientation.signs 3 0x63a7a38663a7))).map Grid.toRows)
private def box12898_6_gram48_run0 : Option (Grid 12) := box12898_6_gram48_run0Rows.map Grid.ofRows
private theorem box12898_6_gram48_run0_eq : (box12898_6_gram0_right.bind (run row12898Orientation.signs 3 0x63a7a38663a7)) = box12898_6_gram48_run0 := by decide +kernel

private theorem box12898_6_gram48_run : box12898_6_gram0_right.bind (run row12898Orientation.signs 3 0x63a7a38663a7) = box12898_6_gram48_run0 :=
  box12898_6_gram48_run0_eq

def box12898_6_gram48 : Tree 12 := .close 3 0x63a7a38663a7
private theorem box12898_6_gram48_checked : box12898_6_gram48.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box12898_6_gram48_run (by decide +kernel)

def box12898_6_gram0 : Tree 12 := .split 8 0x213060323260b295a0639062a9426032 6 7 (113219021286510) box12898_6_gram1 box12898_6_gram48
private theorem box12898_6_gram0_checked : box12898_6_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_6_start = true :=
  Tree.checkToFrom_split_eq box12898_6_gram0_run box12898_6_gram0_left_eq box12898_6_gram0_right_eq box12898_6_gram1_checked box12898_6_gram48_checked

def box12898_6 : CoherenceTree 12 := .box box12898_6_gram0

theorem box12898_6_checked : box12898_6.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12898_6_gram0)
    box12898_6_start_eq box12898_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
