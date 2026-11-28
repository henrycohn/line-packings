module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12898 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12898_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12898Pattern row12898Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12898_5_start : Option (Grid 12) := box12898_5_startRows.map Grid.ofRows
private theorem box12898_5_start_eq : (some (angleStart row12898Pattern row12898Cuts (205635062673177, 206004498580110))) = box12898_5_start := by decide +kernel

private def box12898_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_start.bind (run row12898Orientation.signs 7 0x603232602130b295a94260323260))).map Grid.toRows)
private def box12898_5_gram0_run0 : Option (Grid 12) := box12898_5_gram0_run0Rows.map Grid.ofRows
private theorem box12898_5_gram0_run0_eq : (box12898_5_start.bind (run row12898Orientation.signs 7 0x603232602130b295a94260323260)) = box12898_5_gram0_run0 := by decide +kernel

private theorem box12898_5_gram0_run : box12898_5_start.bind (run row12898Orientation.signs 7 0x603232602130b295a94260323260) = box12898_5_gram0_run0 :=
  box12898_5_gram0_run0_eq

private def box12898_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram0_run0 0 0 6 7 (112494026408898) false).map Grid.toRows)
private def box12898_5_gram0_left : Option (Grid 12) := box12898_5_gram0_leftRows.map Grid.ofRows
private theorem box12898_5_gram0_left_eq : splitChild? row12898Orientation.signs box12898_5_gram0_run0 0 0 6 7 (112494026408898) false = box12898_5_gram0_left := by decide +kernel

private def box12898_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram0_run0 0 0 6 7 (112494026408898) true).map Grid.toRows)
private def box12898_5_gram0_right : Option (Grid 12) := box12898_5_gram0_rightRows.map Grid.ofRows
private theorem box12898_5_gram0_right_eq : splitChild? row12898Orientation.signs box12898_5_gram0_run0 0 0 6 7 (112494026408898) true = box12898_5_gram0_right := by decide +kernel

private theorem box12898_5_gram1_run : box12898_5_gram0_left.bind (run row12898Orientation.signs 0 0x0) = box12898_5_gram0_left :=
  run_from_zero row12898Orientation.signs 0 box12898_5_gram0_left

private def box12898_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram0_left 0 0 7 8 (123527188691838) false).map Grid.toRows)
private def box12898_5_gram1_left : Option (Grid 12) := box12898_5_gram1_leftRows.map Grid.ofRows
private theorem box12898_5_gram1_left_eq : splitChild? row12898Orientation.signs box12898_5_gram0_left 0 0 7 8 (123527188691838) false = box12898_5_gram1_left := by decide +kernel

private def box12898_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram0_left 0 0 7 8 (123527188691838) true).map Grid.toRows)
private def box12898_5_gram1_right : Option (Grid 12) := box12898_5_gram1_rightRows.map Grid.ofRows
private theorem box12898_5_gram1_right_eq : splitChild? row12898Orientation.signs box12898_5_gram0_left 0 0 7 8 (123527188691838) true = box12898_5_gram1_right := by decide +kernel

private def box12898_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173))).map Grid.toRows)
private def box12898_5_gram2_run0 : Option (Grid 12) := box12898_5_gram2_run0Rows.map Grid.ofRows
private theorem box12898_5_gram2_run0_eq : (box12898_5_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173)) = box12898_5_gram2_run0 := by decide +kernel

private theorem box12898_5_gram2_run : box12898_5_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173) = box12898_5_gram2_run0 :=
  box12898_5_gram2_run0_eq

private def box12898_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram2_run0 0 0 6 7 (65738790323292) false).map Grid.toRows)
private def box12898_5_gram2_left : Option (Grid 12) := box12898_5_gram2_leftRows.map Grid.ofRows
private theorem box12898_5_gram2_left_eq : splitChild? row12898Orientation.signs box12898_5_gram2_run0 0 0 6 7 (65738790323292) false = box12898_5_gram2_left := by decide +kernel

private def box12898_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram2_run0 0 0 6 7 (65738790323292) true).map Grid.toRows)
private def box12898_5_gram2_right : Option (Grid 12) := box12898_5_gram2_rightRows.map Grid.ofRows
private theorem box12898_5_gram2_right_eq : splitChild? row12898Orientation.signs box12898_5_gram2_run0 0 0 6 7 (65738790323292) true = box12898_5_gram2_right := by decide +kernel

private theorem box12898_5_gram3_run : box12898_5_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_5_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_5_gram2_left

private def box12898_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram2_left 0 0 7 8 (85242456857145) false).map Grid.toRows)
private def box12898_5_gram3_left : Option (Grid 12) := box12898_5_gram3_leftRows.map Grid.ofRows
private theorem box12898_5_gram3_left_eq : splitChild? row12898Orientation.signs box12898_5_gram2_left 0 0 7 8 (85242456857145) false = box12898_5_gram3_left := by decide +kernel

private def box12898_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram2_left 0 0 7 8 (85242456857145) true).map Grid.toRows)
private def box12898_5_gram3_right : Option (Grid 12) := box12898_5_gram3_rightRows.map Grid.ofRows
private theorem box12898_5_gram3_right_eq : splitChild? row12898Orientation.signs box12898_5_gram2_left 0 0 7 8 (85242456857145) true = box12898_5_gram3_right := by decide +kernel

private def box12898_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram3_left.bind (run row12898Orientation.signs 3 0x71a881a7a871))).map Grid.toRows)
private def box12898_5_gram4_run0 : Option (Grid 12) := box12898_5_gram4_run0Rows.map Grid.ofRows
private theorem box12898_5_gram4_run0_eq : (box12898_5_gram3_left.bind (run row12898Orientation.signs 3 0x71a881a7a871)) = box12898_5_gram4_run0 := by decide +kernel

private theorem box12898_5_gram4_run : box12898_5_gram3_left.bind (run row12898Orientation.signs 3 0x71a881a7a871) = box12898_5_gram4_run0 :=
  box12898_5_gram4_run0_eq

def box12898_5_gram4 : Tree 12 := .close 3 0x71a881a7a871
private theorem box12898_5_gram4_checked : box12898_5_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_5_gram4_run (by decide +kernel)

private def box12898_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram3_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_5_gram5_run0 : Option (Grid 12) := box12898_5_gram5_run0Rows.map Grid.ofRows
private theorem box12898_5_gram5_run0_eq : (box12898_5_gram3_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_5_gram5_run0 := by decide +kernel

private theorem box12898_5_gram5_run : box12898_5_gram3_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_5_gram5_run0 :=
  box12898_5_gram5_run0_eq

private def box12898_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram5_run0 0 0 6 7 (42361172280489) false).map Grid.toRows)
private def box12898_5_gram5_left : Option (Grid 12) := box12898_5_gram5_leftRows.map Grid.ofRows
private theorem box12898_5_gram5_left_eq : splitChild? row12898Orientation.signs box12898_5_gram5_run0 0 0 6 7 (42361172280489) false = box12898_5_gram5_left := by decide +kernel

private def box12898_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram5_run0 0 0 6 7 (42361172280489) true).map Grid.toRows)
private def box12898_5_gram5_right : Option (Grid 12) := box12898_5_gram5_rightRows.map Grid.ofRows
private theorem box12898_5_gram5_right_eq : splitChild? row12898Orientation.signs box12898_5_gram5_run0 0 0 6 7 (42361172280489) true = box12898_5_gram5_right := by decide +kernel

private def box12898_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram5_left.bind (run row12898Orientation.signs 2 0x97a6b673))).map Grid.toRows)
private def box12898_5_gram6_run0 : Option (Grid 12) := box12898_5_gram6_run0Rows.map Grid.ofRows
private theorem box12898_5_gram6_run0_eq : (box12898_5_gram5_left.bind (run row12898Orientation.signs 2 0x97a6b673)) = box12898_5_gram6_run0 := by decide +kernel

private theorem box12898_5_gram6_run : box12898_5_gram5_left.bind (run row12898Orientation.signs 2 0x97a6b673) = box12898_5_gram6_run0 :=
  box12898_5_gram6_run0_eq

private def box12898_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram6_run0 0 0 7 8 (104384822774491) false).map Grid.toRows)
private def box12898_5_gram6_left : Option (Grid 12) := box12898_5_gram6_leftRows.map Grid.ofRows
private theorem box12898_5_gram6_left_eq : splitChild? row12898Orientation.signs box12898_5_gram6_run0 0 0 7 8 (104384822774491) false = box12898_5_gram6_left := by decide +kernel

private def box12898_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram6_run0 0 0 7 8 (104384822774491) true).map Grid.toRows)
private def box12898_5_gram6_right : Option (Grid 12) := box12898_5_gram6_rightRows.map Grid.ofRows
private theorem box12898_5_gram6_right_eq : splitChild? row12898Orientation.signs box12898_5_gram6_run0 0 0 7 8 (104384822774491) true = box12898_5_gram6_right := by decide +kernel

private def box12898_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram6_left.bind (run row12898Orientation.signs 27 0x76212130321072b921b971a8a1876187327691767295b183718372633260723075b963b861a8619881a7b687b3876087978697837083))).map Grid.toRows)
private def box12898_5_gram7_run0 : Option (Grid 12) := box12898_5_gram7_run0Rows.map Grid.ofRows
private theorem box12898_5_gram7_run0_eq : (box12898_5_gram6_left.bind (run row12898Orientation.signs 27 0x76212130321072b921b971a8a1876187327691767295b183718372633260723075b963b861a8619881a7b687b3876087978697837083)) = box12898_5_gram7_run0 := by decide +kernel

private theorem box12898_5_gram7_run : box12898_5_gram6_left.bind (run row12898Orientation.signs 27 0x76212130321072b921b971a8a1876187327691767295b183718372633260723075b963b861a8619881a7b687b3876087978697837083) = box12898_5_gram7_run0 :=
  box12898_5_gram7_run0_eq

def box12898_5_gram7 : Tree 12 := .close 27 0x76212130321072b921b971a8a1876187327691767295b183718372633260723075b963b861a8619881a7b687b3876087978697837083
private theorem box12898_5_gram7_checked : box12898_5_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box12898_5_gram7_run (by decide +kernel)

private def box12898_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram6_right.bind (run row12898Orientation.signs 23 0x321032b882b7b2872187827672633260213072b932b963b872b8608782b69376b673706363b8b687b38797869783))).map Grid.toRows)
private def box12898_5_gram8_run0 : Option (Grid 12) := box12898_5_gram8_run0Rows.map Grid.ofRows
private theorem box12898_5_gram8_run0_eq : (box12898_5_gram6_right.bind (run row12898Orientation.signs 23 0x321032b882b7b2872187827672633260213072b932b963b872b8608782b69376b673706363b8b687b38797869783)) = box12898_5_gram8_run0 := by decide +kernel

private theorem box12898_5_gram8_run : box12898_5_gram6_right.bind (run row12898Orientation.signs 23 0x321032b882b7b2872187827672633260213072b932b963b872b8608782b69376b673706363b8b687b38797869783) = box12898_5_gram8_run0 :=
  box12898_5_gram8_run0_eq

def box12898_5_gram8 : Tree 12 := .close 23 0x321032b882b7b2872187827672633260213072b932b963b872b8608782b69376b673706363b8b687b38797869783
private theorem box12898_5_gram8_checked : box12898_5_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box12898_5_gram8_run (by decide +kernel)

def box12898_5_gram6 : Tree 12 := .split 2 0x97a6b673 7 8 (104384822774491) box12898_5_gram7 box12898_5_gram8
private theorem box12898_5_gram6_checked : box12898_5_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box12898_5_gram6_run box12898_5_gram6_left_eq box12898_5_gram6_right_eq box12898_5_gram7_checked box12898_5_gram8_checked

private theorem box12898_5_gram9_run : box12898_5_gram5_right.bind (run row12898Orientation.signs 0 0x0) = box12898_5_gram5_right :=
  run_from_zero row12898Orientation.signs 0 box12898_5_gram5_right

private def box12898_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram5_right 0 0 7 8 (104384822774491) false).map Grid.toRows)
private def box12898_5_gram9_left : Option (Grid 12) := box12898_5_gram9_leftRows.map Grid.ofRows
private theorem box12898_5_gram9_left_eq : splitChild? row12898Orientation.signs box12898_5_gram5_right 0 0 7 8 (104384822774491) false = box12898_5_gram9_left := by decide +kernel

private def box12898_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram5_right 0 0 7 8 (104384822774491) true).map Grid.toRows)
private def box12898_5_gram9_right : Option (Grid 12) := box12898_5_gram9_rightRows.map Grid.ofRows
private theorem box12898_5_gram9_right_eq : splitChild? row12898Orientation.signs box12898_5_gram5_right 0 0 7 8 (104384822774491) true = box12898_5_gram9_right := by decide +kernel

private def box12898_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram9_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a876))).map Grid.toRows)
private def box12898_5_gram10_run0 : Option (Grid 12) := box12898_5_gram10_run0Rows.map Grid.ofRows
private theorem box12898_5_gram10_run0_eq : (box12898_5_gram9_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a876)) = box12898_5_gram10_run0 := by decide +kernel

private theorem box12898_5_gram10_run : box12898_5_gram9_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a876) = box12898_5_gram10_run0 :=
  box12898_5_gram10_run0_eq

def box12898_5_gram10 : Tree 12 := .close 4 0x71a881a7a187a876
private theorem box12898_5_gram10_checked : box12898_5_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box12898_5_gram10_run (by decide +kernel)

private def box12898_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram9_right.bind (run row12898Orientation.signs 5 0x91b29783b18393b8b387))).map Grid.toRows)
private def box12898_5_gram11_run0 : Option (Grid 12) := box12898_5_gram11_run0Rows.map Grid.ofRows
private theorem box12898_5_gram11_run0_eq : (box12898_5_gram9_right.bind (run row12898Orientation.signs 5 0x91b29783b18393b8b387)) = box12898_5_gram11_run0 := by decide +kernel

private theorem box12898_5_gram11_run : box12898_5_gram9_right.bind (run row12898Orientation.signs 5 0x91b29783b18393b8b387) = box12898_5_gram11_run0 :=
  box12898_5_gram11_run0_eq

private def box12898_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram11_run0 0 0 6 7 (54049981301890) false).map Grid.toRows)
private def box12898_5_gram11_left : Option (Grid 12) := box12898_5_gram11_leftRows.map Grid.ofRows
private theorem box12898_5_gram11_left_eq : splitChild? row12898Orientation.signs box12898_5_gram11_run0 0 0 6 7 (54049981301890) false = box12898_5_gram11_left := by decide +kernel

private def box12898_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram11_run0 0 0 6 7 (54049981301890) true).map Grid.toRows)
private def box12898_5_gram11_right : Option (Grid 12) := box12898_5_gram11_rightRows.map Grid.ofRows
private theorem box12898_5_gram11_right_eq : splitChild? row12898Orientation.signs box12898_5_gram11_run0 0 0 6 7 (54049981301890) true = box12898_5_gram11_right := by decide +kernel

private def box12898_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram11_left.bind (run row12898Orientation.signs 5 0x968797a6a9869786a876))).map Grid.toRows)
private def box12898_5_gram12_run0 : Option (Grid 12) := box12898_5_gram12_run0Rows.map Grid.ofRows
private theorem box12898_5_gram12_run0_eq : (box12898_5_gram11_left.bind (run row12898Orientation.signs 5 0x968797a6a9869786a876)) = box12898_5_gram12_run0 := by decide +kernel

private theorem box12898_5_gram12_run : box12898_5_gram11_left.bind (run row12898Orientation.signs 5 0x968797a6a9869786a876) = box12898_5_gram12_run0 :=
  box12898_5_gram12_run0_eq

def box12898_5_gram12 : Tree 12 := .close 5 0x968797a6a9869786a876
private theorem box12898_5_gram12_checked : box12898_5_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box12898_5_gram12_run (by decide +kernel)

private def box12898_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram11_right.bind (run row12898Orientation.signs 22 0xb0737063b0626032703160316130321021b963b871a86198b687b18781a370a3b673a031a3876387a376a076))).map Grid.toRows)
private def box12898_5_gram13_run0 : Option (Grid 12) := box12898_5_gram13_run0Rows.map Grid.ofRows
private theorem box12898_5_gram13_run0_eq : (box12898_5_gram11_right.bind (run row12898Orientation.signs 22 0xb0737063b0626032703160316130321021b963b871a86198b687b18781a370a3b673a031a3876387a376a076)) = box12898_5_gram13_run0 := by decide +kernel

private theorem box12898_5_gram13_run : box12898_5_gram11_right.bind (run row12898Orientation.signs 22 0xb0737063b0626032703160316130321021b963b871a86198b687b18781a370a3b673a031a3876387a376a076) = box12898_5_gram13_run0 :=
  box12898_5_gram13_run0_eq

def box12898_5_gram13 : Tree 12 := .close 22 0xb0737063b0626032703160316130321021b963b871a86198b687b18781a370a3b673a031a3876387a376a076
private theorem box12898_5_gram13_checked : box12898_5_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box12898_5_gram13_run (by decide +kernel)

def box12898_5_gram11 : Tree 12 := .split 5 0x91b29783b18393b8b387 6 7 (54049981301890) box12898_5_gram12 box12898_5_gram13
private theorem box12898_5_gram11_checked : box12898_5_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box12898_5_gram11_run box12898_5_gram11_left_eq box12898_5_gram11_right_eq box12898_5_gram12_checked box12898_5_gram13_checked

def box12898_5_gram9 : Tree 12 := .split 0 0x0 7 8 (104384822774491) box12898_5_gram10 box12898_5_gram11
private theorem box12898_5_gram9_checked : box12898_5_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box12898_5_gram9_run box12898_5_gram9_left_eq box12898_5_gram9_right_eq box12898_5_gram10_checked box12898_5_gram11_checked

def box12898_5_gram5 : Tree 12 := .split 1 0xb387 6 7 (42361172280489) box12898_5_gram6 box12898_5_gram9
private theorem box12898_5_gram5_checked : box12898_5_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_5_gram5_run box12898_5_gram5_left_eq box12898_5_gram5_right_eq box12898_5_gram6_checked box12898_5_gram9_checked

def box12898_5_gram3 : Tree 12 := .split 0 0x0 7 8 (85242456857145) box12898_5_gram4 box12898_5_gram5
private theorem box12898_5_gram3_checked : box12898_5_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_5_gram3_run box12898_5_gram3_left_eq box12898_5_gram3_right_eq box12898_5_gram4_checked box12898_5_gram5_checked

private def box12898_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram2_right.bind (run row12898Orientation.signs 2 0x61737263))).map Grid.toRows)
private def box12898_5_gram14_run0 : Option (Grid 12) := box12898_5_gram14_run0Rows.map Grid.ofRows
private theorem box12898_5_gram14_run0_eq : (box12898_5_gram2_right.bind (run row12898Orientation.signs 2 0x61737263)) = box12898_5_gram14_run0 := by decide +kernel

private theorem box12898_5_gram14_run : box12898_5_gram2_right.bind (run row12898Orientation.signs 2 0x61737263) = box12898_5_gram14_run0 :=
  box12898_5_gram14_run0_eq

private def box12898_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram14_run0 0 0 7 8 (85242456857145) false).map Grid.toRows)
private def box12898_5_gram14_left : Option (Grid 12) := box12898_5_gram14_leftRows.map Grid.ofRows
private theorem box12898_5_gram14_left_eq : splitChild? row12898Orientation.signs box12898_5_gram14_run0 0 0 7 8 (85242456857145) false = box12898_5_gram14_left := by decide +kernel

private def box12898_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram14_run0 0 0 7 8 (85242456857145) true).map Grid.toRows)
private def box12898_5_gram14_right : Option (Grid 12) := box12898_5_gram14_rightRows.map Grid.ofRows
private theorem box12898_5_gram14_right_eq : splitChild? row12898Orientation.signs box12898_5_gram14_run0 0 0 7 8 (85242456857145) true = box12898_5_gram14_right := by decide +kernel

private def box12898_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram14_left.bind (run row12898Orientation.signs 3 0x71a881a7a871))).map Grid.toRows)
private def box12898_5_gram15_run0 : Option (Grid 12) := box12898_5_gram15_run0Rows.map Grid.ofRows
private theorem box12898_5_gram15_run0_eq : (box12898_5_gram14_left.bind (run row12898Orientation.signs 3 0x71a881a7a871)) = box12898_5_gram15_run0 := by decide +kernel

private theorem box12898_5_gram15_run : box12898_5_gram14_left.bind (run row12898Orientation.signs 3 0x71a881a7a871) = box12898_5_gram15_run0 :=
  box12898_5_gram15_run0_eq

def box12898_5_gram15 : Tree 12 := .close 3 0x71a881a7a871
private theorem box12898_5_gram15_checked : box12898_5_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box12898_5_gram15_run (by decide +kernel)

private def box12898_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram14_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783))).map Grid.toRows)
private def box12898_5_gram16_run0 : Option (Grid 12) := box12898_5_gram16_run0Rows.map Grid.ofRows
private theorem box12898_5_gram16_run0_eq : (box12898_5_gram14_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783)) = box12898_5_gram16_run0 := by decide +kernel

private theorem box12898_5_gram16_run : box12898_5_gram14_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783) = box12898_5_gram16_run0 :=
  box12898_5_gram16_run0_eq

private def box12898_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram16_run0 0 0 6 7 (89116408366095) false).map Grid.toRows)
private def box12898_5_gram16_left : Option (Grid 12) := box12898_5_gram16_leftRows.map Grid.ofRows
private theorem box12898_5_gram16_left_eq : splitChild? row12898Orientation.signs box12898_5_gram16_run0 0 0 6 7 (89116408366095) false = box12898_5_gram16_left := by decide +kernel

private def box12898_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram16_run0 0 0 6 7 (89116408366095) true).map Grid.toRows)
private def box12898_5_gram16_right : Option (Grid 12) := box12898_5_gram16_rightRows.map Grid.ofRows
private theorem box12898_5_gram16_right_eq : splitChild? row12898Orientation.signs box12898_5_gram16_run0 0 0 6 7 (89116408366095) true = box12898_5_gram16_right := by decide +kernel

private def box12898_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram16_left.bind (run row12898Orientation.signs 11 0x3120217672633210217661a7619881a372b997a6a376))).map Grid.toRows)
private def box12898_5_gram17_run0 : Option (Grid 12) := box12898_5_gram17_run0Rows.map Grid.ofRows
private theorem box12898_5_gram17_run0_eq : (box12898_5_gram16_left.bind (run row12898Orientation.signs 11 0x3120217672633210217661a7619881a372b997a6a376)) = box12898_5_gram17_run0 := by decide +kernel

private theorem box12898_5_gram17_run : box12898_5_gram16_left.bind (run row12898Orientation.signs 11 0x3120217672633210217661a7619881a372b997a6a376) = box12898_5_gram17_run0 :=
  box12898_5_gram17_run0_eq

def box12898_5_gram17 : Tree 12 := .close 11 0x3120217672633210217661a7619881a372b997a6a376
private theorem box12898_5_gram17_checked : box12898_5_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box12898_5_gram17_run (by decide +kernel)

private def box12898_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram16_right.bind (run row12898Orientation.signs 13 0x621061a72176726371636371603161a77183619881a3a3766173))).map Grid.toRows)
private def box12898_5_gram18_run0 : Option (Grid 12) := box12898_5_gram18_run0Rows.map Grid.ofRows
private theorem box12898_5_gram18_run0_eq : (box12898_5_gram16_right.bind (run row12898Orientation.signs 13 0x621061a72176726371636371603161a77183619881a3a3766173)) = box12898_5_gram18_run0 := by decide +kernel

private theorem box12898_5_gram18_run : box12898_5_gram16_right.bind (run row12898Orientation.signs 13 0x621061a72176726371636371603161a77183619881a3a3766173) = box12898_5_gram18_run0 :=
  box12898_5_gram18_run0_eq

def box12898_5_gram18 : Tree 12 := .close 13 0x621061a72176726371636371603161a77183619881a3a3766173
private theorem box12898_5_gram18_checked : box12898_5_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box12898_5_gram18_run (by decide +kernel)

def box12898_5_gram16 : Tree 12 := .split 4 0x91b2b183b3879783 6 7 (89116408366095) box12898_5_gram17 box12898_5_gram18
private theorem box12898_5_gram16_checked : box12898_5_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box12898_5_gram16_run box12898_5_gram16_left_eq box12898_5_gram16_right_eq box12898_5_gram17_checked box12898_5_gram18_checked

def box12898_5_gram14 : Tree 12 := .split 2 0x61737263 7 8 (85242456857145) box12898_5_gram15 box12898_5_gram16
private theorem box12898_5_gram14_checked : box12898_5_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_5_gram14_run box12898_5_gram14_left_eq box12898_5_gram14_right_eq box12898_5_gram15_checked box12898_5_gram16_checked

def box12898_5_gram2 : Tree 12 := .split 3 0x87a170838173 6 7 (65738790323292) box12898_5_gram3 box12898_5_gram14
private theorem box12898_5_gram2_checked : box12898_5_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_5_gram2_run box12898_5_gram2_left_eq box12898_5_gram2_right_eq box12898_5_gram3_checked box12898_5_gram14_checked

private theorem box12898_5_gram19_run : box12898_5_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_5_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_5_gram1_right

private def box12898_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram1_right 0 0 6 7 (65738790323292) false).map Grid.toRows)
private def box12898_5_gram19_left : Option (Grid 12) := box12898_5_gram19_leftRows.map Grid.ofRows
private theorem box12898_5_gram19_left_eq : splitChild? row12898Orientation.signs box12898_5_gram1_right 0 0 6 7 (65738790323292) false = box12898_5_gram19_left := by decide +kernel

private def box12898_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram1_right 0 0 6 7 (65738790323292) true).map Grid.toRows)
private def box12898_5_gram19_right : Option (Grid 12) := box12898_5_gram19_rightRows.map Grid.ofRows
private theorem box12898_5_gram19_right_eq : splitChild? row12898Orientation.signs box12898_5_gram1_right 0 0 6 7 (65738790323292) true = box12898_5_gram19_right := by decide +kernel

private theorem box12898_5_gram20_run : box12898_5_gram19_left.bind (run row12898Orientation.signs 0 0x0) = box12898_5_gram19_left :=
  run_from_zero row12898Orientation.signs 0 box12898_5_gram19_left

private def box12898_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram19_left 0 0 7 8 (164765843635974) false).map Grid.toRows)
private def box12898_5_gram20_left : Option (Grid 12) := box12898_5_gram20_leftRows.map Grid.ofRows
private theorem box12898_5_gram20_left_eq : splitChild? row12898Orientation.signs box12898_5_gram19_left 0 0 7 8 (164765843635974) false = box12898_5_gram20_left := by decide +kernel

private def box12898_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram19_left 0 0 7 8 (164765843635974) true).map Grid.toRows)
private def box12898_5_gram20_right : Option (Grid 12) := box12898_5_gram20_rightRows.map Grid.ofRows
private theorem box12898_5_gram20_right_eq : splitChild? row12898Orientation.signs box12898_5_gram19_left 0 0 7 8 (164765843635974) true = box12898_5_gram20_right := by decide +kernel

private def box12898_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram20_left.bind (run row12898Orientation.signs 2 0x93b8b387))).map Grid.toRows)
private def box12898_5_gram21_run0 : Option (Grid 12) := box12898_5_gram21_run0Rows.map Grid.ofRows
private theorem box12898_5_gram21_run0_eq : (box12898_5_gram20_left.bind (run row12898Orientation.signs 2 0x93b8b387)) = box12898_5_gram21_run0 := by decide +kernel

private theorem box12898_5_gram21_run : box12898_5_gram20_left.bind (run row12898Orientation.signs 2 0x93b8b387) = box12898_5_gram21_run0 :=
  box12898_5_gram21_run0_eq

private def box12898_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram21_run0 0 0 6 7 (42361172280489) false).map Grid.toRows)
private def box12898_5_gram21_left : Option (Grid 12) := box12898_5_gram21_leftRows.map Grid.ofRows
private theorem box12898_5_gram21_left_eq : splitChild? row12898Orientation.signs box12898_5_gram21_run0 0 0 6 7 (42361172280489) false = box12898_5_gram21_left := by decide +kernel

private def box12898_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram21_run0 0 0 6 7 (42361172280489) true).map Grid.toRows)
private def box12898_5_gram21_right : Option (Grid 12) := box12898_5_gram21_rightRows.map Grid.ofRows
private theorem box12898_5_gram21_right_eq : splitChild? row12898Orientation.signs box12898_5_gram21_run0 0 0 6 7 (42361172280489) true = box12898_5_gram21_right := by decide +kernel

private def box12898_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram21_left.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_5_gram22_run0 : Option (Grid 12) := box12898_5_gram22_run0Rows.map Grid.ofRows
private theorem box12898_5_gram22_run0_eq : (box12898_5_gram21_left.bind (run row12898Orientation.signs 1 0x7263)) = box12898_5_gram22_run0 := by decide +kernel

private theorem box12898_5_gram22_run : box12898_5_gram21_left.bind (run row12898Orientation.signs 1 0x7263) = box12898_5_gram22_run0 :=
  box12898_5_gram22_run0_eq

private def box12898_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram22_run0 0 0 7 8 (144146516163906) false).map Grid.toRows)
private def box12898_5_gram22_left : Option (Grid 12) := box12898_5_gram22_leftRows.map Grid.ofRows
private theorem box12898_5_gram22_left_eq : splitChild? row12898Orientation.signs box12898_5_gram22_run0 0 0 7 8 (144146516163906) false = box12898_5_gram22_left := by decide +kernel

private def box12898_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram22_run0 0 0 7 8 (144146516163906) true).map Grid.toRows)
private def box12898_5_gram22_right : Option (Grid 12) := box12898_5_gram22_rightRows.map Grid.ofRows
private theorem box12898_5_gram22_right_eq : splitChild? row12898Orientation.signs box12898_5_gram22_run0 0 0 7 8 (144146516163906) true = box12898_5_gram22_right := by decide +kernel

private def box12898_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram22_left.bind (run row12898Orientation.signs 25 0x21979276978371837263816393b26172972161302130321021973276726321303210219772b9729572b575b9b38797869783))).map Grid.toRows)
private def box12898_5_gram23_run0 : Option (Grid 12) := box12898_5_gram23_run0Rows.map Grid.ofRows
private theorem box12898_5_gram23_run0_eq : (box12898_5_gram22_left.bind (run row12898Orientation.signs 25 0x21979276978371837263816393b26172972161302130321021973276726321303210219772b9729572b575b9b38797869783)) = box12898_5_gram23_run0 := by decide +kernel

private theorem box12898_5_gram23_run : box12898_5_gram22_left.bind (run row12898Orientation.signs 25 0x21979276978371837263816393b26172972161302130321021973276726321303210219772b9729572b575b9b38797869783) = box12898_5_gram23_run0 :=
  box12898_5_gram23_run0_eq

def box12898_5_gram23 : Tree 12 := .close 25 0x21979276978371837263816393b26172972161302130321021973276726321303210219772b9729572b575b9b38797869783
private theorem box12898_5_gram23_checked : box12898_5_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box12898_5_gram23_run (by decide +kernel)

private def box12898_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram22_right.bind (run row12898Orientation.signs 5 0x72b993b8b38797869783))).map Grid.toRows)
private def box12898_5_gram24_run0 : Option (Grid 12) := box12898_5_gram24_run0Rows.map Grid.ofRows
private theorem box12898_5_gram24_run0_eq : (box12898_5_gram22_right.bind (run row12898Orientation.signs 5 0x72b993b8b38797869783)) = box12898_5_gram24_run0 := by decide +kernel

private theorem box12898_5_gram24_run : box12898_5_gram22_right.bind (run row12898Orientation.signs 5 0x72b993b8b38797869783) = box12898_5_gram24_run0 :=
  box12898_5_gram24_run0_eq

private def box12898_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram24_run0 0 0 6 7 (30672363259087) false).map Grid.toRows)
private def box12898_5_gram24_left : Option (Grid 12) := box12898_5_gram24_leftRows.map Grid.ofRows
private theorem box12898_5_gram24_left_eq : splitChild? row12898Orientation.signs box12898_5_gram24_run0 0 0 6 7 (30672363259087) false = box12898_5_gram24_left := by decide +kernel

private def box12898_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram24_run0 0 0 6 7 (30672363259087) true).map Grid.toRows)
private def box12898_5_gram24_right : Option (Grid 12) := box12898_5_gram24_rightRows.map Grid.ofRows
private theorem box12898_5_gram24_right_eq : splitChild? row12898Orientation.signs box12898_5_gram24_run0 0 0 6 7 (30672363259087) true = box12898_5_gram24_right := by decide +kernel

private def box12898_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram24_left.bind (run row12898Orientation.signs 9 0x927692757263321075b9219772a697869783))).map Grid.toRows)
private def box12898_5_gram25_run0 : Option (Grid 12) := box12898_5_gram25_run0Rows.map Grid.ofRows
private theorem box12898_5_gram25_run0_eq : (box12898_5_gram24_left.bind (run row12898Orientation.signs 9 0x927692757263321075b9219772a697869783)) = box12898_5_gram25_run0 := by decide +kernel

private theorem box12898_5_gram25_run : box12898_5_gram24_left.bind (run row12898Orientation.signs 9 0x927692757263321075b9219772a697869783) = box12898_5_gram25_run0 :=
  box12898_5_gram25_run0_eq

def box12898_5_gram25 : Tree 12 := .close 9 0x927692757263321075b9219772a697869783
private theorem box12898_5_gram25_checked : box12898_5_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box12898_5_gram25_run (by decide +kernel)

private def box12898_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram24_right.bind (run row12898Orientation.signs 15 0x3210219792763276978372632130321072b9219793769783937697839786))).map Grid.toRows)
private def box12898_5_gram26_run0 : Option (Grid 12) := box12898_5_gram26_run0Rows.map Grid.ofRows
private theorem box12898_5_gram26_run0_eq : (box12898_5_gram24_right.bind (run row12898Orientation.signs 15 0x3210219792763276978372632130321072b9219793769783937697839786)) = box12898_5_gram26_run0 := by decide +kernel

private theorem box12898_5_gram26_run : box12898_5_gram24_right.bind (run row12898Orientation.signs 15 0x3210219792763276978372632130321072b9219793769783937697839786) = box12898_5_gram26_run0 :=
  box12898_5_gram26_run0_eq

def box12898_5_gram26 : Tree 12 := .close 15 0x3210219792763276978372632130321072b9219793769783937697839786
private theorem box12898_5_gram26_checked : box12898_5_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box12898_5_gram26_run (by decide +kernel)

def box12898_5_gram24 : Tree 12 := .split 5 0x72b993b8b38797869783 6 7 (30672363259087) box12898_5_gram25 box12898_5_gram26
private theorem box12898_5_gram24_checked : box12898_5_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box12898_5_gram24_run box12898_5_gram24_left_eq box12898_5_gram24_right_eq box12898_5_gram25_checked box12898_5_gram26_checked

def box12898_5_gram22 : Tree 12 := .split 1 0x7263 7 8 (144146516163906) box12898_5_gram23 box12898_5_gram24
private theorem box12898_5_gram22_checked : box12898_5_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box12898_5_gram22_run box12898_5_gram22_left_eq box12898_5_gram22_right_eq box12898_5_gram23_checked box12898_5_gram24_checked

private def box12898_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram21_right.bind (run row12898Orientation.signs 2 0x97867263))).map Grid.toRows)
private def box12898_5_gram27_run0 : Option (Grid 12) := box12898_5_gram27_run0Rows.map Grid.ofRows
private theorem box12898_5_gram27_run0_eq : (box12898_5_gram21_right.bind (run row12898Orientation.signs 2 0x97867263)) = box12898_5_gram27_run0 := by decide +kernel

private theorem box12898_5_gram27_run : box12898_5_gram21_right.bind (run row12898Orientation.signs 2 0x97867263) = box12898_5_gram27_run0 :=
  box12898_5_gram27_run0_eq

private def box12898_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram27_run0 0 0 7 8 (144146516163906) false).map Grid.toRows)
private def box12898_5_gram27_left : Option (Grid 12) := box12898_5_gram27_leftRows.map Grid.ofRows
private theorem box12898_5_gram27_left_eq : splitChild? row12898Orientation.signs box12898_5_gram27_run0 0 0 7 8 (144146516163906) false = box12898_5_gram27_left := by decide +kernel

private def box12898_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram27_run0 0 0 7 8 (144146516163906) true).map Grid.toRows)
private def box12898_5_gram27_right : Option (Grid 12) := box12898_5_gram27_rightRows.map Grid.ofRows
private theorem box12898_5_gram27_right_eq : splitChild? row12898Orientation.signs box12898_5_gram27_run0 0 0 7 8 (144146516163906) true = box12898_5_gram27_right := by decide +kernel

private def box12898_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram27_left.bind (run row12898Orientation.signs 6 0x91b29783b18393b8b3878173))).map Grid.toRows)
private def box12898_5_gram28_run0 : Option (Grid 12) := box12898_5_gram28_run0Rows.map Grid.ofRows
private theorem box12898_5_gram28_run0_eq : (box12898_5_gram27_left.bind (run row12898Orientation.signs 6 0x91b29783b18393b8b3878173)) = box12898_5_gram28_run0 := by decide +kernel

private theorem box12898_5_gram28_run : box12898_5_gram27_left.bind (run row12898Orientation.signs 6 0x91b29783b18393b8b3878173) = box12898_5_gram28_run0 :=
  box12898_5_gram28_run0_eq

private def box12898_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram28_run0 0 0 6 7 (54049981301890) false).map Grid.toRows)
private def box12898_5_gram28_left : Option (Grid 12) := box12898_5_gram28_leftRows.map Grid.ofRows
private theorem box12898_5_gram28_left_eq : splitChild? row12898Orientation.signs box12898_5_gram28_run0 0 0 6 7 (54049981301890) false = box12898_5_gram28_left := by decide +kernel

private def box12898_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram28_run0 0 0 6 7 (54049981301890) true).map Grid.toRows)
private def box12898_5_gram28_right : Option (Grid 12) := box12898_5_gram28_rightRows.map Grid.ofRows
private theorem box12898_5_gram28_right_eq : splitChild? row12898Orientation.signs box12898_5_gram28_run0 0 0 6 7 (54049981301890) true = box12898_5_gram28_right := by decide +kernel

private def box12898_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram28_left.bind (run row12898Orientation.signs 13 0x31202197927632767263321072b921979786978372b997869376))).map Grid.toRows)
private def box12898_5_gram29_run0 : Option (Grid 12) := box12898_5_gram29_run0Rows.map Grid.ofRows
private theorem box12898_5_gram29_run0_eq : (box12898_5_gram28_left.bind (run row12898Orientation.signs 13 0x31202197927632767263321072b921979786978372b997869376)) = box12898_5_gram29_run0 := by decide +kernel

private theorem box12898_5_gram29_run : box12898_5_gram28_left.bind (run row12898Orientation.signs 13 0x31202197927632767263321072b921979786978372b997869376) = box12898_5_gram29_run0 :=
  box12898_5_gram29_run0_eq

def box12898_5_gram29 : Tree 12 := .close 13 0x31202197927632767263321072b921979786978372b997869376
private theorem box12898_5_gram29_checked : box12898_5_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box12898_5_gram29_run (by decide +kernel)

private def box12898_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram28_right.bind (run row12898Orientation.signs 16 0x76327261213061203210217672633260603161a7619881a372b99786a3766173))).map Grid.toRows)
private def box12898_5_gram30_run0 : Option (Grid 12) := box12898_5_gram30_run0Rows.map Grid.ofRows
private theorem box12898_5_gram30_run0_eq : (box12898_5_gram28_right.bind (run row12898Orientation.signs 16 0x76327261213061203210217672633260603161a7619881a372b99786a3766173)) = box12898_5_gram30_run0 := by decide +kernel

private theorem box12898_5_gram30_run : box12898_5_gram28_right.bind (run row12898Orientation.signs 16 0x76327261213061203210217672633260603161a7619881a372b99786a3766173) = box12898_5_gram30_run0 :=
  box12898_5_gram30_run0_eq

def box12898_5_gram30 : Tree 12 := .close 16 0x76327261213061203210217672633260603161a7619881a372b99786a3766173
private theorem box12898_5_gram30_checked : box12898_5_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box12898_5_gram30_run (by decide +kernel)

def box12898_5_gram28 : Tree 12 := .split 6 0x91b29783b18393b8b3878173 6 7 (54049981301890) box12898_5_gram29 box12898_5_gram30
private theorem box12898_5_gram28_checked : box12898_5_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box12898_5_gram28_run box12898_5_gram28_left_eq box12898_5_gram28_right_eq box12898_5_gram29_checked box12898_5_gram30_checked

private def box12898_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram27_right.bind (run row12898Orientation.signs 4 0x978393b8b3879786))).map Grid.toRows)
private def box12898_5_gram31_run0 : Option (Grid 12) := box12898_5_gram31_run0Rows.map Grid.ofRows
private theorem box12898_5_gram31_run0_eq : (box12898_5_gram27_right.bind (run row12898Orientation.signs 4 0x978393b8b3879786)) = box12898_5_gram31_run0 := by decide +kernel

private theorem box12898_5_gram31_run : box12898_5_gram27_right.bind (run row12898Orientation.signs 4 0x978393b8b3879786) = box12898_5_gram31_run0 :=
  box12898_5_gram31_run0_eq

private def box12898_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram31_run0 0 0 6 7 (54049981301890) false).map Grid.toRows)
private def box12898_5_gram31_left : Option (Grid 12) := box12898_5_gram31_leftRows.map Grid.ofRows
private theorem box12898_5_gram31_left_eq : splitChild? row12898Orientation.signs box12898_5_gram31_run0 0 0 6 7 (54049981301890) false = box12898_5_gram31_left := by decide +kernel

private def box12898_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram31_run0 0 0 6 7 (54049981301890) true).map Grid.toRows)
private def box12898_5_gram31_right : Option (Grid 12) := box12898_5_gram31_rightRows.map Grid.ofRows
private theorem box12898_5_gram31_right_eq : splitChild? row12898Orientation.signs box12898_5_gram31_run0 0 0 6 7 (54049981301890) true = box12898_5_gram31_right := by decide +kernel

private def box12898_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram31_left.bind (run row12898Orientation.signs 11 0x312021973276726332102197978372b9978693767263))).map Grid.toRows)
private def box12898_5_gram32_run0 : Option (Grid 12) := box12898_5_gram32_run0Rows.map Grid.ofRows
private theorem box12898_5_gram32_run0_eq : (box12898_5_gram31_left.bind (run row12898Orientation.signs 11 0x312021973276726332102197978372b9978693767263)) = box12898_5_gram32_run0 := by decide +kernel

private theorem box12898_5_gram32_run : box12898_5_gram31_left.bind (run row12898Orientation.signs 11 0x312021973276726332102197978372b9978693767263) = box12898_5_gram32_run0 :=
  box12898_5_gram32_run0_eq

def box12898_5_gram32 : Tree 12 := .close 11 0x312021973276726332102197978372b9978693767263
private theorem box12898_5_gram32_checked : box12898_5_gram32.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box12898_5_gram32_run (by decide +kernel)

private def box12898_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram31_right.bind (run row12898Orientation.signs 11 0x3210219732767263321021977295978375b993b79786))).map Grid.toRows)
private def box12898_5_gram33_run0 : Option (Grid 12) := box12898_5_gram33_run0Rows.map Grid.ofRows
private theorem box12898_5_gram33_run0_eq : (box12898_5_gram31_right.bind (run row12898Orientation.signs 11 0x3210219732767263321021977295978375b993b79786)) = box12898_5_gram33_run0 := by decide +kernel

private theorem box12898_5_gram33_run : box12898_5_gram31_right.bind (run row12898Orientation.signs 11 0x3210219732767263321021977295978375b993b79786) = box12898_5_gram33_run0 :=
  box12898_5_gram33_run0_eq

def box12898_5_gram33 : Tree 12 := .close 11 0x3210219732767263321021977295978375b993b79786
private theorem box12898_5_gram33_checked : box12898_5_gram33.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box12898_5_gram33_run (by decide +kernel)

def box12898_5_gram31 : Tree 12 := .split 4 0x978393b8b3879786 6 7 (54049981301890) box12898_5_gram32 box12898_5_gram33
private theorem box12898_5_gram31_checked : box12898_5_gram31.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box12898_5_gram31_run box12898_5_gram31_left_eq box12898_5_gram31_right_eq box12898_5_gram32_checked box12898_5_gram33_checked

def box12898_5_gram27 : Tree 12 := .split 2 0x97867263 7 8 (144146516163906) box12898_5_gram28 box12898_5_gram31
private theorem box12898_5_gram27_checked : box12898_5_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box12898_5_gram27_run box12898_5_gram27_left_eq box12898_5_gram27_right_eq box12898_5_gram28_checked box12898_5_gram31_checked

def box12898_5_gram21 : Tree 12 := .split 2 0x93b8b387 6 7 (42361172280489) box12898_5_gram22 box12898_5_gram27
private theorem box12898_5_gram21_checked : box12898_5_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box12898_5_gram21_run box12898_5_gram21_left_eq box12898_5_gram21_right_eq box12898_5_gram22_checked box12898_5_gram27_checked

private def box12898_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram20_right.bind (run row12898Orientation.signs 3 0x978393b8b387))).map Grid.toRows)
private def box12898_5_gram34_run0 : Option (Grid 12) := box12898_5_gram34_run0Rows.map Grid.ofRows
private theorem box12898_5_gram34_run0_eq : (box12898_5_gram20_right.bind (run row12898Orientation.signs 3 0x978393b8b387)) = box12898_5_gram34_run0 := by decide +kernel

private theorem box12898_5_gram34_run : box12898_5_gram20_right.bind (run row12898Orientation.signs 3 0x978393b8b387) = box12898_5_gram34_run0 :=
  box12898_5_gram34_run0_eq

private def box12898_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram34_run0 0 0 6 7 (42361172280489) false).map Grid.toRows)
private def box12898_5_gram34_left : Option (Grid 12) := box12898_5_gram34_leftRows.map Grid.ofRows
private theorem box12898_5_gram34_left_eq : splitChild? row12898Orientation.signs box12898_5_gram34_run0 0 0 6 7 (42361172280489) false = box12898_5_gram34_left := by decide +kernel

private def box12898_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram34_run0 0 0 6 7 (42361172280489) true).map Grid.toRows)
private def box12898_5_gram34_right : Option (Grid 12) := box12898_5_gram34_rightRows.map Grid.ofRows
private theorem box12898_5_gram34_right_eq : splitChild? row12898Orientation.signs box12898_5_gram34_run0 0 0 6 7 (42361172280489) true = box12898_5_gram34_right := by decide +kernel

private def box12898_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram34_left.bind (run row12898Orientation.signs 4 0xa27672b997867263))).map Grid.toRows)
private def box12898_5_gram35_run0 : Option (Grid 12) := box12898_5_gram35_run0Rows.map Grid.ofRows
private theorem box12898_5_gram35_run0_eq : (box12898_5_gram34_left.bind (run row12898Orientation.signs 4 0xa27672b997867263)) = box12898_5_gram35_run0 := by decide +kernel

private theorem box12898_5_gram35_run : box12898_5_gram34_left.bind (run row12898Orientation.signs 4 0xa27672b997867263) = box12898_5_gram35_run0 :=
  box12898_5_gram35_run0_eq

private def box12898_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram35_run0 0 0 7 8 (185385171108042) false).map Grid.toRows)
private def box12898_5_gram35_left : Option (Grid 12) := box12898_5_gram35_leftRows.map Grid.ofRows
private theorem box12898_5_gram35_left_eq : splitChild? row12898Orientation.signs box12898_5_gram35_run0 0 0 7 8 (185385171108042) false = box12898_5_gram35_left := by decide +kernel

private def box12898_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram35_run0 0 0 7 8 (185385171108042) true).map Grid.toRows)
private def box12898_5_gram35_right : Option (Grid 12) := box12898_5_gram35_rightRows.map Grid.ofRows
private theorem box12898_5_gram35_right_eq : splitChild? row12898Orientation.signs box12898_5_gram35_run0 0 0 7 8 (185385171108042) true = box12898_5_gram35_right := by decide +kernel

private def box12898_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram35_left.bind (run row12898Orientation.signs 19 0x31202197327697837263324121304320321072b932b99376978342a14031213032b993b8b387))).map Grid.toRows)
private def box12898_5_gram36_run0 : Option (Grid 12) := box12898_5_gram36_run0Rows.map Grid.ofRows
private theorem box12898_5_gram36_run0_eq : (box12898_5_gram35_left.bind (run row12898Orientation.signs 19 0x31202197327697837263324121304320321072b932b99376978342a14031213032b993b8b387)) = box12898_5_gram36_run0 := by decide +kernel

private theorem box12898_5_gram36_run : box12898_5_gram35_left.bind (run row12898Orientation.signs 19 0x31202197327697837263324121304320321072b932b99376978342a14031213032b993b8b387) = box12898_5_gram36_run0 :=
  box12898_5_gram36_run0_eq

def box12898_5_gram36 : Tree 12 := .close 19 0x31202197327697837263324121304320321072b932b99376978342a14031213032b993b8b387
private theorem box12898_5_gram36_checked : box12898_5_gram36.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box12898_5_gram36_run (by decide +kernel)

private def box12898_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram35_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_5_gram37_run0 : Option (Grid 12) := box12898_5_gram37_run0Rows.map Grid.ofRows
private theorem box12898_5_gram37_run0_eq : (box12898_5_gram35_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_5_gram37_run0 := by decide +kernel

private theorem box12898_5_gram37_run : box12898_5_gram35_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_5_gram37_run0 :=
  box12898_5_gram37_run0_eq

def box12898_5_gram37 : Tree 12 := .close 1 0x8076
private theorem box12898_5_gram37_checked : box12898_5_gram37.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box12898_5_gram37_run (by decide +kernel)

def box12898_5_gram35 : Tree 12 := .split 4 0xa27672b997867263 7 8 (185385171108042) box12898_5_gram36 box12898_5_gram37
private theorem box12898_5_gram35_checked : box12898_5_gram35.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box12898_5_gram35_run box12898_5_gram35_left_eq box12898_5_gram35_right_eq box12898_5_gram36_checked box12898_5_gram37_checked

private def box12898_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram34_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_5_gram38_run0 : Option (Grid 12) := box12898_5_gram38_run0Rows.map Grid.ofRows
private theorem box12898_5_gram38_run0_eq : (box12898_5_gram34_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_5_gram38_run0 := by decide +kernel

private theorem box12898_5_gram38_run : box12898_5_gram34_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_5_gram38_run0 :=
  box12898_5_gram38_run0_eq

def box12898_5_gram38 : Tree 12 := .close 1 0x8076
private theorem box12898_5_gram38_checked : box12898_5_gram38.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box12898_5_gram38_run (by decide +kernel)

def box12898_5_gram34 : Tree 12 := .split 3 0x978393b8b387 6 7 (42361172280489) box12898_5_gram35 box12898_5_gram38
private theorem box12898_5_gram34_checked : box12898_5_gram34.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box12898_5_gram34_run box12898_5_gram34_left_eq box12898_5_gram34_right_eq box12898_5_gram35_checked box12898_5_gram38_checked

def box12898_5_gram20 : Tree 12 := .split 0 0x0 7 8 (164765843635974) box12898_5_gram21 box12898_5_gram34
private theorem box12898_5_gram20_checked : box12898_5_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box12898_5_gram20_run box12898_5_gram20_left_eq box12898_5_gram20_right_eq box12898_5_gram21_checked box12898_5_gram34_checked

private def box12898_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram19_right.bind (run row12898Orientation.signs 2 0x61737263))).map Grid.toRows)
private def box12898_5_gram39_run0 : Option (Grid 12) := box12898_5_gram39_run0Rows.map Grid.ofRows
private theorem box12898_5_gram39_run0_eq : (box12898_5_gram19_right.bind (run row12898Orientation.signs 2 0x61737263)) = box12898_5_gram39_run0 := by decide +kernel

private theorem box12898_5_gram39_run : box12898_5_gram19_right.bind (run row12898Orientation.signs 2 0x61737263) = box12898_5_gram39_run0 :=
  box12898_5_gram39_run0_eq

private def box12898_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram39_run0 0 0 7 8 (149915939436976) false).map Grid.toRows)
private def box12898_5_gram39_left : Option (Grid 12) := box12898_5_gram39_leftRows.map Grid.ofRows
private theorem box12898_5_gram39_left_eq : splitChild? row12898Orientation.signs box12898_5_gram39_run0 0 0 7 8 (149915939436976) false = box12898_5_gram39_left := by decide +kernel

private def box12898_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram39_run0 0 0 7 8 (149915939436976) true).map Grid.toRows)
private def box12898_5_gram39_right : Option (Grid 12) := box12898_5_gram39_rightRows.map Grid.ofRows
private theorem box12898_5_gram39_right_eq : splitChild? row12898Orientation.signs box12898_5_gram39_run0 0 0 7 8 (149915939436976) true = box12898_5_gram39_right := by decide +kernel

private def box12898_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram39_left.bind (run row12898Orientation.signs 5 0x91b2b183b387b1878173))).map Grid.toRows)
private def box12898_5_gram40_run0 : Option (Grid 12) := box12898_5_gram40_run0Rows.map Grid.ofRows
private theorem box12898_5_gram40_run0_eq : (box12898_5_gram39_left.bind (run row12898Orientation.signs 5 0x91b2b183b387b1878173)) = box12898_5_gram40_run0 := by decide +kernel

private theorem box12898_5_gram40_run : box12898_5_gram39_left.bind (run row12898Orientation.signs 5 0x91b2b183b387b1878173) = box12898_5_gram40_run0 :=
  box12898_5_gram40_run0_eq

private def box12898_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram40_run0 0 0 6 7 (89116408366095) false).map Grid.toRows)
private def box12898_5_gram40_left : Option (Grid 12) := box12898_5_gram40_leftRows.map Grid.ofRows
private theorem box12898_5_gram40_left_eq : splitChild? row12898Orientation.signs box12898_5_gram40_run0 0 0 6 7 (89116408366095) false = box12898_5_gram40_left := by decide +kernel

private def box12898_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_5_gram40_run0 0 0 6 7 (89116408366095) true).map Grid.toRows)
private def box12898_5_gram40_right : Option (Grid 12) := box12898_5_gram40_rightRows.map Grid.ofRows
private theorem box12898_5_gram40_right_eq : splitChild? row12898Orientation.signs box12898_5_gram40_run0 0 0 6 7 (89116408366095) true = box12898_5_gram40_right := by decide +kernel

private def box12898_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram40_left.bind (run row12898Orientation.signs 17 0x6032326160312130612032102176603172b961a79783619893b681a3b6879786a376))).map Grid.toRows)
private def box12898_5_gram41_run0 : Option (Grid 12) := box12898_5_gram41_run0Rows.map Grid.ofRows
private theorem box12898_5_gram41_run0_eq : (box12898_5_gram40_left.bind (run row12898Orientation.signs 17 0x6032326160312130612032102176603172b961a79783619893b681a3b6879786a376)) = box12898_5_gram41_run0 := by decide +kernel

private theorem box12898_5_gram41_run : box12898_5_gram40_left.bind (run row12898Orientation.signs 17 0x6032326160312130612032102176603172b961a79783619893b681a3b6879786a376) = box12898_5_gram41_run0 :=
  box12898_5_gram41_run0_eq

def box12898_5_gram41 : Tree 12 := .close 17 0x6032326160312130612032102176603172b961a79783619893b681a3b6879786a376
private theorem box12898_5_gram41_checked : box12898_5_gram41.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box12898_5_gram41_run (by decide +kernel)

private def box12898_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram40_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_5_gram42_run0 : Option (Grid 12) := box12898_5_gram42_run0Rows.map Grid.ofRows
private theorem box12898_5_gram42_run0_eq : (box12898_5_gram40_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_5_gram42_run0 := by decide +kernel

private theorem box12898_5_gram42_run : box12898_5_gram40_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_5_gram42_run0 :=
  box12898_5_gram42_run0_eq

def box12898_5_gram42 : Tree 12 := .close 1 0x8076
private theorem box12898_5_gram42_checked : box12898_5_gram42.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box12898_5_gram42_run (by decide +kernel)

def box12898_5_gram40 : Tree 12 := .split 5 0x91b2b183b387b1878173 6 7 (89116408366095) box12898_5_gram41 box12898_5_gram42
private theorem box12898_5_gram40_checked : box12898_5_gram40.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box12898_5_gram40_run box12898_5_gram40_left_eq box12898_5_gram40_right_eq box12898_5_gram41_checked box12898_5_gram42_checked

private def box12898_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram39_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_5_gram43_run0 : Option (Grid 12) := box12898_5_gram43_run0Rows.map Grid.ofRows
private theorem box12898_5_gram43_run0_eq : (box12898_5_gram39_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_5_gram43_run0 := by decide +kernel

private theorem box12898_5_gram43_run : box12898_5_gram39_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_5_gram43_run0 :=
  box12898_5_gram43_run0_eq

def box12898_5_gram43 : Tree 12 := .close 1 0x8076
private theorem box12898_5_gram43_checked : box12898_5_gram43.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box12898_5_gram43_run (by decide +kernel)

def box12898_5_gram39 : Tree 12 := .split 2 0x61737263 7 8 (149915939436976) box12898_5_gram40 box12898_5_gram43
private theorem box12898_5_gram39_checked : box12898_5_gram39.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box12898_5_gram39_run box12898_5_gram39_left_eq box12898_5_gram39_right_eq box12898_5_gram40_checked box12898_5_gram43_checked

def box12898_5_gram19 : Tree 12 := .split 0 0x0 6 7 (65738790323292) box12898_5_gram20 box12898_5_gram39
private theorem box12898_5_gram19_checked : box12898_5_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_5_gram19_run box12898_5_gram19_left_eq box12898_5_gram19_right_eq box12898_5_gram20_checked box12898_5_gram39_checked

def box12898_5_gram1 : Tree 12 := .split 0 0x0 7 8 (123527188691838) box12898_5_gram2 box12898_5_gram19
private theorem box12898_5_gram1_checked : box12898_5_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_5_gram1_run box12898_5_gram1_left_eq box12898_5_gram1_right_eq box12898_5_gram2_checked box12898_5_gram19_checked

private def box12898_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_5_gram0_right.bind (run row12898Orientation.signs 11 0x876387a176a1619863a7a3869183816363a761a76173))).map Grid.toRows)
private def box12898_5_gram44_run0 : Option (Grid 12) := box12898_5_gram44_run0Rows.map Grid.ofRows
private theorem box12898_5_gram44_run0_eq : (box12898_5_gram0_right.bind (run row12898Orientation.signs 11 0x876387a176a1619863a7a3869183816363a761a76173)) = box12898_5_gram44_run0 := by decide +kernel

private theorem box12898_5_gram44_run : box12898_5_gram0_right.bind (run row12898Orientation.signs 11 0x876387a176a1619863a7a3869183816363a761a76173) = box12898_5_gram44_run0 :=
  box12898_5_gram44_run0_eq

def box12898_5_gram44 : Tree 12 := .close 11 0x876387a176a1619863a7a3869183816363a761a76173
private theorem box12898_5_gram44_checked : box12898_5_gram44.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box12898_5_gram44_run (by decide +kernel)

def box12898_5_gram0 : Tree 12 := .split 7 0x603232602130b295a94260323260 6 7 (112494026408898) box12898_5_gram1 box12898_5_gram44
private theorem box12898_5_gram0_checked : box12898_5_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_5_start = true :=
  Tree.checkToFrom_split_eq box12898_5_gram0_run box12898_5_gram0_left_eq box12898_5_gram0_right_eq box12898_5_gram1_checked box12898_5_gram44_checked

def box12898_5 : CoherenceTree 12 := .box box12898_5_gram0

theorem box12898_5_checked : box12898_5.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12898_5_gram0)
    box12898_5_start_eq box12898_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
