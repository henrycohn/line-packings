module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box04.Bounds

/-! # Gram checks for row 11663 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram53_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_4_gram83_run0 : Option (Grid 12) := box11663_4_gram83_run0Rows.map Grid.ofRows
private theorem box11663_4_gram83_run0_eq : (box11663_4_gram53_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_4_gram83_run0 := by decide +kernel

private theorem box11663_4_gram83_run : box11663_4_gram53_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_4_gram83_run0 :=
  box11663_4_gram83_run0_eq

private def box11663_4_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram83_run0 0 0 8 11 (-64837470614227) false).map Grid.toRows)
private def box11663_4_gram83_left : Option (Grid 12) := box11663_4_gram83_leftRows.map Grid.ofRows
private theorem box11663_4_gram83_left_eq : splitChild? row11663Orientation.signs box11663_4_gram83_run0 0 0 8 11 (-64837470614227) false = box11663_4_gram83_left := by decide +kernel

private def box11663_4_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram83_run0 0 0 8 11 (-64837470614227) true).map Grid.toRows)
private def box11663_4_gram83_right : Option (Grid 12) := box11663_4_gram83_rightRows.map Grid.ofRows
private theorem box11663_4_gram83_right_eq : splitChild? row11663Orientation.signs box11663_4_gram83_run0 0 0 8 11 (-64837470614227) true = box11663_4_gram83_right := by decide +kernel

private def box11663_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram83_left.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_4_gram84_run0 : Option (Grid 12) := box11663_4_gram84_run0Rows.map Grid.ofRows
private theorem box11663_4_gram84_run0_eq : (box11663_4_gram83_left.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_4_gram84_run0 := by decide +kernel

private theorem box11663_4_gram84_run : box11663_4_gram83_left.bind (run row11663Orientation.signs 1 0x82b6) = box11663_4_gram84_run0 :=
  box11663_4_gram84_run0_eq

private def box11663_4_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram84_run0 0 0 3 11 (64837470614226) false).map Grid.toRows)
private def box11663_4_gram84_left : Option (Grid 12) := box11663_4_gram84_leftRows.map Grid.ofRows
private theorem box11663_4_gram84_left_eq : splitChild? row11663Orientation.signs box11663_4_gram84_run0 0 0 3 11 (64837470614226) false = box11663_4_gram84_left := by decide +kernel

private def box11663_4_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram84_run0 0 0 3 11 (64837470614226) true).map Grid.toRows)
private def box11663_4_gram84_right : Option (Grid 12) := box11663_4_gram84_rightRows.map Grid.ofRows
private theorem box11663_4_gram84_right_eq : splitChild? row11663Orientation.signs box11663_4_gram84_run0 0 0 3 11 (64837470614226) true = box11663_4_gram84_right := by decide +kernel

private def box11663_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram84_left.bind (run row11663Orientation.signs 11 0x20b660b3b263b063603232b0b230b32032b6b063b230))).map Grid.toRows)
private def box11663_4_gram85_run0 : Option (Grid 12) := box11663_4_gram85_run0Rows.map Grid.ofRows
private theorem box11663_4_gram85_run0_eq : (box11663_4_gram84_left.bind (run row11663Orientation.signs 11 0x20b660b3b263b063603232b0b230b32032b6b063b230)) = box11663_4_gram85_run0 := by decide +kernel

private theorem box11663_4_gram85_run : box11663_4_gram84_left.bind (run row11663Orientation.signs 11 0x20b660b3b263b063603232b0b230b32032b6b063b230) = box11663_4_gram85_run0 :=
  box11663_4_gram85_run0_eq

def box11663_4_gram85 : Tree 12 := .close 11 0x20b660b3b263b063603232b0b230b32032b6b063b230
private theorem box11663_4_gram85_checked : box11663_4_gram85.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram84_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram85_run (by decide +kernel)

private theorem box11663_4_gram86_run : box11663_4_gram84_right.bind (run row11663Orientation.signs 0 0x0) = box11663_4_gram84_right :=
  run_from_zero row11663Orientation.signs 0 box11663_4_gram84_right

private def box11663_4_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram84_right 0 0 0 11 (167661301163098) false).map Grid.toRows)
private def box11663_4_gram86_left : Option (Grid 12) := box11663_4_gram86_leftRows.map Grid.ofRows
private theorem box11663_4_gram86_left_eq : splitChild? row11663Orientation.signs box11663_4_gram84_right 0 0 0 11 (167661301163098) false = box11663_4_gram86_left := by decide +kernel

private def box11663_4_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram84_right 0 0 0 11 (167661301163098) true).map Grid.toRows)
private def box11663_4_gram86_right : Option (Grid 12) := box11663_4_gram86_rightRows.map Grid.ofRows
private theorem box11663_4_gram86_right_eq : splitChild? row11663Orientation.signs box11663_4_gram84_right 0 0 0 11 (167661301163098) true = box11663_4_gram86_right := by decide +kernel

private def box11663_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram86_left.bind (run row11663Orientation.signs 9 0xb26332b0b26332b0b26332b070b3b26332b0))).map Grid.toRows)
private def box11663_4_gram87_run0 : Option (Grid 12) := box11663_4_gram87_run0Rows.map Grid.ofRows
private theorem box11663_4_gram87_run0_eq : (box11663_4_gram86_left.bind (run row11663Orientation.signs 9 0xb26332b0b26332b0b26332b070b3b26332b0)) = box11663_4_gram87_run0 := by decide +kernel

private theorem box11663_4_gram87_run : box11663_4_gram86_left.bind (run row11663Orientation.signs 9 0xb26332b0b26332b0b26332b070b3b26332b0) = box11663_4_gram87_run0 :=
  box11663_4_gram87_run0_eq

private def box11663_4_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram87_run0 0 0 3 11 (88303735957384) false).map Grid.toRows)
private def box11663_4_gram87_left : Option (Grid 12) := box11663_4_gram87_leftRows.map Grid.ofRows
private theorem box11663_4_gram87_left_eq : splitChild? row11663Orientation.signs box11663_4_gram87_run0 0 0 3 11 (88303735957384) false = box11663_4_gram87_left := by decide +kernel

private def box11663_4_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram87_run0 0 0 3 11 (88303735957384) true).map Grid.toRows)
private def box11663_4_gram87_right : Option (Grid 12) := box11663_4_gram87_rightRows.map Grid.ofRows
private theorem box11663_4_gram87_right_eq : splitChild? row11663Orientation.signs box11663_4_gram87_run0 0 0 3 11 (88303735957384) true = box11663_4_gram87_right := by decide +kernel

private def box11663_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram87_left.bind (run row11663Orientation.signs 20 0xb862b8328231b2802130321082b62183817232b0b2802130b82082b687b372b3b26372b032b0b230))).map Grid.toRows)
private def box11663_4_gram88_run0 : Option (Grid 12) := box11663_4_gram88_run0Rows.map Grid.ofRows
private theorem box11663_4_gram88_run0_eq : (box11663_4_gram87_left.bind (run row11663Orientation.signs 20 0xb862b8328231b2802130321082b62183817232b0b2802130b82082b687b372b3b26372b032b0b230)) = box11663_4_gram88_run0 := by decide +kernel

private theorem box11663_4_gram88_run : box11663_4_gram87_left.bind (run row11663Orientation.signs 20 0xb862b8328231b2802130321082b62183817232b0b2802130b82082b687b372b3b26372b032b0b230) = box11663_4_gram88_run0 :=
  box11663_4_gram88_run0_eq

def box11663_4_gram88 : Tree 12 := .close 20 0xb862b8328231b2802130321082b62183817232b0b2802130b82082b687b372b3b26372b032b0b230
private theorem box11663_4_gram88_checked : box11663_4_gram88.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram87_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram88_run (by decide +kernel)

private def box11663_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram87_right.bind (run row11663Orientation.signs 4 0x60b3b26332b0b130))).map Grid.toRows)
private def box11663_4_gram89_run0 : Option (Grid 12) := box11663_4_gram89_run0Rows.map Grid.ofRows
private theorem box11663_4_gram89_run0_eq : (box11663_4_gram87_right.bind (run row11663Orientation.signs 4 0x60b3b26332b0b130)) = box11663_4_gram89_run0 := by decide +kernel

private theorem box11663_4_gram89_run : box11663_4_gram87_right.bind (run row11663Orientation.signs 4 0x60b3b26332b0b130) = box11663_4_gram89_run0 :=
  box11663_4_gram89_run0_eq

private def box11663_4_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram89_run0 0 0 8 11 (-88303735957386) false).map Grid.toRows)
private def box11663_4_gram89_left : Option (Grid 12) := box11663_4_gram89_leftRows.map Grid.ofRows
private theorem box11663_4_gram89_left_eq : splitChild? row11663Orientation.signs box11663_4_gram89_run0 0 0 8 11 (-88303735957386) false = box11663_4_gram89_left := by decide +kernel

private def box11663_4_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram89_run0 0 0 8 11 (-88303735957386) true).map Grid.toRows)
private def box11663_4_gram89_right : Option (Grid 12) := box11663_4_gram89_rightRows.map Grid.ofRows
private theorem box11663_4_gram89_right_eq : splitChild? row11663Orientation.signs box11663_4_gram89_run0 0 0 8 11 (-88303735957386) true = box11663_4_gram89_right := by decide +kernel

private def box11663_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram89_left.bind (run row11663Orientation.signs 17 0x8231218021308210321080b6b08621838132603232b0b28060b882b680b681b32130))).map Grid.toRows)
private def box11663_4_gram90_run0 : Option (Grid 12) := box11663_4_gram90_run0Rows.map Grid.ofRows
private theorem box11663_4_gram90_run0_eq : (box11663_4_gram89_left.bind (run row11663Orientation.signs 17 0x8231218021308210321080b6b08621838132603232b0b28060b882b680b681b32130)) = box11663_4_gram90_run0 := by decide +kernel

private theorem box11663_4_gram90_run : box11663_4_gram89_left.bind (run row11663Orientation.signs 17 0x8231218021308210321080b6b08621838132603232b0b28060b882b680b681b32130) = box11663_4_gram90_run0 :=
  box11663_4_gram90_run0_eq

def box11663_4_gram90 : Tree 12 := .close 17 0x8231218021308210321080b6b08621838132603232b0b28060b882b680b681b32130
private theorem box11663_4_gram90_checked : box11663_4_gram90.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram89_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram90_run (by decide +kernel)

private def box11663_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram89_right.bind (run row11663Orientation.signs 19 0x4391932191b8913281328130213092b680b681b232b0b28096b893b860b8b26382b032b02130))).map Grid.toRows)
private def box11663_4_gram91_run0 : Option (Grid 12) := box11663_4_gram91_run0Rows.map Grid.ofRows
private theorem box11663_4_gram91_run0_eq : (box11663_4_gram89_right.bind (run row11663Orientation.signs 19 0x4391932191b8913281328130213092b680b681b232b0b28096b893b860b8b26382b032b02130)) = box11663_4_gram91_run0 := by decide +kernel

private theorem box11663_4_gram91_run : box11663_4_gram89_right.bind (run row11663Orientation.signs 19 0x4391932191b8913281328130213092b680b681b232b0b28096b893b860b8b26382b032b02130) = box11663_4_gram91_run0 :=
  box11663_4_gram91_run0_eq

private def box11663_4_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram91_run0 0 0 0 11 (148674420408059) false).map Grid.toRows)
private def box11663_4_gram91_left : Option (Grid 12) := box11663_4_gram91_leftRows.map Grid.ofRows
private theorem box11663_4_gram91_left_eq : splitChild? row11663Orientation.signs box11663_4_gram91_run0 0 0 0 11 (148674420408059) false = box11663_4_gram91_left := by decide +kernel

private def box11663_4_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram91_run0 0 0 0 11 (148674420408059) true).map Grid.toRows)
private def box11663_4_gram91_right : Option (Grid 12) := box11663_4_gram91_rightRows.map Grid.ofRows
private theorem box11663_4_gram91_right_eq : splitChild? row11663Orientation.signs box11663_4_gram91_run0 0 0 0 11 (148674420408059) true = box11663_4_gram91_right := by decide +kernel

private def box11663_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram91_left.bind (run row11663Orientation.signs 25 0x42a5a495a493a2934293a3929341924193214321213091b8928642a54293a2832183a273a392813282b072b032b0b280b130))).map Grid.toRows)
private def box11663_4_gram92_run0 : Option (Grid 12) := box11663_4_gram92_run0Rows.map Grid.ofRows
private theorem box11663_4_gram92_run0_eq : (box11663_4_gram91_left.bind (run row11663Orientation.signs 25 0x42a5a495a493a2934293a3929341924193214321213091b8928642a54293a2832183a273a392813282b072b032b0b280b130)) = box11663_4_gram92_run0 := by decide +kernel

private theorem box11663_4_gram92_run : box11663_4_gram91_left.bind (run row11663Orientation.signs 25 0x42a5a495a493a2934293a3929341924193214321213091b8928642a54293a2832183a273a392813282b072b032b0b280b130) = box11663_4_gram92_run0 :=
  box11663_4_gram92_run0_eq

def box11663_4_gram92 : Tree 12 := .close 25 0x42a5a495a493a2934293a3929341924193214321213091b8928642a54293a2832183a273a392813282b072b032b0b280b130
private theorem box11663_4_gram92_checked : box11663_4_gram92.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram91_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram92_run (by decide +kernel)

private def box11663_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram91_right.bind (run row11663Orientation.signs 3 0xb82082b6b230))).map Grid.toRows)
private def box11663_4_gram93_run0 : Option (Grid 12) := box11663_4_gram93_run0Rows.map Grid.ofRows
private theorem box11663_4_gram93_run0_eq : (box11663_4_gram91_right.bind (run row11663Orientation.signs 3 0xb82082b6b230)) = box11663_4_gram93_run0 := by decide +kernel

private theorem box11663_4_gram93_run : box11663_4_gram91_right.bind (run row11663Orientation.signs 3 0xb82082b6b230) = box11663_4_gram93_run0 :=
  box11663_4_gram93_run0_eq

def box11663_4_gram93 : Tree 12 := .close 3 0xb82082b6b230
private theorem box11663_4_gram93_checked : box11663_4_gram93.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram91_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram93_run (by decide +kernel)

def box11663_4_gram91 : Tree 12 := .split 19 0x4391932191b8913281328130213092b680b681b232b0b28096b893b860b8b26382b032b02130 0 11 (148674420408059) box11663_4_gram92 box11663_4_gram93
private theorem box11663_4_gram91_checked : box11663_4_gram91.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram89_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram91_run box11663_4_gram91_left_eq box11663_4_gram91_right_eq box11663_4_gram92_checked box11663_4_gram93_checked

def box11663_4_gram89 : Tree 12 := .split 4 0x60b3b26332b0b130 8 11 (-88303735957386) box11663_4_gram90 box11663_4_gram91
private theorem box11663_4_gram89_checked : box11663_4_gram89.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram87_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram89_run box11663_4_gram89_left_eq box11663_4_gram89_right_eq box11663_4_gram90_checked box11663_4_gram91_checked

def box11663_4_gram87 : Tree 12 := .split 9 0xb26332b0b26332b0b26332b070b3b26332b0 3 11 (88303735957384) box11663_4_gram88 box11663_4_gram89
private theorem box11663_4_gram87_checked : box11663_4_gram87.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram86_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram87_run box11663_4_gram87_left_eq box11663_4_gram87_right_eq box11663_4_gram88_checked box11663_4_gram89_checked

private def box11663_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram86_right.bind (run row11663Orientation.signs 5 0xb26332b0b23032b0b230))).map Grid.toRows)
private def box11663_4_gram94_run0 : Option (Grid 12) := box11663_4_gram94_run0Rows.map Grid.ofRows
private theorem box11663_4_gram94_run0_eq : (box11663_4_gram86_right.bind (run row11663Orientation.signs 5 0xb26332b0b23032b0b230)) = box11663_4_gram94_run0 := by decide +kernel

private theorem box11663_4_gram94_run : box11663_4_gram86_right.bind (run row11663Orientation.signs 5 0xb26332b0b23032b0b230) = box11663_4_gram94_run0 :=
  box11663_4_gram94_run0_eq

private def box11663_4_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram94_run0 0 0 3 11 (88303735957384) false).map Grid.toRows)
private def box11663_4_gram94_left : Option (Grid 12) := box11663_4_gram94_leftRows.map Grid.ofRows
private theorem box11663_4_gram94_left_eq : splitChild? row11663Orientation.signs box11663_4_gram94_run0 0 0 3 11 (88303735957384) false = box11663_4_gram94_left := by decide +kernel

private def box11663_4_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram94_run0 0 0 3 11 (88303735957384) true).map Grid.toRows)
private def box11663_4_gram94_right : Option (Grid 12) := box11663_4_gram94_rightRows.map Grid.ofRows
private theorem box11663_4_gram94_right_eq : splitChild? row11663Orientation.signs box11663_4_gram94_run0 0 0 3 11 (88303735957384) true = box11663_4_gram94_right := by decide +kernel

private def box11663_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram94_left.bind (run row11663Orientation.signs 5 0x312032b621b3b263b130))).map Grid.toRows)
private def box11663_4_gram95_run0 : Option (Grid 12) := box11663_4_gram95_run0Rows.map Grid.ofRows
private theorem box11663_4_gram95_run0_eq : (box11663_4_gram94_left.bind (run row11663Orientation.signs 5 0x312032b621b3b263b130)) = box11663_4_gram95_run0 := by decide +kernel

private theorem box11663_4_gram95_run : box11663_4_gram94_left.bind (run row11663Orientation.signs 5 0x312032b621b3b263b130) = box11663_4_gram95_run0 :=
  box11663_4_gram95_run0_eq

def box11663_4_gram95 : Tree 12 := .close 5 0x312032b621b3b263b130
private theorem box11663_4_gram95_checked : box11663_4_gram95.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram94_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram95_run (by decide +kernel)

private def box11663_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram94_right.bind (run row11663Orientation.signs 22 0x823121308120321082b62183b2638172873272b172b032b0b230213082b672b687b370b3b26332b0b230b130))).map Grid.toRows)
private def box11663_4_gram96_run0 : Option (Grid 12) := box11663_4_gram96_run0Rows.map Grid.ofRows
private theorem box11663_4_gram96_run0_eq : (box11663_4_gram94_right.bind (run row11663Orientation.signs 22 0x823121308120321082b62183b2638172873272b172b032b0b230213082b672b687b370b3b26332b0b230b130)) = box11663_4_gram96_run0 := by decide +kernel

private theorem box11663_4_gram96_run : box11663_4_gram94_right.bind (run row11663Orientation.signs 22 0x823121308120321082b62183b2638172873272b172b032b0b230213082b672b687b370b3b26332b0b230b130) = box11663_4_gram96_run0 :=
  box11663_4_gram96_run0_eq

def box11663_4_gram96 : Tree 12 := .close 22 0x823121308120321082b62183b2638172873272b172b032b0b230213082b672b687b370b3b26332b0b230b130
private theorem box11663_4_gram96_checked : box11663_4_gram96.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram94_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram96_run (by decide +kernel)

def box11663_4_gram94 : Tree 12 := .split 5 0xb26332b0b23032b0b230 3 11 (88303735957384) box11663_4_gram95 box11663_4_gram96
private theorem box11663_4_gram94_checked : box11663_4_gram94.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram86_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram94_run box11663_4_gram94_left_eq box11663_4_gram94_right_eq box11663_4_gram95_checked box11663_4_gram96_checked

def box11663_4_gram86 : Tree 12 := .split 0 0x0 0 11 (167661301163098) box11663_4_gram87 box11663_4_gram94
private theorem box11663_4_gram86_checked : box11663_4_gram86.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram84_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram86_run box11663_4_gram86_left_eq box11663_4_gram86_right_eq box11663_4_gram87_checked box11663_4_gram94_checked

def box11663_4_gram84 : Tree 12 := .split 1 0x82b6 3 11 (64837470614226) box11663_4_gram85 box11663_4_gram86
private theorem box11663_4_gram84_checked : box11663_4_gram84.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram83_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram84_run box11663_4_gram84_left_eq box11663_4_gram84_right_eq box11663_4_gram85_checked box11663_4_gram86_checked

private def box11663_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram83_right.bind (run row11663Orientation.signs 12 0x96b8b89696b8b89696b8b89696b893b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_4_gram97_run0 : Option (Grid 12) := box11663_4_gram97_run0Rows.map Grid.ofRows
private theorem box11663_4_gram97_run0_eq : (box11663_4_gram83_right.bind (run row11663Orientation.signs 12 0x96b8b89696b8b89696b8b89696b893b8b89696b8b89696b8)) = box11663_4_gram97_run0 := by decide +kernel

private theorem box11663_4_gram97_run : box11663_4_gram83_right.bind (run row11663Orientation.signs 12 0x96b8b89696b8b89696b8b89696b893b8b89696b8b89696b8) = box11663_4_gram97_run0 :=
  box11663_4_gram97_run0_eq

private def box11663_4_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram97_run0 0 0 3 11 (64837470614226) false).map Grid.toRows)
private def box11663_4_gram97_left : Option (Grid 12) := box11663_4_gram97_leftRows.map Grid.ofRows
private theorem box11663_4_gram97_left_eq : splitChild? row11663Orientation.signs box11663_4_gram97_run0 0 0 3 11 (64837470614226) false = box11663_4_gram97_left := by decide +kernel

private def box11663_4_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram97_run0 0 0 3 11 (64837470614226) true).map Grid.toRows)
private def box11663_4_gram97_right : Option (Grid 12) := box11663_4_gram97_rightRows.map Grid.ofRows
private theorem box11663_4_gram97_right_eq : splitChild? row11663Orientation.signs box11663_4_gram97_run0 0 0 3 11 (64837470614226) true = box11663_4_gram97_right := by decide +kernel

private def box11663_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram97_left.bind (run row11663Orientation.signs 8 0xb320329893b692b682b6b896b063b230))).map Grid.toRows)
private def box11663_4_gram98_run0 : Option (Grid 12) := box11663_4_gram98_run0Rows.map Grid.ofRows
private theorem box11663_4_gram98_run0_eq : (box11663_4_gram97_left.bind (run row11663Orientation.signs 8 0xb320329893b692b682b6b896b063b230)) = box11663_4_gram98_run0 := by decide +kernel

private theorem box11663_4_gram98_run : box11663_4_gram97_left.bind (run row11663Orientation.signs 8 0xb320329893b692b682b6b896b063b230) = box11663_4_gram98_run0 :=
  box11663_4_gram98_run0_eq

def box11663_4_gram98 : Tree 12 := .close 8 0xb320329893b692b682b6b896b063b230
private theorem box11663_4_gram98_checked : box11663_4_gram98.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram97_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram98_run (by decide +kernel)

private def box11663_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram97_right.bind (run row11663Orientation.signs 32 0x93212130329892b682b6b8962193b263923132609130213096b893b890b860b892b690b680b6b0636032b260326060b8b89660b3b06360323260639893b893b663b8))).map Grid.toRows)
private def box11663_4_gram99_run0 : Option (Grid 12) := box11663_4_gram99_run0Rows.map Grid.ofRows
private theorem box11663_4_gram99_run0_eq : (box11663_4_gram97_right.bind (run row11663Orientation.signs 32 0x93212130329892b682b6b8962193b263923132609130213096b893b890b860b892b690b680b6b0636032b260326060b8b89660b3b06360323260639893b893b663b8)) = box11663_4_gram99_run0 := by decide +kernel

private def box11663_4_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram99_run0.bind (run row11663Orientation.signs 1 0x9321))).map Grid.toRows)
private def box11663_4_gram99_run32 : Option (Grid 12) := box11663_4_gram99_run32Rows.map Grid.ofRows
private theorem box11663_4_gram99_run32_eq : (box11663_4_gram99_run0.bind (run row11663Orientation.signs 1 0x9321)) = box11663_4_gram99_run32 := by decide +kernel

private theorem box11663_4_gram99_run : box11663_4_gram97_right.bind (run row11663Orientation.signs 33 0x93212130329892b682b6b8962193b263923132609130213096b893b890b860b892b690b680b6b0636032b260326060b8b89660b3b06360323260639893b893b663b8) = box11663_4_gram99_run32 :=
  run_from_eq row11663Orientation.signs 32 1 0x93212130329892b682b6b8962193b263923132609130213096b893b890b860b892b690b680b6b0636032b260326060b8b89660b3b06360323260639893b893b663b8 box11663_4_gram99_run0_eq (box11663_4_gram99_run32_eq)

def box11663_4_gram99 : Tree 12 := .close 33 0x93212130329892b682b6b8962193b263923132609130213096b893b890b860b892b690b680b6b0636032b260326060b8b89660b3b06360323260639893b893b663b8
private theorem box11663_4_gram99_checked : box11663_4_gram99.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram97_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram99_run (by decide +kernel)

def box11663_4_gram97 : Tree 12 := .split 12 0x96b8b89696b8b89696b8b89696b893b8b89696b8b89696b8 3 11 (64837470614226) box11663_4_gram98 box11663_4_gram99
private theorem box11663_4_gram97_checked : box11663_4_gram97.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram83_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram97_run box11663_4_gram97_left_eq box11663_4_gram97_right_eq box11663_4_gram98_checked box11663_4_gram99_checked

def box11663_4_gram83 : Tree 12 := .split 1 0xb230 8 11 (-64837470614227) box11663_4_gram84 box11663_4_gram97
theorem box11663_4_gram83_checked : box11663_4_gram83.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram53_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram83_run box11663_4_gram83_left_eq box11663_4_gram83_right_eq box11663_4_gram84_checked box11663_4_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
