module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.Bounds

/-! # Gram checks for row 11663 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram55_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_14_gram127_run0 : Option (Grid 12) := box11663_14_gram127_run0Rows.map Grid.ofRows
private theorem box11663_14_gram127_run0_eq : (box11663_14_gram55_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_14_gram127_run0 := by decide +kernel

private theorem box11663_14_gram127_run : box11663_14_gram55_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_14_gram127_run0 :=
  box11663_14_gram127_run0_eq

private def box11663_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram127_run0 0 0 3 11 (73916127129659) false).map Grid.toRows)
private def box11663_14_gram127_left : Option (Grid 12) := box11663_14_gram127_leftRows.map Grid.ofRows
private theorem box11663_14_gram127_left_eq : splitChild? row11663Orientation.signs box11663_14_gram127_run0 0 0 3 11 (73916127129659) false = box11663_14_gram127_left := by decide +kernel

private def box11663_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram127_run0 0 0 3 11 (73916127129659) true).map Grid.toRows)
private def box11663_14_gram127_right : Option (Grid 12) := box11663_14_gram127_rightRows.map Grid.ofRows
private theorem box11663_14_gram127_right_eq : splitChild? row11663Orientation.signs box11663_14_gram127_run0 0 0 3 11 (73916127129659) true = box11663_14_gram127_right := by decide +kernel

private theorem box11663_14_gram128_run : box11663_14_gram127_left.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram127_left :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram127_left

private def box11663_14_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram127_left 0 0 8 11 (-72029283308754) false).map Grid.toRows)
private def box11663_14_gram128_left : Option (Grid 12) := box11663_14_gram128_leftRows.map Grid.ofRows
private theorem box11663_14_gram128_left_eq : splitChild? row11663Orientation.signs box11663_14_gram127_left 0 0 8 11 (-72029283308754) false = box11663_14_gram128_left := by decide +kernel

private def box11663_14_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram127_left 0 0 8 11 (-72029283308754) true).map Grid.toRows)
private def box11663_14_gram128_right : Option (Grid 12) := box11663_14_gram128_rightRows.map Grid.ofRows
private theorem box11663_14_gram128_right_eq : splitChild? row11663Orientation.signs box11663_14_gram127_left 0 0 8 11 (-72029283308754) true = box11663_14_gram128_right := by decide +kernel

private theorem box11663_14_gram129_run : box11663_14_gram128_left.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram128_left :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram128_left

private def box11663_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram128_left 0 0 0 11 (175278183727876) false).map Grid.toRows)
private def box11663_14_gram129_left : Option (Grid 12) := box11663_14_gram129_leftRows.map Grid.ofRows
private theorem box11663_14_gram129_left_eq : splitChild? row11663Orientation.signs box11663_14_gram128_left 0 0 0 11 (175278183727876) false = box11663_14_gram129_left := by decide +kernel

private def box11663_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram128_left 0 0 0 11 (175278183727876) true).map Grid.toRows)
private def box11663_14_gram129_right : Option (Grid 12) := box11663_14_gram129_rightRows.map Grid.ofRows
private theorem box11663_14_gram129_right_eq : splitChild? row11663Orientation.signs box11663_14_gram128_left 0 0 0 11 (175278183727876) true = box11663_14_gram129_right := by decide +kernel

private def box11663_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram129_left.bind (run row11663Orientation.signs 12 0xb26332b0b230b26332b0b230b26332b0b26332b0b23032b0))).map Grid.toRows)
private def box11663_14_gram130_run0 : Option (Grid 12) := box11663_14_gram130_run0Rows.map Grid.ofRows
private theorem box11663_14_gram130_run0_eq : (box11663_14_gram129_left.bind (run row11663Orientation.signs 12 0xb26332b0b230b26332b0b230b26332b0b26332b0b23032b0)) = box11663_14_gram130_run0 := by decide +kernel

private theorem box11663_14_gram130_run : box11663_14_gram129_left.bind (run row11663Orientation.signs 12 0xb26332b0b230b26332b0b230b26332b0b26332b0b23032b0) = box11663_14_gram130_run0 :=
  box11663_14_gram130_run0_eq

private def box11663_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram130_run0 0 0 3 11 (51347244694184) false).map Grid.toRows)
private def box11663_14_gram130_left : Option (Grid 12) := box11663_14_gram130_leftRows.map Grid.ofRows
private theorem box11663_14_gram130_left_eq : splitChild? row11663Orientation.signs box11663_14_gram130_run0 0 0 3 11 (51347244694184) false = box11663_14_gram130_left := by decide +kernel

private def box11663_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram130_run0 0 0 3 11 (51347244694184) true).map Grid.toRows)
private def box11663_14_gram130_right : Option (Grid 12) := box11663_14_gram130_rightRows.map Grid.ofRows
private theorem box11663_14_gram130_right_eq : splitChild? row11663Orientation.signs box11663_14_gram130_run0 0 0 3 11 (51347244694184) true = box11663_14_gram130_right := by decide +kernel

private def box11663_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram130_left.bind (run row11663Orientation.signs 8 0x312021b882b632b681b3b263b230b130))).map Grid.toRows)
private def box11663_14_gram131_run0 : Option (Grid 12) := box11663_14_gram131_run0Rows.map Grid.ofRows
private theorem box11663_14_gram131_run0_eq : (box11663_14_gram130_left.bind (run row11663Orientation.signs 8 0x312021b882b632b681b3b263b230b130)) = box11663_14_gram131_run0 := by decide +kernel

private theorem box11663_14_gram131_run : box11663_14_gram130_left.bind (run row11663Orientation.signs 8 0x312021b882b632b681b3b263b230b130) = box11663_14_gram131_run0 :=
  box11663_14_gram131_run0_eq

def box11663_14_gram131 : Tree 12 := .close 8 0x312021b882b632b681b3b263b230b130
private theorem box11663_14_gram131_checked : box11663_14_gram131.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram130_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram131_run (by decide +kernel)

private def box11663_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram130_right.bind (run row11663Orientation.signs 22 0x312032b6218381b232b0b280b230b1302130b32082b632b632b0b280b23082b6b26332b0b230b26332b0b230))).map Grid.toRows)
private def box11663_14_gram132_run0 : Option (Grid 12) := box11663_14_gram132_run0Rows.map Grid.ofRows
private theorem box11663_14_gram132_run0_eq : (box11663_14_gram130_right.bind (run row11663Orientation.signs 22 0x312032b6218381b232b0b280b230b1302130b32082b632b632b0b280b23082b6b26332b0b230b26332b0b230)) = box11663_14_gram132_run0 := by decide +kernel

private theorem box11663_14_gram132_run : box11663_14_gram130_right.bind (run row11663Orientation.signs 22 0x312032b6218381b232b0b280b230b1302130b32082b632b632b0b280b23082b6b26332b0b230b26332b0b230) = box11663_14_gram132_run0 :=
  box11663_14_gram132_run0_eq

def box11663_14_gram132 : Tree 12 := .close 22 0x312032b6218381b232b0b280b230b1302130b32082b632b632b0b280b23082b6b26332b0b230b26332b0b230
private theorem box11663_14_gram132_checked : box11663_14_gram132.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram130_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram132_run (by decide +kernel)

def box11663_14_gram130 : Tree 12 := .split 12 0xb26332b0b230b26332b0b230b26332b0b26332b0b23032b0 3 11 (51347244694184) box11663_14_gram131 box11663_14_gram132
private theorem box11663_14_gram130_checked : box11663_14_gram130.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram129_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram130_run box11663_14_gram130_left_eq box11663_14_gram130_right_eq box11663_14_gram131_checked box11663_14_gram132_checked

private def box11663_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram129_right.bind (run row11663Orientation.signs 3 0xb32032b6b230))).map Grid.toRows)
private def box11663_14_gram133_run0 : Option (Grid 12) := box11663_14_gram133_run0Rows.map Grid.ofRows
private theorem box11663_14_gram133_run0_eq : (box11663_14_gram129_right.bind (run row11663Orientation.signs 3 0xb32032b6b230)) = box11663_14_gram133_run0 := by decide +kernel

private theorem box11663_14_gram133_run : box11663_14_gram129_right.bind (run row11663Orientation.signs 3 0xb32032b6b230) = box11663_14_gram133_run0 :=
  box11663_14_gram133_run0_eq

def box11663_14_gram133 : Tree 12 := .close 3 0xb32032b6b230
private theorem box11663_14_gram133_checked : box11663_14_gram133.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram129_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram133_run (by decide +kernel)

def box11663_14_gram129 : Tree 12 := .split 0 0x0 0 11 (175278183727876) box11663_14_gram130 box11663_14_gram133
private theorem box11663_14_gram129_checked : box11663_14_gram129.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram128_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram129_run box11663_14_gram129_left_eq box11663_14_gram129_right_eq box11663_14_gram130_checked box11663_14_gram133_checked

private def box11663_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram128_right.bind (run row11663Orientation.signs 3 0x96b8b89696b8))).map Grid.toRows)
private def box11663_14_gram134_run0 : Option (Grid 12) := box11663_14_gram134_run0Rows.map Grid.ofRows
private theorem box11663_14_gram134_run0_eq : (box11663_14_gram128_right.bind (run row11663Orientation.signs 3 0x96b8b89696b8)) = box11663_14_gram134_run0 := by decide +kernel

private theorem box11663_14_gram134_run : box11663_14_gram128_right.bind (run row11663Orientation.signs 3 0x96b8b89696b8) = box11663_14_gram134_run0 :=
  box11663_14_gram134_run0_eq

def box11663_14_gram134 : Tree 12 := .close 3 0x96b8b89696b8
private theorem box11663_14_gram134_checked : box11663_14_gram134.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram128_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram134_run (by decide +kernel)

def box11663_14_gram128 : Tree 12 := .split 0 0x0 8 11 (-72029283308754) box11663_14_gram129 box11663_14_gram134
private theorem box11663_14_gram128_checked : box11663_14_gram128.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram127_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram128_run box11663_14_gram128_left_eq box11663_14_gram128_right_eq box11663_14_gram129_checked box11663_14_gram134_checked

private theorem box11663_14_gram135_run : box11663_14_gram127_right.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram127_right :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram127_right

private def box11663_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram127_right 0 0 8 11 (-72029283308754) false).map Grid.toRows)
private def box11663_14_gram135_left : Option (Grid 12) := box11663_14_gram135_leftRows.map Grid.ofRows
private theorem box11663_14_gram135_left_eq : splitChild? row11663Orientation.signs box11663_14_gram127_right 0 0 8 11 (-72029283308754) false = box11663_14_gram135_left := by decide +kernel

private def box11663_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram127_right 0 0 8 11 (-72029283308754) true).map Grid.toRows)
private def box11663_14_gram135_right : Option (Grid 12) := box11663_14_gram135_rightRows.map Grid.ofRows
private theorem box11663_14_gram135_right_eq : splitChild? row11663Orientation.signs box11663_14_gram127_right 0 0 8 11 (-72029283308754) true = box11663_14_gram135_right := by decide +kernel

private theorem box11663_14_gram136_run : box11663_14_gram135_left.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram135_left :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram135_left

private def box11663_14_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram135_left 0 0 0 11 (175278183727876) false).map Grid.toRows)
private def box11663_14_gram136_left : Option (Grid 12) := box11663_14_gram136_leftRows.map Grid.ofRows
private theorem box11663_14_gram136_left_eq : splitChild? row11663Orientation.signs box11663_14_gram135_left 0 0 0 11 (175278183727876) false = box11663_14_gram136_left := by decide +kernel

private def box11663_14_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram135_left 0 0 0 11 (175278183727876) true).map Grid.toRows)
private def box11663_14_gram136_right : Option (Grid 12) := box11663_14_gram136_rightRows.map Grid.ofRows
private theorem box11663_14_gram136_right_eq : splitChild? row11663Orientation.signs box11663_14_gram135_left 0 0 0 11 (175278183727876) true = box11663_14_gram136_right := by decide +kernel

private theorem box11663_14_gram137_run : box11663_14_gram136_left.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram136_left :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram136_left

private def box11663_14_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram136_left 0 0 3 11 (96485009565133) false).map Grid.toRows)
private def box11663_14_gram137_left : Option (Grid 12) := box11663_14_gram137_leftRows.map Grid.ofRows
private theorem box11663_14_gram137_left_eq : splitChild? row11663Orientation.signs box11663_14_gram136_left 0 0 3 11 (96485009565133) false = box11663_14_gram137_left := by decide +kernel

private def box11663_14_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram136_left 0 0 3 11 (96485009565133) true).map Grid.toRows)
private def box11663_14_gram137_right : Option (Grid 12) := box11663_14_gram137_rightRows.map Grid.ofRows
private theorem box11663_14_gram137_right_eq : splitChild? row11663Orientation.signs box11663_14_gram136_left 0 0 3 11 (96485009565133) true = box11663_14_gram137_right := by decide +kernel

private def box11663_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram137_left.bind (run row11663Orientation.signs 18 0xb26332b0b26332b0b230b26332b0b26332b0b26332b0b26332b0b230b26332b0b230b130))).map Grid.toRows)
private def box11663_14_gram138_run0 : Option (Grid 12) := box11663_14_gram138_run0Rows.map Grid.ofRows
private theorem box11663_14_gram138_run0_eq : (box11663_14_gram137_left.bind (run row11663Orientation.signs 18 0xb26332b0b26332b0b230b26332b0b26332b0b26332b0b26332b0b230b26332b0b230b130)) = box11663_14_gram138_run0 := by decide +kernel

private theorem box11663_14_gram138_run : box11663_14_gram137_left.bind (run row11663Orientation.signs 18 0xb26332b0b26332b0b230b26332b0b26332b0b26332b0b26332b0b230b26332b0b230b130) = box11663_14_gram138_run0 :=
  box11663_14_gram138_run0_eq

private def box11663_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram138_run0 0 0 8 11 (-93654743833776) false).map Grid.toRows)
private def box11663_14_gram138_left : Option (Grid 12) := box11663_14_gram138_leftRows.map Grid.ofRows
private theorem box11663_14_gram138_left_eq : splitChild? row11663Orientation.signs box11663_14_gram138_run0 0 0 8 11 (-93654743833776) false = box11663_14_gram138_left := by decide +kernel

private def box11663_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram138_run0 0 0 8 11 (-93654743833776) true).map Grid.toRows)
private def box11663_14_gram138_right : Option (Grid 12) := box11663_14_gram138_rightRows.map Grid.ofRows
private theorem box11663_14_gram138_right_eq : splitChild? row11663Orientation.signs box11663_14_gram138_run0 0 0 8 11 (-93654743833776) true = box11663_14_gram138_right := by decide +kernel

private def box11663_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram138_left.bind (run row11663Orientation.signs 20 0x3182813282312130321082b621838132b23021303210218332b0b230213082b681b3b26332b0b230))).map Grid.toRows)
private def box11663_14_gram139_run0 : Option (Grid 12) := box11663_14_gram139_run0Rows.map Grid.ofRows
private theorem box11663_14_gram139_run0_eq : (box11663_14_gram138_left.bind (run row11663Orientation.signs 20 0x3182813282312130321082b621838132b23021303210218332b0b230213082b681b3b26332b0b230)) = box11663_14_gram139_run0 := by decide +kernel

private theorem box11663_14_gram139_run : box11663_14_gram138_left.bind (run row11663Orientation.signs 20 0x3182813282312130321082b621838132b23021303210218332b0b230213082b681b3b26332b0b230) = box11663_14_gram139_run0 :=
  box11663_14_gram139_run0_eq

def box11663_14_gram139 : Tree 12 := .close 20 0x3182813282312130321082b621838132b23021303210218332b0b230213082b681b3b26332b0b230
private theorem box11663_14_gram139_checked : box11663_14_gram139.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram138_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram139_run (by decide +kernel)

private def box11663_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram138_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8))).map Grid.toRows)
private def box11663_14_gram140_run0 : Option (Grid 12) := box11663_14_gram140_run0Rows.map Grid.ofRows
private theorem box11663_14_gram140_run0_eq : (box11663_14_gram138_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8)) = box11663_14_gram140_run0 := by decide +kernel

private theorem box11663_14_gram140_run : box11663_14_gram138_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8) = box11663_14_gram140_run0 :=
  box11663_14_gram140_run0_eq

private def box11663_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram140_run0 0 0 0 11 (158252564720561) false).map Grid.toRows)
private def box11663_14_gram140_left : Option (Grid 12) := box11663_14_gram140_leftRows.map Grid.ofRows
private theorem box11663_14_gram140_left_eq : splitChild? row11663Orientation.signs box11663_14_gram140_run0 0 0 0 11 (158252564720561) false = box11663_14_gram140_left := by decide +kernel

private def box11663_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram140_run0 0 0 0 11 (158252564720561) true).map Grid.toRows)
private def box11663_14_gram140_right : Option (Grid 12) := box11663_14_gram140_rightRows.map Grid.ofRows
private theorem box11663_14_gram140_right_eq : splitChild? row11663Orientation.signs box11663_14_gram140_run0 0 0 0 11 (158252564720561) true = box11663_14_gram140_right := by decide +kernel

private def box11663_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram140_left.bind (run row11663Orientation.signs 32 0xb052b5a1ba71b521b230b13071302130b320321051baa1b55194a1b370b3b28321839543b58293825342b5329532b132ba718231932153214321b13071302130b3204210321053baa1b891b853a7a38792b6a1b370b34293b2832183b58293828732b1328132ba71534182314031b52175219321432132b0b2307230b13071302130b3203210a1b892b682b642a5519472b370b3b283a2832183813243914291ba7182b032b0ba80b230b1302130b320a1b891b892b682b6b283a1832183a0739132813282b072b032b0b280b2307130213092b682b681b370b3b26382b032b0b230b130))).map Grid.toRows)
private def box11663_14_gram141_run0 : Option (Grid 12) := box11663_14_gram141_run0Rows.map Grid.ofRows
private theorem box11663_14_gram141_run0_eq : (box11663_14_gram140_left.bind (run row11663Orientation.signs 32 0xb052b5a1ba71b521b230b13071302130b320321051baa1b55194a1b370b3b28321839543b58293825342b5329532b132ba718231932153214321b13071302130b3204210321053baa1b891b853a7a38792b6a1b370b34293b2832183b58293828732b1328132ba71534182314031b52175219321432132b0b2307230b13071302130b3203210a1b892b682b642a5519472b370b3b283a2832183813243914291ba7182b032b0ba80b230b1302130b320a1b891b892b682b6b283a1832183a0739132813282b072b032b0b280b2307130213092b682b681b370b3b26382b032b0b230b130)) = box11663_14_gram141_run0 := by decide +kernel

private def box11663_14_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram141_run0.bind (run row11663Orientation.signs 32 0xb052b5a1ba71b521b230b13071302130b320321051baa1b55194a1b370b3b28321839543b58293825342b5329532b132ba718231932153214321b13071302130b3204210321053baa1b891b853a7a38792b6a1b370b34293b2832183b58293828732b1328132ba71534182314031b52175219321432132b0b2307230b13071302130b3203210a1b892b682b642a5519472b370b3b283a2832183813243914291ba7182b0))).map Grid.toRows)
private def box11663_14_gram141_run32 : Option (Grid 12) := box11663_14_gram141_run32Rows.map Grid.ofRows
private theorem box11663_14_gram141_run32_eq : (box11663_14_gram141_run0.bind (run row11663Orientation.signs 32 0xb052b5a1ba71b521b230b13071302130b320321051baa1b55194a1b370b3b28321839543b58293825342b5329532b132ba718231932153214321b13071302130b3204210321053baa1b891b853a7a38792b6a1b370b34293b2832183b58293828732b1328132ba71534182314031b52175219321432132b0b2307230b13071302130b3203210a1b892b682b642a5519472b370b3b283a2832183813243914291ba7182b0)) = box11663_14_gram141_run32 := by decide +kernel

private def box11663_14_gram141_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram141_run32.bind (run row11663Orientation.signs 32 0xb052b5a1ba71b521b230b13071302130b320321051baa1b55194a1b370b3b28321839543b58293825342b5329532b132ba718231932153214321b13071302130b3204210321053baa1b891b853a7a38792b6a1b370b34293b2832183b58293828732b132))).map Grid.toRows)
private def box11663_14_gram141_run64 : Option (Grid 12) := box11663_14_gram141_run64Rows.map Grid.ofRows
private theorem box11663_14_gram141_run64_eq : (box11663_14_gram141_run32.bind (run row11663Orientation.signs 32 0xb052b5a1ba71b521b230b13071302130b320321051baa1b55194a1b370b3b28321839543b58293825342b5329532b132ba718231932153214321b13071302130b3204210321053baa1b891b853a7a38792b6a1b370b34293b2832183b58293828732b132)) = box11663_14_gram141_run64 := by decide +kernel

private def box11663_14_gram141_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram141_run64.bind (run row11663Orientation.signs 18 0xb052b5a1ba71b521b230b13071302130b320321051baa1b55194a1b370b3b28321839543))).map Grid.toRows)
private def box11663_14_gram141_run96 : Option (Grid 12) := box11663_14_gram141_run96Rows.map Grid.ofRows
private theorem box11663_14_gram141_run96_eq : (box11663_14_gram141_run64.bind (run row11663Orientation.signs 18 0xb052b5a1ba71b521b230b13071302130b320321051baa1b55194a1b370b3b28321839543)) = box11663_14_gram141_run96 := by decide +kernel

private theorem box11663_14_gram141_run : box11663_14_gram140_left.bind (run row11663Orientation.signs 114 0xb052b5a1ba71b521b230b13071302130b320321051baa1b55194a1b370b3b28321839543b58293825342b5329532b132ba718231932153214321b13071302130b3204210321053baa1b891b853a7a38792b6a1b370b34293b2832183b58293828732b1328132ba71534182314031b52175219321432132b0b2307230b13071302130b3203210a1b892b682b642a5519472b370b3b283a2832183813243914291ba7182b032b0ba80b230b1302130b320a1b891b892b682b6b283a1832183a0739132813282b072b032b0b280b2307130213092b682b681b370b3b26382b032b0b230b130) = box11663_14_gram141_run96 :=
  run_from_eq row11663Orientation.signs 32 82 0xb052b5a1ba71b521b230b13071302130b320321051baa1b55194a1b370b3b28321839543b58293825342b5329532b132ba718231932153214321b13071302130b3204210321053baa1b891b853a7a38792b6a1b370b34293b2832183b58293828732b1328132ba71534182314031b52175219321432132b0b2307230b13071302130b3203210a1b892b682b642a5519472b370b3b283a2832183813243914291ba7182b032b0ba80b230b1302130b320a1b891b892b682b6b283a1832183a0739132813282b072b032b0b280b2307130213092b682b681b370b3b26382b032b0b230b130 box11663_14_gram141_run0_eq (run_from_eq row11663Orientation.signs 32 50 0xb052b5a1ba71b521b230b13071302130b320321051baa1b55194a1b370b3b28321839543b58293825342b5329532b132ba718231932153214321b13071302130b3204210321053baa1b891b853a7a38792b6a1b370b34293b2832183b58293828732b1328132ba71534182314031b52175219321432132b0b2307230b13071302130b3203210a1b892b682b642a5519472b370b3b283a2832183813243914291ba7182b0 box11663_14_gram141_run32_eq (run_from_eq row11663Orientation.signs 32 18 0xb052b5a1ba71b521b230b13071302130b320321051baa1b55194a1b370b3b28321839543b58293825342b5329532b132ba718231932153214321b13071302130b3204210321053baa1b891b853a7a38792b6a1b370b34293b2832183b58293828732b132 box11663_14_gram141_run64_eq (box11663_14_gram141_run96_eq)))

def box11663_14_gram141 : Tree 12 := .close 114 0xb052b5a1ba71b521b230b13071302130b320321051baa1b55194a1b370b3b28321839543b58293825342b5329532b132ba718231932153214321b13071302130b3204210321053baa1b891b853a7a38792b6a1b370b34293b2832183b58293828732b1328132ba71534182314031b52175219321432132b0b2307230b13071302130b3203210a1b892b682b642a5519472b370b3b283a2832183813243914291ba7182b032b0ba80b230b1302130b320a1b891b892b682b6b283a1832183a0739132813282b072b032b0b280b2307130213092b682b681b370b3b26382b032b0b230b130
private theorem box11663_14_gram141_checked : box11663_14_gram141.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram140_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram141_run (by decide +kernel)

private def box11663_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram140_right.bind (run row11663Orientation.signs 8 0xb08380b282b0b28082b6b26332b0b230))).map Grid.toRows)
private def box11663_14_gram142_run0 : Option (Grid 12) := box11663_14_gram142_run0Rows.map Grid.ofRows
private theorem box11663_14_gram142_run0_eq : (box11663_14_gram140_right.bind (run row11663Orientation.signs 8 0xb08380b282b0b28082b6b26332b0b230)) = box11663_14_gram142_run0 := by decide +kernel

private theorem box11663_14_gram142_run : box11663_14_gram140_right.bind (run row11663Orientation.signs 8 0xb08380b282b0b28082b6b26332b0b230) = box11663_14_gram142_run0 :=
  box11663_14_gram142_run0_eq

def box11663_14_gram142 : Tree 12 := .close 8 0xb08380b282b0b28082b6b26332b0b230
private theorem box11663_14_gram142_checked : box11663_14_gram142.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram140_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram142_run (by decide +kernel)

def box11663_14_gram140 : Tree 12 := .split 3 0x96b8a3b893b8 0 11 (158252564720561) box11663_14_gram141 box11663_14_gram142
private theorem box11663_14_gram140_checked : box11663_14_gram140.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram138_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram140_run box11663_14_gram140_left_eq box11663_14_gram140_right_eq box11663_14_gram141_checked box11663_14_gram142_checked

def box11663_14_gram138 : Tree 12 := .split 18 0xb26332b0b26332b0b230b26332b0b26332b0b26332b0b26332b0b230b26332b0b230b130 8 11 (-93654743833776) box11663_14_gram139 box11663_14_gram140
private theorem box11663_14_gram138_checked : box11663_14_gram138.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram137_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram138_run box11663_14_gram138_left_eq box11663_14_gram138_right_eq box11663_14_gram139_checked box11663_14_gram140_checked

private def box11663_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram137_right.bind (run row11663Orientation.signs 3 0x63b770b3b130))).map Grid.toRows)
private def box11663_14_gram143_run0 : Option (Grid 12) := box11663_14_gram143_run0Rows.map Grid.ofRows
private theorem box11663_14_gram143_run0_eq : (box11663_14_gram137_right.bind (run row11663Orientation.signs 3 0x63b770b3b130)) = box11663_14_gram143_run0 := by decide +kernel

private theorem box11663_14_gram143_run : box11663_14_gram137_right.bind (run row11663Orientation.signs 3 0x63b770b3b130) = box11663_14_gram143_run0 :=
  box11663_14_gram143_run0_eq

private def box11663_14_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram143_run0 0 0 8 11 (-93654743833776) false).map Grid.toRows)
private def box11663_14_gram143_left : Option (Grid 12) := box11663_14_gram143_leftRows.map Grid.ofRows
private theorem box11663_14_gram143_left_eq : splitChild? row11663Orientation.signs box11663_14_gram143_run0 0 0 8 11 (-93654743833776) false = box11663_14_gram143_left := by decide +kernel

private def box11663_14_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram143_run0 0 0 8 11 (-93654743833776) true).map Grid.toRows)
private def box11663_14_gram143_right : Option (Grid 12) := box11663_14_gram143_rightRows.map Grid.ofRows
private theorem box11663_14_gram143_right_eq : splitChild? row11663Orientation.signs box11663_14_gram143_run0 0 0 8 11 (-93654743833776) true = box11663_14_gram143_right := by decide +kernel

private def box11663_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram143_left.bind (run row11663Orientation.signs 10 0x807391baa18396b8a3b893b882b687b381b3ba83))).map Grid.toRows)
private def box11663_14_gram144_run0 : Option (Grid 12) := box11663_14_gram144_run0Rows.map Grid.ofRows
private theorem box11663_14_gram144_run0_eq : (box11663_14_gram143_left.bind (run row11663Orientation.signs 10 0x807391baa18396b8a3b893b882b687b381b3ba83)) = box11663_14_gram144_run0 := by decide +kernel

private theorem box11663_14_gram144_run : box11663_14_gram143_left.bind (run row11663Orientation.signs 10 0x807391baa18396b8a3b893b882b687b381b3ba83) = box11663_14_gram144_run0 :=
  box11663_14_gram144_run0_eq

private def box11663_14_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram144_run0 0 0 0 11 (158252564720561) false).map Grid.toRows)
private def box11663_14_gram144_left : Option (Grid 12) := box11663_14_gram144_leftRows.map Grid.ofRows
private theorem box11663_14_gram144_left_eq : splitChild? row11663Orientation.signs box11663_14_gram144_run0 0 0 0 11 (158252564720561) false = box11663_14_gram144_left := by decide +kernel

private def box11663_14_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram144_run0 0 0 0 11 (158252564720561) true).map Grid.toRows)
private def box11663_14_gram144_right : Option (Grid 12) := box11663_14_gram144_rightRows.map Grid.ofRows
private theorem box11663_14_gram144_right_eq : splitChild? row11663Orientation.signs box11663_14_gram144_run0 0 0 0 11 (158252564720561) true = box11663_14_gram144_right := by decide +kernel

private def box11663_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram144_left.bind (run row11663Orientation.signs 32 0x324121304320321042932183924393828231403193214321218021304210321092b680b6b28642936082823140314321213092b6218360324381843132b0b280b26060b881b3603232b0b130))).map Grid.toRows)
private def box11663_14_gram145_run0 : Option (Grid 12) := box11663_14_gram145_run0Rows.map Grid.ofRows
private theorem box11663_14_gram145_run0_eq : (box11663_14_gram144_left.bind (run row11663Orientation.signs 32 0x324121304320321042932183924393828231403193214321218021304210321092b680b6b28642936082823140314321213092b6218360324381843132b0b280b26060b881b3603232b0b130)) = box11663_14_gram145_run0 := by decide +kernel

private def box11663_14_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram145_run0.bind (run row11663Orientation.signs 6 0x324121304320321042932183))).map Grid.toRows)
private def box11663_14_gram145_run32 : Option (Grid 12) := box11663_14_gram145_run32Rows.map Grid.ofRows
private theorem box11663_14_gram145_run32_eq : (box11663_14_gram145_run0.bind (run row11663Orientation.signs 6 0x324121304320321042932183)) = box11663_14_gram145_run32 := by decide +kernel

private theorem box11663_14_gram145_run : box11663_14_gram144_left.bind (run row11663Orientation.signs 38 0x324121304320321042932183924393828231403193214321218021304210321092b680b6b28642936082823140314321213092b6218360324381843132b0b280b26060b881b3603232b0b130) = box11663_14_gram145_run32 :=
  run_from_eq row11663Orientation.signs 32 6 0x324121304320321042932183924393828231403193214321218021304210321092b680b6b28642936082823140314321213092b6218360324381843132b0b280b26060b881b3603232b0b130 box11663_14_gram145_run0_eq (box11663_14_gram145_run32_eq)

def box11663_14_gram145 : Tree 12 := .close 38 0x324121304320321042932183924393828231403193214321218021304210321092b680b6b28642936082823140314321213092b6218360324381843132b0b280b26060b881b3603232b0b130
private theorem box11663_14_gram145_checked : box11663_14_gram145.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram144_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram145_run (by decide +kernel)

private def box11663_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram144_right.bind (run row11663Orientation.signs 8 0x3120218332b0b28082b6b26332b0b230))).map Grid.toRows)
private def box11663_14_gram146_run0 : Option (Grid 12) := box11663_14_gram146_run0Rows.map Grid.ofRows
private theorem box11663_14_gram146_run0_eq : (box11663_14_gram144_right.bind (run row11663Orientation.signs 8 0x3120218332b0b28082b6b26332b0b230)) = box11663_14_gram146_run0 := by decide +kernel

private theorem box11663_14_gram146_run : box11663_14_gram144_right.bind (run row11663Orientation.signs 8 0x3120218332b0b28082b6b26332b0b230) = box11663_14_gram146_run0 :=
  box11663_14_gram146_run0_eq

def box11663_14_gram146 : Tree 12 := .close 8 0x3120218332b0b28082b6b26332b0b230
private theorem box11663_14_gram146_checked : box11663_14_gram146.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram144_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram146_run (by decide +kernel)

def box11663_14_gram144 : Tree 12 := .split 10 0x807391baa18396b8a3b893b882b687b381b3ba83 0 11 (158252564720561) box11663_14_gram145 box11663_14_gram146
private theorem box11663_14_gram144_checked : box11663_14_gram144.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram143_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram144_run box11663_14_gram144_left_eq box11663_14_gram144_right_eq box11663_14_gram145_checked box11663_14_gram146_checked

private def box11663_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram143_right.bind (run row11663Orientation.signs 4 0x64b996b8a3b893b8))).map Grid.toRows)
private def box11663_14_gram147_run0 : Option (Grid 12) := box11663_14_gram147_run0Rows.map Grid.ofRows
private theorem box11663_14_gram147_run0_eq : (box11663_14_gram143_right.bind (run row11663Orientation.signs 4 0x64b996b8a3b893b8)) = box11663_14_gram147_run0 := by decide +kernel

private theorem box11663_14_gram147_run : box11663_14_gram143_right.bind (run row11663Orientation.signs 4 0x64b996b8a3b893b8) = box11663_14_gram147_run0 :=
  box11663_14_gram147_run0_eq

private def box11663_14_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram147_run0 0 0 0 11 (158252564720561) false).map Grid.toRows)
private def box11663_14_gram147_left : Option (Grid 12) := box11663_14_gram147_leftRows.map Grid.ofRows
private theorem box11663_14_gram147_left_eq : splitChild? row11663Orientation.signs box11663_14_gram147_run0 0 0 0 11 (158252564720561) false = box11663_14_gram147_left := by decide +kernel

private def box11663_14_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram147_run0 0 0 0 11 (158252564720561) true).map Grid.toRows)
private def box11663_14_gram147_right : Option (Grid 12) := box11663_14_gram147_rightRows.map Grid.ofRows
private theorem box11663_14_gram147_right_eq : splitChild? row11663Orientation.signs box11663_14_gram147_run0 0 0 0 11 (158252564720561) true = box11663_14_gram147_right := by decide +kernel

private def box11663_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram147_left.bind (run row11663Orientation.signs 22 0x439191b8813080b6913232b0b260213060b892b680b6603232b0b26060b880b660b881b360b3603232b0b130))).map Grid.toRows)
private def box11663_14_gram148_run0 : Option (Grid 12) := box11663_14_gram148_run0Rows.map Grid.ofRows
private theorem box11663_14_gram148_run0_eq : (box11663_14_gram147_left.bind (run row11663Orientation.signs 22 0x439191b8813080b6913232b0b260213060b892b680b6603232b0b26060b880b660b881b360b3603232b0b130)) = box11663_14_gram148_run0 := by decide +kernel

private theorem box11663_14_gram148_run : box11663_14_gram147_left.bind (run row11663Orientation.signs 22 0x439191b8813080b6913232b0b260213060b892b680b6603232b0b26060b880b660b881b360b3603232b0b130) = box11663_14_gram148_run0 :=
  box11663_14_gram148_run0_eq

private def box11663_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram148_run0 0 0 3 11 (107769450782870) false).map Grid.toRows)
private def box11663_14_gram148_left : Option (Grid 12) := box11663_14_gram148_leftRows.map Grid.ofRows
private theorem box11663_14_gram148_left_eq : splitChild? row11663Orientation.signs box11663_14_gram148_run0 0 0 3 11 (107769450782870) false = box11663_14_gram148_left := by decide +kernel

private def box11663_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram148_run0 0 0 3 11 (107769450782870) true).map Grid.toRows)
private def box11663_14_gram148_right : Option (Grid 12) := box11663_14_gram148_rightRows.map Grid.ofRows
private theorem box11663_14_gram148_right_eq : splitChild? row11663Orientation.signs box11663_14_gram148_run0 0 0 3 11 (107769450782870) true = box11663_14_gram148_right := by decide +kernel

private def box11663_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram148_left.bind (run row11663Orientation.signs 32 0x84b9b49892b6b28642a5a2544293a483a273436184318231932132b0b430213084b9b498619892b6b28642a572b3a4832183a2739243814364328132843182314031432132b0b430213084b9b28642a5a4838132436182314031432132b0b43084b96198b28642a5a483218381436432436182314031b43084b9b498619842a5a4838143643243614031b430421084b9b4986432436140314321b430421084b9643240314321b4304210649342934031432142104293843140314321421061984293a2738132613282314031932143212130619892b642a572b3a2832183439182b032b0b280723091b882b681b370b382b0b230b130))).map Grid.toRows)
private def box11663_14_gram149_run0 : Option (Grid 12) := box11663_14_gram149_run0Rows.map Grid.ofRows
private theorem box11663_14_gram149_run0_eq : (box11663_14_gram148_left.bind (run row11663Orientation.signs 32 0x84b9b49892b6b28642a5a2544293a483a273436184318231932132b0b430213084b9b498619892b6b28642a572b3a4832183a2739243814364328132843182314031432132b0b430213084b9b28642a5a4838132436182314031432132b0b43084b96198b28642a5a483218381436432436182314031b43084b9b498619842a5a4838143643243614031b430421084b9b4986432436140314321b430421084b9643240314321b4304210649342934031432142104293843140314321421061984293a2738132613282314031932143212130619892b642a572b3a2832183439182b032b0b280723091b882b681b370b382b0b230b130)) = box11663_14_gram149_run0 := by decide +kernel

private def box11663_14_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram149_run0.bind (run row11663Orientation.signs 32 0x84b9b49892b6b28642a5a2544293a483a273436184318231932132b0b430213084b9b498619892b6b28642a572b3a4832183a2739243814364328132843182314031432132b0b430213084b9b28642a5a4838132436182314031432132b0b43084b96198b28642a5a483218381436432436182314031b43084b9b498619842a5a4838143643243614031b430421084b9b4986432436140314321b430421084b9643240314321b4304210649342934031432142104293))).map Grid.toRows)
private def box11663_14_gram149_run32 : Option (Grid 12) := box11663_14_gram149_run32Rows.map Grid.ofRows
private theorem box11663_14_gram149_run32_eq : (box11663_14_gram149_run0.bind (run row11663Orientation.signs 32 0x84b9b49892b6b28642a5a2544293a483a273436184318231932132b0b430213084b9b498619892b6b28642a572b3a4832183a2739243814364328132843182314031432132b0b430213084b9b28642a5a4838132436182314031432132b0b43084b96198b28642a5a483218381436432436182314031b43084b9b498619842a5a4838143643243614031b430421084b9b4986432436140314321b430421084b9643240314321b4304210649342934031432142104293)) = box11663_14_gram149_run32 := by decide +kernel

private def box11663_14_gram149_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram149_run32.bind (run row11663Orientation.signs 32 0x84b9b49892b6b28642a5a2544293a483a273436184318231932132b0b430213084b9b498619892b6b28642a572b3a4832183a2739243814364328132843182314031432132b0b430213084b9b28642a5a4838132436182314031432132b0b43084b96198b28642a5a483218381436432436182314031))).map Grid.toRows)
private def box11663_14_gram149_run64 : Option (Grid 12) := box11663_14_gram149_run64Rows.map Grid.ofRows
private theorem box11663_14_gram149_run64_eq : (box11663_14_gram149_run32.bind (run row11663Orientation.signs 32 0x84b9b49892b6b28642a5a2544293a483a273436184318231932132b0b430213084b9b498619892b6b28642a572b3a4832183a2739243814364328132843182314031432132b0b430213084b9b28642a5a4838132436182314031432132b0b43084b96198b28642a5a483218381436432436182314031)) = box11663_14_gram149_run64 := by decide +kernel

private def box11663_14_gram149_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram149_run64.bind (run row11663Orientation.signs 27 0x84b9b49892b6b28642a5a2544293a483a273436184318231932132b0b430213084b9b498619892b6b28642a572b3a4832183a2739243))).map Grid.toRows)
private def box11663_14_gram149_run96 : Option (Grid 12) := box11663_14_gram149_run96Rows.map Grid.ofRows
private theorem box11663_14_gram149_run96_eq : (box11663_14_gram149_run64.bind (run row11663Orientation.signs 27 0x84b9b49892b6b28642a5a2544293a483a273436184318231932132b0b430213084b9b498619892b6b28642a572b3a4832183a2739243)) = box11663_14_gram149_run96 := by decide +kernel

private theorem box11663_14_gram149_run : box11663_14_gram148_left.bind (run row11663Orientation.signs 123 0x84b9b49892b6b28642a5a2544293a483a273436184318231932132b0b430213084b9b498619892b6b28642a572b3a4832183a2739243814364328132843182314031432132b0b430213084b9b28642a5a4838132436182314031432132b0b43084b96198b28642a5a483218381436432436182314031b43084b9b498619842a5a4838143643243614031b430421084b9b4986432436140314321b430421084b9643240314321b4304210649342934031432142104293843140314321421061984293a2738132613282314031932143212130619892b642a572b3a2832183439182b032b0b280723091b882b681b370b382b0b230b130) = box11663_14_gram149_run96 :=
  run_from_eq row11663Orientation.signs 32 91 0x84b9b49892b6b28642a5a2544293a483a273436184318231932132b0b430213084b9b498619892b6b28642a572b3a4832183a2739243814364328132843182314031432132b0b430213084b9b28642a5a4838132436182314031432132b0b43084b96198b28642a5a483218381436432436182314031b43084b9b498619842a5a4838143643243614031b430421084b9b4986432436140314321b430421084b9643240314321b4304210649342934031432142104293843140314321421061984293a2738132613282314031932143212130619892b642a572b3a2832183439182b032b0b280723091b882b681b370b382b0b230b130 box11663_14_gram149_run0_eq (run_from_eq row11663Orientation.signs 32 59 0x84b9b49892b6b28642a5a2544293a483a273436184318231932132b0b430213084b9b498619892b6b28642a572b3a4832183a2739243814364328132843182314031432132b0b430213084b9b28642a5a4838132436182314031432132b0b43084b96198b28642a5a483218381436432436182314031b43084b9b498619842a5a4838143643243614031b430421084b9b4986432436140314321b430421084b9643240314321b4304210649342934031432142104293 box11663_14_gram149_run32_eq (run_from_eq row11663Orientation.signs 32 27 0x84b9b49892b6b28642a5a2544293a483a273436184318231932132b0b430213084b9b498619892b6b28642a572b3a4832183a2739243814364328132843182314031432132b0b430213084b9b28642a5a4838132436182314031432132b0b43084b96198b28642a5a483218381436432436182314031 box11663_14_gram149_run64_eq (box11663_14_gram149_run96_eq)))

private def box11663_14_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram149_run96 0 0 8 11 (-82842013571265) false).map Grid.toRows)
private def box11663_14_gram149_left : Option (Grid 12) := box11663_14_gram149_leftRows.map Grid.ofRows
private theorem box11663_14_gram149_left_eq : splitChild? row11663Orientation.signs box11663_14_gram149_run96 0 0 8 11 (-82842013571265) false = box11663_14_gram149_left := by decide +kernel

private def box11663_14_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram149_run96 0 0 8 11 (-82842013571265) true).map Grid.toRows)
private def box11663_14_gram149_right : Option (Grid 12) := box11663_14_gram149_rightRows.map Grid.ofRows
private theorem box11663_14_gram149_right_eq : splitChild? row11663Orientation.signs box11663_14_gram149_run96 0 0 8 11 (-82842013571265) true = box11663_14_gram149_right := by decide +kernel

private def box11663_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram149_left.bind (run row11663Orientation.signs 12 0x42a5a2544293a483a2838243439293429321432132b02130))).map Grid.toRows)
private def box11663_14_gram150_run0 : Option (Grid 12) := box11663_14_gram150_run0Rows.map Grid.ofRows
private theorem box11663_14_gram150_run0_eq : (box11663_14_gram149_left.bind (run row11663Orientation.signs 12 0x42a5a2544293a483a2838243439293429321432132b02130)) = box11663_14_gram150_run0 := by decide +kernel

private theorem box11663_14_gram150_run : box11663_14_gram149_left.bind (run row11663Orientation.signs 12 0x42a5a2544293a483a2838243439293429321432132b02130) = box11663_14_gram150_run0 :=
  box11663_14_gram150_run0_eq

def box11663_14_gram150 : Tree 12 := .close 12 0x42a5a2544293a483a2838243439293429321432132b02130
private theorem box11663_14_gram150_checked : box11663_14_gram150.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram149_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram150_run (by decide +kernel)

private def box11663_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram149_right.bind (run row11663Orientation.signs 10 0x42a54293a483a283824343929342932132b0b280))).map Grid.toRows)
private def box11663_14_gram151_run0 : Option (Grid 12) := box11663_14_gram151_run0Rows.map Grid.ofRows
private theorem box11663_14_gram151_run0_eq : (box11663_14_gram149_right.bind (run row11663Orientation.signs 10 0x42a54293a483a283824343929342932132b0b280)) = box11663_14_gram151_run0 := by decide +kernel

private theorem box11663_14_gram151_run : box11663_14_gram149_right.bind (run row11663Orientation.signs 10 0x42a54293a483a283824343929342932132b0b280) = box11663_14_gram151_run0 :=
  box11663_14_gram151_run0_eq

def box11663_14_gram151 : Tree 12 := .close 10 0x42a54293a483a283824343929342932132b0b280
private theorem box11663_14_gram151_checked : box11663_14_gram151.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram149_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram151_run (by decide +kernel)

def box11663_14_gram149 : Tree 12 := .split 123 0x84b9b49892b6b28642a5a2544293a483a273436184318231932132b0b430213084b9b498619892b6b28642a572b3a4832183a2739243814364328132843182314031432132b0b430213084b9b28642a5a4838132436182314031432132b0b43084b96198b28642a5a483218381436432436182314031b43084b9b498619842a5a4838143643243614031b430421084b9b4986432436140314321b430421084b9643240314321b4304210649342934031432142104293843140314321421061984293a2738132613282314031932143212130619892b642a572b3a2832183439182b032b0b280723091b882b681b370b382b0b230b130 8 11 (-82842013571265) box11663_14_gram150 box11663_14_gram151
private theorem box11663_14_gram149_checked : box11663_14_gram149.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram148_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram149_run box11663_14_gram149_left_eq box11663_14_gram149_right_eq box11663_14_gram150_checked box11663_14_gram151_checked

private def box11663_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram148_right.bind (run row11663Orientation.signs 32 0x6432432164b942a5a254a483a273b4634361b430213084b964b9b4634263216364324361403132b0b43064b942a572b3a483a273b463b263426364324361403132b0b430421084b964b9643243614031b4304210b463b263406364326132603243614031432132b02130421072b364934293b2632163643261324031432132b0213042104293b26321634031432132b02130421092b64293b26372632163403132b0b26392634361843161702130a3b893b861b86198a3b763b776b381b370b332b0b130))).map Grid.toRows)
private def box11663_14_gram152_run0 : Option (Grid 12) := box11663_14_gram152_run0Rows.map Grid.ofRows
private theorem box11663_14_gram152_run0_eq : (box11663_14_gram148_right.bind (run row11663Orientation.signs 32 0x6432432164b942a5a254a483a273b4634361b430213084b964b9b4634263216364324361403132b0b43064b942a572b3a483a273b463b263426364324361403132b0b430421084b964b9643243614031b4304210b463b263406364326132603243614031432132b02130421072b364934293b2632163643261324031432132b0213042104293b26321634031432132b02130421092b64293b26372632163403132b0b26392634361843161702130a3b893b861b86198a3b763b776b381b370b332b0b130)) = box11663_14_gram152_run0 := by decide +kernel

private def box11663_14_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram152_run0.bind (run row11663Orientation.signs 32 0x6432432164b942a5a254a483a273b4634361b430213084b964b9b4634263216364324361403132b0b43064b942a572b3a483a273b463b263426364324361403132b0b430421084b964b9643243614031b4304210b463b263406364326132603243614031432132b02130421072b364934293b2632163643261324031432132b021304210))).map Grid.toRows)
private def box11663_14_gram152_run32 : Option (Grid 12) := box11663_14_gram152_run32Rows.map Grid.ofRows
private theorem box11663_14_gram152_run32_eq : (box11663_14_gram152_run0.bind (run row11663Orientation.signs 32 0x6432432164b942a5a254a483a273b4634361b430213084b964b9b4634263216364324361403132b0b43064b942a572b3a483a273b463b263426364324361403132b0b430421084b964b9643243614031b4304210b463b263406364326132603243614031432132b02130421072b364934293b2632163643261324031432132b021304210)) = box11663_14_gram152_run32 := by decide +kernel

private def box11663_14_gram152_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram152_run32.bind (run row11663Orientation.signs 32 0x6432432164b942a5a254a483a273b4634361b430213084b964b9b4634263216364324361403132b0b43064b942a572b3a483a273b463b263426364324361403132b0b430))).map Grid.toRows)
private def box11663_14_gram152_run64 : Option (Grid 12) := box11663_14_gram152_run64Rows.map Grid.ofRows
private theorem box11663_14_gram152_run64_eq : (box11663_14_gram152_run32.bind (run row11663Orientation.signs 32 0x6432432164b942a5a254a483a273b4634361b430213084b964b9b4634263216364324361403132b0b43064b942a572b3a483a273b463b263426364324361403132b0b430)) = box11663_14_gram152_run64 := by decide +kernel

private def box11663_14_gram152_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram152_run64.bind (run row11663Orientation.signs 2 0x64324321))).map Grid.toRows)
private def box11663_14_gram152_run96 : Option (Grid 12) := box11663_14_gram152_run96Rows.map Grid.ofRows
private theorem box11663_14_gram152_run96_eq : (box11663_14_gram152_run64.bind (run row11663Orientation.signs 2 0x64324321)) = box11663_14_gram152_run96 := by decide +kernel

private theorem box11663_14_gram152_run : box11663_14_gram148_right.bind (run row11663Orientation.signs 98 0x6432432164b942a5a254a483a273b4634361b430213084b964b9b4634263216364324361403132b0b43064b942a572b3a483a273b463b263426364324361403132b0b430421084b964b9643243614031b4304210b463b263406364326132603243614031432132b02130421072b364934293b2632163643261324031432132b0213042104293b26321634031432132b02130421092b64293b26372632163403132b0b26392634361843161702130a3b893b861b86198a3b763b776b381b370b332b0b130) = box11663_14_gram152_run96 :=
  run_from_eq row11663Orientation.signs 32 66 0x6432432164b942a5a254a483a273b4634361b430213084b964b9b4634263216364324361403132b0b43064b942a572b3a483a273b463b263426364324361403132b0b430421084b964b9643243614031b4304210b463b263406364326132603243614031432132b02130421072b364934293b2632163643261324031432132b0213042104293b26321634031432132b02130421092b64293b26372632163403132b0b26392634361843161702130a3b893b861b86198a3b763b776b381b370b332b0b130 box11663_14_gram152_run0_eq (run_from_eq row11663Orientation.signs 32 34 0x6432432164b942a5a254a483a273b4634361b430213084b964b9b4634263216364324361403132b0b43064b942a572b3a483a273b463b263426364324361403132b0b430421084b964b9643243614031b4304210b463b263406364326132603243614031432132b02130421072b364934293b2632163643261324031432132b021304210 box11663_14_gram152_run32_eq (run_from_eq row11663Orientation.signs 32 2 0x6432432164b942a5a254a483a273b4634361b430213084b964b9b4634263216364324361403132b0b43064b942a572b3a483a273b463b263426364324361403132b0b430 box11663_14_gram152_run64_eq (box11663_14_gram152_run96_eq)))

def box11663_14_gram152 : Tree 12 := .close 98 0x6432432164b942a5a254a483a273b4634361b430213084b964b9b4634263216364324361403132b0b43064b942a572b3a483a273b463b263426364324361403132b0b430421084b964b9643243614031b4304210b463b263406364326132603243614031432132b02130421072b364934293b2632163643261324031432132b0213042104293b26321634031432132b02130421092b64293b26372632163403132b0b26392634361843161702130a3b893b861b86198a3b763b776b381b370b332b0b130
private theorem box11663_14_gram152_checked : box11663_14_gram152.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram148_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram152_run (by decide +kernel)

def box11663_14_gram148 : Tree 12 := .split 22 0x439191b8813080b6913232b0b260213060b892b680b6603232b0b26060b880b660b881b360b3603232b0b130 3 11 (107769450782870) box11663_14_gram149 box11663_14_gram152
private theorem box11663_14_gram148_checked : box11663_14_gram148.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram147_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram148_run box11663_14_gram148_left_eq box11663_14_gram148_right_eq box11663_14_gram149_checked box11663_14_gram152_checked

private def box11663_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram147_right.bind (run row11663Orientation.signs 32 0x2194915442934253938295325132823193215321432121304210321053baa38792b6b28642932183b58293828732ba7182314031b521932153214321213042103210a1b892b6b286519472b34293a1832183913281327132823140319321432121303210a38792b642a572b3a28321838732439182b072b032b0b2802130321091b882b62183b2639132813282b032b0213092b682b672b681b3b26332b0b230b130))).map Grid.toRows)
private def box11663_14_gram153_run0 : Option (Grid 12) := box11663_14_gram153_run0Rows.map Grid.ofRows
private theorem box11663_14_gram153_run0_eq : (box11663_14_gram147_right.bind (run row11663Orientation.signs 32 0x2194915442934253938295325132823193215321432121304210321053baa38792b6b28642932183b58293828732ba7182314031b521932153214321213042103210a1b892b6b286519472b34293a1832183913281327132823140319321432121303210a38792b642a572b3a28321838732439182b072b032b0b2802130321091b882b62183b2639132813282b032b0213092b682b672b681b3b26332b0b230b130)) = box11663_14_gram153_run0 := by decide +kernel

private def box11663_14_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram153_run0.bind (run row11663Orientation.signs 32 0x2194915442934253938295325132823193215321432121304210321053baa38792b6b28642932183b58293828732ba7182314031b521932153214321213042103210a1b892b6b286519472b34293a183218391328132713282314031932143212130))).map Grid.toRows)
private def box11663_14_gram153_run32 : Option (Grid 12) := box11663_14_gram153_run32Rows.map Grid.ofRows
private theorem box11663_14_gram153_run32_eq : (box11663_14_gram153_run0.bind (run row11663Orientation.signs 32 0x2194915442934253938295325132823193215321432121304210321053baa38792b6b28642932183b58293828732ba7182314031b521932153214321213042103210a1b892b6b286519472b34293a183218391328132713282314031932143212130)) = box11663_14_gram153_run32 := by decide +kernel

private def box11663_14_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram153_run32.bind (run row11663Orientation.signs 17 0x2194915442934253938295325132823193215321432121304210321053baa38792b6))).map Grid.toRows)
private def box11663_14_gram153_run64 : Option (Grid 12) := box11663_14_gram153_run64Rows.map Grid.ofRows
private theorem box11663_14_gram153_run64_eq : (box11663_14_gram153_run32.bind (run row11663Orientation.signs 17 0x2194915442934253938295325132823193215321432121304210321053baa38792b6)) = box11663_14_gram153_run64 := by decide +kernel

private theorem box11663_14_gram153_run : box11663_14_gram147_right.bind (run row11663Orientation.signs 81 0x2194915442934253938295325132823193215321432121304210321053baa38792b6b28642932183b58293828732ba7182314031b521932153214321213042103210a1b892b6b286519472b34293a1832183913281327132823140319321432121303210a38792b642a572b3a28321838732439182b072b032b0b2802130321091b882b62183b2639132813282b032b0213092b682b672b681b3b26332b0b230b130) = box11663_14_gram153_run64 :=
  run_from_eq row11663Orientation.signs 32 49 0x2194915442934253938295325132823193215321432121304210321053baa38792b6b28642932183b58293828732ba7182314031b521932153214321213042103210a1b892b6b286519472b34293a1832183913281327132823140319321432121303210a38792b642a572b3a28321838732439182b072b032b0b2802130321091b882b62183b2639132813282b032b0213092b682b672b681b3b26332b0b230b130 box11663_14_gram153_run0_eq (run_from_eq row11663Orientation.signs 32 17 0x2194915442934253938295325132823193215321432121304210321053baa38792b6b28642932183b58293828732ba7182314031b521932153214321213042103210a1b892b6b286519472b34293a183218391328132713282314031932143212130 box11663_14_gram153_run32_eq (box11663_14_gram153_run64_eq))

def box11663_14_gram153 : Tree 12 := .close 81 0x2194915442934253938295325132823193215321432121304210321053baa38792b6b28642932183b58293828732ba7182314031b521932153214321213042103210a1b892b6b286519472b34293a1832183913281327132823140319321432121303210a38792b642a572b3a28321838732439182b072b032b0b2802130321091b882b62183b2639132813282b032b0213092b682b672b681b3b26332b0b230b130
private theorem box11663_14_gram153_checked : box11663_14_gram153.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram147_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram153_run (by decide +kernel)

def box11663_14_gram147 : Tree 12 := .split 4 0x64b996b8a3b893b8 0 11 (158252564720561) box11663_14_gram148 box11663_14_gram153
private theorem box11663_14_gram147_checked : box11663_14_gram147.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram143_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram147_run box11663_14_gram147_left_eq box11663_14_gram147_right_eq box11663_14_gram148_checked box11663_14_gram153_checked

def box11663_14_gram143 : Tree 12 := .split 3 0x63b770b3b130 8 11 (-93654743833776) box11663_14_gram144 box11663_14_gram147
private theorem box11663_14_gram143_checked : box11663_14_gram143.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram137_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram143_run box11663_14_gram143_left_eq box11663_14_gram143_right_eq box11663_14_gram144_checked box11663_14_gram147_checked

def box11663_14_gram137 : Tree 12 := .split 0 0x0 3 11 (96485009565133) box11663_14_gram138 box11663_14_gram143
private theorem box11663_14_gram137_checked : box11663_14_gram137.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram136_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram137_run box11663_14_gram137_left_eq box11663_14_gram137_right_eq box11663_14_gram138_checked box11663_14_gram143_checked

private theorem box11663_14_gram154_run : box11663_14_gram136_right.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram136_right :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram136_right

private def box11663_14_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram136_right 0 0 3 11 (96485009565133) false).map Grid.toRows)
private def box11663_14_gram154_left : Option (Grid 12) := box11663_14_gram154_leftRows.map Grid.ofRows
private theorem box11663_14_gram154_left_eq : splitChild? row11663Orientation.signs box11663_14_gram136_right 0 0 3 11 (96485009565133) false = box11663_14_gram154_left := by decide +kernel

private def box11663_14_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram136_right 0 0 3 11 (96485009565133) true).map Grid.toRows)
private def box11663_14_gram154_right : Option (Grid 12) := box11663_14_gram154_rightRows.map Grid.ofRows
private theorem box11663_14_gram154_right_eq : splitChild? row11663Orientation.signs box11663_14_gram136_right 0 0 3 11 (96485009565133) true = box11663_14_gram154_right := by decide +kernel

private def box11663_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram154_left.bind (run row11663Orientation.signs 8 0x72b6b230213032b0b23070b332b0b230))).map Grid.toRows)
private def box11663_14_gram155_run0 : Option (Grid 12) := box11663_14_gram155_run0Rows.map Grid.ofRows
private theorem box11663_14_gram155_run0_eq : (box11663_14_gram154_left.bind (run row11663Orientation.signs 8 0x72b6b230213032b0b23070b332b0b230)) = box11663_14_gram155_run0 := by decide +kernel

private theorem box11663_14_gram155_run : box11663_14_gram154_left.bind (run row11663Orientation.signs 8 0x72b6b230213032b0b23070b332b0b230) = box11663_14_gram155_run0 :=
  box11663_14_gram155_run0_eq

private def box11663_14_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram155_run0 0 0 8 11 (-93654743833776) false).map Grid.toRows)
private def box11663_14_gram155_left : Option (Grid 12) := box11663_14_gram155_leftRows.map Grid.ofRows
private theorem box11663_14_gram155_left_eq : splitChild? row11663Orientation.signs box11663_14_gram155_run0 0 0 8 11 (-93654743833776) false = box11663_14_gram155_left := by decide +kernel

private def box11663_14_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram155_run0 0 0 8 11 (-93654743833776) true).map Grid.toRows)
private def box11663_14_gram155_right : Option (Grid 12) := box11663_14_gram155_rightRows.map Grid.ofRows
private theorem box11663_14_gram155_right_eq : splitChild? row11663Orientation.signs box11663_14_gram155_run0 0 0 8 11 (-93654743833776) true = box11663_14_gram155_right := by decide +kernel

private def box11663_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram155_left.bind (run row11663Orientation.signs 4 0xa2b8a38782b687b3))).map Grid.toRows)
private def box11663_14_gram156_run0 : Option (Grid 12) := box11663_14_gram156_run0Rows.map Grid.ofRows
private theorem box11663_14_gram156_run0_eq : (box11663_14_gram155_left.bind (run row11663Orientation.signs 4 0xa2b8a38782b687b3)) = box11663_14_gram156_run0 := by decide +kernel

private theorem box11663_14_gram156_run : box11663_14_gram155_left.bind (run row11663Orientation.signs 4 0xa2b8a38782b687b3) = box11663_14_gram156_run0 :=
  box11663_14_gram156_run0_eq

private def box11663_14_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram156_run0 0 0 0 11 (192303802735191) false).map Grid.toRows)
private def box11663_14_gram156_left : Option (Grid 12) := box11663_14_gram156_leftRows.map Grid.ofRows
private theorem box11663_14_gram156_left_eq : splitChild? row11663Orientation.signs box11663_14_gram156_run0 0 0 0 11 (192303802735191) false = box11663_14_gram156_left := by decide +kernel

private def box11663_14_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram156_run0 0 0 0 11 (192303802735191) true).map Grid.toRows)
private def box11663_14_gram156_right : Option (Grid 12) := box11663_14_gram156_rightRows.map Grid.ofRows
private theorem box11663_14_gram156_right_eq : splitChild? row11663Orientation.signs box11663_14_gram156_run0 0 0 0 11 (192303802735191) true = box11663_14_gram156_right := by decide +kernel

private def box11663_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram156_left.bind (run row11663Orientation.signs 9 0x312032a882b621838173b263873272b032b0))).map Grid.toRows)
private def box11663_14_gram157_run0 : Option (Grid 12) := box11663_14_gram157_run0Rows.map Grid.ofRows
private theorem box11663_14_gram157_run0_eq : (box11663_14_gram156_left.bind (run row11663Orientation.signs 9 0x312032a882b621838173b263873272b032b0)) = box11663_14_gram157_run0 := by decide +kernel

private theorem box11663_14_gram157_run : box11663_14_gram156_left.bind (run row11663Orientation.signs 9 0x312032a882b621838173b263873272b032b0) = box11663_14_gram157_run0 :=
  box11663_14_gram157_run0_eq

def box11663_14_gram157 : Tree 12 := .close 9 0x312032a882b621838173b263873272b032b0
private theorem box11663_14_gram157_checked : box11663_14_gram157.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram156_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram157_run (by decide +kernel)

private def box11663_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram156_right.bind (run row11663Orientation.signs 8 0x312032b621838172873272b032b0b230))).map Grid.toRows)
private def box11663_14_gram158_run0 : Option (Grid 12) := box11663_14_gram158_run0Rows.map Grid.ofRows
private theorem box11663_14_gram158_run0_eq : (box11663_14_gram156_right.bind (run row11663Orientation.signs 8 0x312032b621838172873272b032b0b230)) = box11663_14_gram158_run0 := by decide +kernel

private theorem box11663_14_gram158_run : box11663_14_gram156_right.bind (run row11663Orientation.signs 8 0x312032b621838172873272b032b0b230) = box11663_14_gram158_run0 :=
  box11663_14_gram158_run0_eq

def box11663_14_gram158 : Tree 12 := .close 8 0x312032b621838172873272b032b0b230
private theorem box11663_14_gram158_checked : box11663_14_gram158.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram156_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram158_run (by decide +kernel)

def box11663_14_gram156 : Tree 12 := .split 4 0xa2b8a38782b687b3 0 11 (192303802735191) box11663_14_gram157 box11663_14_gram158
private theorem box11663_14_gram156_checked : box11663_14_gram156.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram155_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram156_run box11663_14_gram156_left_eq box11663_14_gram156_right_eq box11663_14_gram157_checked box11663_14_gram158_checked

private theorem box11663_14_gram159_run : box11663_14_gram155_right.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram155_right :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram155_right

private def box11663_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram155_right 0 0 0 11 (192303802735191) false).map Grid.toRows)
private def box11663_14_gram159_left : Option (Grid 12) := box11663_14_gram159_leftRows.map Grid.ofRows
private theorem box11663_14_gram159_left_eq : splitChild? row11663Orientation.signs box11663_14_gram155_right 0 0 0 11 (192303802735191) false = box11663_14_gram159_left := by decide +kernel

private def box11663_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram155_right 0 0 0 11 (192303802735191) true).map Grid.toRows)
private def box11663_14_gram159_right : Option (Grid 12) := box11663_14_gram159_rightRows.map Grid.ofRows
private theorem box11663_14_gram159_right_eq : splitChild? row11663Orientation.signs box11663_14_gram155_right 0 0 0 11 (192303802735191) true = box11663_14_gram159_right := by decide +kernel

private def box11663_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram159_left.bind (run row11663Orientation.signs 8 0xb28382b032b0b280b23082b6b26332b0))).map Grid.toRows)
private def box11663_14_gram160_run0 : Option (Grid 12) := box11663_14_gram160_run0Rows.map Grid.ofRows
private theorem box11663_14_gram160_run0_eq : (box11663_14_gram159_left.bind (run row11663Orientation.signs 8 0xb28382b032b0b280b23082b6b26332b0)) = box11663_14_gram160_run0 := by decide +kernel

private theorem box11663_14_gram160_run : box11663_14_gram159_left.bind (run row11663Orientation.signs 8 0xb28382b032b0b280b23082b6b26332b0) = box11663_14_gram160_run0 :=
  box11663_14_gram160_run0_eq

def box11663_14_gram160 : Tree 12 := .close 8 0xb28382b032b0b280b23082b6b26332b0
private theorem box11663_14_gram160_checked : box11663_14_gram160.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram159_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram160_run (by decide +kernel)

private def box11663_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram159_right.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130))).map Grid.toRows)
private def box11663_14_gram161_run0 : Option (Grid 12) := box11663_14_gram161_run0Rows.map Grid.ofRows
private theorem box11663_14_gram161_run0_eq : (box11663_14_gram159_right.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130)) = box11663_14_gram161_run0 := by decide +kernel

private theorem box11663_14_gram161_run : box11663_14_gram159_right.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130) = box11663_14_gram161_run0 :=
  box11663_14_gram161_run0_eq

def box11663_14_gram161 : Tree 12 := .close 7 0x312032b621b3b26332b0b230b130
private theorem box11663_14_gram161_checked : box11663_14_gram161.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram159_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram161_run (by decide +kernel)

def box11663_14_gram159 : Tree 12 := .split 0 0x0 0 11 (192303802735191) box11663_14_gram160 box11663_14_gram161
private theorem box11663_14_gram159_checked : box11663_14_gram159.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram155_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram159_run box11663_14_gram159_left_eq box11663_14_gram159_right_eq box11663_14_gram160_checked box11663_14_gram161_checked

def box11663_14_gram155 : Tree 12 := .split 8 0x72b6b230213032b0b23070b332b0b230 8 11 (-93654743833776) box11663_14_gram156 box11663_14_gram159
private theorem box11663_14_gram155_checked : box11663_14_gram155.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram154_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram155_run box11663_14_gram155_left_eq box11663_14_gram155_right_eq box11663_14_gram156_checked box11663_14_gram159_checked

private def box11663_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram154_right.bind (run row11663Orientation.signs 8 0x2130b23032b0b23063b770b332b0b130))).map Grid.toRows)
private def box11663_14_gram162_run0 : Option (Grid 12) := box11663_14_gram162_run0Rows.map Grid.ofRows
private theorem box11663_14_gram162_run0_eq : (box11663_14_gram154_right.bind (run row11663Orientation.signs 8 0x2130b23032b0b23063b770b332b0b130)) = box11663_14_gram162_run0 := by decide +kernel

private theorem box11663_14_gram162_run : box11663_14_gram154_right.bind (run row11663Orientation.signs 8 0x2130b23032b0b23063b770b332b0b130) = box11663_14_gram162_run0 :=
  box11663_14_gram162_run0_eq

private def box11663_14_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram162_run0 0 0 8 11 (-93654743833776) false).map Grid.toRows)
private def box11663_14_gram162_left : Option (Grid 12) := box11663_14_gram162_leftRows.map Grid.ofRows
private theorem box11663_14_gram162_left_eq : splitChild? row11663Orientation.signs box11663_14_gram162_run0 0 0 8 11 (-93654743833776) false = box11663_14_gram162_left := by decide +kernel

private def box11663_14_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram162_run0 0 0 8 11 (-93654743833776) true).map Grid.toRows)
private def box11663_14_gram162_right : Option (Grid 12) := box11663_14_gram162_rightRows.map Grid.ofRows
private theorem box11663_14_gram162_right_eq : splitChild? row11663Orientation.signs box11663_14_gram162_run0 0 0 8 11 (-93654743833776) true = box11663_14_gram162_right := by decide +kernel

private def box11663_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram162_left.bind (run row11663Orientation.signs 9 0x823121303210218321303210218382b681b3))).map Grid.toRows)
private def box11663_14_gram163_run0 : Option (Grid 12) := box11663_14_gram163_run0Rows.map Grid.ofRows
private theorem box11663_14_gram163_run0_eq : (box11663_14_gram162_left.bind (run row11663Orientation.signs 9 0x823121303210218321303210218382b681b3)) = box11663_14_gram163_run0 := by decide +kernel

private theorem box11663_14_gram163_run : box11663_14_gram162_left.bind (run row11663Orientation.signs 9 0x823121303210218321303210218382b681b3) = box11663_14_gram163_run0 :=
  box11663_14_gram163_run0_eq

def box11663_14_gram163 : Tree 12 := .close 9 0x823121303210218321303210218382b681b3
private theorem box11663_14_gram163_checked : box11663_14_gram163.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram162_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram163_run (by decide +kernel)

private theorem box11663_14_gram164_run : box11663_14_gram162_right.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram162_right :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram162_right

private def box11663_14_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram162_right 0 0 0 11 (192303802735191) false).map Grid.toRows)
private def box11663_14_gram164_left : Option (Grid 12) := box11663_14_gram164_leftRows.map Grid.ofRows
private theorem box11663_14_gram164_left_eq : splitChild? row11663Orientation.signs box11663_14_gram162_right 0 0 0 11 (192303802735191) false = box11663_14_gram164_left := by decide +kernel

private def box11663_14_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram162_right 0 0 0 11 (192303802735191) true).map Grid.toRows)
private def box11663_14_gram164_right : Option (Grid 12) := box11663_14_gram164_rightRows.map Grid.ofRows
private theorem box11663_14_gram164_right_eq : splitChild? row11663Orientation.signs box11663_14_gram162_right 0 0 0 11 (192303802735191) true = box11663_14_gram164_right := by decide +kernel

private def box11663_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram164_left.bind (run row11663Orientation.signs 19 0xb82182b0b280b230b1302130b320321082b62183813232b0b280b23082b681b3b26332b0b130))).map Grid.toRows)
private def box11663_14_gram165_run0 : Option (Grid 12) := box11663_14_gram165_run0Rows.map Grid.ofRows
private theorem box11663_14_gram165_run0_eq : (box11663_14_gram164_left.bind (run row11663Orientation.signs 19 0xb82182b0b280b230b1302130b320321082b62183813232b0b280b23082b681b3b26332b0b130)) = box11663_14_gram165_run0 := by decide +kernel

private theorem box11663_14_gram165_run : box11663_14_gram164_left.bind (run row11663Orientation.signs 19 0xb82182b0b280b230b1302130b320321082b62183813232b0b280b23082b681b3b26332b0b130) = box11663_14_gram165_run0 :=
  box11663_14_gram165_run0_eq

def box11663_14_gram165 : Tree 12 := .close 19 0xb82182b0b280b230b1302130b320321082b62183813232b0b280b23082b681b3b26332b0b130
private theorem box11663_14_gram165_checked : box11663_14_gram165.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram164_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram165_run (by decide +kernel)

private def box11663_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram164_right.bind (run row11663Orientation.signs 24 0x8321823021303210218782b672b672b38732813272b132b0b280b230213021b882b672b681b3b26372b032b0b230b130))).map Grid.toRows)
private def box11663_14_gram166_run0 : Option (Grid 12) := box11663_14_gram166_run0Rows.map Grid.ofRows
private theorem box11663_14_gram166_run0_eq : (box11663_14_gram164_right.bind (run row11663Orientation.signs 24 0x8321823021303210218782b672b672b38732813272b132b0b280b230213021b882b672b681b3b26372b032b0b230b130)) = box11663_14_gram166_run0 := by decide +kernel

private theorem box11663_14_gram166_run : box11663_14_gram164_right.bind (run row11663Orientation.signs 24 0x8321823021303210218782b672b672b38732813272b132b0b280b230213021b882b672b681b3b26372b032b0b230b130) = box11663_14_gram166_run0 :=
  box11663_14_gram166_run0_eq

def box11663_14_gram166 : Tree 12 := .close 24 0x8321823021303210218782b672b672b38732813272b132b0b280b230213021b882b672b681b3b26372b032b0b230b130
private theorem box11663_14_gram166_checked : box11663_14_gram166.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram164_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram166_run (by decide +kernel)

def box11663_14_gram164 : Tree 12 := .split 0 0x0 0 11 (192303802735191) box11663_14_gram165 box11663_14_gram166
private theorem box11663_14_gram164_checked : box11663_14_gram164.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram162_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram164_run box11663_14_gram164_left_eq box11663_14_gram164_right_eq box11663_14_gram165_checked box11663_14_gram166_checked

def box11663_14_gram162 : Tree 12 := .split 8 0x2130b23032b0b23063b770b332b0b130 8 11 (-93654743833776) box11663_14_gram163 box11663_14_gram164
private theorem box11663_14_gram162_checked : box11663_14_gram162.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram154_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram162_run box11663_14_gram162_left_eq box11663_14_gram162_right_eq box11663_14_gram163_checked box11663_14_gram164_checked

def box11663_14_gram154 : Tree 12 := .split 0 0x0 3 11 (96485009565133) box11663_14_gram155 box11663_14_gram162
private theorem box11663_14_gram154_checked : box11663_14_gram154.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram136_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram154_run box11663_14_gram154_left_eq box11663_14_gram154_right_eq box11663_14_gram155_checked box11663_14_gram162_checked

def box11663_14_gram136 : Tree 12 := .split 0 0x0 0 11 (175278183727876) box11663_14_gram137 box11663_14_gram154
private theorem box11663_14_gram136_checked : box11663_14_gram136.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram135_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram136_run box11663_14_gram136_left_eq box11663_14_gram136_right_eq box11663_14_gram137_checked box11663_14_gram154_checked

private def box11663_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram135_right.bind (run row11663Orientation.signs 3 0x96b8b89696b8))).map Grid.toRows)
private def box11663_14_gram167_run0 : Option (Grid 12) := box11663_14_gram167_run0Rows.map Grid.ofRows
private theorem box11663_14_gram167_run0_eq : (box11663_14_gram135_right.bind (run row11663Orientation.signs 3 0x96b8b89696b8)) = box11663_14_gram167_run0 := by decide +kernel

private theorem box11663_14_gram167_run : box11663_14_gram135_right.bind (run row11663Orientation.signs 3 0x96b8b89696b8) = box11663_14_gram167_run0 :=
  box11663_14_gram167_run0_eq

def box11663_14_gram167 : Tree 12 := .close 3 0x96b8b89696b8
private theorem box11663_14_gram167_checked : box11663_14_gram167.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram135_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram167_run (by decide +kernel)

def box11663_14_gram135 : Tree 12 := .split 0 0x0 8 11 (-72029283308754) box11663_14_gram136 box11663_14_gram167
private theorem box11663_14_gram135_checked : box11663_14_gram135.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram127_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram135_run box11663_14_gram135_left_eq box11663_14_gram135_right_eq box11663_14_gram136_checked box11663_14_gram167_checked

def box11663_14_gram127 : Tree 12 := .split 1 0xb230 3 11 (73916127129659) box11663_14_gram128 box11663_14_gram135
theorem box11663_14_gram127_checked : box11663_14_gram127.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram127_run box11663_14_gram127_left_eq box11663_14_gram127_right_eq box11663_14_gram128_checked box11663_14_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
