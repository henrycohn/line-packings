module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

/-! # Gram checks for row 19941 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_10_gram126_run : box19941_10_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram2_right

private def box19941_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram2_right 0 0 4 11 (159110724029403) false).map Grid.toRows)
private def box19941_10_gram126_left : Option (Grid 12) := box19941_10_gram126_leftRows.map Grid.ofRows
private theorem box19941_10_gram126_left_eq : splitChild? row19941Orientation.signs box19941_10_gram2_right 0 0 4 11 (159110724029403) false = box19941_10_gram126_left := by decide +kernel

private def box19941_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram2_right 0 0 4 11 (159110724029403) true).map Grid.toRows)
private def box19941_10_gram126_right : Option (Grid 12) := box19941_10_gram126_rightRows.map Grid.ofRows
private theorem box19941_10_gram126_right_eq : splitChild? row19941Orientation.signs box19941_10_gram2_right 0 0 4 11 (159110724029403) true = box19941_10_gram126_right := by decide +kernel

private theorem box19941_10_gram127_run : box19941_10_gram126_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram126_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram126_left

private def box19941_10_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram126_left 0 0 1 11 (65692610834925) false).map Grid.toRows)
private def box19941_10_gram127_left : Option (Grid 12) := box19941_10_gram127_leftRows.map Grid.ofRows
private theorem box19941_10_gram127_left_eq : splitChild? row19941Orientation.signs box19941_10_gram126_left 0 0 1 11 (65692610834925) false = box19941_10_gram127_left := by decide +kernel

private def box19941_10_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram126_left 0 0 1 11 (65692610834925) true).map Grid.toRows)
private def box19941_10_gram127_right : Option (Grid 12) := box19941_10_gram127_rightRows.map Grid.ofRows
private theorem box19941_10_gram127_right_eq : splitChild? row19941Orientation.signs box19941_10_gram126_left 0 0 1 11 (65692610834925) true = box19941_10_gram127_right := by decide +kernel

private def box19941_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram127_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731))).map Grid.toRows)
private def box19941_10_gram128_run0 : Option (Grid 12) := box19941_10_gram128_run0Rows.map Grid.ofRows
private theorem box19941_10_gram128_run0_eq : (box19941_10_gram127_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731)) = box19941_10_gram128_run0 := by decide +kernel

private theorem box19941_10_gram128_run : box19941_10_gram127_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731) = box19941_10_gram128_run0 :=
  box19941_10_gram128_run0_eq

private def box19941_10_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram128_run0 0 0 3 11 (-159110724029404) false).map Grid.toRows)
private def box19941_10_gram128_left : Option (Grid 12) := box19941_10_gram128_leftRows.map Grid.ofRows
private theorem box19941_10_gram128_left_eq : splitChild? row19941Orientation.signs box19941_10_gram128_run0 0 0 3 11 (-159110724029404) false = box19941_10_gram128_left := by decide +kernel

private def box19941_10_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram128_run0 0 0 3 11 (-159110724029404) true).map Grid.toRows)
private def box19941_10_gram128_right : Option (Grid 12) := box19941_10_gram128_rightRows.map Grid.ofRows
private theorem box19941_10_gram128_right_eq : splitChild? row19941Orientation.signs box19941_10_gram128_run0 0 0 3 11 (-159110724029404) true = box19941_10_gram128_right := by decide +kernel

private def box19941_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram128_left.bind (run row19941Orientation.signs 2 0xb1a7b731))).map Grid.toRows)
private def box19941_10_gram129_run0 : Option (Grid 12) := box19941_10_gram129_run0Rows.map Grid.ofRows
private theorem box19941_10_gram129_run0_eq : (box19941_10_gram128_left.bind (run row19941Orientation.signs 2 0xb1a7b731)) = box19941_10_gram129_run0 := by decide +kernel

private theorem box19941_10_gram129_run : box19941_10_gram128_left.bind (run row19941Orientation.signs 2 0xb1a7b731) = box19941_10_gram129_run0 :=
  box19941_10_gram129_run0_eq

def box19941_10_gram129 : Tree 12 := .close 2 0xb1a7b731
private theorem box19941_10_gram129_checked : box19941_10_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram128_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram129_run (by decide +kernel)

private theorem box19941_10_gram130_run : box19941_10_gram128_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram128_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram128_right

private def box19941_10_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram128_right 0 0 1 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram130_left : Option (Grid 12) := box19941_10_gram130_leftRows.map Grid.ofRows
private theorem box19941_10_gram130_left_eq : splitChild? row19941Orientation.signs box19941_10_gram128_right 0 0 1 11 (42338082536305) false = box19941_10_gram130_left := by decide +kernel

private def box19941_10_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram128_right 0 0 1 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram130_right : Option (Grid 12) := box19941_10_gram130_rightRows.map Grid.ofRows
private theorem box19941_10_gram130_right_eq : splitChild? row19941Orientation.signs box19941_10_gram128_right 0 0 1 11 (42338082536305) true = box19941_10_gram130_right := by decide +kernel

private def box19941_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram130_left.bind (run row19941Orientation.signs 26 0xb4a774b5b7a4b74343b774b5b47575b4b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b47532a5b154b172b1b7a1b731))).map Grid.toRows)
private def box19941_10_gram131_run0 : Option (Grid 12) := box19941_10_gram131_run0Rows.map Grid.ofRows
private theorem box19941_10_gram131_run0_eq : (box19941_10_gram130_left.bind (run row19941Orientation.signs 26 0xb4a774b5b7a4b74343b774b5b47575b4b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b47532a5b154b172b1b7a1b731)) = box19941_10_gram131_run0 := by decide +kernel

private theorem box19941_10_gram131_run : box19941_10_gram130_left.bind (run row19941Orientation.signs 26 0xb4a774b5b7a4b74343b774b5b47575b4b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b47532a5b154b172b1b7a1b731) = box19941_10_gram131_run0 :=
  box19941_10_gram131_run0_eq

def box19941_10_gram131 : Tree 12 := .close 26 0xb4a774b5b7a4b74343b774b5b47575b4b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b47532a5b154b172b1b7a1b731
private theorem box19941_10_gram131_checked : box19941_10_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram130_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram131_run (by decide +kernel)

private def box19941_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram130_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_10_gram132_run0 : Option (Grid 12) := box19941_10_gram132_run0Rows.map Grid.ofRows
private theorem box19941_10_gram132_run0_eq : (box19941_10_gram130_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731)) = box19941_10_gram132_run0 := by decide +kernel

private theorem box19941_10_gram132_run : box19941_10_gram130_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731) = box19941_10_gram132_run0 :=
  box19941_10_gram132_run0_eq

def box19941_10_gram132 : Tree 12 := .close 8 0xb471b74174ba71baa1b4b7a474b1b731
private theorem box19941_10_gram132_checked : box19941_10_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram130_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram132_run (by decide +kernel)

def box19941_10_gram130 : Tree 12 := .split 0 0x0 1 11 (42338082536305) box19941_10_gram131 box19941_10_gram132
private theorem box19941_10_gram130_checked : box19941_10_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram128_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram130_run box19941_10_gram130_left_eq box19941_10_gram130_right_eq box19941_10_gram131_checked box19941_10_gram132_checked

def box19941_10_gram128 : Tree 12 := .split 3 0x74baa1b4b731 3 11 (-159110724029404) box19941_10_gram129 box19941_10_gram130
private theorem box19941_10_gram128_checked : box19941_10_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram127_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram128_run box19941_10_gram128_left_eq box19941_10_gram128_right_eq box19941_10_gram129_checked box19941_10_gram130_checked

private def box19941_10_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram127_right.bind (run row19941Orientation.signs 12 0x71b4b7a4b174b471b74174bab174b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_10_gram133_run0 : Option (Grid 12) := box19941_10_gram133_run0Rows.map Grid.ofRows
private theorem box19941_10_gram133_run0_eq : (box19941_10_gram127_right.bind (run row19941Orientation.signs 12 0x71b4b7a4b174b471b74174bab174b74174ba71baa1b4b731)) = box19941_10_gram133_run0 := by decide +kernel

private theorem box19941_10_gram133_run : box19941_10_gram127_right.bind (run row19941Orientation.signs 12 0x71b4b7a4b174b471b74174bab174b74174ba71baa1b4b731) = box19941_10_gram133_run0 :=
  box19941_10_gram133_run0_eq

def box19941_10_gram133 : Tree 12 := .close 12 0x71b4b7a4b174b471b74174bab174b74174ba71baa1b4b731
private theorem box19941_10_gram133_checked : box19941_10_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram127_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram133_run (by decide +kernel)

def box19941_10_gram127 : Tree 12 := .split 0 0x0 1 11 (65692610834925) box19941_10_gram128 box19941_10_gram133
private theorem box19941_10_gram127_checked : box19941_10_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram126_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram127_run box19941_10_gram127_left_eq box19941_10_gram127_right_eq box19941_10_gram128_checked box19941_10_gram133_checked

private def box19941_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram126_right.bind (run row19941Orientation.signs 2 0xb9a4b1a4))).map Grid.toRows)
private def box19941_10_gram134_run0 : Option (Grid 12) := box19941_10_gram134_run0Rows.map Grid.ofRows
private theorem box19941_10_gram134_run0_eq : (box19941_10_gram126_right.bind (run row19941Orientation.signs 2 0xb9a4b1a4)) = box19941_10_gram134_run0 := by decide +kernel

private theorem box19941_10_gram134_run : box19941_10_gram126_right.bind (run row19941Orientation.signs 2 0xb9a4b1a4) = box19941_10_gram134_run0 :=
  box19941_10_gram134_run0_eq

private def box19941_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram134_run0 0 0 3 11 (-159110724029404) false).map Grid.toRows)
private def box19941_10_gram134_left : Option (Grid 12) := box19941_10_gram134_leftRows.map Grid.ofRows
private theorem box19941_10_gram134_left_eq : splitChild? row19941Orientation.signs box19941_10_gram134_run0 0 0 3 11 (-159110724029404) false = box19941_10_gram134_left := by decide +kernel

private def box19941_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram134_run0 0 0 3 11 (-159110724029404) true).map Grid.toRows)
private def box19941_10_gram134_right : Option (Grid 12) := box19941_10_gram134_rightRows.map Grid.ofRows
private theorem box19941_10_gram134_right_eq : splitChild? row19941Orientation.signs box19941_10_gram134_run0 0 0 3 11 (-159110724029404) true = box19941_10_gram134_right := by decide +kernel

private def box19941_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram134_left.bind (run row19941Orientation.signs 13 0x205454b342734372427172514251754174ba43b993b854b3b731))).map Grid.toRows)
private def box19941_10_gram135_run0 : Option (Grid 12) := box19941_10_gram135_run0Rows.map Grid.ofRows
private theorem box19941_10_gram135_run0_eq : (box19941_10_gram134_left.bind (run row19941Orientation.signs 13 0x205454b342734372427172514251754174ba43b993b854b3b731)) = box19941_10_gram135_run0 := by decide +kernel

private theorem box19941_10_gram135_run : box19941_10_gram134_left.bind (run row19941Orientation.signs 13 0x205454b342734372427172514251754174ba43b993b854b3b731) = box19941_10_gram135_run0 :=
  box19941_10_gram135_run0_eq

def box19941_10_gram135 : Tree 12 := .close 13 0x205454b342734372427172514251754174ba43b993b854b3b731
private theorem box19941_10_gram135_checked : box19941_10_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram134_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram135_run (by decide +kernel)

private theorem box19941_10_gram136_run : box19941_10_gram134_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram134_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram134_right

private def box19941_10_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram134_right 0 0 1 11 (69346596266365) false).map Grid.toRows)
private def box19941_10_gram136_left : Option (Grid 12) := box19941_10_gram136_leftRows.map Grid.ofRows
private theorem box19941_10_gram136_left_eq : splitChild? row19941Orientation.signs box19941_10_gram134_right 0 0 1 11 (69346596266365) false = box19941_10_gram136_left := by decide +kernel

private def box19941_10_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram134_right 0 0 1 11 (69346596266365) true).map Grid.toRows)
private def box19941_10_gram136_right : Option (Grid 12) := box19941_10_gram136_rightRows.map Grid.ofRows
private theorem box19941_10_gram136_right_eq : splitChild? row19941Orientation.signs box19941_10_gram134_right 0 0 1 11 (69346596266365) true = box19941_10_gram136_right := by decide +kernel

private def box19941_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram136_left.bind (run row19941Orientation.signs 4 0x84b054b1b051b731))).map Grid.toRows)
private def box19941_10_gram137_run0 : Option (Grid 12) := box19941_10_gram137_run0Rows.map Grid.ofRows
private theorem box19941_10_gram137_run0_eq : (box19941_10_gram136_left.bind (run row19941Orientation.signs 4 0x84b054b1b051b731)) = box19941_10_gram137_run0 := by decide +kernel

private theorem box19941_10_gram137_run : box19941_10_gram136_left.bind (run row19941Orientation.signs 4 0x84b054b1b051b731) = box19941_10_gram137_run0 :=
  box19941_10_gram137_run0_eq

private def box19941_10_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram137_run0 0 0 4 11 (182465252328023) false).map Grid.toRows)
private def box19941_10_gram137_left : Option (Grid 12) := box19941_10_gram137_leftRows.map Grid.ofRows
private theorem box19941_10_gram137_left_eq : splitChild? row19941Orientation.signs box19941_10_gram137_run0 0 0 4 11 (182465252328023) false = box19941_10_gram137_left := by decide +kernel

private def box19941_10_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram137_run0 0 0 4 11 (182465252328023) true).map Grid.toRows)
private def box19941_10_gram137_right : Option (Grid 12) := box19941_10_gram137_rightRows.map Grid.ofRows
private theorem box19941_10_gram137_right_eq : splitChild? row19941Orientation.signs box19941_10_gram137_run0 0 0 4 11 (182465252328023) true = box19941_10_gram137_right := by decide +kernel

private def box19941_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram137_left.bind (run row19941Orientation.signs 10 0xb754b783753274b172b1b7a17541874074baa1b4))).map Grid.toRows)
private def box19941_10_gram138_run0 : Option (Grid 12) := box19941_10_gram138_run0Rows.map Grid.ofRows
private theorem box19941_10_gram138_run0_eq : (box19941_10_gram137_left.bind (run row19941Orientation.signs 10 0xb754b783753274b172b1b7a17541874074baa1b4)) = box19941_10_gram138_run0 := by decide +kernel

private theorem box19941_10_gram138_run : box19941_10_gram137_left.bind (run row19941Orientation.signs 10 0xb754b783753274b172b1b7a17541874074baa1b4) = box19941_10_gram138_run0 :=
  box19941_10_gram138_run0_eq

def box19941_10_gram138 : Tree 12 := .close 10 0xb754b783753274b172b1b7a17541874074baa1b4
private theorem box19941_10_gram138_checked : box19941_10_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram137_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram138_run (by decide +kernel)

private def box19941_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram137_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_10_gram139_run0 : Option (Grid 12) := box19941_10_gram139_run0Rows.map Grid.ofRows
private theorem box19941_10_gram139_run0_eq : (box19941_10_gram137_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_10_gram139_run0 := by decide +kernel

private theorem box19941_10_gram139_run : box19941_10_gram137_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_10_gram139_run0 :=
  box19941_10_gram139_run0_eq

def box19941_10_gram139 : Tree 12 := .close 1 0xb084
private theorem box19941_10_gram139_checked : box19941_10_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram137_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram139_run (by decide +kernel)

def box19941_10_gram137 : Tree 12 := .split 4 0x84b054b1b051b731 4 11 (182465252328023) box19941_10_gram138 box19941_10_gram139
private theorem box19941_10_gram137_checked : box19941_10_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram136_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram137_run box19941_10_gram137_left_eq box19941_10_gram137_right_eq box19941_10_gram138_checked box19941_10_gram139_checked

private def box19941_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram136_right.bind (run row19941Orientation.signs 9 0x41baa1b7b7a4b7a1b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_10_gram140_run0 : Option (Grid 12) := box19941_10_gram140_run0Rows.map Grid.ofRows
private theorem box19941_10_gram140_run0_eq : (box19941_10_gram136_right.bind (run row19941Orientation.signs 9 0x41baa1b7b7a4b7a1b74174ba71baa1b4b731)) = box19941_10_gram140_run0 := by decide +kernel

private theorem box19941_10_gram140_run : box19941_10_gram136_right.bind (run row19941Orientation.signs 9 0x41baa1b7b7a4b7a1b74174ba71baa1b4b731) = box19941_10_gram140_run0 :=
  box19941_10_gram140_run0_eq

def box19941_10_gram140 : Tree 12 := .close 9 0x41baa1b7b7a4b7a1b74174ba71baa1b4b731
private theorem box19941_10_gram140_checked : box19941_10_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram136_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram140_run (by decide +kernel)

def box19941_10_gram136 : Tree 12 := .split 0 0x0 1 11 (69346596266365) box19941_10_gram137 box19941_10_gram140
private theorem box19941_10_gram136_checked : box19941_10_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram134_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram136_run box19941_10_gram136_left_eq box19941_10_gram136_right_eq box19941_10_gram137_checked box19941_10_gram140_checked

def box19941_10_gram134 : Tree 12 := .split 2 0xb9a4b1a4 3 11 (-159110724029404) box19941_10_gram135 box19941_10_gram136
private theorem box19941_10_gram134_checked : box19941_10_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram126_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram134_run box19941_10_gram134_left_eq box19941_10_gram134_right_eq box19941_10_gram135_checked box19941_10_gram136_checked

def box19941_10_gram126 : Tree 12 := .split 0 0x0 4 11 (159110724029403) box19941_10_gram127 box19941_10_gram134
theorem box19941_10_gram126_checked : box19941_10_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram126_run box19941_10_gram126_left_eq box19941_10_gram126_right_eq box19941_10_gram127_checked box19941_10_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
