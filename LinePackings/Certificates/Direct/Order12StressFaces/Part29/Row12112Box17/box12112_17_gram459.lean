module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_17_gram459_run : box12112_17_gram458_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram458_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram458_left

private def box12112_17_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram458_left 0 0 2 3 (47652106818755) false).map Grid.toRows)
private def box12112_17_gram459_left : Option (Grid 12) := box12112_17_gram459_leftRows.map Grid.ofRows
private theorem box12112_17_gram459_left_eq : splitChild? row12112Orientation.signs box12112_17_gram458_left 0 0 2 3 (47652106818755) false = box12112_17_gram459_left := by decide +kernel

private def box12112_17_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram458_left 0 0 2 3 (47652106818755) true).map Grid.toRows)
private def box12112_17_gram459_right : Option (Grid 12) := box12112_17_gram459_rightRows.map Grid.ofRows
private theorem box12112_17_gram459_right_eq : splitChild? row12112Orientation.signs box12112_17_gram458_left 0 0 2 3 (47652106818755) true = box12112_17_gram459_right := by decide +kernel

private def box12112_17_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram459_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_17_gram460_run0 : Option (Grid 12) := box12112_17_gram460_run0Rows.map Grid.ofRows
private theorem box12112_17_gram460_run0_eq : (box12112_17_gram459_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_17_gram460_run0 := by decide +kernel

private theorem box12112_17_gram460_run : box12112_17_gram459_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_17_gram460_run0 :=
  box12112_17_gram460_run0_eq

private def box12112_17_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram460_run0 0 0 3 6 (40188086196931) false).map Grid.toRows)
private def box12112_17_gram460_left : Option (Grid 12) := box12112_17_gram460_leftRows.map Grid.ofRows
private theorem box12112_17_gram460_left_eq : splitChild? row12112Orientation.signs box12112_17_gram460_run0 0 0 3 6 (40188086196931) false = box12112_17_gram460_left := by decide +kernel

private def box12112_17_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram460_run0 0 0 3 6 (40188086196931) true).map Grid.toRows)
private def box12112_17_gram460_right : Option (Grid 12) := box12112_17_gram460_rightRows.map Grid.ofRows
private theorem box12112_17_gram460_right_eq : splitChild? row12112Orientation.signs box12112_17_gram460_run0 0 0 3 6 (40188086196931) true = box12112_17_gram460_right := by decide +kernel

private def box12112_17_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram460_left.bind (run row12112Orientation.signs 6 0x7563b2635162763265326132))).map Grid.toRows)
private def box12112_17_gram461_run0 : Option (Grid 12) := box12112_17_gram461_run0Rows.map Grid.ofRows
private theorem box12112_17_gram461_run0_eq : (box12112_17_gram460_left.bind (run row12112Orientation.signs 6 0x7563b2635162763265326132)) = box12112_17_gram461_run0 := by decide +kernel

private theorem box12112_17_gram461_run : box12112_17_gram460_left.bind (run row12112Orientation.signs 6 0x7563b2635162763265326132) = box12112_17_gram461_run0 :=
  box12112_17_gram461_run0_eq

private def box12112_17_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram461_run0 0 0 2 8 (-184070452786756) false).map Grid.toRows)
private def box12112_17_gram461_left : Option (Grid 12) := box12112_17_gram461_leftRows.map Grid.ofRows
private theorem box12112_17_gram461_left_eq : splitChild? row12112Orientation.signs box12112_17_gram461_run0 0 0 2 8 (-184070452786756) false = box12112_17_gram461_left := by decide +kernel

private def box12112_17_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram461_run0 0 0 2 8 (-184070452786756) true).map Grid.toRows)
private def box12112_17_gram461_right : Option (Grid 12) := box12112_17_gram461_rightRows.map Grid.ofRows
private theorem box12112_17_gram461_right_eq : splitChild? row12112Orientation.signs box12112_17_gram461_run0 0 0 2 8 (-184070452786756) true = box12112_17_gram461_right := by decide +kernel

private def box12112_17_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram461_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_17_gram462_run0 : Option (Grid 12) := box12112_17_gram462_run0Rows.map Grid.ofRows
private theorem box12112_17_gram462_run0_eq : (box12112_17_gram461_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_17_gram462_run0 := by decide +kernel

private theorem box12112_17_gram462_run : box12112_17_gram461_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_17_gram462_run0 :=
  box12112_17_gram462_run0_eq

def box12112_17_gram462 : Tree 12 := .close 1 0x8120
private theorem box12112_17_gram462_checked : box12112_17_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram461_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram462_run (by decide +kernel)

private def box12112_17_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram461_right.bind (run row12112Orientation.signs 2 0x72855082))).map Grid.toRows)
private def box12112_17_gram463_run0 : Option (Grid 12) := box12112_17_gram463_run0Rows.map Grid.ofRows
private theorem box12112_17_gram463_run0_eq : (box12112_17_gram461_right.bind (run row12112Orientation.signs 2 0x72855082)) = box12112_17_gram463_run0 := by decide +kernel

private theorem box12112_17_gram463_run : box12112_17_gram461_right.bind (run row12112Orientation.signs 2 0x72855082) = box12112_17_gram463_run0 :=
  box12112_17_gram463_run0_eq

private def box12112_17_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram463_run0 0 0 2 3 (35213042503222) false).map Grid.toRows)
private def box12112_17_gram463_left : Option (Grid 12) := box12112_17_gram463_leftRows.map Grid.ofRows
private theorem box12112_17_gram463_left_eq : splitChild? row12112Orientation.signs box12112_17_gram463_run0 0 0 2 3 (35213042503222) false = box12112_17_gram463_left := by decide +kernel

private def box12112_17_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram463_run0 0 0 2 3 (35213042503222) true).map Grid.toRows)
private def box12112_17_gram463_right : Option (Grid 12) := box12112_17_gram463_rightRows.map Grid.ofRows
private theorem box12112_17_gram463_right_eq : splitChild? row12112Orientation.signs box12112_17_gram463_run0 0 0 2 3 (35213042503222) true = box12112_17_gram463_right := by decide +kernel

private def box12112_17_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram463_left.bind (run row12112Orientation.signs 8 0x728575324210b1657283b56351632130))).map Grid.toRows)
private def box12112_17_gram464_run0 : Option (Grid 12) := box12112_17_gram464_run0Rows.map Grid.ofRows
private theorem box12112_17_gram464_run0_eq : (box12112_17_gram463_left.bind (run row12112Orientation.signs 8 0x728575324210b1657283b56351632130)) = box12112_17_gram464_run0 := by decide +kernel

private theorem box12112_17_gram464_run : box12112_17_gram463_left.bind (run row12112Orientation.signs 8 0x728575324210b1657283b56351632130) = box12112_17_gram464_run0 :=
  box12112_17_gram464_run0_eq

private def box12112_17_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram464_run0 0 0 3 6 (28264891903790) false).map Grid.toRows)
private def box12112_17_gram464_left : Option (Grid 12) := box12112_17_gram464_leftRows.map Grid.ofRows
private theorem box12112_17_gram464_left_eq : splitChild? row12112Orientation.signs box12112_17_gram464_run0 0 0 3 6 (28264891903790) false = box12112_17_gram464_left := by decide +kernel

private def box12112_17_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram464_run0 0 0 3 6 (28264891903790) true).map Grid.toRows)
private def box12112_17_gram464_right : Option (Grid 12) := box12112_17_gram464_rightRows.map Grid.ofRows
private theorem box12112_17_gram464_right_eq : splitChild? row12112Orientation.signs box12112_17_gram464_run0 0 0 3 6 (28264891903790) true = box12112_17_gram464_right := by decide +kernel

private def box12112_17_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram464_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b26351638653b372653261326032))).map Grid.toRows)
private def box12112_17_gram465_run0 : Option (Grid 12) := box12112_17_gram465_run0Rows.map Grid.ofRows
private theorem box12112_17_gram465_run0_eq : (box12112_17_gram464_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b26351638653b372653261326032)) = box12112_17_gram465_run0 := by decide +kernel

private theorem box12112_17_gram465_run : box12112_17_gram464_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b26351638653b372653261326032) = box12112_17_gram465_run0 :=
  box12112_17_gram465_run0_eq

private def box12112_17_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram465_run0 0 0 2 8 (-172549276029680) false).map Grid.toRows)
private def box12112_17_gram465_left : Option (Grid 12) := box12112_17_gram465_leftRows.map Grid.ofRows
private theorem box12112_17_gram465_left_eq : splitChild? row12112Orientation.signs box12112_17_gram465_run0 0 0 2 8 (-172549276029680) false = box12112_17_gram465_left := by decide +kernel

private def box12112_17_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram465_run0 0 0 2 8 (-172549276029680) true).map Grid.toRows)
private def box12112_17_gram465_right : Option (Grid 12) := box12112_17_gram465_rightRows.map Grid.ofRows
private theorem box12112_17_gram465_right_eq : splitChild? row12112Orientation.signs box12112_17_gram465_run0 0 0 2 8 (-172549276029680) true = box12112_17_gram465_right := by decide +kernel

private def box12112_17_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram465_left.bind (run row12112Orientation.signs 32 0xb1a5a194b56351635382b37291726532b132713261323280a150a0b8a0b79286a8b5a7857285758372837083b563b2635163b063b3825382b0825082b3728062b8328632))).map Grid.toRows)
private def box12112_17_gram466_run0 : Option (Grid 12) := box12112_17_gram466_run0Rows.map Grid.ofRows
private theorem box12112_17_gram466_run0_eq : (box12112_17_gram465_left.bind (run row12112Orientation.signs 32 0xb1a5a194b56351635382b37291726532b132713261323280a150a0b8a0b79286a8b5a7857285758372837083b563b2635163b063b3825382b0825082b3728062b8328632)) = box12112_17_gram466_run0 := by decide +kernel

private def box12112_17_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram466_run0.bind (run row12112Orientation.signs 2 0xb1a5a194))).map Grid.toRows)
private def box12112_17_gram466_run32 : Option (Grid 12) := box12112_17_gram466_run32Rows.map Grid.ofRows
private theorem box12112_17_gram466_run32_eq : (box12112_17_gram466_run0.bind (run row12112Orientation.signs 2 0xb1a5a194)) = box12112_17_gram466_run32 := by decide +kernel

private theorem box12112_17_gram466_run : box12112_17_gram465_left.bind (run row12112Orientation.signs 34 0xb1a5a194b56351635382b37291726532b132713261323280a150a0b8a0b79286a8b5a7857285758372837083b563b2635163b063b3825382b0825082b3728062b8328632) = box12112_17_gram466_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a5a194b56351635382b37291726532b132713261323280a150a0b8a0b79286a8b5a7857285758372837083b563b2635163b063b3825382b0825082b3728062b8328632 box12112_17_gram466_run0_eq (box12112_17_gram466_run32_eq)

def box12112_17_gram466 : Tree 12 := .close 34 0xb1a5a194b56351635382b37291726532b132713261323280a150a0b8a0b79286a8b5a7857285758372837083b563b2635163b063b3825382b0825082b3728062b8328632
private theorem box12112_17_gram466_checked : box12112_17_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram465_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram466_run (by decide +kernel)

private def box12112_17_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram465_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba43b2b432423140314310b563b26343b2b3724251405154bab43243107285b263b37275324251405154bab563b263b37272855082))).map Grid.toRows)
private def box12112_17_gram467_run0 : Option (Grid 12) := box12112_17_gram467_run0Rows.map Grid.ofRows
private theorem box12112_17_gram467_run0_eq : (box12112_17_gram465_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba43b2b432423140314310b563b26343b2b3724251405154bab43243107285b263b37275324251405154bab563b263b37272855082)) = box12112_17_gram467_run0 := by decide +kernel

private def box12112_17_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram467_run0.bind (run row12112Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12112_17_gram467_run32 : Option (Grid 12) := box12112_17_gram467_run32Rows.map Grid.ofRows
private theorem box12112_17_gram467_run32_eq : (box12112_17_gram467_run0.bind (run row12112Orientation.signs 1 0xb1a4)) = box12112_17_gram467_run32 := by decide +kernel

private theorem box12112_17_gram467_run : box12112_17_gram465_right.bind (run row12112Orientation.signs 33 0xb1a4a154b432b1324231431054ba43b2b432423140314310b563b26343b2b3724251405154bab43243107285b263b37275324251405154bab563b263b37272855082) = box12112_17_gram467_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a4a154b432b1324231431054ba43b2b432423140314310b563b26343b2b3724251405154bab43243107285b263b37275324251405154bab563b263b37272855082 box12112_17_gram467_run0_eq (box12112_17_gram467_run32_eq)

def box12112_17_gram467 : Tree 12 := .close 33 0xb1a4a154b432b1324231431054ba43b2b432423140314310b563b26343b2b3724251405154bab43243107285b263b37275324251405154bab563b263b37272855082
private theorem box12112_17_gram467_checked : box12112_17_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram465_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram467_run (by decide +kernel)

def box12112_17_gram465 : Tree 12 := .split 13 0xb263b372b263b372b263b372b26351638653b372653261326032 2 8 (-172549276029680) box12112_17_gram466 box12112_17_gram467
private theorem box12112_17_gram465_checked : box12112_17_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram464_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram465_run box12112_17_gram465_left_eq box12112_17_gram465_right_eq box12112_17_gram466_checked box12112_17_gram467_checked

private def box12112_17_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram464_right.bind (run row12112Orientation.signs 16 0x54bab563b372b263b372b263b372b263b372b263b372b2635163506365326132))).map Grid.toRows)
private def box12112_17_gram468_run0 : Option (Grid 12) := box12112_17_gram468_run0Rows.map Grid.ofRows
private theorem box12112_17_gram468_run0_eq : (box12112_17_gram464_right.bind (run row12112Orientation.signs 16 0x54bab563b372b263b372b263b372b263b372b263b372b2635163506365326132)) = box12112_17_gram468_run0 := by decide +kernel

private theorem box12112_17_gram468_run : box12112_17_gram464_right.bind (run row12112Orientation.signs 16 0x54bab563b372b263b372b263b372b263b372b263b372b2635163506365326132) = box12112_17_gram468_run0 :=
  box12112_17_gram468_run0_eq

private def box12112_17_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram468_run0 0 0 2 8 (-172549276029680) false).map Grid.toRows)
private def box12112_17_gram468_left : Option (Grid 12) := box12112_17_gram468_leftRows.map Grid.ofRows
private theorem box12112_17_gram468_left_eq : splitChild? row12112Orientation.signs box12112_17_gram468_run0 0 0 2 8 (-172549276029680) false = box12112_17_gram468_left := by decide +kernel

private def box12112_17_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram468_run0 0 0 2 8 (-172549276029680) true).map Grid.toRows)
private def box12112_17_gram468_right : Option (Grid 12) := box12112_17_gram468_rightRows.map Grid.ofRows
private theorem box12112_17_gram468_right_eq : splitChild? row12112Orientation.signs box12112_17_gram468_run0 0 0 2 8 (-172549276029680) true = box12112_17_gram468_right := by decide +kernel

private def box12112_17_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram468_left.bind (run row12112Orientation.signs 25 0xb1a5a194b5635163b3729172a1526532b1327132a2b853869286a8b5728575837283b563b26351638653b3825382b8328632))).map Grid.toRows)
private def box12112_17_gram469_run0 : Option (Grid 12) := box12112_17_gram469_run0Rows.map Grid.ofRows
private theorem box12112_17_gram469_run0_eq : (box12112_17_gram468_left.bind (run row12112Orientation.signs 25 0xb1a5a194b5635163b3729172a1526532b1327132a2b853869286a8b5728575837283b563b26351638653b3825382b8328632)) = box12112_17_gram469_run0 := by decide +kernel

private theorem box12112_17_gram469_run : box12112_17_gram468_left.bind (run row12112Orientation.signs 25 0xb1a5a194b5635163b3729172a1526532b1327132a2b853869286a8b5728575837283b563b26351638653b3825382b8328632) = box12112_17_gram469_run0 :=
  box12112_17_gram469_run0_eq

def box12112_17_gram469 : Tree 12 := .close 25 0xb1a5a194b5635163b3729172a1526532b1327132a2b853869286a8b5728575837283b563b26351638653b3825382b8328632
private theorem box12112_17_gram469_checked : box12112_17_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram468_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram469_run (by decide +kernel)

private def box12112_17_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram468_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba4296b563b263645343b2b372b43242314031431054ba43b2b43242514051431054ba9265b563b2639582b372b43242514051431054ba72859265b563b263b3727532405172855082))).map Grid.toRows)
private def box12112_17_gram470_run0 : Option (Grid 12) := box12112_17_gram470_run0Rows.map Grid.ofRows
private theorem box12112_17_gram470_run0_eq : (box12112_17_gram468_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba4296b563b263645343b2b372b43242314031431054ba43b2b43242514051431054ba9265b563b2639582b372b43242514051431054ba72859265b563b263b3727532405172855082)) = box12112_17_gram470_run0 := by decide +kernel

private def box12112_17_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram470_run0.bind (run row12112Orientation.signs 11 0xb1a4a154b432b1324231431054ba4296b563b2636453))).map Grid.toRows)
private def box12112_17_gram470_run32 : Option (Grid 12) := box12112_17_gram470_run32Rows.map Grid.ofRows
private theorem box12112_17_gram470_run32_eq : (box12112_17_gram470_run0.bind (run row12112Orientation.signs 11 0xb1a4a154b432b1324231431054ba4296b563b2636453)) = box12112_17_gram470_run32 := by decide +kernel

private theorem box12112_17_gram470_run : box12112_17_gram468_right.bind (run row12112Orientation.signs 43 0xb1a4a154b432b1324231431054ba4296b563b263645343b2b372b43242314031431054ba43b2b43242514051431054ba9265b563b2639582b372b43242514051431054ba72859265b563b263b3727532405172855082) = box12112_17_gram470_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a4a154b432b1324231431054ba4296b563b263645343b2b372b43242314031431054ba43b2b43242514051431054ba9265b563b2639582b372b43242514051431054ba72859265b563b263b3727532405172855082 box12112_17_gram470_run0_eq (box12112_17_gram470_run32_eq)

def box12112_17_gram470 : Tree 12 := .close 43 0xb1a4a154b432b1324231431054ba4296b563b263645343b2b372b43242314031431054ba43b2b43242514051431054ba9265b563b2639582b372b43242514051431054ba72859265b563b263b3727532405172855082
private theorem box12112_17_gram470_checked : box12112_17_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram468_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram470_run (by decide +kernel)

def box12112_17_gram468 : Tree 12 := .split 16 0x54bab563b372b263b372b263b372b263b372b263b372b2635163506365326132 2 8 (-172549276029680) box12112_17_gram469 box12112_17_gram470
private theorem box12112_17_gram468_checked : box12112_17_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram464_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram468_run box12112_17_gram468_left_eq box12112_17_gram468_right_eq box12112_17_gram469_checked box12112_17_gram470_checked

def box12112_17_gram464 : Tree 12 := .split 8 0x728575324210b1657283b56351632130 3 6 (28264891903790) box12112_17_gram465 box12112_17_gram468
private theorem box12112_17_gram464_checked : box12112_17_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram463_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram464_run box12112_17_gram464_left_eq box12112_17_gram464_right_eq box12112_17_gram465_checked box12112_17_gram468_checked

private def box12112_17_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram463_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372b172a172a941a72172859183b263b372a172936275329271a2515120b38792867285a1947583728391837183865353829362b1628152b83286327532653281326132513292712130))).map Grid.toRows)
private def box12112_17_gram471_run0 : Option (Grid 12) := box12112_17_gram471_run0Rows.map Grid.ofRows
private theorem box12112_17_gram471_run0_eq : (box12112_17_gram463_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372b172a172a941a72172859183b263b372a172936275329271a2515120b38792867285a1947583728391837183865353829362b1628152b83286327532653281326132513292712130)) = box12112_17_gram471_run0 := by decide +kernel

private def box12112_17_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram471_run0.bind (run row12112Orientation.signs 10 0x51baa1b7b1a5a194b563b372b172a172a941a721))).map Grid.toRows)
private def box12112_17_gram471_run32 : Option (Grid 12) := box12112_17_gram471_run32Rows.map Grid.ofRows
private theorem box12112_17_gram471_run32_eq : (box12112_17_gram471_run0.bind (run row12112Orientation.signs 10 0x51baa1b7b1a5a194b563b372b172a172a941a721)) = box12112_17_gram471_run32 := by decide +kernel

private theorem box12112_17_gram471_run : box12112_17_gram463_right.bind (run row12112Orientation.signs 42 0x51baa1b7b1a5a194b563b372b172a172a941a72172859183b263b372a172936275329271a2515120b38792867285a1947583728391837183865353829362b1628152b83286327532653281326132513292712130) = box12112_17_gram471_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51baa1b7b1a5a194b563b372b172a172a941a72172859183b263b372a172936275329271a2515120b38792867285a1947583728391837183865353829362b1628152b83286327532653281326132513292712130 box12112_17_gram471_run0_eq (box12112_17_gram471_run32_eq)

def box12112_17_gram471 : Tree 12 := .close 42 0x51baa1b7b1a5a194b563b372b172a172a941a72172859183b263b372a172936275329271a2515120b38792867285a1947583728391837183865353829362b1628152b83286327532653281326132513292712130
private theorem box12112_17_gram471_checked : box12112_17_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram463_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram471_run (by decide +kernel)

def box12112_17_gram463 : Tree 12 := .split 2 0x72855082 2 3 (35213042503222) box12112_17_gram464 box12112_17_gram471
private theorem box12112_17_gram463_checked : box12112_17_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram461_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram463_run box12112_17_gram463_left_eq box12112_17_gram463_right_eq box12112_17_gram464_checked box12112_17_gram471_checked

def box12112_17_gram461 : Tree 12 := .split 6 0x7563b2635162763265326132 2 8 (-184070452786756) box12112_17_gram462 box12112_17_gram463
private theorem box12112_17_gram461_checked : box12112_17_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram460_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram461_run box12112_17_gram461_left_eq box12112_17_gram461_right_eq box12112_17_gram462_checked box12112_17_gram463_checked

private def box12112_17_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram460_right.bind (run row12112Orientation.signs 7 0x7563768351635162863265326132))).map Grid.toRows)
private def box12112_17_gram472_run0 : Option (Grid 12) := box12112_17_gram472_run0Rows.map Grid.ofRows
private theorem box12112_17_gram472_run0_eq : (box12112_17_gram460_right.bind (run row12112Orientation.signs 7 0x7563768351635162863265326132)) = box12112_17_gram472_run0 := by decide +kernel

private theorem box12112_17_gram472_run : box12112_17_gram460_right.bind (run row12112Orientation.signs 7 0x7563768351635162863265326132) = box12112_17_gram472_run0 :=
  box12112_17_gram472_run0_eq

private def box12112_17_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram472_run0 0 0 2 8 (-184070452786756) false).map Grid.toRows)
private def box12112_17_gram472_left : Option (Grid 12) := box12112_17_gram472_leftRows.map Grid.ofRows
private theorem box12112_17_gram472_left_eq : splitChild? row12112Orientation.signs box12112_17_gram472_run0 0 0 2 8 (-184070452786756) false = box12112_17_gram472_left := by decide +kernel

private def box12112_17_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram472_run0 0 0 2 8 (-184070452786756) true).map Grid.toRows)
private def box12112_17_gram472_right : Option (Grid 12) := box12112_17_gram472_rightRows.map Grid.ofRows
private theorem box12112_17_gram472_right_eq : splitChild? row12112Orientation.signs box12112_17_gram472_run0 0 0 2 8 (-184070452786756) true = box12112_17_gram472_right := by decide +kernel

private def box12112_17_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram472_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_17_gram473_run0 : Option (Grid 12) := box12112_17_gram473_run0Rows.map Grid.ofRows
private theorem box12112_17_gram473_run0_eq : (box12112_17_gram472_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_17_gram473_run0 := by decide +kernel

private theorem box12112_17_gram473_run : box12112_17_gram472_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_17_gram473_run0 :=
  box12112_17_gram473_run0_eq

def box12112_17_gram473 : Tree 12 := .close 1 0x8120
private theorem box12112_17_gram473_checked : box12112_17_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram472_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram473_run (by decide +kernel)

private def box12112_17_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram472_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3727285b173b263b37275327285b2637532a28572855082))).map Grid.toRows)
private def box12112_17_gram474_run0 : Option (Grid 12) := box12112_17_gram474_run0Rows.map Grid.ofRows
private theorem box12112_17_gram474_run0_eq : (box12112_17_gram472_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3727285b173b263b37275327285b2637532a28572855082)) = box12112_17_gram474_run0 := by decide +kernel

private theorem box12112_17_gram474_run : box12112_17_gram472_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3727285b173b263b37275327285b2637532a28572855082) = box12112_17_gram474_run0 :=
  box12112_17_gram474_run0_eq

private def box12112_17_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram474_run0 0 0 2 3 (35213042503222) false).map Grid.toRows)
private def box12112_17_gram474_left : Option (Grid 12) := box12112_17_gram474_leftRows.map Grid.ofRows
private theorem box12112_17_gram474_left_eq : splitChild? row12112Orientation.signs box12112_17_gram474_run0 0 0 2 3 (35213042503222) false = box12112_17_gram474_left := by decide +kernel

private def box12112_17_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram474_run0 0 0 2 3 (35213042503222) true).map Grid.toRows)
private def box12112_17_gram474_right : Option (Grid 12) := box12112_17_gram474_rightRows.map Grid.ofRows
private theorem box12112_17_gram474_right_eq : splitChild? row12112Orientation.signs box12112_17_gram474_run0 0 0 2 3 (35213042503222) true = box12112_17_gram474_right := by decide +kernel

private def box12112_17_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram474_left.bind (run row12112Orientation.signs 11 0x7285b26376b2b372753242107283b263b37251322130))).map Grid.toRows)
private def box12112_17_gram475_run0 : Option (Grid 12) := box12112_17_gram475_run0Rows.map Grid.ofRows
private theorem box12112_17_gram475_run0_eq : (box12112_17_gram474_left.bind (run row12112Orientation.signs 11 0x7285b26376b2b372753242107283b263b37251322130)) = box12112_17_gram475_run0 := by decide +kernel

private theorem box12112_17_gram475_run : box12112_17_gram474_left.bind (run row12112Orientation.signs 11 0x7285b26376b2b372753242107283b263b37251322130) = box12112_17_gram475_run0 :=
  box12112_17_gram475_run0_eq

private def box12112_17_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram475_run0 0 0 3 6 (52111280490072) false).map Grid.toRows)
private def box12112_17_gram475_left : Option (Grid 12) := box12112_17_gram475_leftRows.map Grid.ofRows
private theorem box12112_17_gram475_left_eq : splitChild? row12112Orientation.signs box12112_17_gram475_run0 0 0 3 6 (52111280490072) false = box12112_17_gram475_left := by decide +kernel

private def box12112_17_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram475_run0 0 0 3 6 (52111280490072) true).map Grid.toRows)
private def box12112_17_gram475_right : Option (Grid 12) := box12112_17_gram475_rightRows.map Grid.ofRows
private theorem box12112_17_gram475_right_eq : splitChild? row12112Orientation.signs box12112_17_gram475_run0 0 0 3 6 (52111280490072) true = box12112_17_gram475_right := by decide +kernel

private def box12112_17_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram475_left.bind (run row12112Orientation.signs 21 0xb263b37272857563b26376b2b372b263b37254ba7285b5637563b26376b2b372b2635163b37250626532))).map Grid.toRows)
private def box12112_17_gram476_run0 : Option (Grid 12) := box12112_17_gram476_run0Rows.map Grid.ofRows
private theorem box12112_17_gram476_run0_eq : (box12112_17_gram475_left.bind (run row12112Orientation.signs 21 0xb263b37272857563b26376b2b372b263b37254ba7285b5637563b26376b2b372b2635163b37250626532)) = box12112_17_gram476_run0 := by decide +kernel

private theorem box12112_17_gram476_run : box12112_17_gram475_left.bind (run row12112Orientation.signs 21 0xb263b37272857563b26376b2b372b263b37254ba7285b5637563b26376b2b372b2635163b37250626532) = box12112_17_gram476_run0 :=
  box12112_17_gram476_run0_eq

private def box12112_17_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram476_run0 0 0 2 8 (-172549276029680) false).map Grid.toRows)
private def box12112_17_gram476_left : Option (Grid 12) := box12112_17_gram476_leftRows.map Grid.ofRows
private theorem box12112_17_gram476_left_eq : splitChild? row12112Orientation.signs box12112_17_gram476_run0 0 0 2 8 (-172549276029680) false = box12112_17_gram476_left := by decide +kernel

private def box12112_17_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram476_run0 0 0 2 8 (-172549276029680) true).map Grid.toRows)
private def box12112_17_gram476_right : Option (Grid 12) := box12112_17_gram476_rightRows.map Grid.ofRows
private theorem box12112_17_gram476_right_eq : splitChild? row12112Orientation.signs box12112_17_gram476_run0 0 0 2 8 (-172549276029680) true = box12112_17_gram476_right := by decide +kernel

private def box12112_17_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram476_left.bind (run row12112Orientation.signs 26 0xb1a5a194b5635382b3729172a152b1327132328051305120a2b89286a8b572857583728350638653538260825082b83286328032))).map Grid.toRows)
private def box12112_17_gram477_run0 : Option (Grid 12) := box12112_17_gram477_run0Rows.map Grid.ofRows
private theorem box12112_17_gram477_run0_eq : (box12112_17_gram476_left.bind (run row12112Orientation.signs 26 0xb1a5a194b5635382b3729172a152b1327132328051305120a2b89286a8b572857583728350638653538260825082b83286328032)) = box12112_17_gram477_run0 := by decide +kernel

private theorem box12112_17_gram477_run : box12112_17_gram476_left.bind (run row12112Orientation.signs 26 0xb1a5a194b5635382b3729172a152b1327132328051305120a2b89286a8b572857583728350638653538260825082b83286328032) = box12112_17_gram477_run0 :=
  box12112_17_gram477_run0_eq

def box12112_17_gram477 : Tree 12 := .close 26 0xb1a5a194b5635382b3729172a152b1327132328051305120a2b89286a8b572857583728350638653538260825082b83286328032
private theorem box12112_17_gram477_checked : box12112_17_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram476_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram477_run (by decide +kernel)

private def box12112_17_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram476_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310a3b5b563b3724031a3b672857563b263a6b276b243b2b372a172425154baa2b8a8b5a7b5a2857285b5637563b26376b2b372b832b43271324251431054baa8b57285b5637563b26376b2b372b83240517285756376b25082))).map Grid.toRows)
private def box12112_17_gram478_run0 : Option (Grid 12) := box12112_17_gram478_run0Rows.map Grid.ofRows
private theorem box12112_17_gram478_run0_eq : (box12112_17_gram476_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310a3b5b563b3724031a3b672857563b263a6b276b243b2b372a172425154baa2b8a8b5a7b5a2857285b5637563b26376b2b372b832b43271324251431054baa8b57285b5637563b26376b2b372b83240517285756376b25082)) = box12112_17_gram478_run0 := by decide +kernel

private def box12112_17_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram478_run0.bind (run row12112Orientation.signs 18 0xb1a4b432b132a132a3414310a3b5b563b3724031a3b672857563b263a6b276b243b2b372))).map Grid.toRows)
private def box12112_17_gram478_run32 : Option (Grid 12) := box12112_17_gram478_run32Rows.map Grid.ofRows
private theorem box12112_17_gram478_run32_eq : (box12112_17_gram478_run0.bind (run row12112Orientation.signs 18 0xb1a4b432b132a132a3414310a3b5b563b3724031a3b672857563b263a6b276b243b2b372)) = box12112_17_gram478_run32 := by decide +kernel

private theorem box12112_17_gram478_run : box12112_17_gram476_right.bind (run row12112Orientation.signs 50 0xb1a4b432b132a132a3414310a3b5b563b3724031a3b672857563b263a6b276b243b2b372a172425154baa2b8a8b5a7b5a2857285b5637563b26376b2b372b832b43271324251431054baa8b57285b5637563b26376b2b372b83240517285756376b25082) = box12112_17_gram478_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb1a4b432b132a132a3414310a3b5b563b3724031a3b672857563b263a6b276b243b2b372a172425154baa2b8a8b5a7b5a2857285b5637563b26376b2b372b832b43271324251431054baa8b57285b5637563b26376b2b372b83240517285756376b25082 box12112_17_gram478_run0_eq (box12112_17_gram478_run32_eq)

def box12112_17_gram478 : Tree 12 := .close 50 0xb1a4b432b132a132a3414310a3b5b563b3724031a3b672857563b263a6b276b243b2b372a172425154baa2b8a8b5a7b5a2857285b5637563b26376b2b372b832b43271324251431054baa8b57285b5637563b26376b2b372b83240517285756376b25082
private theorem box12112_17_gram478_checked : box12112_17_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram476_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram478_run (by decide +kernel)

def box12112_17_gram476 : Tree 12 := .split 21 0xb263b37272857563b26376b2b372b263b37254ba7285b5637563b26376b2b372b2635163b37250626532 2 8 (-172549276029680) box12112_17_gram477 box12112_17_gram478
private theorem box12112_17_gram476_checked : box12112_17_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram475_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram476_run box12112_17_gram476_left_eq box12112_17_gram476_right_eq box12112_17_gram477_checked box12112_17_gram478_checked

private def box12112_17_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram475_right.bind (run row12112Orientation.signs 32 0xa3b8b263a3b2b372a352a152a2b8a3b6a8b5a2857285b873b5637563b263a6b276b2b372b362a2b8a8b57285b873b5637563b26376b2b372b36272857563b263b372b3626532))).map Grid.toRows)
private def box12112_17_gram479_run0 : Option (Grid 12) := box12112_17_gram479_run0Rows.map Grid.ofRows
private theorem box12112_17_gram479_run0_eq : (box12112_17_gram475_right.bind (run row12112Orientation.signs 32 0xa3b8b263a3b2b372a352a152a2b8a3b6a8b5a2857285b873b5637563b263a6b276b2b372b362a2b8a8b57285b873b5637563b26376b2b372b36272857563b263b372b3626532)) = box12112_17_gram479_run0 := by decide +kernel

private def box12112_17_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram479_run0.bind (run row12112Orientation.signs 3 0xa3b8b263a3b2))).map Grid.toRows)
private def box12112_17_gram479_run32 : Option (Grid 12) := box12112_17_gram479_run32Rows.map Grid.ofRows
private theorem box12112_17_gram479_run32_eq : (box12112_17_gram479_run0.bind (run row12112Orientation.signs 3 0xa3b8b263a3b2)) = box12112_17_gram479_run32 := by decide +kernel

private theorem box12112_17_gram479_run : box12112_17_gram475_right.bind (run row12112Orientation.signs 35 0xa3b8b263a3b2b372a352a152a2b8a3b6a8b5a2857285b873b5637563b263a6b276b2b372b362a2b8a8b57285b873b5637563b26376b2b372b36272857563b263b372b3626532) = box12112_17_gram479_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xa3b8b263a3b2b372a352a152a2b8a3b6a8b5a2857285b873b5637563b263a6b276b2b372b362a2b8a8b57285b873b5637563b26376b2b372b36272857563b263b372b3626532 box12112_17_gram479_run0_eq (box12112_17_gram479_run32_eq)

private def box12112_17_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram479_run32 0 0 2 8 (-172549276029680) false).map Grid.toRows)
private def box12112_17_gram479_left : Option (Grid 12) := box12112_17_gram479_leftRows.map Grid.ofRows
private theorem box12112_17_gram479_left_eq : splitChild? row12112Orientation.signs box12112_17_gram479_run32 0 0 2 8 (-172549276029680) false = box12112_17_gram479_left := by decide +kernel

private def box12112_17_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram479_run32 0 0 2 8 (-172549276029680) true).map Grid.toRows)
private def box12112_17_gram479_right : Option (Grid 12) := box12112_17_gram479_rightRows.map Grid.ofRows
private theorem box12112_17_gram479_right_eq : splitChild? row12112Orientation.signs box12112_17_gram479_run32 0 0 2 8 (-172549276029680) true = box12112_17_gram479_right := by decide +kernel

private def box12112_17_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram479_left.bind (run row12112Orientation.signs 7 0x51bab1a5b56351635382b132a132))).map Grid.toRows)
private def box12112_17_gram480_run0 : Option (Grid 12) := box12112_17_gram480_run0Rows.map Grid.ofRows
private theorem box12112_17_gram480_run0_eq : (box12112_17_gram479_left.bind (run row12112Orientation.signs 7 0x51bab1a5b56351635382b132a132)) = box12112_17_gram480_run0 := by decide +kernel

private theorem box12112_17_gram480_run : box12112_17_gram479_left.bind (run row12112Orientation.signs 7 0x51bab1a5b56351635382b132a132) = box12112_17_gram480_run0 :=
  box12112_17_gram480_run0_eq

def box12112_17_gram480 : Tree 12 := .close 7 0x51bab1a5b56351635382b132a132
private theorem box12112_17_gram480_checked : box12112_17_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram479_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram480_run (by decide +kernel)

private def box12112_17_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram479_right.bind (run row12112Orientation.signs 29 0xb365b5a3b372a321a3b8a2b8a8b5a285a86586b3b8738673b563b263b372a6327632a132a3b8a2b8a8b5a2857285b873b563b263a3b2b372b362))).map Grid.toRows)
private def box12112_17_gram481_run0 : Option (Grid 12) := box12112_17_gram481_run0Rows.map Grid.ofRows
private theorem box12112_17_gram481_run0_eq : (box12112_17_gram479_right.bind (run row12112Orientation.signs 29 0xb365b5a3b372a321a3b8a2b8a8b5a285a86586b3b8738673b563b263b372a6327632a132a3b8a2b8a8b5a2857285b873b563b263a3b2b372b362)) = box12112_17_gram481_run0 := by decide +kernel

private theorem box12112_17_gram481_run : box12112_17_gram479_right.bind (run row12112Orientation.signs 29 0xb365b5a3b372a321a3b8a2b8a8b5a285a86586b3b8738673b563b263b372a6327632a132a3b8a2b8a8b5a2857285b873b563b263a3b2b372b362) = box12112_17_gram481_run0 :=
  box12112_17_gram481_run0_eq

def box12112_17_gram481 : Tree 12 := .close 29 0xb365b5a3b372a321a3b8a2b8a8b5a285a86586b3b8738673b563b263b372a6327632a132a3b8a2b8a8b5a2857285b873b563b263a3b2b372b362
private theorem box12112_17_gram481_checked : box12112_17_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram479_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram481_run (by decide +kernel)

def box12112_17_gram479 : Tree 12 := .split 35 0xa3b8b263a3b2b372a352a152a2b8a3b6a8b5a2857285b873b5637563b263a6b276b2b372b362a2b8a8b57285b873b5637563b26376b2b372b36272857563b263b372b3626532 2 8 (-172549276029680) box12112_17_gram480 box12112_17_gram481
private theorem box12112_17_gram479_checked : box12112_17_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram475_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram479_run box12112_17_gram479_left_eq box12112_17_gram479_right_eq box12112_17_gram480_checked box12112_17_gram481_checked

def box12112_17_gram475 : Tree 12 := .split 11 0x7285b26376b2b372753242107283b263b37251322130 3 6 (52111280490072) box12112_17_gram476 box12112_17_gram479
private theorem box12112_17_gram475_checked : box12112_17_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram474_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram475_run box12112_17_gram475_left_eq box12112_17_gram475_right_eq box12112_17_gram476_checked box12112_17_gram479_checked

private def box12112_17_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram474_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1a251b321b1a57285a1949183b563b263b372a17293626532b1329271a251a721752151207285a1947583728391837183b2635382b3729362815275328132513292712130))).map Grid.toRows)
private def box12112_17_gram482_run0 : Option (Grid 12) := box12112_17_gram482_run0Rows.map Grid.ofRows
private theorem box12112_17_gram482_run0_eq : (box12112_17_gram474_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1a251b321b1a57285a1949183b563b263b372a17293626532b1329271a251a721752151207285a1947583728391837183b2635382b3729362815275328132513292712130)) = box12112_17_gram482_run0 := by decide +kernel

private def box12112_17_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram482_run0.bind (run row12112Orientation.signs 9 0x51bab1a5b563b372a152b132a2b1a251b321))).map Grid.toRows)
private def box12112_17_gram482_run32 : Option (Grid 12) := box12112_17_gram482_run32Rows.map Grid.ofRows
private theorem box12112_17_gram482_run32_eq : (box12112_17_gram482_run0.bind (run row12112Orientation.signs 9 0x51bab1a5b563b372a152b132a2b1a251b321)) = box12112_17_gram482_run32 := by decide +kernel

private theorem box12112_17_gram482_run : box12112_17_gram474_right.bind (run row12112Orientation.signs 41 0x51bab1a5b563b372a152b132a2b1a251b321b1a57285a1949183b563b263b372a17293626532b1329271a251a721752151207285a1947583728391837183b2635382b3729362815275328132513292712130) = box12112_17_gram482_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51bab1a5b563b372a152b132a2b1a251b321b1a57285a1949183b563b263b372a17293626532b1329271a251a721752151207285a1947583728391837183b2635382b3729362815275328132513292712130 box12112_17_gram482_run0_eq (box12112_17_gram482_run32_eq)

def box12112_17_gram482 : Tree 12 := .close 41 0x51bab1a5b563b372a152b132a2b1a251b321b1a57285a1949183b563b263b372a17293626532b1329271a251a721752151207285a1947583728391837183b2635382b3729362815275328132513292712130
private theorem box12112_17_gram482_checked : box12112_17_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram474_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram482_run (by decide +kernel)

def box12112_17_gram474 : Tree 12 := .split 17 0xb263b372b263b372b263b3727285b173b263b37275327285b2637532a28572855082 2 3 (35213042503222) box12112_17_gram475 box12112_17_gram482
private theorem box12112_17_gram474_checked : box12112_17_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram472_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram474_run box12112_17_gram474_left_eq box12112_17_gram474_right_eq box12112_17_gram475_checked box12112_17_gram482_checked

def box12112_17_gram472 : Tree 12 := .split 7 0x7563768351635162863265326132 2 8 (-184070452786756) box12112_17_gram473 box12112_17_gram474
private theorem box12112_17_gram472_checked : box12112_17_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram460_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram472_run box12112_17_gram472_left_eq box12112_17_gram472_right_eq box12112_17_gram473_checked box12112_17_gram474_checked

def box12112_17_gram460 : Tree 12 := .split 2 0x72832130 3 6 (40188086196931) box12112_17_gram461 box12112_17_gram472
private theorem box12112_17_gram460_checked : box12112_17_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram459_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram460_run box12112_17_gram460_left_eq box12112_17_gram460_right_eq box12112_17_gram461_checked box12112_17_gram472_checked

private def box12112_17_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram459_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram483_run0 : Option (Grid 12) := box12112_17_gram483_run0Rows.map Grid.ofRows
private theorem box12112_17_gram483_run0_eq : (box12112_17_gram459_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram483_run0 := by decide +kernel

private theorem box12112_17_gram483_run : box12112_17_gram459_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram483_run0 :=
  box12112_17_gram483_run0_eq

def box12112_17_gram483 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram483_checked : box12112_17_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram459_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram483_run (by decide +kernel)

def box12112_17_gram459 : Tree 12 := .split 0 0x0 2 3 (47652106818755) box12112_17_gram460 box12112_17_gram483
theorem box12112_17_gram459_checked : box12112_17_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram458_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram459_run box12112_17_gram459_left_eq box12112_17_gram459_right_eq box12112_17_gram460_checked box12112_17_gram483_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
