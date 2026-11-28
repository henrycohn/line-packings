module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram780_right.bind (run row12112Orientation.signs 6 0x5063b1625162653261326032))).map Grid.toRows)
private def box12112_29_gram814_run0 : Option (Grid 12) := box12112_29_gram814_run0Rows.map Grid.ofRows
private theorem box12112_29_gram814_run0_eq : (box12112_29_gram780_right.bind (run row12112Orientation.signs 6 0x5063b1625162653261326032)) = box12112_29_gram814_run0 := by decide +kernel

private theorem box12112_29_gram814_run : box12112_29_gram780_right.bind (run row12112Orientation.signs 6 0x5063b1625162653261326032) = box12112_29_gram814_run0 :=
  box12112_29_gram814_run0_eq

private def box12112_29_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram814_run0 0 0 2 8 (-141828560338007) false).map Grid.toRows)
private def box12112_29_gram814_left : Option (Grid 12) := box12112_29_gram814_leftRows.map Grid.ofRows
private theorem box12112_29_gram814_left_eq : splitChild? row12112Orientation.signs box12112_29_gram814_run0 0 0 2 8 (-141828560338007) false = box12112_29_gram814_left := by decide +kernel

private def box12112_29_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram814_run0 0 0 2 8 (-141828560338007) true).map Grid.toRows)
private def box12112_29_gram814_right : Option (Grid 12) := box12112_29_gram814_rightRows.map Grid.ofRows
private theorem box12112_29_gram814_right_eq : splitChild? row12112Orientation.signs box12112_29_gram814_run0 0 0 2 8 (-141828560338007) true = box12112_29_gram814_right := by decide +kernel

private theorem box12112_29_gram815_run : box12112_29_gram814_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram814_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram814_left

private def box12112_29_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram814_left 0 0 2 3 (65621689407878) false).map Grid.toRows)
private def box12112_29_gram815_left : Option (Grid 12) := box12112_29_gram815_leftRows.map Grid.ofRows
private theorem box12112_29_gram815_left_eq : splitChild? row12112Orientation.signs box12112_29_gram814_left 0 0 2 3 (65621689407878) false = box12112_29_gram815_left := by decide +kernel

private def box12112_29_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram814_left 0 0 2 3 (65621689407878) true).map Grid.toRows)
private def box12112_29_gram815_right : Option (Grid 12) := box12112_29_gram815_rightRows.map Grid.ofRows
private theorem box12112_29_gram815_right_eq : splitChild? row12112Orientation.signs box12112_29_gram814_left 0 0 2 3 (65621689407878) true = box12112_29_gram815_right := by decide +kernel

private def box12112_29_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram815_left.bind (run row12112Orientation.signs 12 0x728575217285927182317521728371838152813251322130))).map Grid.toRows)
private def box12112_29_gram816_run0 : Option (Grid 12) := box12112_29_gram816_run0Rows.map Grid.ofRows
private theorem box12112_29_gram816_run0_eq : (box12112_29_gram815_left.bind (run row12112Orientation.signs 12 0x728575217285927182317521728371838152813251322130)) = box12112_29_gram816_run0 := by decide +kernel

private theorem box12112_29_gram816_run : box12112_29_gram815_left.bind (run row12112Orientation.signs 12 0x728575217285927182317521728371838152813251322130) = box12112_29_gram816_run0 :=
  box12112_29_gram816_run0_eq

private def box12112_29_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram816_run0 0 0 3 6 (56621790610040) false).map Grid.toRows)
private def box12112_29_gram816_left : Option (Grid 12) := box12112_29_gram816_leftRows.map Grid.ofRows
private theorem box12112_29_gram816_left_eq : splitChild? row12112Orientation.signs box12112_29_gram816_run0 0 0 3 6 (56621790610040) false = box12112_29_gram816_left := by decide +kernel

private def box12112_29_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram816_run0 0 0 3 6 (56621790610040) true).map Grid.toRows)
private def box12112_29_gram816_right : Option (Grid 12) := box12112_29_gram816_rightRows.map Grid.ofRows
private theorem box12112_29_gram816_right_eq : splitChild? row12112Orientation.signs box12112_29_gram816_run0 0 0 3 6 (56621790610040) true = box12112_29_gram816_right := by decide +kernel

private def box12112_29_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram816_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b3724210b263b3724031b263b37243919183b263b37293629271a251a19491838673b263936276326132))).map Grid.toRows)
private def box12112_29_gram817_run0 : Option (Grid 12) := box12112_29_gram817_run0Rows.map Grid.ofRows
private theorem box12112_29_gram817_run0_eq : (box12112_29_gram816_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b3724210b263b3724031b263b37243919183b263b37293629271a251a19491838673b263936276326132)) = box12112_29_gram817_run0 := by decide +kernel

private theorem box12112_29_gram817_run : box12112_29_gram816_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b3724210b263b3724031b263b37243919183b263b37293629271a251a19491838673b263936276326132) = box12112_29_gram817_run0 :=
  box12112_29_gram817_run0_eq

private def box12112_29_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram817_run0 0 0 2 8 (-152781322364143) false).map Grid.toRows)
private def box12112_29_gram817_left : Option (Grid 12) := box12112_29_gram817_leftRows.map Grid.ofRows
private theorem box12112_29_gram817_left_eq : splitChild? row12112Orientation.signs box12112_29_gram817_run0 0 0 2 8 (-152781322364143) false = box12112_29_gram817_left := by decide +kernel

private def box12112_29_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram817_run0 0 0 2 8 (-152781322364143) true).map Grid.toRows)
private def box12112_29_gram817_right : Option (Grid 12) := box12112_29_gram817_rightRows.map Grid.ofRows
private theorem box12112_29_gram817_right_eq : splitChild? row12112Orientation.signs box12112_29_gram817_run0 0 0 2 8 (-152781322364143) true = box12112_29_gram817_right := by decide +kernel

private def box12112_29_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram817_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram818_run0 : Option (Grid 12) := box12112_29_gram818_run0Rows.map Grid.ofRows
private theorem box12112_29_gram818_run0_eq : (box12112_29_gram817_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram818_run0 := by decide +kernel

private theorem box12112_29_gram818_run : box12112_29_gram817_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram818_run0 :=
  box12112_29_gram818_run0_eq

def box12112_29_gram818 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram818_checked : box12112_29_gram818.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram817_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram818_run (by decide +kernel)

private def box12112_29_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram817_right.bind (run row12112Orientation.signs 32 0xb632b241b4214296b1a4b372a172b432b13243916451a251425154baa2b7928691838673b563b263b372936276326532b432713251324391a721928672859183b26342535382b37286328132))).map Grid.toRows)
private def box12112_29_gram819_run0 : Option (Grid 12) := box12112_29_gram819_run0Rows.map Grid.ofRows
private theorem box12112_29_gram819_run0_eq : (box12112_29_gram817_right.bind (run row12112Orientation.signs 32 0xb632b241b4214296b1a4b372a172b432b13243916451a251425154baa2b7928691838673b563b263b372936276326532b432713251324391a721928672859183b26342535382b37286328132)) = box12112_29_gram819_run0 := by decide +kernel

private def box12112_29_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram819_run0.bind (run row12112Orientation.signs 6 0xb632b241b4214296b1a4b372))).map Grid.toRows)
private def box12112_29_gram819_run32 : Option (Grid 12) := box12112_29_gram819_run32Rows.map Grid.ofRows
private theorem box12112_29_gram819_run32_eq : (box12112_29_gram819_run0.bind (run row12112Orientation.signs 6 0xb632b241b4214296b1a4b372)) = box12112_29_gram819_run32 := by decide +kernel

private theorem box12112_29_gram819_run : box12112_29_gram817_right.bind (run row12112Orientation.signs 38 0xb632b241b4214296b1a4b372a172b432b13243916451a251425154baa2b7928691838673b563b263b372936276326532b432713251324391a721928672859183b26342535382b37286328132) = box12112_29_gram819_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb632b241b4214296b1a4b372a172b432b13243916451a251425154baa2b7928691838673b563b263b372936276326532b432713251324391a721928672859183b26342535382b37286328132 box12112_29_gram819_run0_eq (box12112_29_gram819_run32_eq)

def box12112_29_gram819 : Tree 12 := .close 38 0xb632b241b4214296b1a4b372a172b432b13243916451a251425154baa2b7928691838673b563b263b372936276326532b432713251324391a721928672859183b26342535382b37286328132
private theorem box12112_29_gram819_checked : box12112_29_gram819.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram817_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram819_run (by decide +kernel)

def box12112_29_gram817 : Tree 12 := .split 26 0xb263b372b263b372b263b3724210b263b3724031b263b37243919183b263b37293629271a251a19491838673b263936276326132 2 8 (-152781322364143) box12112_29_gram818 box12112_29_gram819
private theorem box12112_29_gram817_checked : box12112_29_gram817.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram816_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram817_run box12112_29_gram817_left_eq box12112_29_gram817_right_eq box12112_29_gram818_checked box12112_29_gram819_checked

private theorem box12112_29_gram820_run : box12112_29_gram816_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram816_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram816_right

private def box12112_29_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram816_right 0 0 2 8 (-152781322364143) false).map Grid.toRows)
private def box12112_29_gram820_left : Option (Grid 12) := box12112_29_gram820_leftRows.map Grid.ofRows
private theorem box12112_29_gram820_left_eq : splitChild? row12112Orientation.signs box12112_29_gram816_right 0 0 2 8 (-152781322364143) false = box12112_29_gram820_left := by decide +kernel

private def box12112_29_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram816_right 0 0 2 8 (-152781322364143) true).map Grid.toRows)
private def box12112_29_gram820_right : Option (Grid 12) := box12112_29_gram820_rightRows.map Grid.ofRows
private theorem box12112_29_gram820_right_eq : splitChild? row12112Orientation.signs box12112_29_gram816_right 0 0 2 8 (-152781322364143) true = box12112_29_gram820_right := by decide +kernel

private def box12112_29_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram820_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram821_run0 : Option (Grid 12) := box12112_29_gram821_run0Rows.map Grid.ofRows
private theorem box12112_29_gram821_run0_eq : (box12112_29_gram820_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram821_run0 := by decide +kernel

private theorem box12112_29_gram821_run : box12112_29_gram820_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram821_run0 :=
  box12112_29_gram821_run0_eq

def box12112_29_gram821 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram821_checked : box12112_29_gram821.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram820_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram821_run (by decide +kernel)

private def box12112_29_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram820_right.bind (run row12112Orientation.signs 7 0xb263b372b263b3727285b2635382))).map Grid.toRows)
private def box12112_29_gram822_run0 : Option (Grid 12) := box12112_29_gram822_run0Rows.map Grid.ofRows
private theorem box12112_29_gram822_run0_eq : (box12112_29_gram820_right.bind (run row12112Orientation.signs 7 0xb263b372b263b3727285b2635382)) = box12112_29_gram822_run0 := by decide +kernel

private theorem box12112_29_gram822_run : box12112_29_gram820_right.bind (run row12112Orientation.signs 7 0xb263b372b263b3727285b2635382) = box12112_29_gram822_run0 :=
  box12112_29_gram822_run0_eq

private def box12112_29_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram822_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram822_left : Option (Grid 12) := box12112_29_gram822_leftRows.map Grid.ofRows
private theorem box12112_29_gram822_left_eq : splitChild? row12112Orientation.signs box12112_29_gram822_run0 0 0 2 3 (59572595283871) false = box12112_29_gram822_left := by decide +kernel

private def box12112_29_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram822_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram822_right : Option (Grid 12) := box12112_29_gram822_rightRows.map Grid.ofRows
private theorem box12112_29_gram822_right_eq : splitChild? row12112Orientation.signs box12112_29_gram822_run0 0 0 2 3 (59572595283871) true = box12112_29_gram822_right := by decide +kernel

private def box12112_29_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram822_left.bind (run row12112Orientation.signs 14 0x51bab1a5a1949183b563b372b17293626532b1328132713251322130))).map Grid.toRows)
private def box12112_29_gram823_run0 : Option (Grid 12) := box12112_29_gram823_run0Rows.map Grid.ofRows
private theorem box12112_29_gram823_run0_eq : (box12112_29_gram822_left.bind (run row12112Orientation.signs 14 0x51bab1a5a1949183b563b372b17293626532b1328132713251322130)) = box12112_29_gram823_run0 := by decide +kernel

private theorem box12112_29_gram823_run : box12112_29_gram822_left.bind (run row12112Orientation.signs 14 0x51bab1a5a1949183b563b372b17293626532b1328132713251322130) = box12112_29_gram823_run0 :=
  box12112_29_gram823_run0_eq

def box12112_29_gram823 : Tree 12 := .close 14 0x51bab1a5a1949183b563b372b17293626532b1328132713251322130
private theorem box12112_29_gram823_checked : box12112_29_gram823.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram822_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram823_run (by decide +kernel)

private def box12112_29_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram822_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram824_run0 : Option (Grid 12) := box12112_29_gram824_run0Rows.map Grid.ofRows
private theorem box12112_29_gram824_run0_eq : (box12112_29_gram822_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram824_run0 := by decide +kernel

private theorem box12112_29_gram824_run : box12112_29_gram822_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram824_run0 :=
  box12112_29_gram824_run0_eq

def box12112_29_gram824 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram824_checked : box12112_29_gram824.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram822_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram824_run (by decide +kernel)

def box12112_29_gram822 : Tree 12 := .split 7 0xb263b372b263b3727285b2635382 2 3 (59572595283871) box12112_29_gram823 box12112_29_gram824
private theorem box12112_29_gram822_checked : box12112_29_gram822.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram820_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram822_run box12112_29_gram822_left_eq box12112_29_gram822_right_eq box12112_29_gram823_checked box12112_29_gram824_checked

def box12112_29_gram820 : Tree 12 := .split 0 0x0 2 8 (-152781322364143) box12112_29_gram821 box12112_29_gram822
private theorem box12112_29_gram820_checked : box12112_29_gram820.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram816_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram820_run box12112_29_gram820_left_eq box12112_29_gram820_right_eq box12112_29_gram821_checked box12112_29_gram822_checked

def box12112_29_gram816 : Tree 12 := .split 12 0x728575217285927182317521728371838152813251322130 3 6 (56621790610040) box12112_29_gram817 box12112_29_gram820
private theorem box12112_29_gram816_checked : box12112_29_gram816.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram815_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram816_run box12112_29_gram816_left_eq box12112_29_gram816_right_eq box12112_29_gram817_checked box12112_29_gram820_checked

private def box12112_29_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram815_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram825_run0 : Option (Grid 12) := box12112_29_gram825_run0Rows.map Grid.ofRows
private theorem box12112_29_gram825_run0_eq : (box12112_29_gram815_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram825_run0 := by decide +kernel

private theorem box12112_29_gram825_run : box12112_29_gram815_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram825_run0 :=
  box12112_29_gram825_run0_eq

def box12112_29_gram825 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram825_checked : box12112_29_gram825.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram815_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram825_run (by decide +kernel)

def box12112_29_gram815 : Tree 12 := .split 0 0x0 2 3 (65621689407878) box12112_29_gram816 box12112_29_gram825
private theorem box12112_29_gram815_checked : box12112_29_gram815.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram814_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram815_run box12112_29_gram815_left_eq box12112_29_gram815_right_eq box12112_29_gram816_checked box12112_29_gram825_checked

private theorem box12112_29_gram826_run : box12112_29_gram814_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram814_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram814_right

private def box12112_29_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram814_right 0 0 2 3 (65621689407878) false).map Grid.toRows)
private def box12112_29_gram826_left : Option (Grid 12) := box12112_29_gram826_leftRows.map Grid.ofRows
private theorem box12112_29_gram826_left_eq : splitChild? row12112Orientation.signs box12112_29_gram814_right 0 0 2 3 (65621689407878) false = box12112_29_gram826_left := by decide +kernel

private def box12112_29_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram814_right 0 0 2 3 (65621689407878) true).map Grid.toRows)
private def box12112_29_gram826_right : Option (Grid 12) := box12112_29_gram826_rightRows.map Grid.ofRows
private theorem box12112_29_gram826_right_eq : splitChild? row12112Orientation.signs box12112_29_gram814_right 0 0 2 3 (65621689407878) true = box12112_29_gram826_right := by decide +kernel

private def box12112_29_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram826_left.bind (run row12112Orientation.signs 8 0x92717285752172857521728351322130))).map Grid.toRows)
private def box12112_29_gram827_run0 : Option (Grid 12) := box12112_29_gram827_run0Rows.map Grid.ofRows
private theorem box12112_29_gram827_run0_eq : (box12112_29_gram826_left.bind (run row12112Orientation.signs 8 0x92717285752172857521728351322130)) = box12112_29_gram827_run0 := by decide +kernel

private theorem box12112_29_gram827_run : box12112_29_gram826_left.bind (run row12112Orientation.signs 8 0x92717285752172857521728351322130) = box12112_29_gram827_run0 :=
  box12112_29_gram827_run0_eq

private def box12112_29_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram827_run0 0 0 3 6 (56621790610040) false).map Grid.toRows)
private def box12112_29_gram827_left : Option (Grid 12) := box12112_29_gram827_leftRows.map Grid.ofRows
private theorem box12112_29_gram827_left_eq : splitChild? row12112Orientation.signs box12112_29_gram827_run0 0 0 3 6 (56621790610040) false = box12112_29_gram827_left := by decide +kernel

private def box12112_29_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram827_run0 0 0 3 6 (56621790610040) true).map Grid.toRows)
private def box12112_29_gram827_right : Option (Grid 12) := box12112_29_gram827_rightRows.map Grid.ofRows
private theorem box12112_29_gram827_right_eq : splitChild? row12112Orientation.signs box12112_29_gram827_run0 0 0 3 6 (56621790610040) true = box12112_29_gram827_right := by decide +kernel

private def box12112_29_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram827_left.bind (run row12112Orientation.signs 5 0x72857563768365326132))).map Grid.toRows)
private def box12112_29_gram828_run0 : Option (Grid 12) := box12112_29_gram828_run0Rows.map Grid.ofRows
private theorem box12112_29_gram828_run0_eq : (box12112_29_gram827_left.bind (run row12112Orientation.signs 5 0x72857563768365326132)) = box12112_29_gram828_run0 := by decide +kernel

private theorem box12112_29_gram828_run : box12112_29_gram827_left.bind (run row12112Orientation.signs 5 0x72857563768365326132) = box12112_29_gram828_run0 :=
  box12112_29_gram828_run0_eq

private def box12112_29_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram828_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram828_left : Option (Grid 12) := box12112_29_gram828_leftRows.map Grid.ofRows
private theorem box12112_29_gram828_left_eq : splitChild? row12112Orientation.signs box12112_29_gram828_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram828_left := by decide +kernel

private def box12112_29_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram828_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram828_right : Option (Grid 12) := box12112_29_gram828_rightRows.map Grid.ofRows
private theorem box12112_29_gram828_right_eq : splitChild? row12112Orientation.signs box12112_29_gram828_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram828_right := by decide +kernel

private def box12112_29_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram828_left.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b26372859183b37293627521728572837183b26381528132))).map Grid.toRows)
private def box12112_29_gram829_run0 : Option (Grid 12) := box12112_29_gram829_run0Rows.map Grid.ofRows
private theorem box12112_29_gram829_run0_eq : (box12112_29_gram828_left.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b26372859183b37293627521728572837183b26381528132)) = box12112_29_gram829_run0 := by decide +kernel

private theorem box12112_29_gram829_run : box12112_29_gram828_left.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b26372859183b37293627521728572837183b26381528132) = box12112_29_gram829_run0 :=
  box12112_29_gram829_run0_eq

private def box12112_29_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram829_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram829_left : Option (Grid 12) := box12112_29_gram829_leftRows.map Grid.ofRows
private theorem box12112_29_gram829_left_eq : splitChild? row12112Orientation.signs box12112_29_gram829_run0 0 0 2 3 (59572595283871) false = box12112_29_gram829_left := by decide +kernel

private def box12112_29_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram829_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram829_right : Option (Grid 12) := box12112_29_gram829_rightRows.map Grid.ofRows
private theorem box12112_29_gram829_right_eq : splitChild? row12112Orientation.signs box12112_29_gram829_run0 0 0 2 3 (59572595283871) true = box12112_29_gram829_right := by decide +kernel

private def box12112_29_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram829_left.bind (run row12112Orientation.signs 25 0xb1a4a152b432a2b1432142a5a152b132a2b1439154614210b1a5a194b563b263b372936291626532b1326132513292712130))).map Grid.toRows)
private def box12112_29_gram830_run0 : Option (Grid 12) := box12112_29_gram830_run0Rows.map Grid.ofRows
private theorem box12112_29_gram830_run0_eq : (box12112_29_gram829_left.bind (run row12112Orientation.signs 25 0xb1a4a152b432a2b1432142a5a152b132a2b1439154614210b1a5a194b563b263b372936291626532b1326132513292712130)) = box12112_29_gram830_run0 := by decide +kernel

private theorem box12112_29_gram830_run : box12112_29_gram829_left.bind (run row12112Orientation.signs 25 0xb1a4a152b432a2b1432142a5a152b132a2b1439154614210b1a5a194b563b263b372936291626532b1326132513292712130) = box12112_29_gram830_run0 :=
  box12112_29_gram830_run0_eq

def box12112_29_gram830 : Tree 12 := .close 25 0xb1a4a152b432a2b1432142a5a152b132a2b1439154614210b1a5a194b563b263b372936291626532b1326132513292712130
private theorem box12112_29_gram830_checked : box12112_29_gram830.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram829_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram830_run (by decide +kernel)

private def box12112_29_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram829_right.bind (run row12112Orientation.signs 21 0x51bab1a4b563a152b432a2b14391b3214210b1a5a1949183b563b26342539362b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram831_run0 : Option (Grid 12) := box12112_29_gram831_run0Rows.map Grid.ofRows
private theorem box12112_29_gram831_run0_eq : (box12112_29_gram829_right.bind (run row12112Orientation.signs 21 0x51bab1a4b563a152b432a2b14391b3214210b1a5a1949183b563b26342539362b1328132513292712130)) = box12112_29_gram831_run0 := by decide +kernel

private theorem box12112_29_gram831_run : box12112_29_gram829_right.bind (run row12112Orientation.signs 21 0x51bab1a4b563a152b432a2b14391b3214210b1a5a1949183b563b26342539362b1328132513292712130) = box12112_29_gram831_run0 :=
  box12112_29_gram831_run0_eq

def box12112_29_gram831 : Tree 12 := .close 21 0x51bab1a4b563a152b432a2b14391b3214210b1a5a1949183b563b26342539362b1328132513292712130
private theorem box12112_29_gram831_checked : box12112_29_gram831.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram829_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram831_run (by decide +kernel)

def box12112_29_gram829 : Tree 12 := .split 19 0xb372b263b372b263b372b263b372b26372859183b37293627521728572837183b26381528132 2 3 (59572595283871) box12112_29_gram830 box12112_29_gram831
private theorem box12112_29_gram829_checked : box12112_29_gram829.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram828_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram829_run box12112_29_gram829_left_eq box12112_29_gram829_right_eq box12112_29_gram830_checked box12112_29_gram831_checked

private def box12112_29_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram828_right.bind (run row12112Orientation.signs 19 0xa285a8b5b863b563b263b372b263b3728163863292718673b263b372763271327283b2635382))).map Grid.toRows)
private def box12112_29_gram832_run0 : Option (Grid 12) := box12112_29_gram832_run0Rows.map Grid.ofRows
private theorem box12112_29_gram832_run0_eq : (box12112_29_gram828_right.bind (run row12112Orientation.signs 19 0xa285a8b5b863b563b263b372b263b3728163863292718673b263b372763271327283b2635382)) = box12112_29_gram832_run0 := by decide +kernel

private theorem box12112_29_gram832_run : box12112_29_gram828_right.bind (run row12112Orientation.signs 19 0xa285a8b5b863b563b263b372b263b3728163863292718673b263b372763271327283b2635382) = box12112_29_gram832_run0 :=
  box12112_29_gram832_run0_eq

private def box12112_29_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram832_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram832_left : Option (Grid 12) := box12112_29_gram832_leftRows.map Grid.ofRows
private theorem box12112_29_gram832_left_eq : splitChild? row12112Orientation.signs box12112_29_gram832_run0 0 0 2 3 (59572595283871) false = box12112_29_gram832_left := by decide +kernel

private def box12112_29_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram832_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram832_right : Option (Grid 12) := box12112_29_gram832_rightRows.map Grid.ofRows
private theorem box12112_29_gram832_right_eq : splitChild? row12112Orientation.signs box12112_29_gram832_run0 0 0 2 3 (59572595283871) true = box12112_29_gram832_right := by decide +kernel

private def box12112_29_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram832_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563538251829162b132813261322130))).map Grid.toRows)
private def box12112_29_gram833_run0 : Option (Grid 12) := box12112_29_gram833_run0Rows.map Grid.ofRows
private theorem box12112_29_gram833_run0_eq : (box12112_29_gram832_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563538251829162b132813261322130)) = box12112_29_gram833_run0 := by decide +kernel

private theorem box12112_29_gram833_run : box12112_29_gram832_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563538251829162b132813261322130) = box12112_29_gram833_run0 :=
  box12112_29_gram833_run0_eq

def box12112_29_gram833 : Tree 12 := .close 10 0xb1a5a194b563538251829162b132813261322130
private theorem box12112_29_gram833_checked : box12112_29_gram833.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram832_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram833_run (by decide +kernel)

private def box12112_29_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram832_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538251829162a1526532b1328132613251322130))).map Grid.toRows)
private def box12112_29_gram834_run0 : Option (Grid 12) := box12112_29_gram834_run0Rows.map Grid.ofRows
private theorem box12112_29_gram834_run0_eq : (box12112_29_gram832_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538251829162a1526532b1328132613251322130)) = box12112_29_gram834_run0 := by decide +kernel

private theorem box12112_29_gram834_run : box12112_29_gram832_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538251829162a1526532b1328132613251322130) = box12112_29_gram834_run0 :=
  box12112_29_gram834_run0_eq

def box12112_29_gram834 : Tree 12 := .close 14 0x51bab1a5a194b563538251829162a1526532b1328132613251322130
private theorem box12112_29_gram834_checked : box12112_29_gram834.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram832_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram834_run (by decide +kernel)

def box12112_29_gram832 : Tree 12 := .split 19 0xa285a8b5b863b563b263b372b263b3728163863292718673b263b372763271327283b2635382 2 3 (59572595283871) box12112_29_gram833 box12112_29_gram834
private theorem box12112_29_gram832_checked : box12112_29_gram832.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram828_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram832_run box12112_29_gram832_left_eq box12112_29_gram832_right_eq box12112_29_gram833_checked box12112_29_gram834_checked

def box12112_29_gram828 : Tree 12 := .split 5 0x72857563768365326132 2 8 (-130578416770590) box12112_29_gram829 box12112_29_gram832
private theorem box12112_29_gram828_checked : box12112_29_gram828.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram827_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram828_run box12112_29_gram828_left_eq box12112_29_gram828_right_eq box12112_29_gram829_checked box12112_29_gram832_checked

private def box12112_29_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram827_right.bind (run row12112Orientation.signs 5 0x72857563768391626132))).map Grid.toRows)
private def box12112_29_gram835_run0 : Option (Grid 12) := box12112_29_gram835_run0Rows.map Grid.ofRows
private theorem box12112_29_gram835_run0_eq : (box12112_29_gram827_right.bind (run row12112Orientation.signs 5 0x72857563768391626132)) = box12112_29_gram835_run0 := by decide +kernel

private theorem box12112_29_gram835_run : box12112_29_gram827_right.bind (run row12112Orientation.signs 5 0x72857563768391626132) = box12112_29_gram835_run0 :=
  box12112_29_gram835_run0_eq

private def box12112_29_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram835_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram835_left : Option (Grid 12) := box12112_29_gram835_leftRows.map Grid.ofRows
private theorem box12112_29_gram835_left_eq : splitChild? row12112Orientation.signs box12112_29_gram835_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram835_left := by decide +kernel

private def box12112_29_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram835_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram835_right : Option (Grid 12) := box12112_29_gram835_rightRows.map Grid.ofRows
private theorem box12112_29_gram835_right_eq : splitChild? row12112Orientation.signs box12112_29_gram835_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram835_right := by decide +kernel

private def box12112_29_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram835_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b37271327285b263b37275217285b2637132752172857283))).map Grid.toRows)
private def box12112_29_gram836_run0 : Option (Grid 12) := box12112_29_gram836_run0Rows.map Grid.ofRows
private theorem box12112_29_gram836_run0_eq : (box12112_29_gram835_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b37271327285b263b37275217285b2637132752172857283)) = box12112_29_gram836_run0 := by decide +kernel

private theorem box12112_29_gram836_run : box12112_29_gram835_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b37271327285b263b37275217285b2637132752172857283) = box12112_29_gram836_run0 :=
  box12112_29_gram836_run0_eq

private def box12112_29_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram836_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram836_left : Option (Grid 12) := box12112_29_gram836_leftRows.map Grid.ofRows
private theorem box12112_29_gram836_left_eq : splitChild? row12112Orientation.signs box12112_29_gram836_run0 0 0 2 3 (59572595283871) false = box12112_29_gram836_left := by decide +kernel

private def box12112_29_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram836_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram836_right : Option (Grid 12) := box12112_29_gram836_rightRows.map Grid.ofRows
private theorem box12112_29_gram836_right_eq : splitChild? row12112Orientation.signs box12112_29_gram836_run0 0 0 2 3 (59572595283871) true = box12112_29_gram836_right := by decide +kernel

private def box12112_29_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram836_left.bind (run row12112Orientation.signs 32 0xba32a2b1a351a2513251a321532151baa3b8a3b6a8b5b1a5b873b563b372a152a632a2b1a251b321a3b6b1a5a1947283b563b263b37291626532b1326132513292712130))).map Grid.toRows)
private def box12112_29_gram837_run0 : Option (Grid 12) := box12112_29_gram837_run0Rows.map Grid.ofRows
private theorem box12112_29_gram837_run0_eq : (box12112_29_gram836_left.bind (run row12112Orientation.signs 32 0xba32a2b1a351a2513251a321532151baa3b8a3b6a8b5b1a5b873b563b372a152a632a2b1a251b321a3b6b1a5a1947283b563b263b37291626532b1326132513292712130)) = box12112_29_gram837_run0 := by decide +kernel

private def box12112_29_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram837_run0.bind (run row12112Orientation.signs 2 0xba32a2b1))).map Grid.toRows)
private def box12112_29_gram837_run32 : Option (Grid 12) := box12112_29_gram837_run32Rows.map Grid.ofRows
private theorem box12112_29_gram837_run32_eq : (box12112_29_gram837_run0.bind (run row12112Orientation.signs 2 0xba32a2b1)) = box12112_29_gram837_run32 := by decide +kernel

private theorem box12112_29_gram837_run : box12112_29_gram836_left.bind (run row12112Orientation.signs 34 0xba32a2b1a351a2513251a321532151baa3b8a3b6a8b5b1a5b873b563b372a152a632a2b1a251b321a3b6b1a5a1947283b563b263b37291626532b1326132513292712130) = box12112_29_gram837_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xba32a2b1a351a2513251a321532151baa3b8a3b6a8b5b1a5b873b563b372a152a632a2b1a251b321a3b6b1a5a1947283b563b263b37291626532b1326132513292712130 box12112_29_gram837_run0_eq (box12112_29_gram837_run32_eq)

def box12112_29_gram837 : Tree 12 := .close 34 0xba32a2b1a351a2513251a321532151baa3b8a3b6a8b5b1a5b873b563b372a152a632a2b1a251b321a3b6b1a5a1947283b563b263b37291626532b1326132513292712130
private theorem box12112_29_gram837_checked : box12112_29_gram837.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram836_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram837_run (by decide +kernel)

private def box12112_29_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram836_right.bind (run row12112Orientation.signs 32 0x217371b2b142b43242b14251432154ba51ba42a5b1a5b563b372a152b432b132a2b143915461b3214210b1a5a194b563b2634253b372936291626532b1326132513292712130))).map Grid.toRows)
private def box12112_29_gram838_run0 : Option (Grid 12) := box12112_29_gram838_run0Rows.map Grid.ofRows
private theorem box12112_29_gram838_run0_eq : (box12112_29_gram836_right.bind (run row12112Orientation.signs 32 0x217371b2b142b43242b14251432154ba51ba42a5b1a5b563b372a152b432b132a2b143915461b3214210b1a5a194b563b2634253b372936291626532b1326132513292712130)) = box12112_29_gram838_run0 := by decide +kernel

private def box12112_29_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram838_run0.bind (run row12112Orientation.signs 3 0x217371b2b142))).map Grid.toRows)
private def box12112_29_gram838_run32 : Option (Grid 12) := box12112_29_gram838_run32Rows.map Grid.ofRows
private theorem box12112_29_gram838_run32_eq : (box12112_29_gram838_run0.bind (run row12112Orientation.signs 3 0x217371b2b142)) = box12112_29_gram838_run32 := by decide +kernel

private theorem box12112_29_gram838_run : box12112_29_gram836_right.bind (run row12112Orientation.signs 35 0x217371b2b142b43242b14251432154ba51ba42a5b1a5b563b372a152b432b132a2b143915461b3214210b1a5a194b563b2634253b372936291626532b1326132513292712130) = box12112_29_gram838_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x217371b2b142b43242b14251432154ba51ba42a5b1a5b563b372a152b432b132a2b143915461b3214210b1a5a194b563b2634253b372936291626532b1326132513292712130 box12112_29_gram838_run0_eq (box12112_29_gram838_run32_eq)

def box12112_29_gram838 : Tree 12 := .close 35 0x217371b2b142b43242b14251432154ba51ba42a5b1a5b563b372a152b432b132a2b143915461b3214210b1a5a194b563b2634253b372936291626532b1326132513292712130
private theorem box12112_29_gram838_checked : box12112_29_gram838.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram836_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram838_run (by decide +kernel)

def box12112_29_gram836 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b37271327285b263b37275217285b2637132752172857283 2 3 (59572595283871) box12112_29_gram837 box12112_29_gram838
private theorem box12112_29_gram836_checked : box12112_29_gram836.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram835_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram836_run box12112_29_gram836_left_eq box12112_29_gram836_right_eq box12112_29_gram837_checked box12112_29_gram838_checked

private def box12112_29_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram835_right.bind (run row12112Orientation.signs 32 0xb142b432423143214310429643b2b132648140314296846543b2b372648142515496b263b37281326451549695869286b2638163b3728632867376326532513242857283b2635382))).map Grid.toRows)
private def box12112_29_gram839_run0 : Option (Grid 12) := box12112_29_gram839_run0Rows.map Grid.ofRows
private theorem box12112_29_gram839_run0_eq : (box12112_29_gram835_right.bind (run row12112Orientation.signs 32 0xb142b432423143214310429643b2b132648140314296846543b2b372648142515496b263b37281326451549695869286b2638163b3728632867376326532513242857283b2635382)) = box12112_29_gram839_run0 := by decide +kernel

private def box12112_29_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram839_run0.bind (run row12112Orientation.signs 4 0xb142b43242314321))).map Grid.toRows)
private def box12112_29_gram839_run32 : Option (Grid 12) := box12112_29_gram839_run32Rows.map Grid.ofRows
private theorem box12112_29_gram839_run32_eq : (box12112_29_gram839_run0.bind (run row12112Orientation.signs 4 0xb142b43242314321)) = box12112_29_gram839_run32 := by decide +kernel

private theorem box12112_29_gram839_run : box12112_29_gram835_right.bind (run row12112Orientation.signs 36 0xb142b432423143214310429643b2b132648140314296846543b2b372648142515496b263b37281326451549695869286b2638163b3728632867376326532513242857283b2635382) = box12112_29_gram839_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb142b432423143214310429643b2b132648140314296846543b2b372648142515496b263b37281326451549695869286b2638163b3728632867376326532513242857283b2635382 box12112_29_gram839_run0_eq (box12112_29_gram839_run32_eq)

def box12112_29_gram839 : Tree 12 := .close 36 0xb142b432423143214310429643b2b132648140314296846543b2b372648142515496b263b37281326451549695869286b2638163b3728632867376326532513242857283b2635382
private theorem box12112_29_gram839_checked : box12112_29_gram839.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram835_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram839_run (by decide +kernel)

def box12112_29_gram835 : Tree 12 := .split 5 0x72857563768391626132 2 8 (-130578416770590) box12112_29_gram836 box12112_29_gram839
private theorem box12112_29_gram835_checked : box12112_29_gram835.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram827_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram835_run box12112_29_gram835_left_eq box12112_29_gram835_right_eq box12112_29_gram836_checked box12112_29_gram839_checked

def box12112_29_gram827 : Tree 12 := .split 8 0x92717285752172857521728351322130 3 6 (56621790610040) box12112_29_gram828 box12112_29_gram835
private theorem box12112_29_gram827_checked : box12112_29_gram827.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram826_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram827_run box12112_29_gram827_left_eq box12112_29_gram827_right_eq box12112_29_gram828_checked box12112_29_gram835_checked

private def box12112_29_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram826_right.bind (run row12112Orientation.signs 15 0x927172857521728575214210728371834253b16281528132513250322130))).map Grid.toRows)
private def box12112_29_gram840_run0 : Option (Grid 12) := box12112_29_gram840_run0Rows.map Grid.ofRows
private theorem box12112_29_gram840_run0_eq : (box12112_29_gram826_right.bind (run row12112Orientation.signs 15 0x927172857521728575214210728371834253b16281528132513250322130)) = box12112_29_gram840_run0 := by decide +kernel

private theorem box12112_29_gram840_run : box12112_29_gram826_right.bind (run row12112Orientation.signs 15 0x927172857521728575214210728371834253b16281528132513250322130) = box12112_29_gram840_run0 :=
  box12112_29_gram840_run0_eq

private def box12112_29_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram840_run0 0 0 3 6 (56621790610040) false).map Grid.toRows)
private def box12112_29_gram840_left : Option (Grid 12) := box12112_29_gram840_leftRows.map Grid.ofRows
private theorem box12112_29_gram840_left_eq : splitChild? row12112Orientation.signs box12112_29_gram840_run0 0 0 3 6 (56621790610040) false = box12112_29_gram840_left := by decide +kernel

private def box12112_29_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram840_run0 0 0 3 6 (56621790610040) true).map Grid.toRows)
private def box12112_29_gram840_right : Option (Grid 12) := box12112_29_gram840_rightRows.map Grid.ofRows
private theorem box12112_29_gram840_right_eq : splitChild? row12112Orientation.signs box12112_29_gram840_run0 0 0 3 6 (56621790610040) true = box12112_29_gram840_right := by decide +kernel

private def box12112_29_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram840_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3728673b2639362763261326032))).map Grid.toRows)
private def box12112_29_gram841_run0 : Option (Grid 12) := box12112_29_gram841_run0Rows.map Grid.ofRows
private theorem box12112_29_gram841_run0_eq : (box12112_29_gram840_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3728673b2639362763261326032)) = box12112_29_gram841_run0 := by decide +kernel

private theorem box12112_29_gram841_run : box12112_29_gram840_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3728673b2639362763261326032) = box12112_29_gram841_run0 :=
  box12112_29_gram841_run0_eq

private def box12112_29_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram841_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram841_left : Option (Grid 12) := box12112_29_gram841_leftRows.map Grid.ofRows
private theorem box12112_29_gram841_left_eq : splitChild? row12112Orientation.signs box12112_29_gram841_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram841_left := by decide +kernel

private def box12112_29_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram841_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram841_right : Option (Grid 12) := box12112_29_gram841_rightRows.map Grid.ofRows
private theorem box12112_29_gram841_right_eq : splitChild? row12112Orientation.signs box12112_29_gram841_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram841_right := by decide +kernel

private def box12112_29_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram841_left.bind (run row12112Orientation.signs 32 0xb142b1324251b241b42154ba42969286b563b263b372b172b432439164514251869054ba9183b563b263b37293629062b4324391927190719286978391838673b2637063b3729362763265325132927192867285728391837183b26342535382b3728152805286328132))).map Grid.toRows)
private def box12112_29_gram842_run0 : Option (Grid 12) := box12112_29_gram842_run0Rows.map Grid.ofRows
private theorem box12112_29_gram842_run0_eq : (box12112_29_gram841_left.bind (run row12112Orientation.signs 32 0xb142b1324251b241b42154ba42969286b563b263b372b172b432439164514251869054ba9183b563b263b37293629062b4324391927190719286978391838673b2637063b3729362763265325132927192867285728391837183b26342535382b3728152805286328132)) = box12112_29_gram842_run0 := by decide +kernel

private def box12112_29_gram842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram842_run0.bind (run row12112Orientation.signs 21 0xb142b1324251b241b42154ba42969286b563b263b372b172b432439164514251869054ba9183b563b263))).map Grid.toRows)
private def box12112_29_gram842_run32 : Option (Grid 12) := box12112_29_gram842_run32Rows.map Grid.ofRows
private theorem box12112_29_gram842_run32_eq : (box12112_29_gram842_run0.bind (run row12112Orientation.signs 21 0xb142b1324251b241b42154ba42969286b563b263b372b172b432439164514251869054ba9183b563b263)) = box12112_29_gram842_run32 := by decide +kernel

private theorem box12112_29_gram842_run : box12112_29_gram841_left.bind (run row12112Orientation.signs 53 0xb142b1324251b241b42154ba42969286b563b263b372b172b432439164514251869054ba9183b563b263b37293629062b4324391927190719286978391838673b2637063b3729362763265325132927192867285728391837183b26342535382b3728152805286328132) = box12112_29_gram842_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb142b1324251b241b42154ba42969286b563b263b372b172b432439164514251869054ba9183b563b263b37293629062b4324391927190719286978391838673b2637063b3729362763265325132927192867285728391837183b26342535382b3728152805286328132 box12112_29_gram842_run0_eq (box12112_29_gram842_run32_eq)

def box12112_29_gram842 : Tree 12 := .close 53 0xb142b1324251b241b42154ba42969286b563b263b372b172b432439164514251869054ba9183b563b263b37293629062b4324391927190719286978391838673b2637063b3729362763265325132927192867285728391837183b26342535382b3728152805286328132
private theorem box12112_29_gram842_checked : box12112_29_gram842.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram841_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram842_run (by decide +kernel)

private def box12112_29_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram841_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_29_gram843_run0 : Option (Grid 12) := box12112_29_gram843_run0Rows.map Grid.ofRows
private theorem box12112_29_gram843_run0_eq : (box12112_29_gram841_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_29_gram843_run0 := by decide +kernel

private theorem box12112_29_gram843_run : box12112_29_gram841_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_29_gram843_run0 :=
  box12112_29_gram843_run0_eq

private def box12112_29_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram843_run0 0 0 2 3 (71670783531884) false).map Grid.toRows)
private def box12112_29_gram843_left : Option (Grid 12) := box12112_29_gram843_leftRows.map Grid.ofRows
private theorem box12112_29_gram843_left_eq : splitChild? row12112Orientation.signs box12112_29_gram843_run0 0 0 2 3 (71670783531884) false = box12112_29_gram843_left := by decide +kernel

private def box12112_29_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram843_run0 0 0 2 3 (71670783531884) true).map Grid.toRows)
private def box12112_29_gram843_right : Option (Grid 12) := box12112_29_gram843_rightRows.map Grid.ofRows
private theorem box12112_29_gram843_right_eq : splitChild? row12112Orientation.signs box12112_29_gram843_run0 0 0 2 3 (71670783531884) true = box12112_29_gram843_right := by decide +kernel

private def box12112_29_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram843_left.bind (run row12112Orientation.signs 32 0x21b442b3b463b2634263b432b132436164514351425154bab372b172b4324321b563b2634253b3724391546172839183b263b372936265328132613251322130))).map Grid.toRows)
private def box12112_29_gram844_run0 : Option (Grid 12) := box12112_29_gram844_run0Rows.map Grid.ofRows
private theorem box12112_29_gram844_run0_eq : (box12112_29_gram843_left.bind (run row12112Orientation.signs 32 0x21b442b3b463b2634263b432b132436164514351425154bab372b172b4324321b563b2634253b3724391546172839183b263b372936265328132613251322130)) = box12112_29_gram844_run0 := by decide +kernel

private theorem box12112_29_gram844_run : box12112_29_gram843_left.bind (run row12112Orientation.signs 32 0x21b442b3b463b2634263b432b132436164514351425154bab372b172b4324321b563b2634253b3724391546172839183b263b372936265328132613251322130) = box12112_29_gram844_run0 :=
  box12112_29_gram844_run0_eq

def box12112_29_gram844 : Tree 12 := .close 32 0x21b442b3b463b2634263b432b132436164514351425154bab372b172b4324321b563b2634253b3724391546172839183b263b372936265328132613251322130
private theorem box12112_29_gram844_checked : box12112_29_gram844.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram843_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram844_run (by decide +kernel)

private def box12112_29_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram843_right.bind (run row12112Orientation.signs 27 0xb241b4214263645142514321421054bab43240314321b263b372b1324391421072839183b563b2634253b37265328132613251322130))).map Grid.toRows)
private def box12112_29_gram845_run0 : Option (Grid 12) := box12112_29_gram845_run0Rows.map Grid.ofRows
private theorem box12112_29_gram845_run0_eq : (box12112_29_gram843_right.bind (run row12112Orientation.signs 27 0xb241b4214263645142514321421054bab43240314321b263b372b1324391421072839183b563b2634253b37265328132613251322130)) = box12112_29_gram845_run0 := by decide +kernel

private theorem box12112_29_gram845_run : box12112_29_gram843_right.bind (run row12112Orientation.signs 27 0xb241b4214263645142514321421054bab43240314321b263b372b1324391421072839183b563b2634253b37265328132613251322130) = box12112_29_gram845_run0 :=
  box12112_29_gram845_run0_eq

def box12112_29_gram845 : Tree 12 := .close 27 0xb241b4214263645142514321421054bab43240314321b263b372b1324391421072839183b563b2634253b37265328132613251322130
private theorem box12112_29_gram845_checked : box12112_29_gram845.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram843_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram845_run (by decide +kernel)

def box12112_29_gram843 : Tree 12 := .split 1 0x7285 2 3 (71670783531884) box12112_29_gram844 box12112_29_gram845
private theorem box12112_29_gram843_checked : box12112_29_gram843.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram841_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram843_run box12112_29_gram843_left_eq box12112_29_gram843_right_eq box12112_29_gram844_checked box12112_29_gram845_checked

def box12112_29_gram841 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3728673b2639362763261326032 2 8 (-130578416770590) box12112_29_gram842 box12112_29_gram843
private theorem box12112_29_gram841_checked : box12112_29_gram841.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram840_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram841_run box12112_29_gram841_left_eq box12112_29_gram841_right_eq box12112_29_gram842_checked box12112_29_gram843_checked

private def box12112_29_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram840_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362927191626132))).map Grid.toRows)
private def box12112_29_gram846_run0 : Option (Grid 12) := box12112_29_gram846_run0Rows.map Grid.ofRows
private theorem box12112_29_gram846_run0_eq : (box12112_29_gram840_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362927191626132)) = box12112_29_gram846_run0 := by decide +kernel

private theorem box12112_29_gram846_run : box12112_29_gram840_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362927191626132) = box12112_29_gram846_run0 :=
  box12112_29_gram846_run0_eq

private def box12112_29_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram846_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram846_left : Option (Grid 12) := box12112_29_gram846_leftRows.map Grid.ofRows
private theorem box12112_29_gram846_left_eq : splitChild? row12112Orientation.signs box12112_29_gram846_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram846_left := by decide +kernel

private def box12112_29_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram846_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram846_right : Option (Grid 12) := box12112_29_gram846_rightRows.map Grid.ofRows
private theorem box12112_29_gram846_right_eq : splitChild? row12112Orientation.signs box12112_29_gram846_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram846_right := by decide +kernel

private def box12112_29_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram846_left.bind (run row12112Orientation.signs 32 0x91749183817374b271b29362b142b43242b192714251b4217421432154ba4296b263b372b172b4326451425174314321421054bab563b263b372b43240314321b263b37265327132513243917285728391837183b26342535382b37281528132))).map Grid.toRows)
private def box12112_29_gram847_run0 : Option (Grid 12) := box12112_29_gram847_run0Rows.map Grid.ofRows
private theorem box12112_29_gram847_run0_eq : (box12112_29_gram846_left.bind (run row12112Orientation.signs 32 0x91749183817374b271b29362b142b43242b192714251b4217421432154ba4296b263b372b172b4326451425174314321421054bab563b263b372b43240314321b263b37265327132513243917285728391837183b26342535382b37281528132)) = box12112_29_gram847_run0 := by decide +kernel

private def box12112_29_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram847_run0.bind (run row12112Orientation.signs 16 0x91749183817374b271b29362b142b43242b192714251b4217421432154ba4296))).map Grid.toRows)
private def box12112_29_gram847_run32 : Option (Grid 12) := box12112_29_gram847_run32Rows.map Grid.ofRows
private theorem box12112_29_gram847_run32_eq : (box12112_29_gram847_run0.bind (run row12112Orientation.signs 16 0x91749183817374b271b29362b142b43242b192714251b4217421432154ba4296)) = box12112_29_gram847_run32 := by decide +kernel

private theorem box12112_29_gram847_run : box12112_29_gram846_left.bind (run row12112Orientation.signs 48 0x91749183817374b271b29362b142b43242b192714251b4217421432154ba4296b263b372b172b4326451425174314321421054bab563b263b372b43240314321b263b37265327132513243917285728391837183b26342535382b37281528132) = box12112_29_gram847_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x91749183817374b271b29362b142b43242b192714251b4217421432154ba4296b263b372b172b4326451425174314321421054bab563b263b372b43240314321b263b37265327132513243917285728391837183b26342535382b37281528132 box12112_29_gram847_run0_eq (box12112_29_gram847_run32_eq)

def box12112_29_gram847 : Tree 12 := .close 48 0x91749183817374b271b29362b142b43242b192714251b4217421432154ba4296b263b372b172b4326451425174314321421054bab563b263b372b43240314321b263b37265327132513243917285728391837183b26342535382b37281528132
private theorem box12112_29_gram847_checked : box12112_29_gram847.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram846_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram847_run (by decide +kernel)

private theorem box12112_29_gram848_run : box12112_29_gram846_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram846_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram846_right

private def box12112_29_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram846_right 0 0 2 3 (71670783531884) false).map Grid.toRows)
private def box12112_29_gram848_left : Option (Grid 12) := box12112_29_gram848_leftRows.map Grid.ofRows
private theorem box12112_29_gram848_left_eq : splitChild? row12112Orientation.signs box12112_29_gram846_right 0 0 2 3 (71670783531884) false = box12112_29_gram848_left := by decide +kernel

private def box12112_29_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram846_right 0 0 2 3 (71670783531884) true).map Grid.toRows)
private def box12112_29_gram848_right : Option (Grid 12) := box12112_29_gram848_rightRows.map Grid.ofRows
private theorem box12112_29_gram848_right_eq : splitChild? row12112Orientation.signs box12112_29_gram846_right 0 0 2 3 (71670783531884) true = box12112_29_gram848_right := by decide +kernel

private def box12112_29_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram848_left.bind (run row12112Orientation.signs 20 0xb241b4214296b432b1326451425154bab372b4324321b563b263b372439191626532613251322130))).map Grid.toRows)
private def box12112_29_gram849_run0 : Option (Grid 12) := box12112_29_gram849_run0Rows.map Grid.ofRows
private theorem box12112_29_gram849_run0_eq : (box12112_29_gram848_left.bind (run row12112Orientation.signs 20 0xb241b4214296b432b1326451425154bab372b4324321b563b263b372439191626532613251322130)) = box12112_29_gram849_run0 := by decide +kernel

private theorem box12112_29_gram849_run : box12112_29_gram848_left.bind (run row12112Orientation.signs 20 0xb241b4214296b432b1326451425154bab372b4324321b563b263b372439191626532613251322130) = box12112_29_gram849_run0 :=
  box12112_29_gram849_run0_eq

def box12112_29_gram849 : Tree 12 := .close 20 0xb241b4214296b432b1326451425154bab372b4324321b563b263b372439191626532613251322130
private theorem box12112_29_gram849_checked : box12112_29_gram849.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram848_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram849_run (by decide +kernel)

private def box12112_29_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram848_right.bind (run row12112Orientation.signs 25 0xb241b42142966451425154bab4324321b563b263b372b172b132439172837183b26342539162815265328132613251322130))).map Grid.toRows)
private def box12112_29_gram850_run0 : Option (Grid 12) := box12112_29_gram850_run0Rows.map Grid.ofRows
private theorem box12112_29_gram850_run0_eq : (box12112_29_gram848_right.bind (run row12112Orientation.signs 25 0xb241b42142966451425154bab4324321b563b263b372b172b132439172837183b26342539162815265328132613251322130)) = box12112_29_gram850_run0 := by decide +kernel

private theorem box12112_29_gram850_run : box12112_29_gram848_right.bind (run row12112Orientation.signs 25 0xb241b42142966451425154bab4324321b563b263b372b172b132439172837183b26342539162815265328132613251322130) = box12112_29_gram850_run0 :=
  box12112_29_gram850_run0_eq

def box12112_29_gram850 : Tree 12 := .close 25 0xb241b42142966451425154bab4324321b563b263b372b172b132439172837183b26342539162815265328132613251322130
private theorem box12112_29_gram850_checked : box12112_29_gram850.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram848_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram850_run (by decide +kernel)

def box12112_29_gram848 : Tree 12 := .split 0 0x0 2 3 (71670783531884) box12112_29_gram849 box12112_29_gram850
private theorem box12112_29_gram848_checked : box12112_29_gram848.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram846_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram848_run box12112_29_gram848_left_eq box12112_29_gram848_right_eq box12112_29_gram849_checked box12112_29_gram850_checked

def box12112_29_gram846 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362927191626132 2 8 (-130578416770590) box12112_29_gram847 box12112_29_gram848
private theorem box12112_29_gram846_checked : box12112_29_gram846.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram840_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram846_run box12112_29_gram846_left_eq box12112_29_gram846_right_eq box12112_29_gram847_checked box12112_29_gram848_checked

def box12112_29_gram840 : Tree 12 := .split 15 0x927172857521728575214210728371834253b16281528132513250322130 3 6 (56621790610040) box12112_29_gram841 box12112_29_gram846
private theorem box12112_29_gram840_checked : box12112_29_gram840.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram826_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram840_run box12112_29_gram840_left_eq box12112_29_gram840_right_eq box12112_29_gram841_checked box12112_29_gram846_checked

def box12112_29_gram826 : Tree 12 := .split 0 0x0 2 3 (65621689407878) box12112_29_gram827 box12112_29_gram840
private theorem box12112_29_gram826_checked : box12112_29_gram826.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram814_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram826_run box12112_29_gram826_left_eq box12112_29_gram826_right_eq box12112_29_gram827_checked box12112_29_gram840_checked

def box12112_29_gram814 : Tree 12 := .split 6 0x5063b1625162653261326032 2 8 (-141828560338007) box12112_29_gram815 box12112_29_gram826
theorem box12112_29_gram814_checked : box12112_29_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram780_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram814_run box12112_29_gram814_left_eq box12112_29_gram814_right_eq box12112_29_gram815_checked box12112_29_gram826_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
