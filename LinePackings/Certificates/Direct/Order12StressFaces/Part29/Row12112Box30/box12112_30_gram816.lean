module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram784_right.bind (run row12112Orientation.signs 4 0xb162516265326132))).map Grid.toRows)
private def box12112_30_gram816_run0 : Option (Grid 12) := box12112_30_gram816_run0Rows.map Grid.ofRows
private theorem box12112_30_gram816_run0_eq : (box12112_30_gram784_right.bind (run row12112Orientation.signs 4 0xb162516265326132)) = box12112_30_gram816_run0 := by decide +kernel

private theorem box12112_30_gram816_run : box12112_30_gram784_right.bind (run row12112Orientation.signs 4 0xb162516265326132) = box12112_30_gram816_run0 :=
  box12112_30_gram816_run0_eq

private def box12112_30_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram816_run0 0 0 2 8 (-142149976792584) false).map Grid.toRows)
private def box12112_30_gram816_left : Option (Grid 12) := box12112_30_gram816_leftRows.map Grid.ofRows
private theorem box12112_30_gram816_left_eq : splitChild? row12112Orientation.signs box12112_30_gram816_run0 0 0 2 8 (-142149976792584) false = box12112_30_gram816_left := by decide +kernel

private def box12112_30_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram816_run0 0 0 2 8 (-142149976792584) true).map Grid.toRows)
private def box12112_30_gram816_right : Option (Grid 12) := box12112_30_gram816_rightRows.map Grid.ofRows
private theorem box12112_30_gram816_right_eq : splitChild? row12112Orientation.signs box12112_30_gram816_run0 0 0 2 8 (-142149976792584) true = box12112_30_gram816_right := by decide +kernel

private theorem box12112_30_gram817_run : box12112_30_gram816_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram816_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram816_left

private def box12112_30_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram816_left 0 0 2 3 (65741698045356) false).map Grid.toRows)
private def box12112_30_gram817_left : Option (Grid 12) := box12112_30_gram817_leftRows.map Grid.ofRows
private theorem box12112_30_gram817_left_eq : splitChild? row12112Orientation.signs box12112_30_gram816_left 0 0 2 3 (65741698045356) false = box12112_30_gram817_left := by decide +kernel

private def box12112_30_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram816_left 0 0 2 3 (65741698045356) true).map Grid.toRows)
private def box12112_30_gram817_right : Option (Grid 12) := box12112_30_gram817_rightRows.map Grid.ofRows
private theorem box12112_30_gram817_right_eq : splitChild? row12112Orientation.signs box12112_30_gram816_left 0 0 2 3 (65741698045356) true = box12112_30_gram817_right := by decide +kernel

private def box12112_30_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram817_left.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b372439172859183b2634253538293628132927182317521728371838152813251322130))).map Grid.toRows)
private def box12112_30_gram818_run0 : Option (Grid 12) := box12112_30_gram818_run0Rows.map Grid.ofRows
private theorem box12112_30_gram818_run0_eq : (box12112_30_gram817_left.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b372439172859183b2634253538293628132927182317521728371838152813251322130)) = box12112_30_gram818_run0 := by decide +kernel

private theorem box12112_30_gram818_run : box12112_30_gram817_left.bind (run row12112Orientation.signs 31 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b372439172859183b2634253538293628132927182317521728371838152813251322130) = box12112_30_gram818_run0 :=
  box12112_30_gram818_run0_eq

private def box12112_30_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram818_run0 0 0 3 6 (57003352704467) false).map Grid.toRows)
private def box12112_30_gram818_left : Option (Grid 12) := box12112_30_gram818_leftRows.map Grid.ofRows
private theorem box12112_30_gram818_left_eq : splitChild? row12112Orientation.signs box12112_30_gram818_run0 0 0 3 6 (57003352704467) false = box12112_30_gram818_left := by decide +kernel

private def box12112_30_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram818_run0 0 0 3 6 (57003352704467) true).map Grid.toRows)
private def box12112_30_gram818_right : Option (Grid 12) := box12112_30_gram818_rightRows.map Grid.ofRows
private theorem box12112_30_gram818_right_eq : splitChild? row12112Orientation.signs box12112_30_gram818_run0 0 0 3 6 (57003352704467) true = box12112_30_gram818_right := by decide +kernel

private def box12112_30_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram818_left.bind (run row12112Orientation.signs 32 0x6194917474b2b43242517421432154ba4296b563b263b372b43243916451425154ba7483b563b263b3729362b4328491439192719183b263b37293629271928691838673b263b37293628632763265326132))).map Grid.toRows)
private def box12112_30_gram819_run0 : Option (Grid 12) := box12112_30_gram819_run0Rows.map Grid.ofRows
private theorem box12112_30_gram819_run0_eq : (box12112_30_gram818_left.bind (run row12112Orientation.signs 32 0x6194917474b2b43242517421432154ba4296b563b263b372b43243916451425154ba7483b563b263b3729362b4328491439192719183b263b37293629271928691838673b263b37293628632763265326132)) = box12112_30_gram819_run0 := by decide +kernel

private def box12112_30_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram819_run0.bind (run row12112Orientation.signs 9 0x6194917474b2b43242517421432154ba4296))).map Grid.toRows)
private def box12112_30_gram819_run32 : Option (Grid 12) := box12112_30_gram819_run32Rows.map Grid.ofRows
private theorem box12112_30_gram819_run32_eq : (box12112_30_gram819_run0.bind (run row12112Orientation.signs 9 0x6194917474b2b43242517421432154ba4296)) = box12112_30_gram819_run32 := by decide +kernel

private theorem box12112_30_gram819_run : box12112_30_gram818_left.bind (run row12112Orientation.signs 41 0x6194917474b2b43242517421432154ba4296b563b263b372b43243916451425154ba7483b563b263b3729362b4328491439192719183b263b37293629271928691838673b263b37293628632763265326132) = box12112_30_gram819_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x6194917474b2b43242517421432154ba4296b563b263b372b43243916451425154ba7483b563b263b3729362b4328491439192719183b263b37293629271928691838673b263b37293628632763265326132 box12112_30_gram819_run0_eq (box12112_30_gram819_run32_eq)

def box12112_30_gram819 : Tree 12 := .close 41 0x6194917474b2b43242517421432154ba4296b563b263b372b43243916451425154ba7483b563b263b3729362b4328491439192719183b263b37293629271928691838673b263b37293628632763265326132
private theorem box12112_30_gram819_checked : box12112_30_gram819.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram818_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram819_run (by decide +kernel)

private def box12112_30_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram818_right.bind (run row12112Orientation.signs 5 0xb263b372b26393629271))).map Grid.toRows)
private def box12112_30_gram820_run0 : Option (Grid 12) := box12112_30_gram820_run0Rows.map Grid.ofRows
private theorem box12112_30_gram820_run0_eq : (box12112_30_gram818_right.bind (run row12112Orientation.signs 5 0xb263b372b26393629271)) = box12112_30_gram820_run0 := by decide +kernel

private theorem box12112_30_gram820_run : box12112_30_gram818_right.bind (run row12112Orientation.signs 5 0xb263b372b26393629271) = box12112_30_gram820_run0 :=
  box12112_30_gram820_run0_eq

private def box12112_30_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram820_run0 0 0 2 8 (-152555317239041) false).map Grid.toRows)
private def box12112_30_gram820_left : Option (Grid 12) := box12112_30_gram820_leftRows.map Grid.ofRows
private theorem box12112_30_gram820_left_eq : splitChild? row12112Orientation.signs box12112_30_gram820_run0 0 0 2 8 (-152555317239041) false = box12112_30_gram820_left := by decide +kernel

private def box12112_30_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram820_run0 0 0 2 8 (-152555317239041) true).map Grid.toRows)
private def box12112_30_gram820_right : Option (Grid 12) := box12112_30_gram820_rightRows.map Grid.ofRows
private theorem box12112_30_gram820_right_eq : splitChild? row12112Orientation.signs box12112_30_gram820_run0 0 0 2 8 (-152555317239041) true = box12112_30_gram820_right := by decide +kernel

private def box12112_30_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram820_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram821_run0 : Option (Grid 12) := box12112_30_gram821_run0Rows.map Grid.ofRows
private theorem box12112_30_gram821_run0_eq : (box12112_30_gram820_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram821_run0 := by decide +kernel

private theorem box12112_30_gram821_run : box12112_30_gram820_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram821_run0 :=
  box12112_30_gram821_run0_eq

def box12112_30_gram821 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram821_checked : box12112_30_gram821.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram820_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram821_run (by decide +kernel)

private def box12112_30_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram820_right.bind (run row12112Orientation.signs 32 0x42b3426343b2b342b43242b164514351425154ba51bab1a4b563b372a152b432b132a2b143914210b1a5a1949183b563b263b3729362b1329271403192868673b263b3727632653271325132439172859183b26342535382b37286328132))).map Grid.toRows)
private def box12112_30_gram822_run0 : Option (Grid 12) := box12112_30_gram822_run0Rows.map Grid.ofRows
private theorem box12112_30_gram822_run0_eq : (box12112_30_gram820_right.bind (run row12112Orientation.signs 32 0x42b3426343b2b342b43242b164514351425154ba51bab1a4b563b372a152b432b132a2b143914210b1a5a1949183b563b263b3729362b1329271403192868673b263b3727632653271325132439172859183b26342535382b37286328132)) = box12112_30_gram822_run0 := by decide +kernel

private def box12112_30_gram822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram822_run0.bind (run row12112Orientation.signs 15 0x42b3426343b2b342b43242b164514351425154ba51bab1a4b563b372a152))).map Grid.toRows)
private def box12112_30_gram822_run32 : Option (Grid 12) := box12112_30_gram822_run32Rows.map Grid.ofRows
private theorem box12112_30_gram822_run32_eq : (box12112_30_gram822_run0.bind (run row12112Orientation.signs 15 0x42b3426343b2b342b43242b164514351425154ba51bab1a4b563b372a152)) = box12112_30_gram822_run32 := by decide +kernel

private theorem box12112_30_gram822_run : box12112_30_gram820_right.bind (run row12112Orientation.signs 47 0x42b3426343b2b342b43242b164514351425154ba51bab1a4b563b372a152b432b132a2b143914210b1a5a1949183b563b263b3729362b1329271403192868673b263b3727632653271325132439172859183b26342535382b37286328132) = box12112_30_gram822_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x42b3426343b2b342b43242b164514351425154ba51bab1a4b563b372a152b432b132a2b143914210b1a5a1949183b563b263b3729362b1329271403192868673b263b3727632653271325132439172859183b26342535382b37286328132 box12112_30_gram822_run0_eq (box12112_30_gram822_run32_eq)

def box12112_30_gram822 : Tree 12 := .close 47 0x42b3426343b2b342b43242b164514351425154ba51bab1a4b563b372a152b432b132a2b143914210b1a5a1949183b563b263b3729362b1329271403192868673b263b3727632653271325132439172859183b26342535382b37286328132
private theorem box12112_30_gram822_checked : box12112_30_gram822.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram820_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram822_run (by decide +kernel)

def box12112_30_gram820 : Tree 12 := .split 5 0xb263b372b26393629271 2 8 (-152555317239041) box12112_30_gram821 box12112_30_gram822
private theorem box12112_30_gram820_checked : box12112_30_gram820.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram818_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram820_run box12112_30_gram820_left_eq box12112_30_gram820_right_eq box12112_30_gram821_checked box12112_30_gram822_checked

def box12112_30_gram818 : Tree 12 := .split 31 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b372439172859183b2634253538293628132927182317521728371838152813251322130 3 6 (57003352704467) box12112_30_gram819 box12112_30_gram820
private theorem box12112_30_gram818_checked : box12112_30_gram818.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram817_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram818_run box12112_30_gram818_left_eq box12112_30_gram818_right_eq box12112_30_gram819_checked box12112_30_gram820_checked

private def box12112_30_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram817_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram823_run0 : Option (Grid 12) := box12112_30_gram823_run0Rows.map Grid.ofRows
private theorem box12112_30_gram823_run0_eq : (box12112_30_gram817_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram823_run0 := by decide +kernel

private theorem box12112_30_gram823_run : box12112_30_gram817_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram823_run0 :=
  box12112_30_gram823_run0_eq

def box12112_30_gram823 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram823_checked : box12112_30_gram823.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram817_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram823_run (by decide +kernel)

def box12112_30_gram817 : Tree 12 := .split 0 0x0 2 3 (65741698045356) box12112_30_gram818 box12112_30_gram823
private theorem box12112_30_gram817_checked : box12112_30_gram817.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram816_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram817_run box12112_30_gram817_left_eq box12112_30_gram817_right_eq box12112_30_gram818_checked box12112_30_gram823_checked

private theorem box12112_30_gram824_run : box12112_30_gram816_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram816_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram816_right

private def box12112_30_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram816_right 0 0 2 3 (65741698045356) false).map Grid.toRows)
private def box12112_30_gram824_left : Option (Grid 12) := box12112_30_gram824_leftRows.map Grid.ofRows
private theorem box12112_30_gram824_left_eq : splitChild? row12112Orientation.signs box12112_30_gram816_right 0 0 2 3 (65741698045356) false = box12112_30_gram824_left := by decide +kernel

private def box12112_30_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram816_right 0 0 2 3 (65741698045356) true).map Grid.toRows)
private def box12112_30_gram824_right : Option (Grid 12) := box12112_30_gram824_rightRows.map Grid.ofRows
private theorem box12112_30_gram824_right_eq : splitChild? row12112Orientation.signs box12112_30_gram816_right 0 0 2 3 (65741698045356) true = box12112_30_gram824_right := by decide +kernel

private def box12112_30_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram824_left.bind (run row12112Orientation.signs 8 0x92717285752172857521728351322130))).map Grid.toRows)
private def box12112_30_gram825_run0 : Option (Grid 12) := box12112_30_gram825_run0Rows.map Grid.ofRows
private theorem box12112_30_gram825_run0_eq : (box12112_30_gram824_left.bind (run row12112Orientation.signs 8 0x92717285752172857521728351322130)) = box12112_30_gram825_run0 := by decide +kernel

private theorem box12112_30_gram825_run : box12112_30_gram824_left.bind (run row12112Orientation.signs 8 0x92717285752172857521728351322130) = box12112_30_gram825_run0 :=
  box12112_30_gram825_run0_eq

private def box12112_30_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram825_run0 0 0 3 6 (57003352704467) false).map Grid.toRows)
private def box12112_30_gram825_left : Option (Grid 12) := box12112_30_gram825_leftRows.map Grid.ofRows
private theorem box12112_30_gram825_left_eq : splitChild? row12112Orientation.signs box12112_30_gram825_run0 0 0 3 6 (57003352704467) false = box12112_30_gram825_left := by decide +kernel

private def box12112_30_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram825_run0 0 0 3 6 (57003352704467) true).map Grid.toRows)
private def box12112_30_gram825_right : Option (Grid 12) := box12112_30_gram825_rightRows.map Grid.ofRows
private theorem box12112_30_gram825_right_eq : splitChild? row12112Orientation.signs box12112_30_gram825_run0 0 0 3 6 (57003352704467) true = box12112_30_gram825_right := by decide +kernel

private def box12112_30_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram825_left.bind (run row12112Orientation.signs 3 0x768365326132))).map Grid.toRows)
private def box12112_30_gram826_run0 : Option (Grid 12) := box12112_30_gram826_run0Rows.map Grid.ofRows
private theorem box12112_30_gram826_run0_eq : (box12112_30_gram825_left.bind (run row12112Orientation.signs 3 0x768365326132)) = box12112_30_gram826_run0 := by decide +kernel

private theorem box12112_30_gram826_run : box12112_30_gram825_left.bind (run row12112Orientation.signs 3 0x768365326132) = box12112_30_gram826_run0 :=
  box12112_30_gram826_run0_eq

private def box12112_30_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram826_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram826_left : Option (Grid 12) := box12112_30_gram826_leftRows.map Grid.ofRows
private theorem box12112_30_gram826_left_eq : splitChild? row12112Orientation.signs box12112_30_gram826_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram826_left := by decide +kernel

private def box12112_30_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram826_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram826_right : Option (Grid 12) := box12112_30_gram826_rightRows.map Grid.ofRows
private theorem box12112_30_gram826_right_eq : splitChild? row12112Orientation.signs box12112_30_gram826_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram826_right := by decide +kernel

private def box12112_30_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram826_left.bind (run row12112Orientation.signs 21 0xb263b372b263b3729183b263b37293627285b263b37275217285b263b372752172837183b26381528132))).map Grid.toRows)
private def box12112_30_gram827_run0 : Option (Grid 12) := box12112_30_gram827_run0Rows.map Grid.ofRows
private theorem box12112_30_gram827_run0_eq : (box12112_30_gram826_left.bind (run row12112Orientation.signs 21 0xb263b372b263b3729183b263b37293627285b263b37275217285b263b372752172837183b26381528132)) = box12112_30_gram827_run0 := by decide +kernel

private theorem box12112_30_gram827_run : box12112_30_gram826_left.bind (run row12112Orientation.signs 21 0xb263b372b263b3729183b263b37293627285b263b37275217285b263b372752172837183b26381528132) = box12112_30_gram827_run0 :=
  box12112_30_gram827_run0_eq

private def box12112_30_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram827_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram827_left : Option (Grid 12) := box12112_30_gram827_leftRows.map Grid.ofRows
private theorem box12112_30_gram827_left_eq : splitChild? row12112Orientation.signs box12112_30_gram827_run0 0 0 2 3 (59764143696730) false = box12112_30_gram827_left := by decide +kernel

private def box12112_30_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram827_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram827_right : Option (Grid 12) := box12112_30_gram827_rightRows.map Grid.ofRows
private theorem box12112_30_gram827_right_eq : splitChild? row12112Orientation.signs box12112_30_gram827_run0 0 0 2 3 (59764143696730) true = box12112_30_gram827_right := by decide +kernel

private def box12112_30_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram827_left.bind (run row12112Orientation.signs 31 0xb1a4a152b432a2b14321421042a5a152a2b14391a152b132a2b1b263b3729362b132b1a5b563b263b3725461a194b263b372916265326132513292712130))).map Grid.toRows)
private def box12112_30_gram828_run0 : Option (Grid 12) := box12112_30_gram828_run0Rows.map Grid.ofRows
private theorem box12112_30_gram828_run0_eq : (box12112_30_gram827_left.bind (run row12112Orientation.signs 31 0xb1a4a152b432a2b14321421042a5a152a2b14391a152b132a2b1b263b3729362b132b1a5b563b263b3725461a194b263b372916265326132513292712130)) = box12112_30_gram828_run0 := by decide +kernel

private theorem box12112_30_gram828_run : box12112_30_gram827_left.bind (run row12112Orientation.signs 31 0xb1a4a152b432a2b14321421042a5a152a2b14391a152b132a2b1b263b3729362b132b1a5b563b263b3725461a194b263b372916265326132513292712130) = box12112_30_gram828_run0 :=
  box12112_30_gram828_run0_eq

def box12112_30_gram828 : Tree 12 := .close 31 0xb1a4a152b432a2b14321421042a5a152a2b14391a152b132a2b1b263b3729362b132b1a5b563b263b3725461a194b263b372916265326132513292712130
private theorem box12112_30_gram828_checked : box12112_30_gram828.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram827_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram828_run (by decide +kernel)

private def box12112_30_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram827_right.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563a982b372a152b432b132a2b143919271a251b3214210b1a5a1949783728391837183b563b2634253b372936281526532b1328132513292712130))).map Grid.toRows)
private def box12112_30_gram829_run0 : Option (Grid 12) := box12112_30_gram829_run0Rows.map Grid.ofRows
private theorem box12112_30_gram829_run0_eq : (box12112_30_gram827_right.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563a982b372a152b432b132a2b143919271a251b3214210b1a5a1949783728391837183b563b2634253b372936281526532b1328132513292712130)) = box12112_30_gram829_run0 := by decide +kernel

private def box12112_30_gram829_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram829_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_30_gram829_run32 : Option (Grid 12) := box12112_30_gram829_run32Rows.map Grid.ofRows
private theorem box12112_30_gram829_run32_eq : (box12112_30_gram829_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_30_gram829_run32 := by decide +kernel

private theorem box12112_30_gram829_run : box12112_30_gram827_right.bind (run row12112Orientation.signs 33 0x51bab1a4a194b563a982b372a152b432b132a2b143919271a251b3214210b1a5a1949783728391837183b563b2634253b372936281526532b1328132513292712130) = box12112_30_gram829_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51bab1a4a194b563a982b372a152b432b132a2b143919271a251b3214210b1a5a1949783728391837183b563b2634253b372936281526532b1328132513292712130 box12112_30_gram829_run0_eq (box12112_30_gram829_run32_eq)

def box12112_30_gram829 : Tree 12 := .close 33 0x51bab1a4a194b563a982b372a152b432b132a2b143919271a251b3214210b1a5a1949783728391837183b563b2634253b372936281526532b1328132513292712130
private theorem box12112_30_gram829_checked : box12112_30_gram829.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram827_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram829_run (by decide +kernel)

def box12112_30_gram827 : Tree 12 := .split 21 0xb263b372b263b3729183b263b37293627285b263b37275217285b263b372752172837183b26381528132 2 3 (59764143696730) box12112_30_gram828 box12112_30_gram829
private theorem box12112_30_gram827_checked : box12112_30_gram827.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram826_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram827_run box12112_30_gram827_left_eq box12112_30_gram827_right_eq box12112_30_gram828_checked box12112_30_gram829_checked

private def box12112_30_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram826_right.bind (run row12112Orientation.signs 18 0xb372b263b372b263b372b2638163b37286328673b263b3727632728372857563b2635382))).map Grid.toRows)
private def box12112_30_gram830_run0 : Option (Grid 12) := box12112_30_gram830_run0Rows.map Grid.ofRows
private theorem box12112_30_gram830_run0_eq : (box12112_30_gram826_right.bind (run row12112Orientation.signs 18 0xb372b263b372b263b372b2638163b37286328673b263b3727632728372857563b2635382)) = box12112_30_gram830_run0 := by decide +kernel

private theorem box12112_30_gram830_run : box12112_30_gram826_right.bind (run row12112Orientation.signs 18 0xb372b263b372b263b372b2638163b37286328673b263b3727632728372857563b2635382) = box12112_30_gram830_run0 :=
  box12112_30_gram830_run0_eq

private def box12112_30_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram830_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram830_left : Option (Grid 12) := box12112_30_gram830_leftRows.map Grid.ofRows
private theorem box12112_30_gram830_left_eq : splitChild? row12112Orientation.signs box12112_30_gram830_run0 0 0 2 3 (59764143696730) false = box12112_30_gram830_left := by decide +kernel

private def box12112_30_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram830_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram830_right : Option (Grid 12) := box12112_30_gram830_rightRows.map Grid.ofRows
private theorem box12112_30_gram830_right_eq : splitChild? row12112Orientation.signs box12112_30_gram830_run0 0 0 2 3 (59764143696730) true = box12112_30_gram830_right := by decide +kernel

private def box12112_30_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram830_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b37291626532b1328132613251322130))).map Grid.toRows)
private def box12112_30_gram831_run0 : Option (Grid 12) := box12112_30_gram831_run0Rows.map Grid.ofRows
private theorem box12112_30_gram831_run0_eq : (box12112_30_gram830_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b37291626532b1328132613251322130)) = box12112_30_gram831_run0 := by decide +kernel

private theorem box12112_30_gram831_run : box12112_30_gram830_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b37291626532b1328132613251322130) = box12112_30_gram831_run0 :=
  box12112_30_gram831_run0_eq

def box12112_30_gram831 : Tree 12 := .close 13 0xb1a5a194b56353825182b37291626532b1328132613251322130
private theorem box12112_30_gram831_checked : box12112_30_gram831.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram830_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram831_run (by decide +kernel)

private def box12112_30_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram830_right.bind (run row12112Orientation.signs 17 0x85328251532151bab1a5a194b5635382518291626532b13281326132513292712130))).map Grid.toRows)
private def box12112_30_gram832_run0 : Option (Grid 12) := box12112_30_gram832_run0Rows.map Grid.ofRows
private theorem box12112_30_gram832_run0_eq : (box12112_30_gram830_right.bind (run row12112Orientation.signs 17 0x85328251532151bab1a5a194b5635382518291626532b13281326132513292712130)) = box12112_30_gram832_run0 := by decide +kernel

private theorem box12112_30_gram832_run : box12112_30_gram830_right.bind (run row12112Orientation.signs 17 0x85328251532151bab1a5a194b5635382518291626532b13281326132513292712130) = box12112_30_gram832_run0 :=
  box12112_30_gram832_run0_eq

def box12112_30_gram832 : Tree 12 := .close 17 0x85328251532151bab1a5a194b5635382518291626532b13281326132513292712130
private theorem box12112_30_gram832_checked : box12112_30_gram832.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram830_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram832_run (by decide +kernel)

def box12112_30_gram830 : Tree 12 := .split 18 0xb372b263b372b263b372b2638163b37286328673b263b3727632728372857563b2635382 2 3 (59764143696730) box12112_30_gram831 box12112_30_gram832
private theorem box12112_30_gram830_checked : box12112_30_gram830.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram826_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram830_run box12112_30_gram830_left_eq box12112_30_gram830_right_eq box12112_30_gram831_checked box12112_30_gram832_checked

def box12112_30_gram826 : Tree 12 := .split 3 0x768365326132 2 8 (-130922616308686) box12112_30_gram827 box12112_30_gram830
private theorem box12112_30_gram826_checked : box12112_30_gram826.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram825_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram826_run box12112_30_gram826_left_eq box12112_30_gram826_right_eq box12112_30_gram827_checked box12112_30_gram830_checked

private def box12112_30_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram825_right.bind (run row12112Orientation.signs 7 0x7285756372637683916265326132))).map Grid.toRows)
private def box12112_30_gram833_run0 : Option (Grid 12) := box12112_30_gram833_run0Rows.map Grid.ofRows
private theorem box12112_30_gram833_run0_eq : (box12112_30_gram825_right.bind (run row12112Orientation.signs 7 0x7285756372637683916265326132)) = box12112_30_gram833_run0 := by decide +kernel

private theorem box12112_30_gram833_run : box12112_30_gram825_right.bind (run row12112Orientation.signs 7 0x7285756372637683916265326132) = box12112_30_gram833_run0 :=
  box12112_30_gram833_run0_eq

private def box12112_30_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram833_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram833_left : Option (Grid 12) := box12112_30_gram833_leftRows.map Grid.ofRows
private theorem box12112_30_gram833_left_eq : splitChild? row12112Orientation.signs box12112_30_gram833_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram833_left := by decide +kernel

private def box12112_30_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram833_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram833_right : Option (Grid 12) := box12112_30_gram833_rightRows.map Grid.ofRows
private theorem box12112_30_gram833_right_eq : splitChild? row12112Orientation.signs box12112_30_gram833_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram833_right := by decide +kernel

private def box12112_30_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram833_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b3727285b263b3727132752172837183b26381528132))).map Grid.toRows)
private def box12112_30_gram834_run0 : Option (Grid 12) := box12112_30_gram834_run0Rows.map Grid.ofRows
private theorem box12112_30_gram834_run0_eq : (box12112_30_gram833_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b3727285b263b3727132752172837183b26381528132)) = box12112_30_gram834_run0 := by decide +kernel

private theorem box12112_30_gram834_run : box12112_30_gram833_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b3727285b263b3727132752172837183b26381528132) = box12112_30_gram834_run0 :=
  box12112_30_gram834_run0_eq

private def box12112_30_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram834_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram834_left : Option (Grid 12) := box12112_30_gram834_leftRows.map Grid.ofRows
private theorem box12112_30_gram834_left_eq : splitChild? row12112Orientation.signs box12112_30_gram834_run0 0 0 2 3 (59764143696730) false = box12112_30_gram834_left := by decide +kernel

private def box12112_30_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram834_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram834_right : Option (Grid 12) := box12112_30_gram834_rightRows.map Grid.ofRows
private theorem box12112_30_gram834_right_eq : splitChild? row12112Orientation.signs box12112_30_gram834_run0 0 0 2 3 (59764143696730) true = box12112_30_gram834_right := by decide +kernel

private def box12112_30_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram834_left.bind (run row12112Orientation.signs 25 0xa1b2b1a2a152a2b1a25151bab263b372a152b132a2b1b321b1a5a1947283b563b263b37291626532b1326132513292712130))).map Grid.toRows)
private def box12112_30_gram835_run0 : Option (Grid 12) := box12112_30_gram835_run0Rows.map Grid.ofRows
private theorem box12112_30_gram835_run0_eq : (box12112_30_gram834_left.bind (run row12112Orientation.signs 25 0xa1b2b1a2a152a2b1a25151bab263b372a152b132a2b1b321b1a5a1947283b563b263b37291626532b1326132513292712130)) = box12112_30_gram835_run0 := by decide +kernel

private theorem box12112_30_gram835_run : box12112_30_gram834_left.bind (run row12112Orientation.signs 25 0xa1b2b1a2a152a2b1a25151bab263b372a152b132a2b1b321b1a5a1947283b563b263b37291626532b1326132513292712130) = box12112_30_gram835_run0 :=
  box12112_30_gram835_run0_eq

def box12112_30_gram835 : Tree 12 := .close 25 0xa1b2b1a2a152a2b1a25151bab263b372a152b132a2b1b321b1a5a1947283b563b263b37291626532b1326132513292712130
private theorem box12112_30_gram835_checked : box12112_30_gram835.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram834_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram835_run (by decide +kernel)

private def box12112_30_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram834_right.bind (run row12112Orientation.signs 32 0xb541b521b42154ba51ba4296b1a4a152b432b132a2b164816451432154bab1a58673b563b2634253b372a1527632b432a2b1439154614210b1a5a1947283b563b2634253b3729362916281526532b13281326132513292712130))).map Grid.toRows)
private def box12112_30_gram836_run0 : Option (Grid 12) := box12112_30_gram836_run0Rows.map Grid.ofRows
private theorem box12112_30_gram836_run0_eq : (box12112_30_gram834_right.bind (run row12112Orientation.signs 32 0xb541b521b42154ba51ba4296b1a4a152b432b132a2b164816451432154bab1a58673b563b2634253b372a1527632b432a2b1439154614210b1a5a1947283b563b2634253b3729362916281526532b13281326132513292712130)) = box12112_30_gram836_run0 := by decide +kernel

private def box12112_30_gram836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram836_run0.bind (run row12112Orientation.signs 13 0xb541b521b42154ba51ba4296b1a4a152b432b132a2b164816451))).map Grid.toRows)
private def box12112_30_gram836_run32 : Option (Grid 12) := box12112_30_gram836_run32Rows.map Grid.ofRows
private theorem box12112_30_gram836_run32_eq : (box12112_30_gram836_run0.bind (run row12112Orientation.signs 13 0xb541b521b42154ba51ba4296b1a4a152b432b132a2b164816451)) = box12112_30_gram836_run32 := by decide +kernel

private theorem box12112_30_gram836_run : box12112_30_gram834_right.bind (run row12112Orientation.signs 45 0xb541b521b42154ba51ba4296b1a4a152b432b132a2b164816451432154bab1a58673b563b2634253b372a1527632b432a2b1439154614210b1a5a1947283b563b2634253b3729362916281526532b13281326132513292712130) = box12112_30_gram836_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb541b521b42154ba51ba4296b1a4a152b432b132a2b164816451432154bab1a58673b563b2634253b372a1527632b432a2b1439154614210b1a5a1947283b563b2634253b3729362916281526532b13281326132513292712130 box12112_30_gram836_run0_eq (box12112_30_gram836_run32_eq)

def box12112_30_gram836 : Tree 12 := .close 45 0xb541b521b42154ba51ba4296b1a4a152b432b132a2b164816451432154bab1a58673b563b2634253b372a1527632b432a2b1439154614210b1a5a1947283b563b2634253b3729362916281526532b13281326132513292712130
private theorem box12112_30_gram836_checked : box12112_30_gram836.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram834_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram836_run (by decide +kernel)

def box12112_30_gram834 : Tree 12 := .split 16 0xb263b372b263b372b263b3727285b263b3727132752172837183b26381528132 2 3 (59764143696730) box12112_30_gram835 box12112_30_gram836
private theorem box12112_30_gram834_checked : box12112_30_gram834.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram833_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram834_run box12112_30_gram834_left_eq box12112_30_gram834_right_eq box12112_30_gram835_checked box12112_30_gram836_checked

private def box12112_30_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram833_right.bind (run row12112Orientation.signs 15 0xb372b263b372b2638163b372863292718673b263b37276327283b2635382))).map Grid.toRows)
private def box12112_30_gram837_run0 : Option (Grid 12) := box12112_30_gram837_run0Rows.map Grid.ofRows
private theorem box12112_30_gram837_run0_eq : (box12112_30_gram833_right.bind (run row12112Orientation.signs 15 0xb372b263b372b2638163b372863292718673b263b37276327283b2635382)) = box12112_30_gram837_run0 := by decide +kernel

private theorem box12112_30_gram837_run : box12112_30_gram833_right.bind (run row12112Orientation.signs 15 0xb372b263b372b2638163b372863292718673b263b37276327283b2635382) = box12112_30_gram837_run0 :=
  box12112_30_gram837_run0_eq

private def box12112_30_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram837_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram837_left : Option (Grid 12) := box12112_30_gram837_leftRows.map Grid.ofRows
private theorem box12112_30_gram837_left_eq : splitChild? row12112Orientation.signs box12112_30_gram837_run0 0 0 2 3 (59764143696730) false = box12112_30_gram837_left := by decide +kernel

private def box12112_30_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram837_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram837_right : Option (Grid 12) := box12112_30_gram837_rightRows.map Grid.ofRows
private theorem box12112_30_gram837_right_eq : splitChild? row12112Orientation.signs box12112_30_gram837_run0 0 0 2 3 (59764143696730) true = box12112_30_gram837_right := by decide +kernel

private def box12112_30_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram837_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56351829162b132813261322130))).map Grid.toRows)
private def box12112_30_gram838_run0 : Option (Grid 12) := box12112_30_gram838_run0Rows.map Grid.ofRows
private theorem box12112_30_gram838_run0_eq : (box12112_30_gram837_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56351829162b132813261322130)) = box12112_30_gram838_run0 := by decide +kernel

private theorem box12112_30_gram838_run : box12112_30_gram837_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56351829162b132813261322130) = box12112_30_gram838_run0 :=
  box12112_30_gram838_run0_eq

def box12112_30_gram838 : Tree 12 := .close 9 0xb1a5a194b56351829162b132813261322130
private theorem box12112_30_gram838_checked : box12112_30_gram838.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram837_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram838_run (by decide +kernel)

private def box12112_30_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram837_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538251829162b5326532b1328132613251322130))).map Grid.toRows)
private def box12112_30_gram839_run0 : Option (Grid 12) := box12112_30_gram839_run0Rows.map Grid.ofRows
private theorem box12112_30_gram839_run0_eq : (box12112_30_gram837_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538251829162b5326532b1328132613251322130)) = box12112_30_gram839_run0 := by decide +kernel

private theorem box12112_30_gram839_run : box12112_30_gram837_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538251829162b5326532b1328132613251322130) = box12112_30_gram839_run0 :=
  box12112_30_gram839_run0_eq

def box12112_30_gram839 : Tree 12 := .close 14 0x51bab1a5a194b563538251829162b5326532b1328132613251322130
private theorem box12112_30_gram839_checked : box12112_30_gram839.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram837_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram839_run (by decide +kernel)

def box12112_30_gram837 : Tree 12 := .split 15 0xb372b263b372b2638163b372863292718673b263b37276327283b2635382 2 3 (59764143696730) box12112_30_gram838 box12112_30_gram839
private theorem box12112_30_gram837_checked : box12112_30_gram837.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram833_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram837_run box12112_30_gram837_left_eq box12112_30_gram837_right_eq box12112_30_gram838_checked box12112_30_gram839_checked

def box12112_30_gram833 : Tree 12 := .split 7 0x7285756372637683916265326132 2 8 (-130922616308686) box12112_30_gram834 box12112_30_gram837
private theorem box12112_30_gram833_checked : box12112_30_gram833.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram825_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram833_run box12112_30_gram833_left_eq box12112_30_gram833_right_eq box12112_30_gram834_checked box12112_30_gram837_checked

def box12112_30_gram825 : Tree 12 := .split 8 0x92717285752172857521728351322130 3 6 (57003352704467) box12112_30_gram826 box12112_30_gram833
private theorem box12112_30_gram825_checked : box12112_30_gram825.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram824_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram825_run box12112_30_gram825_left_eq box12112_30_gram825_right_eq box12112_30_gram826_checked box12112_30_gram833_checked

private def box12112_30_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram824_right.bind (run row12112Orientation.signs 9 0x728575217285752172834253b16251322130))).map Grid.toRows)
private def box12112_30_gram840_run0 : Option (Grid 12) := box12112_30_gram840_run0Rows.map Grid.ofRows
private theorem box12112_30_gram840_run0_eq : (box12112_30_gram824_right.bind (run row12112Orientation.signs 9 0x728575217285752172834253b16251322130)) = box12112_30_gram840_run0 := by decide +kernel

private theorem box12112_30_gram840_run : box12112_30_gram824_right.bind (run row12112Orientation.signs 9 0x728575217285752172834253b16251322130) = box12112_30_gram840_run0 :=
  box12112_30_gram840_run0_eq

private def box12112_30_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram840_run0 0 0 3 6 (57003352704467) false).map Grid.toRows)
private def box12112_30_gram840_left : Option (Grid 12) := box12112_30_gram840_leftRows.map Grid.ofRows
private theorem box12112_30_gram840_left_eq : splitChild? row12112Orientation.signs box12112_30_gram840_run0 0 0 3 6 (57003352704467) false = box12112_30_gram840_left := by decide +kernel

private def box12112_30_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram840_run0 0 0 3 6 (57003352704467) true).map Grid.toRows)
private def box12112_30_gram840_right : Option (Grid 12) := box12112_30_gram840_rightRows.map Grid.ofRows
private theorem box12112_30_gram840_right_eq : splitChild? row12112Orientation.signs box12112_30_gram840_run0 0 0 3 6 (57003352704467) true = box12112_30_gram840_right := by decide +kernel

private def box12112_30_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram840_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b26393629271867376326032))).map Grid.toRows)
private def box12112_30_gram841_run0 : Option (Grid 12) := box12112_30_gram841_run0Rows.map Grid.ofRows
private theorem box12112_30_gram841_run0_eq : (box12112_30_gram840_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b26393629271867376326032)) = box12112_30_gram841_run0 := by decide +kernel

private theorem box12112_30_gram841_run : box12112_30_gram840_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b26393629271867376326032) = box12112_30_gram841_run0 :=
  box12112_30_gram841_run0_eq

private def box12112_30_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram841_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram841_left : Option (Grid 12) := box12112_30_gram841_leftRows.map Grid.ofRows
private theorem box12112_30_gram841_left_eq : splitChild? row12112Orientation.signs box12112_30_gram841_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram841_left := by decide +kernel

private def box12112_30_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram841_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram841_right : Option (Grid 12) := box12112_30_gram841_rightRows.map Grid.ofRows
private theorem box12112_30_gram841_right_eq : splitChild? row12112Orientation.signs box12112_30_gram841_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram841_right := by decide +kernel

private def box12112_30_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram841_left.bind (run row12112Orientation.signs 32 0xb241b42142969286b263b372b17242518690643054bab563b263b372b4324391907140314321429397839183b2637063b37293629062763265324391927192867285728391837183b263425353825182b3728152863281328032))).map Grid.toRows)
private def box12112_30_gram842_run0 : Option (Grid 12) := box12112_30_gram842_run0Rows.map Grid.ofRows
private theorem box12112_30_gram842_run0_eq : (box12112_30_gram841_left.bind (run row12112Orientation.signs 32 0xb241b42142969286b263b372b17242518690643054bab563b263b372b4324391907140314321429397839183b2637063b37293629062763265324391927192867285728391837183b263425353825182b3728152863281328032)) = box12112_30_gram842_run0 := by decide +kernel

private def box12112_30_gram842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram842_run0.bind (run row12112Orientation.signs 13 0xb241b42142969286b263b372b17242518690643054bab563b263))).map Grid.toRows)
private def box12112_30_gram842_run32 : Option (Grid 12) := box12112_30_gram842_run32Rows.map Grid.ofRows
private theorem box12112_30_gram842_run32_eq : (box12112_30_gram842_run0.bind (run row12112Orientation.signs 13 0xb241b42142969286b263b372b17242518690643054bab563b263)) = box12112_30_gram842_run32 := by decide +kernel

private theorem box12112_30_gram842_run : box12112_30_gram841_left.bind (run row12112Orientation.signs 45 0xb241b42142969286b263b372b17242518690643054bab563b263b372b4324391907140314321429397839183b2637063b37293629062763265324391927192867285728391837183b263425353825182b3728152863281328032) = box12112_30_gram842_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb241b42142969286b263b372b17242518690643054bab563b263b372b4324391907140314321429397839183b2637063b37293629062763265324391927192867285728391837183b263425353825182b3728152863281328032 box12112_30_gram842_run0_eq (box12112_30_gram842_run32_eq)

def box12112_30_gram842 : Tree 12 := .close 45 0xb241b42142969286b263b372b17242518690643054bab563b263b372b4324391907140314321429397839183b2637063b37293629062763265324391927192867285728391837183b263425353825182b3728152863281328032
private theorem box12112_30_gram842_checked : box12112_30_gram842.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram841_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram842_run (by decide +kernel)

private def box12112_30_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram841_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_30_gram843_run0 : Option (Grid 12) := box12112_30_gram843_run0Rows.map Grid.ofRows
private theorem box12112_30_gram843_run0_eq : (box12112_30_gram841_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_30_gram843_run0 := by decide +kernel

private theorem box12112_30_gram843_run : box12112_30_gram841_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_30_gram843_run0 :=
  box12112_30_gram843_run0_eq

private def box12112_30_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram843_run0 0 0 2 3 (71719252393982) false).map Grid.toRows)
private def box12112_30_gram843_left : Option (Grid 12) := box12112_30_gram843_leftRows.map Grid.ofRows
private theorem box12112_30_gram843_left_eq : splitChild? row12112Orientation.signs box12112_30_gram843_run0 0 0 2 3 (71719252393982) false = box12112_30_gram843_left := by decide +kernel

private def box12112_30_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram843_run0 0 0 2 3 (71719252393982) true).map Grid.toRows)
private def box12112_30_gram843_right : Option (Grid 12) := box12112_30_gram843_rightRows.map Grid.ofRows
private theorem box12112_30_gram843_right_eq : splitChild? row12112Orientation.signs box12112_30_gram843_run0 0 0 2 3 (71719252393982) true = box12112_30_gram843_right := by decide +kernel

private def box12112_30_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram843_left.bind (run row12112Orientation.signs 30 0xb241b4214296b1729271645154ba97839183b4324321b563b263b3729362439192714210728391837183b263b3729362815265328132613251322130))).map Grid.toRows)
private def box12112_30_gram844_run0 : Option (Grid 12) := box12112_30_gram844_run0Rows.map Grid.ofRows
private theorem box12112_30_gram844_run0_eq : (box12112_30_gram843_left.bind (run row12112Orientation.signs 30 0xb241b4214296b1729271645154ba97839183b4324321b563b263b3729362439192714210728391837183b263b3729362815265328132613251322130)) = box12112_30_gram844_run0 := by decide +kernel

private theorem box12112_30_gram844_run : box12112_30_gram843_left.bind (run row12112Orientation.signs 30 0xb241b4214296b1729271645154ba97839183b4324321b563b263b3729362439192714210728391837183b263b3729362815265328132613251322130) = box12112_30_gram844_run0 :=
  box12112_30_gram844_run0_eq

def box12112_30_gram844 : Tree 12 := .close 30 0xb241b4214296b1729271645154ba97839183b4324321b563b263b3729362439192714210728391837183b263b3729362815265328132613251322130
private theorem box12112_30_gram844_checked : box12112_30_gram844.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram843_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram844_run (by decide +kernel)

private def box12112_30_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram843_right.bind (run row12112Orientation.signs 30 0xb241b4214263b1724361645142514321421054bab43240314321b263b37243914210728391837183b563b2634253b372815265328132613251322130))).map Grid.toRows)
private def box12112_30_gram845_run0 : Option (Grid 12) := box12112_30_gram845_run0Rows.map Grid.ofRows
private theorem box12112_30_gram845_run0_eq : (box12112_30_gram843_right.bind (run row12112Orientation.signs 30 0xb241b4214263b1724361645142514321421054bab43240314321b263b37243914210728391837183b563b2634253b372815265328132613251322130)) = box12112_30_gram845_run0 := by decide +kernel

private theorem box12112_30_gram845_run : box12112_30_gram843_right.bind (run row12112Orientation.signs 30 0xb241b4214263b1724361645142514321421054bab43240314321b263b37243914210728391837183b563b2634253b372815265328132613251322130) = box12112_30_gram845_run0 :=
  box12112_30_gram845_run0_eq

def box12112_30_gram845 : Tree 12 := .close 30 0xb241b4214263b1724361645142514321421054bab43240314321b263b37243914210728391837183b563b2634253b372815265328132613251322130
private theorem box12112_30_gram845_checked : box12112_30_gram845.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram843_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram845_run (by decide +kernel)

def box12112_30_gram843 : Tree 12 := .split 1 0x7285 2 3 (71719252393982) box12112_30_gram844 box12112_30_gram845
private theorem box12112_30_gram843_checked : box12112_30_gram843.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram841_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram843_run box12112_30_gram843_left_eq box12112_30_gram843_right_eq box12112_30_gram844_checked box12112_30_gram845_checked

def box12112_30_gram841 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b26393629271867376326032 2 8 (-130922616308686) box12112_30_gram842 box12112_30_gram843
private theorem box12112_30_gram841_checked : box12112_30_gram841.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram840_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram841_run box12112_30_gram841_left_eq box12112_30_gram841_right_eq box12112_30_gram842_checked box12112_30_gram843_checked

private def box12112_30_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram840_right.bind (run row12112Orientation.signs 9 0xb263b3724210b263b372b263936292716132))).map Grid.toRows)
private def box12112_30_gram846_run0 : Option (Grid 12) := box12112_30_gram846_run0Rows.map Grid.ofRows
private theorem box12112_30_gram846_run0_eq : (box12112_30_gram840_right.bind (run row12112Orientation.signs 9 0xb263b3724210b263b372b263936292716132)) = box12112_30_gram846_run0 := by decide +kernel

private theorem box12112_30_gram846_run : box12112_30_gram840_right.bind (run row12112Orientation.signs 9 0xb263b3724210b263b372b263936292716132) = box12112_30_gram846_run0 :=
  box12112_30_gram846_run0_eq

private def box12112_30_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram846_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram846_left : Option (Grid 12) := box12112_30_gram846_leftRows.map Grid.ofRows
private theorem box12112_30_gram846_left_eq : splitChild? row12112Orientation.signs box12112_30_gram846_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram846_left := by decide +kernel

private def box12112_30_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram846_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram846_right : Option (Grid 12) := box12112_30_gram846_rightRows.map Grid.ofRows
private theorem box12112_30_gram846_right_eq : splitChild? row12112Orientation.signs box12112_30_gram846_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram846_right := by decide +kernel

private def box12112_30_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram846_left.bind (run row12112Orientation.signs 32 0x6194917474b2b43242517421432174ba54ba4296b432645142514321421054ba7483b563b2638453b372b4324031a7214321b263b3726532713251324391a2857285a19472839183b26342535382b3728132))).map Grid.toRows)
private def box12112_30_gram847_run0 : Option (Grid 12) := box12112_30_gram847_run0Rows.map Grid.ofRows
private theorem box12112_30_gram847_run0_eq : (box12112_30_gram846_left.bind (run row12112Orientation.signs 32 0x6194917474b2b43242517421432174ba54ba4296b432645142514321421054ba7483b563b2638453b372b4324031a7214321b263b3726532713251324391a2857285a19472839183b26342535382b3728132)) = box12112_30_gram847_run0 := by decide +kernel

private def box12112_30_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram847_run0.bind (run row12112Orientation.signs 9 0x6194917474b2b43242517421432174ba54ba))).map Grid.toRows)
private def box12112_30_gram847_run32 : Option (Grid 12) := box12112_30_gram847_run32Rows.map Grid.ofRows
private theorem box12112_30_gram847_run32_eq : (box12112_30_gram847_run0.bind (run row12112Orientation.signs 9 0x6194917474b2b43242517421432174ba54ba)) = box12112_30_gram847_run32 := by decide +kernel

private theorem box12112_30_gram847_run : box12112_30_gram846_left.bind (run row12112Orientation.signs 41 0x6194917474b2b43242517421432174ba54ba4296b432645142514321421054ba7483b563b2638453b372b4324031a7214321b263b3726532713251324391a2857285a19472839183b26342535382b3728132) = box12112_30_gram847_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x6194917474b2b43242517421432174ba54ba4296b432645142514321421054ba7483b563b2638453b372b4324031a7214321b263b3726532713251324391a2857285a19472839183b26342535382b3728132 box12112_30_gram847_run0_eq (box12112_30_gram847_run32_eq)

def box12112_30_gram847 : Tree 12 := .close 41 0x6194917474b2b43242517421432174ba54ba4296b432645142514321421054ba7483b563b2638453b372b4324031a7214321b263b3726532713251324391a2857285a19472839183b26342535382b3728132
private theorem box12112_30_gram847_checked : box12112_30_gram847.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram846_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram847_run (by decide +kernel)

private def box12112_30_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram846_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_30_gram848_run0 : Option (Grid 12) := box12112_30_gram848_run0Rows.map Grid.ofRows
private theorem box12112_30_gram848_run0_eq : (box12112_30_gram846_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_30_gram848_run0 := by decide +kernel

private theorem box12112_30_gram848_run : box12112_30_gram846_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_30_gram848_run0 :=
  box12112_30_gram848_run0_eq

private def box12112_30_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram848_run0 0 0 2 3 (71719252393982) false).map Grid.toRows)
private def box12112_30_gram848_left : Option (Grid 12) := box12112_30_gram848_leftRows.map Grid.ofRows
private theorem box12112_30_gram848_left_eq : splitChild? row12112Orientation.signs box12112_30_gram848_run0 0 0 2 3 (71719252393982) false = box12112_30_gram848_left := by decide +kernel

private def box12112_30_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram848_run0 0 0 2 3 (71719252393982) true).map Grid.toRows)
private def box12112_30_gram848_right : Option (Grid 12) := box12112_30_gram848_rightRows.map Grid.ofRows
private theorem box12112_30_gram848_right_eq : splitChild? row12112Orientation.signs box12112_30_gram848_run0 0 0 2 3 (71719252393982) true = box12112_30_gram848_right := by decide +kernel

private def box12112_30_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram848_left.bind (run row12112Orientation.signs 22 0xb241b4214296b432b1326451425154bab563b263b372b4324321b263b3724391728391626532613251322130))).map Grid.toRows)
private def box12112_30_gram849_run0 : Option (Grid 12) := box12112_30_gram849_run0Rows.map Grid.ofRows
private theorem box12112_30_gram849_run0_eq : (box12112_30_gram848_left.bind (run row12112Orientation.signs 22 0xb241b4214296b432b1326451425154bab563b263b372b4324321b263b3724391728391626532613251322130)) = box12112_30_gram849_run0 := by decide +kernel

private theorem box12112_30_gram849_run : box12112_30_gram848_left.bind (run row12112Orientation.signs 22 0xb241b4214296b432b1326451425154bab563b263b372b4324321b263b3724391728391626532613251322130) = box12112_30_gram849_run0 :=
  box12112_30_gram849_run0_eq

def box12112_30_gram849 : Tree 12 := .close 22 0xb241b4214296b432b1326451425154bab563b263b372b4324321b263b3724391728391626532613251322130
private theorem box12112_30_gram849_checked : box12112_30_gram849.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram848_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram849_run (by decide +kernel)

private def box12112_30_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram848_right.bind (run row12112Orientation.signs 25 0xb241b42142966451425154bab172b4324321b563b263b372439172837183b2634253b3729162815265328132613251322130))).map Grid.toRows)
private def box12112_30_gram850_run0 : Option (Grid 12) := box12112_30_gram850_run0Rows.map Grid.ofRows
private theorem box12112_30_gram850_run0_eq : (box12112_30_gram848_right.bind (run row12112Orientation.signs 25 0xb241b42142966451425154bab172b4324321b563b263b372439172837183b2634253b3729162815265328132613251322130)) = box12112_30_gram850_run0 := by decide +kernel

private theorem box12112_30_gram850_run : box12112_30_gram848_right.bind (run row12112Orientation.signs 25 0xb241b42142966451425154bab172b4324321b563b263b372439172837183b2634253b3729162815265328132613251322130) = box12112_30_gram850_run0 :=
  box12112_30_gram850_run0_eq

def box12112_30_gram850 : Tree 12 := .close 25 0xb241b42142966451425154bab172b4324321b563b263b372439172837183b2634253b3729162815265328132613251322130
private theorem box12112_30_gram850_checked : box12112_30_gram850.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram848_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram850_run (by decide +kernel)

def box12112_30_gram848 : Tree 12 := .split 1 0x7285 2 3 (71719252393982) box12112_30_gram849 box12112_30_gram850
private theorem box12112_30_gram848_checked : box12112_30_gram848.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram846_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram848_run box12112_30_gram848_left_eq box12112_30_gram848_right_eq box12112_30_gram849_checked box12112_30_gram850_checked

def box12112_30_gram846 : Tree 12 := .split 9 0xb263b3724210b263b372b263936292716132 2 8 (-130922616308686) box12112_30_gram847 box12112_30_gram848
private theorem box12112_30_gram846_checked : box12112_30_gram846.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram840_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram846_run box12112_30_gram846_left_eq box12112_30_gram846_right_eq box12112_30_gram847_checked box12112_30_gram848_checked

def box12112_30_gram840 : Tree 12 := .split 9 0x728575217285752172834253b16251322130 3 6 (57003352704467) box12112_30_gram841 box12112_30_gram846
private theorem box12112_30_gram840_checked : box12112_30_gram840.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram824_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram840_run box12112_30_gram840_left_eq box12112_30_gram840_right_eq box12112_30_gram841_checked box12112_30_gram846_checked

def box12112_30_gram824 : Tree 12 := .split 0 0x0 2 3 (65741698045356) box12112_30_gram825 box12112_30_gram840
private theorem box12112_30_gram824_checked : box12112_30_gram824.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram816_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram824_run box12112_30_gram824_left_eq box12112_30_gram824_right_eq box12112_30_gram825_checked box12112_30_gram840_checked

def box12112_30_gram816 : Tree 12 := .split 4 0xb162516265326132 2 8 (-142149976792584) box12112_30_gram817 box12112_30_gram824
theorem box12112_30_gram816_checked : box12112_30_gram816.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram784_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram816_run box12112_30_gram816_left_eq box12112_30_gram816_right_eq box12112_30_gram817_checked box12112_30_gram824_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
