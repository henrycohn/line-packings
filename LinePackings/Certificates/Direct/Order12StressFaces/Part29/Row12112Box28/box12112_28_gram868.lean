module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram867_left.bind (run row12112Orientation.signs 4 0x7683516265326132))).map Grid.toRows)
private def box12112_28_gram868_run0 : Option (Grid 12) := box12112_28_gram868_run0Rows.map Grid.ofRows
private theorem box12112_28_gram868_run0_eq : (box12112_28_gram867_left.bind (run row12112Orientation.signs 4 0x7683516265326132)) = box12112_28_gram868_run0 := by decide +kernel

private theorem box12112_28_gram868_run : box12112_28_gram867_left.bind (run row12112Orientation.signs 4 0x7683516265326132) = box12112_28_gram868_run0 :=
  box12112_28_gram868_run0_eq

private def box12112_28_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram868_run0 0 0 2 8 (-141507325715166) false).map Grid.toRows)
private def box12112_28_gram868_left : Option (Grid 12) := box12112_28_gram868_leftRows.map Grid.ofRows
private theorem box12112_28_gram868_left_eq : splitChild? row12112Orientation.signs box12112_28_gram868_run0 0 0 2 8 (-141507325715166) false = box12112_28_gram868_left := by decide +kernel

private def box12112_28_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram868_run0 0 0 2 8 (-141507325715166) true).map Grid.toRows)
private def box12112_28_gram868_right : Option (Grid 12) := box12112_28_gram868_rightRows.map Grid.ofRows
private theorem box12112_28_gram868_right_eq : splitChild? row12112Orientation.signs box12112_28_gram868_run0 0 0 2 8 (-141507325715166) true = box12112_28_gram868_right := by decide +kernel

private def box12112_28_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram868_left.bind (run row12112Orientation.signs 1 0xb162))).map Grid.toRows)
private def box12112_28_gram869_run0 : Option (Grid 12) := box12112_28_gram869_run0Rows.map Grid.ofRows
private theorem box12112_28_gram869_run0_eq : (box12112_28_gram868_left.bind (run row12112Orientation.signs 1 0xb162)) = box12112_28_gram869_run0 := by decide +kernel

private theorem box12112_28_gram869_run : box12112_28_gram868_left.bind (run row12112Orientation.signs 1 0xb162) = box12112_28_gram869_run0 :=
  box12112_28_gram869_run0_eq

private def box12112_28_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram869_run0 0 0 2 3 (65499201282187) false).map Grid.toRows)
private def box12112_28_gram869_left : Option (Grid 12) := box12112_28_gram869_leftRows.map Grid.ofRows
private theorem box12112_28_gram869_left_eq : splitChild? row12112Orientation.signs box12112_28_gram869_run0 0 0 2 3 (65499201282187) false = box12112_28_gram869_left := by decide +kernel

private def box12112_28_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram869_run0 0 0 2 3 (65499201282187) true).map Grid.toRows)
private def box12112_28_gram869_right : Option (Grid 12) := box12112_28_gram869_rightRows.map Grid.ofRows
private theorem box12112_28_gram869_right_eq : splitChild? row12112Orientation.signs box12112_28_gram869_run0 0 0 2 3 (65499201282187) true = box12112_28_gram869_right := by decide +kernel

private def box12112_28_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram869_left.bind (run row12112Orientation.signs 5 0x75219271728351322130))).map Grid.toRows)
private def box12112_28_gram870_run0 : Option (Grid 12) := box12112_28_gram870_run0Rows.map Grid.ofRows
private theorem box12112_28_gram870_run0_eq : (box12112_28_gram869_left.bind (run row12112Orientation.signs 5 0x75219271728351322130)) = box12112_28_gram870_run0 := by decide +kernel

private theorem box12112_28_gram870_run : box12112_28_gram869_left.bind (run row12112Orientation.signs 5 0x75219271728351322130) = box12112_28_gram870_run0 :=
  box12112_28_gram870_run0_eq

private def box12112_28_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram870_run0 0 0 3 6 (79764736570182) false).map Grid.toRows)
private def box12112_28_gram870_left : Option (Grid 12) := box12112_28_gram870_leftRows.map Grid.ofRows
private theorem box12112_28_gram870_left_eq : splitChild? row12112Orientation.signs box12112_28_gram870_run0 0 0 3 6 (79764736570182) false = box12112_28_gram870_left := by decide +kernel

private def box12112_28_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram870_run0 0 0 3 6 (79764736570182) true).map Grid.toRows)
private def box12112_28_gram870_right : Option (Grid 12) := box12112_28_gram870_rightRows.map Grid.ofRows
private theorem box12112_28_gram870_right_eq : splitChild? row12112Orientation.signs box12112_28_gram870_run0 0 0 3 6 (79764736570182) true = box12112_28_gram870_right := by decide +kernel

private theorem box12112_28_gram871_run : box12112_28_gram870_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram870_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram870_left

private def box12112_28_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram870_left 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram871_left : Option (Grid 12) := box12112_28_gram871_leftRows.map Grid.ofRows
private theorem box12112_28_gram871_left_eq : splitChild? row12112Orientation.signs box12112_28_gram870_left 0 0 2 8 (-152780222060812) false = box12112_28_gram871_left := by decide +kernel

private def box12112_28_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram870_left 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram871_right : Option (Grid 12) := box12112_28_gram871_rightRows.map Grid.ofRows
private theorem box12112_28_gram871_right_eq : splitChild? row12112Orientation.signs box12112_28_gram870_left 0 0 2 8 (-152780222060812) true = box12112_28_gram871_right := by decide +kernel

private def box12112_28_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram871_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram872_run0 : Option (Grid 12) := box12112_28_gram872_run0Rows.map Grid.ofRows
private theorem box12112_28_gram872_run0_eq : (box12112_28_gram871_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram872_run0 := by decide +kernel

private theorem box12112_28_gram872_run : box12112_28_gram871_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram872_run0 :=
  box12112_28_gram872_run0_eq

def box12112_28_gram872 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram872_checked : box12112_28_gram872.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram871_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram872_run (by decide +kernel)

private def box12112_28_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram871_right.bind (run row12112Orientation.signs 10 0xb372b263b372b263b372b263b3727285b2635382))).map Grid.toRows)
private def box12112_28_gram873_run0 : Option (Grid 12) := box12112_28_gram873_run0Rows.map Grid.ofRows
private theorem box12112_28_gram873_run0_eq : (box12112_28_gram871_right.bind (run row12112Orientation.signs 10 0xb372b263b372b263b372b263b3727285b2635382)) = box12112_28_gram873_run0 := by decide +kernel

private theorem box12112_28_gram873_run : box12112_28_gram871_right.bind (run row12112Orientation.signs 10 0xb372b263b372b263b372b263b3727285b2635382) = box12112_28_gram873_run0 :=
  box12112_28_gram873_run0_eq

private def box12112_28_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram873_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram873_left : Option (Grid 12) := box12112_28_gram873_leftRows.map Grid.ofRows
private theorem box12112_28_gram873_left_eq : splitChild? row12112Orientation.signs box12112_28_gram873_run0 0 0 2 3 (59379061444941) false = box12112_28_gram873_left := by decide +kernel

private def box12112_28_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram873_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram873_right : Option (Grid 12) := box12112_28_gram873_rightRows.map Grid.ofRows
private theorem box12112_28_gram873_right_eq : splitChild? row12112Orientation.signs box12112_28_gram873_run0 0 0 2 3 (59379061444941) true = box12112_28_gram873_right := by decide +kernel

private def box12112_28_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram873_left.bind (run row12112Orientation.signs 13 0x51bab1a5a194b5635382b37291626532b1326132513292712130))).map Grid.toRows)
private def box12112_28_gram874_run0 : Option (Grid 12) := box12112_28_gram874_run0Rows.map Grid.ofRows
private theorem box12112_28_gram874_run0_eq : (box12112_28_gram873_left.bind (run row12112Orientation.signs 13 0x51bab1a5a194b5635382b37291626532b1326132513292712130)) = box12112_28_gram874_run0 := by decide +kernel

private theorem box12112_28_gram874_run : box12112_28_gram873_left.bind (run row12112Orientation.signs 13 0x51bab1a5a194b5635382b37291626532b1326132513292712130) = box12112_28_gram874_run0 :=
  box12112_28_gram874_run0_eq

def box12112_28_gram874 : Tree 12 := .close 13 0x51bab1a5a194b5635382b37291626532b1326132513292712130
private theorem box12112_28_gram874_checked : box12112_28_gram874.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram873_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram874_run (by decide +kernel)

private def box12112_28_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram873_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram875_run0 : Option (Grid 12) := box12112_28_gram875_run0Rows.map Grid.ofRows
private theorem box12112_28_gram875_run0_eq : (box12112_28_gram873_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram875_run0 := by decide +kernel

private theorem box12112_28_gram875_run : box12112_28_gram873_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram875_run0 :=
  box12112_28_gram875_run0_eq

def box12112_28_gram875 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram875_checked : box12112_28_gram875.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram873_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram875_run (by decide +kernel)

def box12112_28_gram873 : Tree 12 := .split 10 0xb372b263b372b263b372b263b3727285b2635382 2 3 (59379061444941) box12112_28_gram874 box12112_28_gram875
private theorem box12112_28_gram873_checked : box12112_28_gram873.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram871_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram873_run box12112_28_gram873_left_eq box12112_28_gram873_right_eq box12112_28_gram874_checked box12112_28_gram875_checked

def box12112_28_gram871 : Tree 12 := .split 0 0x0 2 8 (-152780222060812) box12112_28_gram872 box12112_28_gram873
private theorem box12112_28_gram871_checked : box12112_28_gram871.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram870_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram871_run box12112_28_gram871_left_eq box12112_28_gram871_right_eq box12112_28_gram872_checked box12112_28_gram873_checked

private def box12112_28_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram870_right.bind (run row12112Orientation.signs 32 0xb263706376b2b372b36272857563b26376b2b372b36280624210728586737563b26376b2b372b362763272857563b26376b2b372b362b263b372b3627285b263b362b2639162b0629062653261326032))).map Grid.toRows)
private def box12112_28_gram876_run0 : Option (Grid 12) := box12112_28_gram876_run0Rows.map Grid.ofRows
private theorem box12112_28_gram876_run0_eq : (box12112_28_gram870_right.bind (run row12112Orientation.signs 32 0xb263706376b2b372b36272857563b26376b2b372b36280624210728586737563b26376b2b372b362763272857563b26376b2b372b362b263b372b3627285b263b362b2639162b0629062653261326032)) = box12112_28_gram876_run0 := by decide +kernel

private def box12112_28_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram876_run0.bind (run row12112Orientation.signs 8 0xb263706376b2b372b36272857563b263))).map Grid.toRows)
private def box12112_28_gram876_run32 : Option (Grid 12) := box12112_28_gram876_run32Rows.map Grid.ofRows
private theorem box12112_28_gram876_run32_eq : (box12112_28_gram876_run0.bind (run row12112Orientation.signs 8 0xb263706376b2b372b36272857563b263)) = box12112_28_gram876_run32 := by decide +kernel

private theorem box12112_28_gram876_run : box12112_28_gram870_right.bind (run row12112Orientation.signs 40 0xb263706376b2b372b36272857563b26376b2b372b36280624210728586737563b26376b2b372b362763272857563b26376b2b372b362b263b372b3627285b263b362b2639162b0629062653261326032) = box12112_28_gram876_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb263706376b2b372b36272857563b26376b2b372b36280624210728586737563b26376b2b372b362763272857563b26376b2b372b362b263b372b3627285b263b362b2639162b0629062653261326032 box12112_28_gram876_run0_eq (box12112_28_gram876_run32_eq)

private def box12112_28_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram876_run32 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram876_left : Option (Grid 12) := box12112_28_gram876_leftRows.map Grid.ofRows
private theorem box12112_28_gram876_left_eq : splitChild? row12112Orientation.signs box12112_28_gram876_run32 0 0 2 8 (-152780222060812) false = box12112_28_gram876_left := by decide +kernel

private def box12112_28_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram876_run32 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram876_right : Option (Grid 12) := box12112_28_gram876_rightRows.map Grid.ofRows
private theorem box12112_28_gram876_right_eq : splitChild? row12112Orientation.signs box12112_28_gram876_run32 0 0 2 8 (-152780222060812) true = box12112_28_gram876_right := by decide +kernel

private def box12112_28_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram876_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram877_run0 : Option (Grid 12) := box12112_28_gram877_run0Rows.map Grid.ofRows
private theorem box12112_28_gram877_run0_eq : (box12112_28_gram876_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram877_run0 := by decide +kernel

private theorem box12112_28_gram877_run : box12112_28_gram876_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram877_run0 :=
  box12112_28_gram877_run0_eq

def box12112_28_gram877 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram877_checked : box12112_28_gram877.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram876_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram877_run (by decide +kernel)

private def box12112_28_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram876_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132432142a54391a2b893b6a8b5a194b873b563b263b37291729362653271329271b98072857183b873b263b0635382b372b362815281329071))).map Grid.toRows)
private def box12112_28_gram878_run0 : Option (Grid 12) := box12112_28_gram878_run0Rows.map Grid.ofRows
private theorem box12112_28_gram878_run0_eq : (box12112_28_gram876_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132432142a54391a2b893b6a8b5a194b873b563b263b37291729362653271329271b98072857183b873b263b0635382b372b362815281329071)) = box12112_28_gram878_run0 := by decide +kernel

private theorem box12112_28_gram878_run : box12112_28_gram876_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132432142a54391a2b893b6a8b5a194b873b563b263b37291729362653271329271b98072857183b873b263b0635382b372b362815281329071) = box12112_28_gram878_run0 :=
  box12112_28_gram878_run0_eq

def box12112_28_gram878 : Tree 12 := .close 32 0xb1a4a152b432b132432142a54391a2b893b6a8b5a194b873b563b263b37291729362653271329271b98072857183b873b263b0635382b372b362815281329071
private theorem box12112_28_gram878_checked : box12112_28_gram878.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram876_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram878_run (by decide +kernel)

def box12112_28_gram876 : Tree 12 := .split 40 0xb263706376b2b372b36272857563b26376b2b372b36280624210728586737563b26376b2b372b362763272857563b26376b2b372b362b263b372b3627285b263b362b2639162b0629062653261326032 2 8 (-152780222060812) box12112_28_gram877 box12112_28_gram878
private theorem box12112_28_gram876_checked : box12112_28_gram876.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram870_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram876_run box12112_28_gram876_left_eq box12112_28_gram876_right_eq box12112_28_gram877_checked box12112_28_gram878_checked

def box12112_28_gram870 : Tree 12 := .split 5 0x75219271728351322130 3 6 (79764736570182) box12112_28_gram871 box12112_28_gram876
private theorem box12112_28_gram870_checked : box12112_28_gram870.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram869_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram870_run box12112_28_gram870_left_eq box12112_28_gram870_right_eq box12112_28_gram871_checked box12112_28_gram876_checked

private def box12112_28_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram869_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram879_run0 : Option (Grid 12) := box12112_28_gram879_run0Rows.map Grid.ofRows
private theorem box12112_28_gram879_run0_eq : (box12112_28_gram869_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram879_run0 := by decide +kernel

private theorem box12112_28_gram879_run : box12112_28_gram869_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram879_run0 :=
  box12112_28_gram879_run0_eq

def box12112_28_gram879 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram879_checked : box12112_28_gram879.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram869_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram879_run (by decide +kernel)

def box12112_28_gram869 : Tree 12 := .split 1 0xb162 2 3 (65499201282187) box12112_28_gram870 box12112_28_gram879
private theorem box12112_28_gram869_checked : box12112_28_gram869.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram868_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram869_run box12112_28_gram869_left_eq box12112_28_gram869_right_eq box12112_28_gram870_checked box12112_28_gram879_checked

private theorem box12112_28_gram880_run : box12112_28_gram868_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram868_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram868_right

private def box12112_28_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram868_right 0 0 2 3 (65499201282187) false).map Grid.toRows)
private def box12112_28_gram880_left : Option (Grid 12) := box12112_28_gram880_leftRows.map Grid.ofRows
private theorem box12112_28_gram880_left_eq : splitChild? row12112Orientation.signs box12112_28_gram868_right 0 0 2 3 (65499201282187) false = box12112_28_gram880_left := by decide +kernel

private def box12112_28_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram868_right 0 0 2 3 (65499201282187) true).map Grid.toRows)
private def box12112_28_gram880_right : Option (Grid 12) := box12112_28_gram880_rightRows.map Grid.ofRows
private theorem box12112_28_gram880_right_eq : splitChild? row12112Orientation.signs box12112_28_gram868_right 0 0 2 3 (65499201282187) true = box12112_28_gram880_right := by decide +kernel

private def box12112_28_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram880_left.bind (run row12112Orientation.signs 13 0xb263b3729271b16072857563b2637263b0636532513260322130))).map Grid.toRows)
private def box12112_28_gram881_run0 : Option (Grid 12) := box12112_28_gram881_run0Rows.map Grid.ofRows
private theorem box12112_28_gram881_run0_eq : (box12112_28_gram880_left.bind (run row12112Orientation.signs 13 0xb263b3729271b16072857563b2637263b0636532513260322130)) = box12112_28_gram881_run0 := by decide +kernel

private theorem box12112_28_gram881_run : box12112_28_gram880_left.bind (run row12112Orientation.signs 13 0xb263b3729271b16072857563b2637263b0636532513260322130) = box12112_28_gram881_run0 :=
  box12112_28_gram881_run0_eq

private def box12112_28_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram881_run0 0 0 3 6 (79764736570182) false).map Grid.toRows)
private def box12112_28_gram881_left : Option (Grid 12) := box12112_28_gram881_leftRows.map Grid.ofRows
private theorem box12112_28_gram881_left_eq : splitChild? row12112Orientation.signs box12112_28_gram881_run0 0 0 3 6 (79764736570182) false = box12112_28_gram881_left := by decide +kernel

private def box12112_28_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram881_run0 0 0 3 6 (79764736570182) true).map Grid.toRows)
private def box12112_28_gram881_right : Option (Grid 12) := box12112_28_gram881_rightRows.map Grid.ofRows
private theorem box12112_28_gram881_right_eq : splitChild? row12112Orientation.signs box12112_28_gram881_run0 0 0 3 6 (79764736570182) true = box12112_28_gram881_right := by decide +kernel

private def box12112_28_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram881_left.bind (run row12112Orientation.signs 12 0x72857563b2637263b372a1947683b2637263b37291626132))).map Grid.toRows)
private def box12112_28_gram882_run0 : Option (Grid 12) := box12112_28_gram882_run0Rows.map Grid.ofRows
private theorem box12112_28_gram882_run0_eq : (box12112_28_gram881_left.bind (run row12112Orientation.signs 12 0x72857563b2637263b372a1947683b2637263b37291626132)) = box12112_28_gram882_run0 := by decide +kernel

private theorem box12112_28_gram882_run : box12112_28_gram881_left.bind (run row12112Orientation.signs 12 0x72857563b2637263b372a1947683b2637263b37291626132) = box12112_28_gram882_run0 :=
  box12112_28_gram882_run0_eq

private def box12112_28_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram882_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram882_left : Option (Grid 12) := box12112_28_gram882_leftRows.map Grid.ofRows
private theorem box12112_28_gram882_left_eq : splitChild? row12112Orientation.signs box12112_28_gram882_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram882_left := by decide +kernel

private def box12112_28_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram882_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram882_right : Option (Grid 12) := box12112_28_gram882_rightRows.map Grid.ofRows
private theorem box12112_28_gram882_right_eq : splitChild? row12112Orientation.signs box12112_28_gram882_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram882_right := by decide +kernel

private def box12112_28_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram882_left.bind (run row12112Orientation.signs 8 0xb263b372b263b37272857283b263b372))).map Grid.toRows)
private def box12112_28_gram883_run0 : Option (Grid 12) := box12112_28_gram883_run0Rows.map Grid.ofRows
private theorem box12112_28_gram883_run0_eq : (box12112_28_gram882_left.bind (run row12112Orientation.signs 8 0xb263b372b263b37272857283b263b372)) = box12112_28_gram883_run0 := by decide +kernel

private theorem box12112_28_gram883_run : box12112_28_gram882_left.bind (run row12112Orientation.signs 8 0xb263b372b263b37272857283b263b372) = box12112_28_gram883_run0 :=
  box12112_28_gram883_run0_eq

private def box12112_28_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram883_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram883_left : Option (Grid 12) := box12112_28_gram883_leftRows.map Grid.ofRows
private theorem box12112_28_gram883_left_eq : splitChild? row12112Orientation.signs box12112_28_gram883_run0 0 0 2 3 (59379061444941) false = box12112_28_gram883_left := by decide +kernel

private def box12112_28_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram883_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram883_right : Option (Grid 12) := box12112_28_gram883_rightRows.map Grid.ofRows
private theorem box12112_28_gram883_right_eq : splitChild? row12112Orientation.signs box12112_28_gram883_run0 0 0 2 3 (59379061444941) true = box12112_28_gram883_right := by decide +kernel

private def box12112_28_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram883_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a194b563b372b36291626532b132613251322130))).map Grid.toRows)
private def box12112_28_gram884_run0 : Option (Grid 12) := box12112_28_gram884_run0Rows.map Grid.ofRows
private theorem box12112_28_gram884_run0_eq : (box12112_28_gram883_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a194b563b372b36291626532b132613251322130)) = box12112_28_gram884_run0 := by decide +kernel

private theorem box12112_28_gram884_run : box12112_28_gram883_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a194b563b372b36291626532b132613251322130) = box12112_28_gram884_run0 :=
  box12112_28_gram884_run0_eq

def box12112_28_gram884 : Tree 12 := .close 16 0xb1a2a152a2b1a25151bab1a5a194b563b372b36291626532b132613251322130
private theorem box12112_28_gram884_checked : box12112_28_gram884.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram883_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram884_run (by decide +kernel)

private def box12112_28_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram883_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a194b563b36291626532b1326132513292712130))).map Grid.toRows)
private def box12112_28_gram885_run0 : Option (Grid 12) := box12112_28_gram885_run0Rows.map Grid.ofRows
private theorem box12112_28_gram885_run0_eq : (box12112_28_gram883_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a194b563b36291626532b1326132513292712130)) = box12112_28_gram885_run0 := by decide +kernel

private theorem box12112_28_gram885_run : box12112_28_gram883_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a194b563b36291626532b1326132513292712130) = box12112_28_gram885_run0 :=
  box12112_28_gram885_run0_eq

def box12112_28_gram885 : Tree 12 := .close 16 0xb1a2a152a2b1a25151bab1a5a194b563b36291626532b1326132513292712130
private theorem box12112_28_gram885_checked : box12112_28_gram885.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram883_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram885_run (by decide +kernel)

def box12112_28_gram883 : Tree 12 := .split 8 0xb263b372b263b37272857283b263b372 2 3 (59379061444941) box12112_28_gram884 box12112_28_gram885
private theorem box12112_28_gram883_checked : box12112_28_gram883.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram882_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram883_run box12112_28_gram883_left_eq box12112_28_gram883_right_eq box12112_28_gram884_checked box12112_28_gram885_checked

private def box12112_28_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram882_right.bind (run row12112Orientation.signs 32 0xb1a4b4a2a152b13242b1425151baa2b854969586a8b5b873b563b263b372b362a152b8328632b132a2b8a8b58673b863b563b263b3727632653251327283b2635382b372b362))).map Grid.toRows)
private def box12112_28_gram886_run0 : Option (Grid 12) := box12112_28_gram886_run0Rows.map Grid.ofRows
private theorem box12112_28_gram886_run0_eq : (box12112_28_gram882_right.bind (run row12112Orientation.signs 32 0xb1a4b4a2a152b13242b1425151baa2b854969586a8b5b873b563b263b372b362a152b8328632b132a2b8a8b58673b863b563b263b3727632653251327283b2635382b372b362)) = box12112_28_gram886_run0 := by decide +kernel

private def box12112_28_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram886_run0.bind (run row12112Orientation.signs 3 0xb1a4b4a2a152))).map Grid.toRows)
private def box12112_28_gram886_run32 : Option (Grid 12) := box12112_28_gram886_run32Rows.map Grid.ofRows
private theorem box12112_28_gram886_run32_eq : (box12112_28_gram886_run0.bind (run row12112Orientation.signs 3 0xb1a4b4a2a152)) = box12112_28_gram886_run32 := by decide +kernel

private theorem box12112_28_gram886_run : box12112_28_gram882_right.bind (run row12112Orientation.signs 35 0xb1a4b4a2a152b13242b1425151baa2b854969586a8b5b873b563b263b372b362a152b8328632b132a2b8a8b58673b863b563b263b3727632653251327283b2635382b372b362) = box12112_28_gram886_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4b4a2a152b13242b1425151baa2b854969586a8b5b873b563b263b372b362a152b8328632b132a2b8a8b58673b863b563b263b3727632653251327283b2635382b372b362 box12112_28_gram886_run0_eq (box12112_28_gram886_run32_eq)

def box12112_28_gram886 : Tree 12 := .close 35 0xb1a4b4a2a152b13242b1425151baa2b854969586a8b5b873b563b263b372b362a152b8328632b132a2b8a8b58673b863b563b263b3727632653251327283b2635382b372b362
private theorem box12112_28_gram886_checked : box12112_28_gram886.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram882_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram886_run (by decide +kernel)

def box12112_28_gram882 : Tree 12 := .split 12 0x72857563b2637263b372a1947683b2637263b37291626132 2 8 (-130234429369521) box12112_28_gram883 box12112_28_gram886
private theorem box12112_28_gram882_checked : box12112_28_gram882.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram881_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram882_run box12112_28_gram882_left_eq box12112_28_gram882_right_eq box12112_28_gram883_checked box12112_28_gram886_checked

private def box12112_28_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram881_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132432142a54391a2b893b6a8b5b873b563b263b372b36293629271b9804210b873b263b063b372b36272857563b2637263b372728576837563b2637263b372b3629162b0629062653261326032))).map Grid.toRows)
private def box12112_28_gram887_run0 : Option (Grid 12) := box12112_28_gram887_run0Rows.map Grid.ofRows
private theorem box12112_28_gram887_run0_eq : (box12112_28_gram881_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132432142a54391a2b893b6a8b5b873b563b263b372b36293629271b9804210b873b263b063b372b36272857563b2637263b372728576837563b2637263b372b3629162b0629062653261326032)) = box12112_28_gram887_run0 := by decide +kernel

private def box12112_28_gram887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram887_run0.bind (run row12112Orientation.signs 10 0xb1a4a152b432b132432142a54391a2b893b6a8b5))).map Grid.toRows)
private def box12112_28_gram887_run32 : Option (Grid 12) := box12112_28_gram887_run32Rows.map Grid.ofRows
private theorem box12112_28_gram887_run32_eq : (box12112_28_gram887_run0.bind (run row12112Orientation.signs 10 0xb1a4a152b432b132432142a54391a2b893b6a8b5)) = box12112_28_gram887_run32 := by decide +kernel

private theorem box12112_28_gram887_run : box12112_28_gram881_right.bind (run row12112Orientation.signs 42 0xb1a4a152b432b132432142a54391a2b893b6a8b5b873b563b263b372b36293629271b9804210b873b263b063b372b36272857563b2637263b372728576837563b2637263b372b3629162b0629062653261326032) = box12112_28_gram887_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a4a152b432b132432142a54391a2b893b6a8b5b873b563b263b372b36293629271b9804210b873b263b063b372b36272857563b2637263b372728576837563b2637263b372b3629162b0629062653261326032 box12112_28_gram887_run0_eq (box12112_28_gram887_run32_eq)

def box12112_28_gram887 : Tree 12 := .close 42 0xb1a4a152b432b132432142a54391a2b893b6a8b5b873b563b263b372b36293629271b9804210b873b263b063b372b36272857563b2637263b372728576837563b2637263b372b3629162b0629062653261326032
private theorem box12112_28_gram887_checked : box12112_28_gram887.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram881_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram887_run (by decide +kernel)

def box12112_28_gram881 : Tree 12 := .split 13 0xb263b3729271b16072857563b2637263b0636532513260322130 3 6 (79764736570182) box12112_28_gram882 box12112_28_gram887
private theorem box12112_28_gram881_checked : box12112_28_gram881.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram880_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram881_run box12112_28_gram881_left_eq box12112_28_gram881_right_eq box12112_28_gram882_checked box12112_28_gram887_checked

private def box12112_28_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram880_right.bind (run row12112Orientation.signs 14 0x92717521b1607285728371837563b063425381528132513260322130))).map Grid.toRows)
private def box12112_28_gram888_run0 : Option (Grid 12) := box12112_28_gram888_run0Rows.map Grid.ofRows
private theorem box12112_28_gram888_run0_eq : (box12112_28_gram880_right.bind (run row12112Orientation.signs 14 0x92717521b1607285728371837563b063425381528132513260322130)) = box12112_28_gram888_run0 := by decide +kernel

private theorem box12112_28_gram888_run : box12112_28_gram880_right.bind (run row12112Orientation.signs 14 0x92717521b1607285728371837563b063425381528132513260322130) = box12112_28_gram888_run0 :=
  box12112_28_gram888_run0_eq

private def box12112_28_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram888_run0 0 0 3 6 (79764736570182) false).map Grid.toRows)
private def box12112_28_gram888_left : Option (Grid 12) := box12112_28_gram888_leftRows.map Grid.ofRows
private theorem box12112_28_gram888_left_eq : splitChild? row12112Orientation.signs box12112_28_gram888_run0 0 0 3 6 (79764736570182) false = box12112_28_gram888_left := by decide +kernel

private def box12112_28_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram888_run0 0 0 3 6 (79764736570182) true).map Grid.toRows)
private def box12112_28_gram888_right : Option (Grid 12) := box12112_28_gram888_rightRows.map Grid.ofRows
private theorem box12112_28_gram888_right_eq : splitChild? row12112Orientation.signs box12112_28_gram888_run0 0 0 3 6 (79764736570182) true = box12112_28_gram888_right := by decide +kernel

private def box12112_28_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram888_left.bind (run row12112Orientation.signs 5 0x70637683916261326032))).map Grid.toRows)
private def box12112_28_gram889_run0 : Option (Grid 12) := box12112_28_gram889_run0Rows.map Grid.ofRows
private theorem box12112_28_gram889_run0_eq : (box12112_28_gram888_left.bind (run row12112Orientation.signs 5 0x70637683916261326032)) = box12112_28_gram889_run0 := by decide +kernel

private theorem box12112_28_gram889_run : box12112_28_gram888_left.bind (run row12112Orientation.signs 5 0x70637683916261326032) = box12112_28_gram889_run0 :=
  box12112_28_gram889_run0_eq

private def box12112_28_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram889_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram889_left : Option (Grid 12) := box12112_28_gram889_leftRows.map Grid.ofRows
private theorem box12112_28_gram889_left_eq : splitChild? row12112Orientation.signs box12112_28_gram889_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram889_left := by decide +kernel

private def box12112_28_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram889_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram889_right : Option (Grid 12) := box12112_28_gram889_rightRows.map Grid.ofRows
private theorem box12112_28_gram889_right_eq : splitChild? row12112Orientation.signs box12112_28_gram889_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram889_right := by decide +kernel

private def box12112_28_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram889_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3724031b263b3724391b263936292717285728375217280))).map Grid.toRows)
private def box12112_28_gram890_run0 : Option (Grid 12) := box12112_28_gram890_run0Rows.map Grid.ofRows
private theorem box12112_28_gram890_run0_eq : (box12112_28_gram889_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3724031b263b3724391b263936292717285728375217280)) = box12112_28_gram890_run0 := by decide +kernel

private theorem box12112_28_gram890_run : box12112_28_gram889_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3724031b263b3724391b263936292717285728375217280) = box12112_28_gram890_run0 :=
  box12112_28_gram890_run0_eq

private def box12112_28_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram890_run0 0 0 2 3 (71619341119433) false).map Grid.toRows)
private def box12112_28_gram890_left : Option (Grid 12) := box12112_28_gram890_leftRows.map Grid.ofRows
private theorem box12112_28_gram890_left_eq : splitChild? row12112Orientation.signs box12112_28_gram890_run0 0 0 2 3 (71619341119433) false = box12112_28_gram890_left := by decide +kernel

private def box12112_28_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram890_run0 0 0 2 3 (71619341119433) true).map Grid.toRows)
private def box12112_28_gram890_right : Option (Grid 12) := box12112_28_gram890_rightRows.map Grid.ofRows
private theorem box12112_28_gram890_right_eq : splitChild? row12112Orientation.signs box12112_28_gram890_run0 0 0 2 3 (71619341119433) true = box12112_28_gram890_right := by decide +kernel

private def box12112_28_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram890_left.bind (run row12112Orientation.signs 30 0xb1a4a194a982b172a152b4325132a2b19271a25143214210b1a5a1947183b563b263425353825182b372b17291628152653281327132613251322130))).map Grid.toRows)
private def box12112_28_gram891_run0 : Option (Grid 12) := box12112_28_gram891_run0Rows.map Grid.ofRows
private theorem box12112_28_gram891_run0_eq : (box12112_28_gram890_left.bind (run row12112Orientation.signs 30 0xb1a4a194a982b172a152b4325132a2b19271a25143214210b1a5a1947183b563b263425353825182b372b17291628152653281327132613251322130)) = box12112_28_gram891_run0 := by decide +kernel

private theorem box12112_28_gram891_run : box12112_28_gram890_left.bind (run row12112Orientation.signs 30 0xb1a4a194a982b172a152b4325132a2b19271a25143214210b1a5a1947183b563b263425353825182b372b17291628152653281327132613251322130) = box12112_28_gram891_run0 :=
  box12112_28_gram891_run0_eq

def box12112_28_gram891 : Tree 12 := .close 30 0xb1a4a194a982b172a152b4325132a2b19271a25143214210b1a5a1947183b563b263425353825182b372b17291628152653281327132613251322130
private theorem box12112_28_gram891_checked : box12112_28_gram891.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram890_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram891_run (by decide +kernel)

private def box12112_28_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram890_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram892_run0 : Option (Grid 12) := box12112_28_gram892_run0Rows.map Grid.ofRows
private theorem box12112_28_gram892_run0_eq : (box12112_28_gram890_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram892_run0 := by decide +kernel

private theorem box12112_28_gram892_run : box12112_28_gram890_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram892_run0 :=
  box12112_28_gram892_run0_eq

def box12112_28_gram892 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram892_checked : box12112_28_gram892.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram890_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram892_run (by decide +kernel)

def box12112_28_gram890 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b3724031b263b3724391b263936292717285728375217280 2 3 (71619341119433) box12112_28_gram891 box12112_28_gram892
private theorem box12112_28_gram890_checked : box12112_28_gram890.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram889_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram890_run box12112_28_gram890_left_eq box12112_28_gram890_right_eq box12112_28_gram891_checked box12112_28_gram892_checked

private def box12112_28_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram889_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3724031b2634391b372936292717285b263))).map Grid.toRows)
private def box12112_28_gram893_run0 : Option (Grid 12) := box12112_28_gram893_run0Rows.map Grid.ofRows
private theorem box12112_28_gram893_run0_eq : (box12112_28_gram889_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3724031b2634391b372936292717285b263)) = box12112_28_gram893_run0 := by decide +kernel

private theorem box12112_28_gram893_run : box12112_28_gram889_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3724031b2634391b372936292717285b263) = box12112_28_gram893_run0 :=
  box12112_28_gram893_run0_eq

private def box12112_28_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram893_run0 0 0 2 3 (71619341119433) false).map Grid.toRows)
private def box12112_28_gram893_left : Option (Grid 12) := box12112_28_gram893_leftRows.map Grid.ofRows
private theorem box12112_28_gram893_left_eq : splitChild? row12112Orientation.signs box12112_28_gram893_run0 0 0 2 3 (71619341119433) false = box12112_28_gram893_left := by decide +kernel

private def box12112_28_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram893_run0 0 0 2 3 (71619341119433) true).map Grid.toRows)
private def box12112_28_gram893_right : Option (Grid 12) := box12112_28_gram893_rightRows.map Grid.ofRows
private theorem box12112_28_gram893_right_eq : splitChild? row12112Orientation.signs box12112_28_gram893_run0 0 0 2 3 (71619341119433) true = box12112_28_gram893_right := by decide +kernel

private def box12112_28_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram893_left.bind (run row12112Orientation.signs 21 0xb241b4214296b43264514251432154bab563b432b13243914210b263b372936291626532613251322130))).map Grid.toRows)
private def box12112_28_gram894_run0 : Option (Grid 12) := box12112_28_gram894_run0Rows.map Grid.ofRows
private theorem box12112_28_gram894_run0_eq : (box12112_28_gram893_left.bind (run row12112Orientation.signs 21 0xb241b4214296b43264514251432154bab563b432b13243914210b263b372936291626532613251322130)) = box12112_28_gram894_run0 := by decide +kernel

private theorem box12112_28_gram894_run : box12112_28_gram893_left.bind (run row12112Orientation.signs 21 0xb241b4214296b43264514251432154bab563b432b13243914210b263b372936291626532613251322130) = box12112_28_gram894_run0 :=
  box12112_28_gram894_run0_eq

def box12112_28_gram894 : Tree 12 := .close 21 0xb241b4214296b43264514251432154bab563b432b13243914210b263b372936291626532613251322130
private theorem box12112_28_gram894_checked : box12112_28_gram894.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram893_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram894_run (by decide +kernel)

private def box12112_28_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram893_right.bind (run row12112Orientation.signs 30 0xb241b42142104296b172b43264514031432154bab563b263b372b4324391421072837183b2634253b372936291628152653281326132513292712130))).map Grid.toRows)
private def box12112_28_gram895_run0 : Option (Grid 12) := box12112_28_gram895_run0Rows.map Grid.ofRows
private theorem box12112_28_gram895_run0_eq : (box12112_28_gram893_right.bind (run row12112Orientation.signs 30 0xb241b42142104296b172b43264514031432154bab563b263b372b4324391421072837183b2634253b372936291628152653281326132513292712130)) = box12112_28_gram895_run0 := by decide +kernel

private theorem box12112_28_gram895_run : box12112_28_gram893_right.bind (run row12112Orientation.signs 30 0xb241b42142104296b172b43264514031432154bab563b263b372b4324391421072837183b2634253b372936291628152653281326132513292712130) = box12112_28_gram895_run0 :=
  box12112_28_gram895_run0_eq

def box12112_28_gram895 : Tree 12 := .close 30 0xb241b42142104296b172b43264514031432154bab563b263b372b4324391421072837183b2634253b372936291628152653281326132513292712130
private theorem box12112_28_gram895_checked : box12112_28_gram895.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram893_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram895_run (by decide +kernel)

def box12112_28_gram893 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b3724031b2634391b372936292717285b263 2 3 (71619341119433) box12112_28_gram894 box12112_28_gram895
private theorem box12112_28_gram893_checked : box12112_28_gram893.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram889_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram893_run box12112_28_gram893_left_eq box12112_28_gram893_right_eq box12112_28_gram894_checked box12112_28_gram895_checked

def box12112_28_gram889 : Tree 12 := .split 5 0x70637683916261326032 2 8 (-130234429369521) box12112_28_gram890 box12112_28_gram893
private theorem box12112_28_gram889_checked : box12112_28_gram889.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram888_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram889_run box12112_28_gram889_left_eq box12112_28_gram889_right_eq box12112_28_gram890_checked box12112_28_gram893_checked

private def box12112_28_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram888_right.bind (run row12112Orientation.signs 4 0x7263768391626132))).map Grid.toRows)
private def box12112_28_gram896_run0 : Option (Grid 12) := box12112_28_gram896_run0Rows.map Grid.ofRows
private theorem box12112_28_gram896_run0_eq : (box12112_28_gram888_right.bind (run row12112Orientation.signs 4 0x7263768391626132)) = box12112_28_gram896_run0 := by decide +kernel

private theorem box12112_28_gram896_run : box12112_28_gram888_right.bind (run row12112Orientation.signs 4 0x7263768391626132) = box12112_28_gram896_run0 :=
  box12112_28_gram896_run0_eq

private def box12112_28_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram896_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram896_left : Option (Grid 12) := box12112_28_gram896_leftRows.map Grid.ofRows
private theorem box12112_28_gram896_left_eq : splitChild? row12112Orientation.signs box12112_28_gram896_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram896_left := by decide +kernel

private def box12112_28_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram896_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram896_right : Option (Grid 12) := box12112_28_gram896_rightRows.map Grid.ofRows
private theorem box12112_28_gram896_right_eq : splitChild? row12112Orientation.signs box12112_28_gram896_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram896_right := by decide +kernel

private def box12112_28_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram896_left.bind (run row12112Orientation.signs 13 0xb263b3724210b263b3724391728572837563b263425353829362))).map Grid.toRows)
private def box12112_28_gram897_run0 : Option (Grid 12) := box12112_28_gram897_run0Rows.map Grid.ofRows
private theorem box12112_28_gram897_run0_eq : (box12112_28_gram896_left.bind (run row12112Orientation.signs 13 0xb263b3724210b263b3724391728572837563b263425353829362)) = box12112_28_gram897_run0 := by decide +kernel

private theorem box12112_28_gram897_run : box12112_28_gram896_left.bind (run row12112Orientation.signs 13 0xb263b3724210b263b3724391728572837563b263425353829362) = box12112_28_gram897_run0 :=
  box12112_28_gram897_run0_eq

private def box12112_28_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram897_run0 0 0 2 3 (71619341119433) false).map Grid.toRows)
private def box12112_28_gram897_left : Option (Grid 12) := box12112_28_gram897_leftRows.map Grid.ofRows
private theorem box12112_28_gram897_left_eq : splitChild? row12112Orientation.signs box12112_28_gram897_run0 0 0 2 3 (71619341119433) false = box12112_28_gram897_left := by decide +kernel

private def box12112_28_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram897_run0 0 0 2 3 (71619341119433) true).map Grid.toRows)
private def box12112_28_gram897_right : Option (Grid 12) := box12112_28_gram897_rightRows.map Grid.ofRows
private theorem box12112_28_gram897_right_eq : splitChild? row12112Orientation.signs box12112_28_gram897_run0 0 0 2 3 (71619341119433) true = box12112_28_gram897_right := by decide +kernel

private def box12112_28_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram897_left.bind (run row12112Orientation.signs 32 0xb1a4a194a982b172a152b4325132a2b192714351a251425154bab1a5a1947183b563b26353825182b372b172b362916281526532b432813271326132513243212130))).map Grid.toRows)
private def box12112_28_gram898_run0 : Option (Grid 12) := box12112_28_gram898_run0Rows.map Grid.ofRows
private theorem box12112_28_gram898_run0_eq : (box12112_28_gram897_left.bind (run row12112Orientation.signs 32 0xb1a4a194a982b172a152b4325132a2b192714351a251425154bab1a5a1947183b563b26353825182b372b172b362916281526532b432813271326132513243212130)) = box12112_28_gram898_run0 := by decide +kernel

private def box12112_28_gram898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram898_run0.bind (run row12112Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12112_28_gram898_run32 : Option (Grid 12) := box12112_28_gram898_run32Rows.map Grid.ofRows
private theorem box12112_28_gram898_run32_eq : (box12112_28_gram898_run0.bind (run row12112Orientation.signs 1 0xb1a4)) = box12112_28_gram898_run32 := by decide +kernel

private theorem box12112_28_gram898_run : box12112_28_gram897_left.bind (run row12112Orientation.signs 33 0xb1a4a194a982b172a152b4325132a2b192714351a251425154bab1a5a1947183b563b26353825182b372b172b362916281526532b432813271326132513243212130) = box12112_28_gram898_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a4a194a982b172a152b4325132a2b192714351a251425154bab1a5a1947183b563b26353825182b372b172b362916281526532b432813271326132513243212130 box12112_28_gram898_run0_eq (box12112_28_gram898_run32_eq)

def box12112_28_gram898 : Tree 12 := .close 33 0xb1a4a194a982b172a152b4325132a2b192714351a251425154bab1a5a1947183b563b26353825182b372b172b362916281526532b432813271326132513243212130
private theorem box12112_28_gram898_checked : box12112_28_gram898.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram897_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram898_run (by decide +kernel)

private def box12112_28_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram897_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram899_run0 : Option (Grid 12) := box12112_28_gram899_run0Rows.map Grid.ofRows
private theorem box12112_28_gram899_run0_eq : (box12112_28_gram897_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram899_run0 := by decide +kernel

private theorem box12112_28_gram899_run : box12112_28_gram897_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram899_run0 :=
  box12112_28_gram899_run0_eq

def box12112_28_gram899 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram899_checked : box12112_28_gram899.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram897_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram899_run (by decide +kernel)

def box12112_28_gram897 : Tree 12 := .split 13 0xb263b3724210b263b3724391728572837563b263425353829362 2 3 (71619341119433) box12112_28_gram898 box12112_28_gram899
private theorem box12112_28_gram897_checked : box12112_28_gram897.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram896_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram897_run box12112_28_gram897_left_eq box12112_28_gram897_right_eq box12112_28_gram898_checked box12112_28_gram899_checked

private def box12112_28_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram896_right.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b3724391b263b372936292717285b263))).map Grid.toRows)
private def box12112_28_gram900_run0 : Option (Grid 12) := box12112_28_gram900_run0Rows.map Grid.ofRows
private theorem box12112_28_gram900_run0_eq : (box12112_28_gram896_right.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b3724391b263b372936292717285b263)) = box12112_28_gram900_run0 := by decide +kernel

private theorem box12112_28_gram900_run : box12112_28_gram896_right.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b3724391b263b372936292717285b263) = box12112_28_gram900_run0 :=
  box12112_28_gram900_run0_eq

private def box12112_28_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram900_run0 0 0 2 3 (71619341119433) false).map Grid.toRows)
private def box12112_28_gram900_left : Option (Grid 12) := box12112_28_gram900_leftRows.map Grid.ofRows
private theorem box12112_28_gram900_left_eq : splitChild? row12112Orientation.signs box12112_28_gram900_run0 0 0 2 3 (71619341119433) false = box12112_28_gram900_left := by decide +kernel

private def box12112_28_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram900_run0 0 0 2 3 (71619341119433) true).map Grid.toRows)
private def box12112_28_gram900_right : Option (Grid 12) := box12112_28_gram900_rightRows.map Grid.ofRows
private theorem box12112_28_gram900_right_eq : splitChild? row12112Orientation.signs box12112_28_gram900_run0 0 0 2 3 (71619341119433) true = box12112_28_gram900_right := by decide +kernel

private def box12112_28_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram900_left.bind (run row12112Orientation.signs 29 0xb1a4a1949164a9549582a152b432b132a2b142b1927164514351425154bab1a5a194b563b263b372b36291626532b432b1326132513243212130))).map Grid.toRows)
private def box12112_28_gram901_run0 : Option (Grid 12) := box12112_28_gram901_run0Rows.map Grid.ofRows
private theorem box12112_28_gram901_run0_eq : (box12112_28_gram900_left.bind (run row12112Orientation.signs 29 0xb1a4a1949164a9549582a152b432b132a2b142b1927164514351425154bab1a5a194b563b263b372b36291626532b432b1326132513243212130)) = box12112_28_gram901_run0 := by decide +kernel

private theorem box12112_28_gram901_run : box12112_28_gram900_left.bind (run row12112Orientation.signs 29 0xb1a4a1949164a9549582a152b432b132a2b142b1927164514351425154bab1a5a194b563b263b372b36291626532b432b1326132513243212130) = box12112_28_gram901_run0 :=
  box12112_28_gram901_run0_eq

def box12112_28_gram901 : Tree 12 := .close 29 0xb1a4a1949164a9549582a152b432b132a2b142b1927164514351425154bab1a5a194b563b263b372b36291626532b432b1326132513243212130
private theorem box12112_28_gram901_checked : box12112_28_gram901.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram900_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram901_run (by decide +kernel)

private def box12112_28_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram900_right.bind (run row12112Orientation.signs 11 0xb241b4214296645154bab5636532b432b13243212130))).map Grid.toRows)
private def box12112_28_gram902_run0 : Option (Grid 12) := box12112_28_gram902_run0Rows.map Grid.ofRows
private theorem box12112_28_gram902_run0_eq : (box12112_28_gram900_right.bind (run row12112Orientation.signs 11 0xb241b4214296645154bab5636532b432b13243212130)) = box12112_28_gram902_run0 := by decide +kernel

private theorem box12112_28_gram902_run : box12112_28_gram900_right.bind (run row12112Orientation.signs 11 0xb241b4214296645154bab5636532b432b13243212130) = box12112_28_gram902_run0 :=
  box12112_28_gram902_run0_eq

def box12112_28_gram902 : Tree 12 := .close 11 0xb241b4214296645154bab5636532b432b13243212130
private theorem box12112_28_gram902_checked : box12112_28_gram902.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram900_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram902_run (by decide +kernel)

def box12112_28_gram900 : Tree 12 := .split 23 0xb263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b3724391b263b372936292717285b263 2 3 (71619341119433) box12112_28_gram901 box12112_28_gram902
private theorem box12112_28_gram900_checked : box12112_28_gram900.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram896_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram900_run box12112_28_gram900_left_eq box12112_28_gram900_right_eq box12112_28_gram901_checked box12112_28_gram902_checked

def box12112_28_gram896 : Tree 12 := .split 4 0x7263768391626132 2 8 (-130234429369521) box12112_28_gram897 box12112_28_gram900
private theorem box12112_28_gram896_checked : box12112_28_gram896.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram888_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram896_run box12112_28_gram896_left_eq box12112_28_gram896_right_eq box12112_28_gram897_checked box12112_28_gram900_checked

def box12112_28_gram888 : Tree 12 := .split 14 0x92717521b1607285728371837563b063425381528132513260322130 3 6 (79764736570182) box12112_28_gram889 box12112_28_gram896
private theorem box12112_28_gram888_checked : box12112_28_gram888.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram880_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram888_run box12112_28_gram888_left_eq box12112_28_gram888_right_eq box12112_28_gram889_checked box12112_28_gram896_checked

def box12112_28_gram880 : Tree 12 := .split 0 0x0 2 3 (65499201282187) box12112_28_gram881 box12112_28_gram888
private theorem box12112_28_gram880_checked : box12112_28_gram880.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram868_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram880_run box12112_28_gram880_left_eq box12112_28_gram880_right_eq box12112_28_gram881_checked box12112_28_gram888_checked

def box12112_28_gram868 : Tree 12 := .split 4 0x7683516265326132 2 8 (-141507325715166) box12112_28_gram869 box12112_28_gram880
theorem box12112_28_gram868_checked : box12112_28_gram868.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram867_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram868_run box12112_28_gram868_left_eq box12112_28_gram868_right_eq box12112_28_gram869_checked box12112_28_gram880_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
