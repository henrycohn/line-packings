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
private theorem box12112_29_gram586_run : box12112_29_gram585_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram585_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram585_left

private def box12112_29_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram585_left 0 0 2 3 (76656288084196) false).map Grid.toRows)
private def box12112_29_gram586_left : Option (Grid 12) := box12112_29_gram586_leftRows.map Grid.ofRows
private theorem box12112_29_gram586_left_eq : splitChild? row12112Orientation.signs box12112_29_gram585_left 0 0 2 3 (76656288084196) false = box12112_29_gram586_left := by decide +kernel

private def box12112_29_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram585_left 0 0 2 3 (76656288084196) true).map Grid.toRows)
private def box12112_29_gram586_right : Option (Grid 12) := box12112_29_gram586_rightRows.map Grid.ofRows
private theorem box12112_29_gram586_right_eq : splitChild? row12112Orientation.signs box12112_29_gram585_left 0 0 2 3 (76656288084196) true = box12112_29_gram586_right := by decide +kernel

private def box12112_29_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram586_left.bind (run row12112Orientation.signs 2 0x51322130))).map Grid.toRows)
private def box12112_29_gram587_run0 : Option (Grid 12) := box12112_29_gram587_run0Rows.map Grid.ofRows
private theorem box12112_29_gram587_run0_eq : (box12112_29_gram586_left.bind (run row12112Orientation.signs 2 0x51322130)) = box12112_29_gram587_run0 := by decide +kernel

private theorem box12112_29_gram587_run : box12112_29_gram586_left.bind (run row12112Orientation.signs 2 0x51322130) = box12112_29_gram587_run0 :=
  box12112_29_gram587_run0_eq

private def box12112_29_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram587_run0 0 0 3 6 (9634827184666) false).map Grid.toRows)
private def box12112_29_gram587_left : Option (Grid 12) := box12112_29_gram587_leftRows.map Grid.ofRows
private theorem box12112_29_gram587_left_eq : splitChild? row12112Orientation.signs box12112_29_gram587_run0 0 0 3 6 (9634827184666) false = box12112_29_gram587_left := by decide +kernel

private def box12112_29_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram587_run0 0 0 3 6 (9634827184666) true).map Grid.toRows)
private def box12112_29_gram587_right : Option (Grid 12) := box12112_29_gram587_rightRows.map Grid.ofRows
private theorem box12112_29_gram587_right_eq : splitChild? row12112Orientation.signs box12112_29_gram587_run0 0 0 3 6 (9634827184666) true = box12112_29_gram587_right := by decide +kernel

private def box12112_29_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram587_left.bind (run row12112Orientation.signs 4 0x7263b16365326132))).map Grid.toRows)
private def box12112_29_gram588_run0 : Option (Grid 12) := box12112_29_gram588_run0Rows.map Grid.ofRows
private theorem box12112_29_gram588_run0_eq : (box12112_29_gram587_left.bind (run row12112Orientation.signs 4 0x7263b16365326132)) = box12112_29_gram588_run0 := by decide +kernel

private theorem box12112_29_gram588_run : box12112_29_gram587_left.bind (run row12112Orientation.signs 4 0x7263b16365326132) = box12112_29_gram588_run0 :=
  box12112_29_gram588_run0_eq

private def box12112_29_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram588_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram588_left : Option (Grid 12) := box12112_29_gram588_leftRows.map Grid.ofRows
private theorem box12112_29_gram588_left_eq : splitChild? row12112Orientation.signs box12112_29_gram588_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram588_left := by decide +kernel

private def box12112_29_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram588_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram588_right : Option (Grid 12) := box12112_29_gram588_rightRows.map Grid.ofRows
private theorem box12112_29_gram588_right_eq : splitChild? row12112Orientation.signs box12112_29_gram588_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram588_right := by decide +kernel

private def box12112_29_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram588_left.bind (run row12112Orientation.signs 4 0x8652815251325382))).map Grid.toRows)
private def box12112_29_gram589_run0 : Option (Grid 12) := box12112_29_gram589_run0Rows.map Grid.ofRows
private theorem box12112_29_gram589_run0_eq : (box12112_29_gram588_left.bind (run row12112Orientation.signs 4 0x8652815251325382)) = box12112_29_gram589_run0 := by decide +kernel

private theorem box12112_29_gram589_run : box12112_29_gram588_left.bind (run row12112Orientation.signs 4 0x8652815251325382) = box12112_29_gram589_run0 :=
  box12112_29_gram589_run0_eq

private def box12112_29_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram589_run0 0 0 2 3 (68768094180803) false).map Grid.toRows)
private def box12112_29_gram589_left : Option (Grid 12) := box12112_29_gram589_leftRows.map Grid.ofRows
private theorem box12112_29_gram589_left_eq : splitChild? row12112Orientation.signs box12112_29_gram589_run0 0 0 2 3 (68768094180803) false = box12112_29_gram589_left := by decide +kernel

private def box12112_29_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram589_run0 0 0 2 3 (68768094180803) true).map Grid.toRows)
private def box12112_29_gram589_right : Option (Grid 12) := box12112_29_gram589_rightRows.map Grid.ofRows
private theorem box12112_29_gram589_right_eq : splitChild? row12112Orientation.signs box12112_29_gram589_run0 0 0 2 3 (68768094180803) true = box12112_29_gram589_right := by decide +kernel

private def box12112_29_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram589_left.bind (run row12112Orientation.signs 32 0x825151bab1a5a1949183b563a182b372b17293629271a251a8b5a1949183b873b863b563b263b37293626532713251329271b276768372835382863281322130))).map Grid.toRows)
private def box12112_29_gram590_run0 : Option (Grid 12) := box12112_29_gram590_run0Rows.map Grid.ofRows
private theorem box12112_29_gram590_run0_eq : (box12112_29_gram589_left.bind (run row12112Orientation.signs 32 0x825151bab1a5a1949183b563a182b372b17293629271a251a8b5a1949183b873b863b563b263b37293626532713251329271b276768372835382863281322130)) = box12112_29_gram590_run0 := by decide +kernel

private theorem box12112_29_gram590_run : box12112_29_gram589_left.bind (run row12112Orientation.signs 32 0x825151bab1a5a1949183b563a182b372b17293629271a251a8b5a1949183b873b863b563b263b37293626532713251329271b276768372835382863281322130) = box12112_29_gram590_run0 :=
  box12112_29_gram590_run0_eq

def box12112_29_gram590 : Tree 12 := .close 32 0x825151bab1a5a1949183b563a182b372b17293629271a251a8b5a1949183b873b863b563b263b37293626532713251329271b276768372835382863281322130
private theorem box12112_29_gram590_checked : box12112_29_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram589_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram590_run (by decide +kernel)

private def box12112_29_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram589_right.bind (run row12112Orientation.signs 32 0xb164b463b372b172b432648143218690b1a5a194b563b2638063a982b3729062849143919071a25142515496a1949183b263b37295629362703292719286b2767683728391837183936286328132927172858652815265325132752172835382613260322130))).map Grid.toRows)
private def box12112_29_gram591_run0 : Option (Grid 12) := box12112_29_gram591_run0Rows.map Grid.ofRows
private theorem box12112_29_gram591_run0_eq : (box12112_29_gram589_right.bind (run row12112Orientation.signs 32 0xb164b463b372b172b432648143218690b1a5a194b563b2638063a982b3729062849143919071a25142515496a1949183b263b37295629362703292719286b2767683728391837183936286328132927172858652815265325132752172835382613260322130)) = box12112_29_gram591_run0 := by decide +kernel

private def box12112_29_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram591_run0.bind (run row12112Orientation.signs 19 0xb164b463b372b172b432648143218690b1a5a194b563b2638063a982b3729062849143919071))).map Grid.toRows)
private def box12112_29_gram591_run32 : Option (Grid 12) := box12112_29_gram591_run32Rows.map Grid.ofRows
private theorem box12112_29_gram591_run32_eq : (box12112_29_gram591_run0.bind (run row12112Orientation.signs 19 0xb164b463b372b172b432648143218690b1a5a194b563b2638063a982b3729062849143919071)) = box12112_29_gram591_run32 := by decide +kernel

private theorem box12112_29_gram591_run : box12112_29_gram589_right.bind (run row12112Orientation.signs 51 0xb164b463b372b172b432648143218690b1a5a194b563b2638063a982b3729062849143919071a25142515496a1949183b263b37295629362703292719286b2767683728391837183936286328132927172858652815265325132752172835382613260322130) = box12112_29_gram591_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb164b463b372b172b432648143218690b1a5a194b563b2638063a982b3729062849143919071a25142515496a1949183b263b37295629362703292719286b2767683728391837183936286328132927172858652815265325132752172835382613260322130 box12112_29_gram591_run0_eq (box12112_29_gram591_run32_eq)

def box12112_29_gram591 : Tree 12 := .close 51 0xb164b463b372b172b432648143218690b1a5a194b563b2638063a982b3729062849143919071a25142515496a1949183b263b37295629362703292719286b2767683728391837183936286328132927172858652815265325132752172835382613260322130
private theorem box12112_29_gram591_checked : box12112_29_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram589_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram591_run (by decide +kernel)

def box12112_29_gram589 : Tree 12 := .split 4 0x8652815251325382 2 3 (68768094180803) box12112_29_gram590 box12112_29_gram591
private theorem box12112_29_gram589_checked : box12112_29_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram588_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram589_run box12112_29_gram589_left_eq box12112_29_gram589_right_eq box12112_29_gram590_checked box12112_29_gram591_checked

private def box12112_29_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram588_right.bind (run row12112Orientation.signs 19 0xa285a8b5b873b863b563b372b263b372b263b372b263b372b263658286327283538286528152))).map Grid.toRows)
private def box12112_29_gram592_run0 : Option (Grid 12) := box12112_29_gram592_run0Rows.map Grid.ofRows
private theorem box12112_29_gram592_run0_eq : (box12112_29_gram588_right.bind (run row12112Orientation.signs 19 0xa285a8b5b873b863b563b372b263b372b263b372b263b372b263658286327283538286528152)) = box12112_29_gram592_run0 := by decide +kernel

private theorem box12112_29_gram592_run : box12112_29_gram588_right.bind (run row12112Orientation.signs 19 0xa285a8b5b873b863b563b372b263b372b263b372b263b372b263658286327283538286528152) = box12112_29_gram592_run0 :=
  box12112_29_gram592_run0_eq

private def box12112_29_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram592_run0 0 0 2 3 (68768094180803) false).map Grid.toRows)
private def box12112_29_gram592_left : Option (Grid 12) := box12112_29_gram592_leftRows.map Grid.ofRows
private theorem box12112_29_gram592_left_eq : splitChild? row12112Orientation.signs box12112_29_gram592_run0 0 0 2 3 (68768094180803) false = box12112_29_gram592_left := by decide +kernel

private def box12112_29_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram592_run0 0 0 2 3 (68768094180803) true).map Grid.toRows)
private def box12112_29_gram592_right : Option (Grid 12) := box12112_29_gram592_rightRows.map Grid.ofRows
private theorem box12112_29_gram592_right_eq : splitChild? row12112Orientation.signs box12112_29_gram592_run0 0 0 2 3 (68768094180803) true = box12112_29_gram592_right := by decide +kernel

private def box12112_29_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram592_left.bind (run row12112Orientation.signs 23 0x845254b142b184615461425151ba54969586b1a5a194b563538291825182a15286326532b1328132613251322130))).map Grid.toRows)
private def box12112_29_gram593_run0 : Option (Grid 12) := box12112_29_gram593_run0Rows.map Grid.ofRows
private theorem box12112_29_gram593_run0_eq : (box12112_29_gram592_left.bind (run row12112Orientation.signs 23 0x845254b142b184615461425151ba54969586b1a5a194b563538291825182a15286326532b1328132613251322130)) = box12112_29_gram593_run0 := by decide +kernel

private theorem box12112_29_gram593_run : box12112_29_gram592_left.bind (run row12112Orientation.signs 23 0x845254b142b184615461425151ba54969586b1a5a194b563538291825182a15286326532b1328132613251322130) = box12112_29_gram593_run0 :=
  box12112_29_gram593_run0_eq

def box12112_29_gram593 : Tree 12 := .close 23 0x845254b142b184615461425151ba54969586b1a5a194b563538291825182a15286326532b1328132613251322130
private theorem box12112_29_gram593_checked : box12112_29_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram592_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram593_run (by decide +kernel)

private def box12112_29_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram592_right.bind (run row12112Orientation.signs 14 0x61949184648384539182438184615461538251828132613251322130))).map Grid.toRows)
private def box12112_29_gram594_run0 : Option (Grid 12) := box12112_29_gram594_run0Rows.map Grid.ofRows
private theorem box12112_29_gram594_run0_eq : (box12112_29_gram592_right.bind (run row12112Orientation.signs 14 0x61949184648384539182438184615461538251828132613251322130)) = box12112_29_gram594_run0 := by decide +kernel

private theorem box12112_29_gram594_run : box12112_29_gram592_right.bind (run row12112Orientation.signs 14 0x61949184648384539182438184615461538251828132613251322130) = box12112_29_gram594_run0 :=
  box12112_29_gram594_run0_eq

def box12112_29_gram594 : Tree 12 := .close 14 0x61949184648384539182438184615461538251828132613251322130
private theorem box12112_29_gram594_checked : box12112_29_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram592_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram594_run (by decide +kernel)

def box12112_29_gram592 : Tree 12 := .split 19 0xa285a8b5b873b863b563b372b263b372b263b372b263b372b263658286327283538286528152 2 3 (68768094180803) box12112_29_gram593 box12112_29_gram594
private theorem box12112_29_gram592_checked : box12112_29_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram588_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram592_run box12112_29_gram592_left_eq box12112_29_gram592_right_eq box12112_29_gram593_checked box12112_29_gram594_checked

def box12112_29_gram588 : Tree 12 := .split 4 0x7263b16365326132 2 8 (-108078129635757) box12112_29_gram589 box12112_29_gram592
private theorem box12112_29_gram588_checked : box12112_29_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram587_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram588_run box12112_29_gram588_left_eq box12112_29_gram588_right_eq box12112_29_gram589_checked box12112_29_gram592_checked

private def box12112_29_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram587_right.bind (run row12112Orientation.signs 4 0x7263b16365326132))).map Grid.toRows)
private def box12112_29_gram595_run0 : Option (Grid 12) := box12112_29_gram595_run0Rows.map Grid.ofRows
private theorem box12112_29_gram595_run0_eq : (box12112_29_gram587_right.bind (run row12112Orientation.signs 4 0x7263b16365326132)) = box12112_29_gram595_run0 := by decide +kernel

private theorem box12112_29_gram595_run : box12112_29_gram587_right.bind (run row12112Orientation.signs 4 0x7263b16365326132) = box12112_29_gram595_run0 :=
  box12112_29_gram595_run0_eq

private def box12112_29_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram595_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram595_left : Option (Grid 12) := box12112_29_gram595_leftRows.map Grid.ofRows
private theorem box12112_29_gram595_left_eq : splitChild? row12112Orientation.signs box12112_29_gram595_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram595_left := by decide +kernel

private def box12112_29_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram595_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram595_right : Option (Grid 12) := box12112_29_gram595_rightRows.map Grid.ofRows
private theorem box12112_29_gram595_right_eq : splitChild? row12112Orientation.signs box12112_29_gram595_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram595_right := by decide +kernel

private theorem box12112_29_gram596_run : box12112_29_gram595_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram595_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram595_left

private def box12112_29_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram595_left 0 0 2 3 (68768094180803) false).map Grid.toRows)
private def box12112_29_gram596_left : Option (Grid 12) := box12112_29_gram596_leftRows.map Grid.ofRows
private theorem box12112_29_gram596_left_eq : splitChild? row12112Orientation.signs box12112_29_gram595_left 0 0 2 3 (68768094180803) false = box12112_29_gram596_left := by decide +kernel

private def box12112_29_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram595_left 0 0 2 3 (68768094180803) true).map Grid.toRows)
private def box12112_29_gram596_right : Option (Grid 12) := box12112_29_gram596_rightRows.map Grid.ofRows
private theorem box12112_29_gram596_right_eq : splitChild? row12112Orientation.signs box12112_29_gram595_left 0 0 2 3 (68768094180803) true = box12112_29_gram596_right := by decide +kernel

private def box12112_29_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram596_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a1949183b563b263b37293629271b263b3726532713251327283b263538281322130))).map Grid.toRows)
private def box12112_29_gram597_run0 : Option (Grid 12) := box12112_29_gram597_run0Rows.map Grid.ofRows
private theorem box12112_29_gram597_run0_eq : (box12112_29_gram596_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a1949183b563b263b37293629271b263b3726532713251327283b263538281322130)) = box12112_29_gram597_run0 := by decide +kernel

private theorem box12112_29_gram597_run : box12112_29_gram596_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a1949183b563b263b37293629271b263b3726532713251327283b263538281322130) = box12112_29_gram597_run0 :=
  box12112_29_gram597_run0_eq

def box12112_29_gram597 : Tree 12 := .close 19 0x21b7b1a5a1949183b563b263b37293629271b263b3726532713251327283b263538281322130
private theorem box12112_29_gram597_checked : box12112_29_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram596_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram597_run (by decide +kernel)

private def box12112_29_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram596_right.bind (run row12112Orientation.signs 32 0x825151bab1a5b563b372b172a152a2b1b1a5b563b263b372b172b263b372a1949183b263936271329271b37676837283918386328132728593628652815265325132927175217583728353822130))).map Grid.toRows)
private def box12112_29_gram598_run0 : Option (Grid 12) := box12112_29_gram598_run0Rows.map Grid.ofRows
private theorem box12112_29_gram598_run0_eq : (box12112_29_gram596_right.bind (run row12112Orientation.signs 32 0x825151bab1a5b563b372b172a152a2b1b1a5b563b263b372b172b263b372a1949183b263936271329271b37676837283918386328132728593628652815265325132927175217583728353822130)) = box12112_29_gram598_run0 := by decide +kernel

private def box12112_29_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram598_run0.bind (run row12112Orientation.signs 7 0x825151bab1a5b563b372b172a152))).map Grid.toRows)
private def box12112_29_gram598_run32 : Option (Grid 12) := box12112_29_gram598_run32Rows.map Grid.ofRows
private theorem box12112_29_gram598_run32_eq : (box12112_29_gram598_run0.bind (run row12112Orientation.signs 7 0x825151bab1a5b563b372b172a152)) = box12112_29_gram598_run32 := by decide +kernel

private theorem box12112_29_gram598_run : box12112_29_gram596_right.bind (run row12112Orientation.signs 39 0x825151bab1a5b563b372b172a152a2b1b1a5b563b263b372b172b263b372a1949183b263936271329271b37676837283918386328132728593628652815265325132927175217583728353822130) = box12112_29_gram598_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x825151bab1a5b563b372b172a152a2b1b1a5b563b263b372b172b263b372a1949183b263936271329271b37676837283918386328132728593628652815265325132927175217583728353822130 box12112_29_gram598_run0_eq (box12112_29_gram598_run32_eq)

def box12112_29_gram598 : Tree 12 := .close 39 0x825151bab1a5b563b372b172a152a2b1b1a5b563b263b372b172b263b372a1949183b263936271329271b37676837283918386328132728593628652815265325132927175217583728353822130
private theorem box12112_29_gram598_checked : box12112_29_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram596_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram598_run (by decide +kernel)

def box12112_29_gram596 : Tree 12 := .split 0 0x0 2 3 (68768094180803) box12112_29_gram597 box12112_29_gram598
private theorem box12112_29_gram596_checked : box12112_29_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram595_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram596_run box12112_29_gram596_left_eq box12112_29_gram596_right_eq box12112_29_gram597_checked box12112_29_gram598_checked

private def box12112_29_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram595_right.bind (run row12112Orientation.signs 18 0xa285b263b372a8b5b873b863b563b263b372b263b3767683863265327283816353828652))).map Grid.toRows)
private def box12112_29_gram599_run0 : Option (Grid 12) := box12112_29_gram599_run0Rows.map Grid.ofRows
private theorem box12112_29_gram599_run0_eq : (box12112_29_gram595_right.bind (run row12112Orientation.signs 18 0xa285b263b372a8b5b873b863b563b263b372b263b3767683863265327283816353828652)) = box12112_29_gram599_run0 := by decide +kernel

private theorem box12112_29_gram599_run : box12112_29_gram595_right.bind (run row12112Orientation.signs 18 0xa285b263b372a8b5b873b863b563b263b372b263b3767683863265327283816353828652) = box12112_29_gram599_run0 :=
  box12112_29_gram599_run0_eq

private def box12112_29_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram599_run0 0 0 2 3 (68768094180803) false).map Grid.toRows)
private def box12112_29_gram599_left : Option (Grid 12) := box12112_29_gram599_leftRows.map Grid.ofRows
private theorem box12112_29_gram599_left_eq : splitChild? row12112Orientation.signs box12112_29_gram599_run0 0 0 2 3 (68768094180803) false = box12112_29_gram599_left := by decide +kernel

private def box12112_29_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram599_run0 0 0 2 3 (68768094180803) true).map Grid.toRows)
private def box12112_29_gram599_right : Option (Grid 12) := box12112_29_gram599_rightRows.map Grid.ofRows
private theorem box12112_29_gram599_right_eq : splitChild? row12112Orientation.signs box12112_29_gram599_run0 0 0 2 3 (68768094180803) true = box12112_29_gram599_right := by decide +kernel

private def box12112_29_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram599_left.bind (run row12112Orientation.signs 16 0x825151baa1b5b1a5a194b563538291825182b372a1526532b132813251322130))).map Grid.toRows)
private def box12112_29_gram600_run0 : Option (Grid 12) := box12112_29_gram600_run0Rows.map Grid.ofRows
private theorem box12112_29_gram600_run0_eq : (box12112_29_gram599_left.bind (run row12112Orientation.signs 16 0x825151baa1b5b1a5a194b563538291825182b372a1526532b132813251322130)) = box12112_29_gram600_run0 := by decide +kernel

private theorem box12112_29_gram600_run : box12112_29_gram599_left.bind (run row12112Orientation.signs 16 0x825151baa1b5b1a5a194b563538291825182b372a1526532b132813251322130) = box12112_29_gram600_run0 :=
  box12112_29_gram600_run0_eq

def box12112_29_gram600 : Tree 12 := .close 16 0x825151baa1b5b1a5a194b563538291825182b372a1526532b132813251322130
private theorem box12112_29_gram600_checked : box12112_29_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram599_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram600_run (by decide +kernel)

private def box12112_29_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram599_right.bind (run row12112Orientation.signs 22 0x9184918384539362815292718461546151bab1a5a194b563538291825182a1526532b1328132613251322130))).map Grid.toRows)
private def box12112_29_gram601_run0 : Option (Grid 12) := box12112_29_gram601_run0Rows.map Grid.ofRows
private theorem box12112_29_gram601_run0_eq : (box12112_29_gram599_right.bind (run row12112Orientation.signs 22 0x9184918384539362815292718461546151bab1a5a194b563538291825182a1526532b1328132613251322130)) = box12112_29_gram601_run0 := by decide +kernel

private theorem box12112_29_gram601_run : box12112_29_gram599_right.bind (run row12112Orientation.signs 22 0x9184918384539362815292718461546151bab1a5a194b563538291825182a1526532b1328132613251322130) = box12112_29_gram601_run0 :=
  box12112_29_gram601_run0_eq

def box12112_29_gram601 : Tree 12 := .close 22 0x9184918384539362815292718461546151bab1a5a194b563538291825182a1526532b1328132613251322130
private theorem box12112_29_gram601_checked : box12112_29_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram599_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram601_run (by decide +kernel)

def box12112_29_gram599 : Tree 12 := .split 18 0xa285b263b372a8b5b873b863b563b263b372b263b3767683863265327283816353828652 2 3 (68768094180803) box12112_29_gram600 box12112_29_gram601
private theorem box12112_29_gram599_checked : box12112_29_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram595_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram599_run box12112_29_gram599_left_eq box12112_29_gram599_right_eq box12112_29_gram600_checked box12112_29_gram601_checked

def box12112_29_gram595 : Tree 12 := .split 4 0x7263b16365326132 2 8 (-108078129635757) box12112_29_gram596 box12112_29_gram599
private theorem box12112_29_gram595_checked : box12112_29_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram587_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram595_run box12112_29_gram595_left_eq box12112_29_gram595_right_eq box12112_29_gram596_checked box12112_29_gram599_checked

def box12112_29_gram587 : Tree 12 := .split 2 0x51322130 3 6 (9634827184666) box12112_29_gram588 box12112_29_gram595
private theorem box12112_29_gram587_checked : box12112_29_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram586_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram587_run box12112_29_gram587_left_eq box12112_29_gram587_right_eq box12112_29_gram588_checked box12112_29_gram595_checked

private def box12112_29_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram586_right.bind (run row12112Orientation.signs 6 0x927175217283726351322130))).map Grid.toRows)
private def box12112_29_gram602_run0 : Option (Grid 12) := box12112_29_gram602_run0Rows.map Grid.ofRows
private theorem box12112_29_gram602_run0_eq : (box12112_29_gram586_right.bind (run row12112Orientation.signs 6 0x927175217283726351322130)) = box12112_29_gram602_run0 := by decide +kernel

private theorem box12112_29_gram602_run : box12112_29_gram586_right.bind (run row12112Orientation.signs 6 0x927175217283726351322130) = box12112_29_gram602_run0 :=
  box12112_29_gram602_run0_eq

private def box12112_29_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram602_run0 0 0 3 6 (9634827184666) false).map Grid.toRows)
private def box12112_29_gram602_left : Option (Grid 12) := box12112_29_gram602_leftRows.map Grid.ofRows
private theorem box12112_29_gram602_left_eq : splitChild? row12112Orientation.signs box12112_29_gram602_run0 0 0 3 6 (9634827184666) false = box12112_29_gram602_left := by decide +kernel

private def box12112_29_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram602_run0 0 0 3 6 (9634827184666) true).map Grid.toRows)
private def box12112_29_gram602_right : Option (Grid 12) := box12112_29_gram602_rightRows.map Grid.ofRows
private theorem box12112_29_gram602_right_eq : splitChild? row12112Orientation.signs box12112_29_gram602_run0 0 0 3 6 (9634827184666) true = box12112_29_gram602_right := by decide +kernel

private def box12112_29_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram602_left.bind (run row12112Orientation.signs 7 0x7063902176838673936286326032))).map Grid.toRows)
private def box12112_29_gram603_run0 : Option (Grid 12) := box12112_29_gram603_run0Rows.map Grid.ofRows
private theorem box12112_29_gram603_run0_eq : (box12112_29_gram602_left.bind (run row12112Orientation.signs 7 0x7063902176838673936286326032)) = box12112_29_gram603_run0 := by decide +kernel

private theorem box12112_29_gram603_run : box12112_29_gram602_left.bind (run row12112Orientation.signs 7 0x7063902176838673936286326032) = box12112_29_gram603_run0 :=
  box12112_29_gram603_run0_eq

private def box12112_29_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram603_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram603_left : Option (Grid 12) := box12112_29_gram603_leftRows.map Grid.ofRows
private theorem box12112_29_gram603_left_eq : splitChild? row12112Orientation.signs box12112_29_gram603_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram603_left := by decide +kernel

private def box12112_29_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram603_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram603_right : Option (Grid 12) := box12112_29_gram603_rightRows.map Grid.ofRows
private theorem box12112_29_gram603_right_eq : splitChild? row12112Orientation.signs box12112_29_gram603_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram603_right := by decide +kernel

private def box12112_29_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram603_left.bind (run row12112Orientation.signs 7 0x9071918370637683728386328132))).map Grid.toRows)
private def box12112_29_gram604_run0 : Option (Grid 12) := box12112_29_gram604_run0Rows.map Grid.ofRows
private theorem box12112_29_gram604_run0_eq : (box12112_29_gram603_left.bind (run row12112Orientation.signs 7 0x9071918370637683728386328132)) = box12112_29_gram604_run0 := by decide +kernel

private theorem box12112_29_gram604_run : box12112_29_gram603_left.bind (run row12112Orientation.signs 7 0x9071918370637683728386328132) = box12112_29_gram604_run0 :=
  box12112_29_gram604_run0_eq

private def box12112_29_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram604_run0 0 0 2 3 (84544481987589) false).map Grid.toRows)
private def box12112_29_gram604_left : Option (Grid 12) := box12112_29_gram604_leftRows.map Grid.ofRows
private theorem box12112_29_gram604_left_eq : splitChild? row12112Orientation.signs box12112_29_gram604_run0 0 0 2 3 (84544481987589) false = box12112_29_gram604_left := by decide +kernel

private def box12112_29_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram604_run0 0 0 2 3 (84544481987589) true).map Grid.toRows)
private def box12112_29_gram604_right : Option (Grid 12) := box12112_29_gram604_rightRows.map Grid.ofRows
private theorem box12112_29_gram604_right_eq : splitChild? row12112Orientation.signs box12112_29_gram604_run0 0 0 2 3 (84544481987589) true = box12112_29_gram604_right := by decide +kernel

private def box12112_29_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram604_left.bind (run row12112Orientation.signs 23 0x81968193869293829172936292719286728591837183816393628690728390628632813261326032927175212130))).map Grid.toRows)
private def box12112_29_gram605_run0 : Option (Grid 12) := box12112_29_gram605_run0Rows.map Grid.ofRows
private theorem box12112_29_gram605_run0_eq : (box12112_29_gram604_left.bind (run row12112Orientation.signs 23 0x81968193869293829172936292719286728591837183816393628690728390628632813261326032927175212130)) = box12112_29_gram605_run0 := by decide +kernel

private theorem box12112_29_gram605_run : box12112_29_gram604_left.bind (run row12112Orientation.signs 23 0x81968193869293829172936292719286728591837183816393628690728390628632813261326032927175212130) = box12112_29_gram605_run0 :=
  box12112_29_gram605_run0_eq

def box12112_29_gram605 : Tree 12 := .close 23 0x81968193869293829172936292719286728591837183816393628690728390628632813261326032927175212130
private theorem box12112_29_gram605_checked : box12112_29_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram604_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram605_run (by decide +kernel)

private def box12112_29_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram604_right.bind (run row12112Orientation.signs 3 0x829686329271))).map Grid.toRows)
private def box12112_29_gram606_run0 : Option (Grid 12) := box12112_29_gram606_run0Rows.map Grid.ofRows
private theorem box12112_29_gram606_run0_eq : (box12112_29_gram604_right.bind (run row12112Orientation.signs 3 0x829686329271)) = box12112_29_gram606_run0 := by decide +kernel

private theorem box12112_29_gram606_run : box12112_29_gram604_right.bind (run row12112Orientation.signs 3 0x829686329271) = box12112_29_gram606_run0 :=
  box12112_29_gram606_run0_eq

def box12112_29_gram606 : Tree 12 := .close 3 0x829686329271
private theorem box12112_29_gram606_checked : box12112_29_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram604_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram606_run (by decide +kernel)

def box12112_29_gram604 : Tree 12 := .split 7 0x9071918370637683728386328132 2 3 (84544481987589) box12112_29_gram605 box12112_29_gram606
private theorem box12112_29_gram604_checked : box12112_29_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram603_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram604_run box12112_29_gram604_left_eq box12112_29_gram604_right_eq box12112_29_gram605_checked box12112_29_gram606_checked

private def box12112_29_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram603_right.bind (run row12112Orientation.signs 3 0x907191838132))).map Grid.toRows)
private def box12112_29_gram607_run0 : Option (Grid 12) := box12112_29_gram607_run0Rows.map Grid.ofRows
private theorem box12112_29_gram607_run0_eq : (box12112_29_gram603_right.bind (run row12112Orientation.signs 3 0x907191838132)) = box12112_29_gram607_run0 := by decide +kernel

private theorem box12112_29_gram607_run : box12112_29_gram603_right.bind (run row12112Orientation.signs 3 0x907191838132) = box12112_29_gram607_run0 :=
  box12112_29_gram607_run0_eq

private def box12112_29_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram607_run0 0 0 2 3 (84544481987589) false).map Grid.toRows)
private def box12112_29_gram607_left : Option (Grid 12) := box12112_29_gram607_leftRows.map Grid.ofRows
private theorem box12112_29_gram607_left_eq : splitChild? row12112Orientation.signs box12112_29_gram607_run0 0 0 2 3 (84544481987589) false = box12112_29_gram607_left := by decide +kernel

private def box12112_29_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram607_run0 0 0 2 3 (84544481987589) true).map Grid.toRows)
private def box12112_29_gram607_right : Option (Grid 12) := box12112_29_gram607_rightRows.map Grid.ofRows
private theorem box12112_29_gram607_right_eq : splitChild? row12112Orientation.signs box12112_29_gram607_run0 0 0 2 3 (84544481987589) true = box12112_29_gram607_right := by decide +kernel

private def box12112_29_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram607_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a9826582b3729271a2518690a1949183b26351829082b3729362906281328032927190719286b2638163b372b16280528632713251327032503286907283b26372635382906286526532613260322130))).map Grid.toRows)
private def box12112_29_gram608_run0 : Option (Grid 12) := box12112_29_gram608_run0Rows.map Grid.ofRows
private theorem box12112_29_gram608_run0_eq : (box12112_29_gram607_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a9826582b3729271a2518690a1949183b26351829082b3729362906281328032927190719286b2638163b372b16280528632713251327032503286907283b26372635382906286526532613260322130)) = box12112_29_gram608_run0 := by decide +kernel

private def box12112_29_gram608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram608_run0.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b263a9826582b3729271a2518690a1949183))).map Grid.toRows)
private def box12112_29_gram608_run32 : Option (Grid 12) := box12112_29_gram608_run32Rows.map Grid.ofRows
private theorem box12112_29_gram608_run32_eq : (box12112_29_gram608_run0.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b263a9826582b3729271a2518690a1949183)) = box12112_29_gram608_run32 := by decide +kernel

private theorem box12112_29_gram608_run : box12112_29_gram607_left.bind (run row12112Orientation.signs 45 0x21b7b1a5a194b563b263a9826582b3729271a2518690a1949183b26351829082b3729362906281328032927190719286b2638163b372b16280528632713251327032503286907283b26372635382906286526532613260322130) = box12112_29_gram608_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x21b7b1a5a194b563b263a9826582b3729271a2518690a1949183b26351829082b3729362906281328032927190719286b2638163b372b16280528632713251327032503286907283b26372635382906286526532613260322130 box12112_29_gram608_run0_eq (box12112_29_gram608_run32_eq)

def box12112_29_gram608 : Tree 12 := .close 45 0x21b7b1a5a194b563b263a9826582b3729271a2518690a1949183b26351829082b3729362906281328032927190719286b2638163b372b16280528632713251327032503286907283b26372635382906286526532613260322130
private theorem box12112_29_gram608_checked : box12112_29_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram607_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram608_run (by decide +kernel)

private def box12112_29_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram607_right.bind (run row12112Orientation.signs 32 0x8196619464838163849143918690918381638063938293629062927190718690928691837183816380639071903186909183706393629062763292719071928672839183706393628632763281326132603292712130))).map Grid.toRows)
private def box12112_29_gram609_run0 : Option (Grid 12) := box12112_29_gram609_run0Rows.map Grid.ofRows
private theorem box12112_29_gram609_run0_eq : (box12112_29_gram607_right.bind (run row12112Orientation.signs 32 0x8196619464838163849143918690918381638063938293629062927190718690928691837183816380639071903186909183706393629062763292719071928672839183706393628632763281326132603292712130)) = box12112_29_gram609_run0 := by decide +kernel

private def box12112_29_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram609_run0.bind (run row12112Orientation.signs 11 0x81966194648381638491439186909183816380639382))).map Grid.toRows)
private def box12112_29_gram609_run32 : Option (Grid 12) := box12112_29_gram609_run32Rows.map Grid.ofRows
private theorem box12112_29_gram609_run32_eq : (box12112_29_gram609_run0.bind (run row12112Orientation.signs 11 0x81966194648381638491439186909183816380639382)) = box12112_29_gram609_run32 := by decide +kernel

private theorem box12112_29_gram609_run : box12112_29_gram607_right.bind (run row12112Orientation.signs 43 0x8196619464838163849143918690918381638063938293629062927190718690928691837183816380639071903186909183706393629062763292719071928672839183706393628632763281326132603292712130) = box12112_29_gram609_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x8196619464838163849143918690918381638063938293629062927190718690928691837183816380639071903186909183706393629062763292719071928672839183706393628632763281326132603292712130 box12112_29_gram609_run0_eq (box12112_29_gram609_run32_eq)

def box12112_29_gram609 : Tree 12 := .close 43 0x8196619464838163849143918690918381638063938293629062927190718690928691837183816380639071903186909183706393629062763292719071928672839183706393628632763281326132603292712130
private theorem box12112_29_gram609_checked : box12112_29_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram607_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram609_run (by decide +kernel)

def box12112_29_gram607 : Tree 12 := .split 3 0x907191838132 2 3 (84544481987589) box12112_29_gram608 box12112_29_gram609
private theorem box12112_29_gram607_checked : box12112_29_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram603_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram607_run box12112_29_gram607_left_eq box12112_29_gram607_right_eq box12112_29_gram608_checked box12112_29_gram609_checked

def box12112_29_gram603 : Tree 12 := .split 7 0x7063902176838673936286326032 2 8 (-108078129635757) box12112_29_gram604 box12112_29_gram607
private theorem box12112_29_gram603_checked : box12112_29_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram602_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram603_run box12112_29_gram603_left_eq box12112_29_gram603_right_eq box12112_29_gram604_checked box12112_29_gram607_checked

private def box12112_29_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram602_right.bind (run row12112Orientation.signs 4 0x8673936290626032))).map Grid.toRows)
private def box12112_29_gram610_run0 : Option (Grid 12) := box12112_29_gram610_run0Rows.map Grid.ofRows
private theorem box12112_29_gram610_run0_eq : (box12112_29_gram602_right.bind (run row12112Orientation.signs 4 0x8673936290626032)) = box12112_29_gram610_run0 := by decide +kernel

private theorem box12112_29_gram610_run : box12112_29_gram602_right.bind (run row12112Orientation.signs 4 0x8673936290626032) = box12112_29_gram610_run0 :=
  box12112_29_gram610_run0_eq

private def box12112_29_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram610_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram610_left : Option (Grid 12) := box12112_29_gram610_leftRows.map Grid.ofRows
private theorem box12112_29_gram610_left_eq : splitChild? row12112Orientation.signs box12112_29_gram610_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram610_left := by decide +kernel

private def box12112_29_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram610_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram610_right : Option (Grid 12) := box12112_29_gram610_rightRows.map Grid.ofRows
private theorem box12112_29_gram610_right_eq : splitChild? row12112Orientation.signs box12112_29_gram610_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram610_right := by decide +kernel

private def box12112_29_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram610_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132))).map Grid.toRows)
private def box12112_29_gram611_run0 : Option (Grid 12) := box12112_29_gram611_run0Rows.map Grid.ofRows
private theorem box12112_29_gram611_run0_eq : (box12112_29_gram610_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132)) = box12112_29_gram611_run0 := by decide +kernel

private theorem box12112_29_gram611_run : box12112_29_gram610_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132) = box12112_29_gram611_run0 :=
  box12112_29_gram611_run0_eq

private def box12112_29_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram611_run0 0 0 2 3 (84544481987589) false).map Grid.toRows)
private def box12112_29_gram611_left : Option (Grid 12) := box12112_29_gram611_leftRows.map Grid.ofRows
private theorem box12112_29_gram611_left_eq : splitChild? row12112Orientation.signs box12112_29_gram611_run0 0 0 2 3 (84544481987589) false = box12112_29_gram611_left := by decide +kernel

private def box12112_29_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram611_run0 0 0 2 3 (84544481987589) true).map Grid.toRows)
private def box12112_29_gram611_right : Option (Grid 12) := box12112_29_gram611_rightRows.map Grid.ofRows
private theorem box12112_29_gram611_right_eq : splitChild? row12112Orientation.signs box12112_29_gram611_run0 0 0 2 3 (84544481987589) true = box12112_29_gram611_right := by decide +kernel

private def box12112_29_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram611_left.bind (run row12112Orientation.signs 32 0x91646491643091839382936292714031432192869183718381639362439186909286728591838163938292719071425175218690421072839183718370639362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_29_gram612_run0 : Option (Grid 12) := box12112_29_gram612_run0Rows.map Grid.ofRows
private theorem box12112_29_gram612_run0_eq : (box12112_29_gram611_left.bind (run row12112Orientation.signs 32 0x91646491643091839382936292714031432192869183718381639362439186909286728591838163938292719071425175218690421072839183718370639362906281528632813261325132603292712130)) = box12112_29_gram612_run0 := by decide +kernel

private def box12112_29_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram612_run0.bind (run row12112Orientation.signs 9 0x916464916430918393829362927140314321))).map Grid.toRows)
private def box12112_29_gram612_run32 : Option (Grid 12) := box12112_29_gram612_run32Rows.map Grid.ofRows
private theorem box12112_29_gram612_run32_eq : (box12112_29_gram612_run0.bind (run row12112Orientation.signs 9 0x916464916430918393829362927140314321)) = box12112_29_gram612_run32 := by decide +kernel

private theorem box12112_29_gram612_run : box12112_29_gram611_left.bind (run row12112Orientation.signs 41 0x91646491643091839382936292714031432192869183718381639362439186909286728591838163938292719071425175218690421072839183718370639362906281528632813261325132603292712130) = box12112_29_gram612_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x91646491643091839382936292714031432192869183718381639362439186909286728591838163938292719071425175218690421072839183718370639362906281528632813261325132603292712130 box12112_29_gram612_run0_eq (box12112_29_gram612_run32_eq)

def box12112_29_gram612 : Tree 12 := .close 41 0x91646491643091839382936292714031432192869183718381639362439186909286728591838163938292719071425175218690421072839183718370639362906281528632813261325132603292712130
private theorem box12112_29_gram612_checked : box12112_29_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram611_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram612_run (by decide +kernel)

private def box12112_29_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram611_right.bind (run row12112Orientation.signs 9 0x986286328690829692868632603292712130))).map Grid.toRows)
private def box12112_29_gram613_run0 : Option (Grid 12) := box12112_29_gram613_run0Rows.map Grid.ofRows
private theorem box12112_29_gram613_run0_eq : (box12112_29_gram611_right.bind (run row12112Orientation.signs 9 0x986286328690829692868632603292712130)) = box12112_29_gram613_run0 := by decide +kernel

private theorem box12112_29_gram613_run : box12112_29_gram611_right.bind (run row12112Orientation.signs 9 0x986286328690829692868632603292712130) = box12112_29_gram613_run0 :=
  box12112_29_gram613_run0_eq

def box12112_29_gram613 : Tree 12 := .close 9 0x986286328690829692868632603292712130
private theorem box12112_29_gram613_checked : box12112_29_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram611_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram613_run (by decide +kernel)

def box12112_29_gram611 : Tree 12 := .split 7 0x9071706376837283918386328132 2 3 (84544481987589) box12112_29_gram612 box12112_29_gram613
private theorem box12112_29_gram611_checked : box12112_29_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram610_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram611_run box12112_29_gram611_left_eq box12112_29_gram611_right_eq box12112_29_gram612_checked box12112_29_gram613_checked

private def box12112_29_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram610_right.bind (run row12112Orientation.signs 3 0x728591838132))).map Grid.toRows)
private def box12112_29_gram614_run0 : Option (Grid 12) := box12112_29_gram614_run0Rows.map Grid.ofRows
private theorem box12112_29_gram614_run0_eq : (box12112_29_gram610_right.bind (run row12112Orientation.signs 3 0x728591838132)) = box12112_29_gram614_run0 := by decide +kernel

private theorem box12112_29_gram614_run : box12112_29_gram610_right.bind (run row12112Orientation.signs 3 0x728591838132) = box12112_29_gram614_run0 :=
  box12112_29_gram614_run0_eq

private def box12112_29_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram614_run0 0 0 2 3 (84544481987589) false).map Grid.toRows)
private def box12112_29_gram614_left : Option (Grid 12) := box12112_29_gram614_leftRows.map Grid.ofRows
private theorem box12112_29_gram614_left_eq : splitChild? row12112Orientation.signs box12112_29_gram614_run0 0 0 2 3 (84544481987589) false = box12112_29_gram614_left := by decide +kernel

private def box12112_29_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram614_run0 0 0 2 3 (84544481987589) true).map Grid.toRows)
private def box12112_29_gram614_right : Option (Grid 12) := box12112_29_gram614_rightRows.map Grid.ofRows
private theorem box12112_29_gram614_right_eq : splitChild? row12112Orientation.signs box12112_29_gram614_run0 0 0 2 3 (84544481987589) true = box12112_29_gram614_right := by decide +kernel

private def box12112_29_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram614_left.bind (run row12112Orientation.signs 32 0xb1a5a154546151baa182b172a8b5b1a5b873b563b263b372a251b2635182b37281328173b263b37265327132a19472839183b26353829362b16281326132513292712130))).map Grid.toRows)
private def box12112_29_gram615_run0 : Option (Grid 12) := box12112_29_gram615_run0Rows.map Grid.ofRows
private theorem box12112_29_gram615_run0_eq : (box12112_29_gram614_left.bind (run row12112Orientation.signs 32 0xb1a5a154546151baa182b172a8b5b1a5b873b563b263b372a251b2635182b37281328173b263b37265327132a19472839183b26353829362b16281326132513292712130)) = box12112_29_gram615_run0 := by decide +kernel

private def box12112_29_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram615_run0.bind (run row12112Orientation.signs 2 0xb1a5a154))).map Grid.toRows)
private def box12112_29_gram615_run32 : Option (Grid 12) := box12112_29_gram615_run32Rows.map Grid.ofRows
private theorem box12112_29_gram615_run32_eq : (box12112_29_gram615_run0.bind (run row12112Orientation.signs 2 0xb1a5a154)) = box12112_29_gram615_run32 := by decide +kernel

private theorem box12112_29_gram615_run : box12112_29_gram614_left.bind (run row12112Orientation.signs 34 0xb1a5a154546151baa182b172a8b5b1a5b873b563b263b372a251b2635182b37281328173b263b37265327132a19472839183b26353829362b16281326132513292712130) = box12112_29_gram615_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a5a154546151baa182b172a8b5b1a5b873b563b263b372a251b2635182b37281328173b263b37265327132a19472839183b26353829362b16281326132513292712130 box12112_29_gram615_run0_eq (box12112_29_gram615_run32_eq)

def box12112_29_gram615 : Tree 12 := .close 34 0xb1a5a154546151baa182b172a8b5b1a5b873b563b263b372a251b2635182b37281328173b263b37265327132a19472839183b26353829362b16281326132513292712130
private theorem box12112_29_gram615_checked : box12112_29_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram614_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram615_run (by decide +kernel)

private def box12112_29_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram614_right.bind (run row12112Orientation.signs 32 0x928691837183816380639362906243919071869092869183718381638063936290629271907186909286718381638063906290718690928691837183816380639362906290718690928691837183816380639362906290718690928691837183816380639062907186909286918371838163806390718690918393629062907192869183718381638690907170639362763242517283918390628632813261325132603292712130))).map Grid.toRows)
private def box12112_29_gram616_run0 : Option (Grid 12) := box12112_29_gram616_run0Rows.map Grid.ofRows
private theorem box12112_29_gram616_run0_eq : (box12112_29_gram614_right.bind (run row12112Orientation.signs 32 0x928691837183816380639362906243919071869092869183718381638063936290629271907186909286718381638063906290718690928691837183816380639362906290718690928691837183816380639362906290718690928691837183816380639062907186909286918371838163806390718690918393629062907192869183718381638690907170639362763242517283918390628632813261325132603292712130)) = box12112_29_gram616_run0 := by decide +kernel

private def box12112_29_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram616_run0.bind (run row12112Orientation.signs 32 0x9286918371838163806393629062439190718690928691837183816380639362906292719071869092867183816380639062907186909286918371838163806393629062907186909286918371838163806393629062907186909286918371838163806390629071))).map Grid.toRows)
private def box12112_29_gram616_run32 : Option (Grid 12) := box12112_29_gram616_run32Rows.map Grid.ofRows
private theorem box12112_29_gram616_run32_eq : (box12112_29_gram616_run0.bind (run row12112Orientation.signs 32 0x9286918371838163806393629062439190718690928691837183816380639362906292719071869092867183816380639062907186909286918371838163806393629062907186909286918371838163806393629062907186909286918371838163806390629071)) = box12112_29_gram616_run32 := by decide +kernel

private def box12112_29_gram616_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram616_run32.bind (run row12112Orientation.signs 20 0x92869183718381638063936290624391907186909286918371838163806393629062927190718690))).map Grid.toRows)
private def box12112_29_gram616_run64 : Option (Grid 12) := box12112_29_gram616_run64Rows.map Grid.ofRows
private theorem box12112_29_gram616_run64_eq : (box12112_29_gram616_run32.bind (run row12112Orientation.signs 20 0x92869183718381638063936290624391907186909286918371838163806393629062927190718690)) = box12112_29_gram616_run64 := by decide +kernel

private theorem box12112_29_gram616_run : box12112_29_gram614_right.bind (run row12112Orientation.signs 84 0x928691837183816380639362906243919071869092869183718381638063936290629271907186909286718381638063906290718690928691837183816380639362906290718690928691837183816380639362906290718690928691837183816380639062907186909286918371838163806390718690918393629062907192869183718381638690907170639362763242517283918390628632813261325132603292712130) = box12112_29_gram616_run64 :=
  run_from_eq row12112Orientation.signs 32 52 0x928691837183816380639362906243919071869092869183718381638063936290629271907186909286718381638063906290718690928691837183816380639362906290718690928691837183816380639362906290718690928691837183816380639062907186909286918371838163806390718690918393629062907192869183718381638690907170639362763242517283918390628632813261325132603292712130 box12112_29_gram616_run0_eq (run_from_eq row12112Orientation.signs 32 20 0x9286918371838163806393629062439190718690928691837183816380639362906292719071869092867183816380639062907186909286918371838163806393629062907186909286918371838163806393629062907186909286918371838163806390629071 box12112_29_gram616_run32_eq (box12112_29_gram616_run64_eq))

private def box12112_29_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram616_run64 0 0 3 6 (15508197612838) false).map Grid.toRows)
private def box12112_29_gram616_left : Option (Grid 12) := box12112_29_gram616_leftRows.map Grid.ofRows
private theorem box12112_29_gram616_left_eq : splitChild? row12112Orientation.signs box12112_29_gram616_run64 0 0 3 6 (15508197612838) false = box12112_29_gram616_left := by decide +kernel

private def box12112_29_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram616_run64 0 0 3 6 (15508197612838) true).map Grid.toRows)
private def box12112_29_gram616_right : Option (Grid 12) := box12112_29_gram616_rightRows.map Grid.ofRows
private theorem box12112_29_gram616_right_eq : splitChild? row12112Orientation.signs box12112_29_gram616_run64 0 0 3 6 (15508197612838) true = box12112_29_gram616_right := by decide +kernel

private def box12112_29_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram616_left.bind (run row12112Orientation.signs 28 0x8410819680964096908661946483918381638453936290629071403143218690421092868063706390628632763261326032439140318690))).map Grid.toRows)
private def box12112_29_gram617_run0 : Option (Grid 12) := box12112_29_gram617_run0Rows.map Grid.ofRows
private theorem box12112_29_gram617_run0_eq : (box12112_29_gram616_left.bind (run row12112Orientation.signs 28 0x8410819680964096908661946483918381638453936290629071403143218690421092868063706390628632763261326032439140318690)) = box12112_29_gram617_run0 := by decide +kernel

private theorem box12112_29_gram617_run : box12112_29_gram616_left.bind (run row12112Orientation.signs 28 0x8410819680964096908661946483918381638453936290629071403143218690421092868063706390628632763261326032439140318690) = box12112_29_gram617_run0 :=
  box12112_29_gram617_run0_eq

def box12112_29_gram617 : Tree 12 := .close 28 0x8410819680964096908661946483918381638453936290629071403143218690421092868063706390628632763261326032439140318690
private theorem box12112_29_gram617_checked : box12112_29_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram616_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram617_run (by decide +kernel)

private def box12112_29_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram616_right.bind (run row12112Orientation.signs 32 0x916464838463842143218690849042304296928664838163806340638453906292719071403143218690421092869183718381638063706393629062613260324391907140318690))).map Grid.toRows)
private def box12112_29_gram618_run0 : Option (Grid 12) := box12112_29_gram618_run0Rows.map Grid.ofRows
private theorem box12112_29_gram618_run0_eq : (box12112_29_gram616_right.bind (run row12112Orientation.signs 32 0x916464838463842143218690849042304296928664838163806340638453906292719071403143218690421092869183718381638063706393629062613260324391907140318690)) = box12112_29_gram618_run0 := by decide +kernel

private def box12112_29_gram618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram618_run0.bind (run row12112Orientation.signs 4 0x9164648384638421))).map Grid.toRows)
private def box12112_29_gram618_run32 : Option (Grid 12) := box12112_29_gram618_run32Rows.map Grid.ofRows
private theorem box12112_29_gram618_run32_eq : (box12112_29_gram618_run0.bind (run row12112Orientation.signs 4 0x9164648384638421)) = box12112_29_gram618_run32 := by decide +kernel

private theorem box12112_29_gram618_run : box12112_29_gram616_right.bind (run row12112Orientation.signs 36 0x916464838463842143218690849042304296928664838163806340638453906292719071403143218690421092869183718381638063706393629062613260324391907140318690) = box12112_29_gram618_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x916464838463842143218690849042304296928664838163806340638453906292719071403143218690421092869183718381638063706393629062613260324391907140318690 box12112_29_gram618_run0_eq (box12112_29_gram618_run32_eq)

def box12112_29_gram618 : Tree 12 := .close 36 0x916464838463842143218690849042304296928664838163806340638453906292719071403143218690421092869183718381638063706393629062613260324391907140318690
private theorem box12112_29_gram618_checked : box12112_29_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram616_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram618_run (by decide +kernel)

def box12112_29_gram616 : Tree 12 := .split 84 0x928691837183816380639362906243919071869092869183718381638063936290629271907186909286718381638063906290718690928691837183816380639362906290718690928691837183816380639362906290718690928691837183816380639062907186909286918371838163806390718690918393629062907192869183718381638690907170639362763242517283918390628632813261325132603292712130 3 6 (15508197612838) box12112_29_gram617 box12112_29_gram618
private theorem box12112_29_gram616_checked : box12112_29_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram614_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram616_run box12112_29_gram616_left_eq box12112_29_gram616_right_eq box12112_29_gram617_checked box12112_29_gram618_checked

def box12112_29_gram614 : Tree 12 := .split 3 0x728591838132 2 3 (84544481987589) box12112_29_gram615 box12112_29_gram616
private theorem box12112_29_gram614_checked : box12112_29_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram610_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram614_run box12112_29_gram614_left_eq box12112_29_gram614_right_eq box12112_29_gram615_checked box12112_29_gram616_checked

def box12112_29_gram610 : Tree 12 := .split 4 0x8673936290626032 2 8 (-108078129635757) box12112_29_gram611 box12112_29_gram614
private theorem box12112_29_gram610_checked : box12112_29_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram602_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram610_run box12112_29_gram610_left_eq box12112_29_gram610_right_eq box12112_29_gram611_checked box12112_29_gram614_checked

def box12112_29_gram602 : Tree 12 := .split 6 0x927175217283726351322130 3 6 (9634827184666) box12112_29_gram603 box12112_29_gram610
private theorem box12112_29_gram602_checked : box12112_29_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram586_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram602_run box12112_29_gram602_left_eq box12112_29_gram602_right_eq box12112_29_gram603_checked box12112_29_gram610_checked

def box12112_29_gram586 : Tree 12 := .split 0 0x0 2 3 (76656288084196) box12112_29_gram587 box12112_29_gram602
theorem box12112_29_gram586_checked : box12112_29_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram585_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram586_run box12112_29_gram586_left_eq box12112_29_gram586_right_eq box12112_29_gram587_checked box12112_29_gram602_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
