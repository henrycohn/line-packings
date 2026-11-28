module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram908_right.bind (run row12112Orientation.signs 4 0x7683506365326032))).map Grid.toRows)
private def box12112_25_gram948_run0 : Option (Grid 12) := box12112_25_gram948_run0Rows.map Grid.ofRows
private theorem box12112_25_gram948_run0_eq : (box12112_25_gram908_right.bind (run row12112Orientation.signs 4 0x7683506365326032)) = box12112_25_gram948_run0 := by decide +kernel

private theorem box12112_25_gram948_run : box12112_25_gram908_right.bind (run row12112Orientation.signs 4 0x7683506365326032) = box12112_25_gram948_run0 :=
  box12112_25_gram948_run0_eq

private def box12112_25_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram948_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram948_left : Option (Grid 12) := box12112_25_gram948_leftRows.map Grid.ofRows
private theorem box12112_25_gram948_left_eq : splitChild? row12112Orientation.signs box12112_25_gram948_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram948_left := by decide +kernel

private def box12112_25_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram948_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram948_right : Option (Grid 12) := box12112_25_gram948_rightRows.map Grid.ofRows
private theorem box12112_25_gram948_right_eq : splitChild? row12112Orientation.signs box12112_25_gram948_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram948_right := by decide +kernel

private def box12112_25_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram948_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_25_gram949_run0 : Option (Grid 12) := box12112_25_gram949_run0Rows.map Grid.ofRows
private theorem box12112_25_gram949_run0_eq : (box12112_25_gram948_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_25_gram949_run0 := by decide +kernel

private theorem box12112_25_gram949_run : box12112_25_gram948_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_25_gram949_run0 :=
  box12112_25_gram949_run0_eq

private def box12112_25_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram949_run0 0 0 2 3 (75003074830787) false).map Grid.toRows)
private def box12112_25_gram949_left : Option (Grid 12) := box12112_25_gram949_leftRows.map Grid.ofRows
private theorem box12112_25_gram949_left_eq : splitChild? row12112Orientation.signs box12112_25_gram949_run0 0 0 2 3 (75003074830787) false = box12112_25_gram949_left := by decide +kernel

private def box12112_25_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram949_run0 0 0 2 3 (75003074830787) true).map Grid.toRows)
private def box12112_25_gram949_right : Option (Grid 12) := box12112_25_gram949_rightRows.map Grid.ofRows
private theorem box12112_25_gram949_right_eq : splitChild? row12112Orientation.signs box12112_25_gram949_run0 0 0 2 3 (75003074830787) true = box12112_25_gram949_right := by decide +kernel

private def box12112_25_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram949_left.bind (run row12112Orientation.signs 5 0x92717263b16261322130))).map Grid.toRows)
private def box12112_25_gram950_run0 : Option (Grid 12) := box12112_25_gram950_run0Rows.map Grid.ofRows
private theorem box12112_25_gram950_run0_eq : (box12112_25_gram949_left.bind (run row12112Orientation.signs 5 0x92717263b16261322130)) = box12112_25_gram950_run0 := by decide +kernel

private theorem box12112_25_gram950_run : box12112_25_gram949_left.bind (run row12112Orientation.signs 5 0x92717263b16261322130) = box12112_25_gram950_run0 :=
  box12112_25_gram950_run0_eq

private def box12112_25_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram950_run0 0 0 3 6 (55104310989342) false).map Grid.toRows)
private def box12112_25_gram950_left : Option (Grid 12) := box12112_25_gram950_leftRows.map Grid.ofRows
private theorem box12112_25_gram950_left_eq : splitChild? row12112Orientation.signs box12112_25_gram950_run0 0 0 3 6 (55104310989342) false = box12112_25_gram950_left := by decide +kernel

private def box12112_25_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram950_run0 0 0 3 6 (55104310989342) true).map Grid.toRows)
private def box12112_25_gram950_right : Option (Grid 12) := box12112_25_gram950_rightRows.map Grid.ofRows
private theorem box12112_25_gram950_right_eq : splitChild? row12112Orientation.signs box12112_25_gram950_run0 0 0 3 6 (55104310989342) true = box12112_25_gram950_right := by decide +kernel

private def box12112_25_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram950_left.bind (run row12112Orientation.signs 32 0xb142b432b13242818431432142104296648164514031648043105496958643b24031b26343b2b37242515496b263b37265325132958653869286b2638063b3728632813286738173b26376327132728372857563726376838163653261326032))).map Grid.toRows)
private def box12112_25_gram951_run0 : Option (Grid 12) := box12112_25_gram951_run0Rows.map Grid.ofRows
private theorem box12112_25_gram951_run0_eq : (box12112_25_gram950_left.bind (run row12112Orientation.signs 32 0xb142b432b13242818431432142104296648164514031648043105496958643b24031b26343b2b37242515496b263b37265325132958653869286b2638063b3728632813286738173b26376327132728372857563726376838163653261326032)) = box12112_25_gram951_run0 := by decide +kernel

private def box12112_25_gram951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram951_run0.bind (run row12112Orientation.signs 16 0xb142b432b13242818431432142104296648164514031648043105496958643b2))).map Grid.toRows)
private def box12112_25_gram951_run32 : Option (Grid 12) := box12112_25_gram951_run32Rows.map Grid.ofRows
private theorem box12112_25_gram951_run32_eq : (box12112_25_gram951_run0.bind (run row12112Orientation.signs 16 0xb142b432b13242818431432142104296648164514031648043105496958643b2)) = box12112_25_gram951_run32 := by decide +kernel

private theorem box12112_25_gram951_run : box12112_25_gram950_left.bind (run row12112Orientation.signs 48 0xb142b432b13242818431432142104296648164514031648043105496958643b24031b26343b2b37242515496b263b37265325132958653869286b2638063b3728632813286738173b26376327132728372857563726376838163653261326032) = box12112_25_gram951_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb142b432b13242818431432142104296648164514031648043105496958643b24031b26343b2b37242515496b263b37265325132958653869286b2638063b3728632813286738173b26376327132728372857563726376838163653261326032 box12112_25_gram951_run0_eq (box12112_25_gram951_run32_eq)

def box12112_25_gram951 : Tree 12 := .close 48 0xb142b432b13242818431432142104296648164514031648043105496958643b24031b26343b2b37242515496b263b37265325132958653869286b2638063b3728632813286738173b26376327132728372857563726376838163653261326032
private theorem box12112_25_gram951_checked : box12112_25_gram951.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram950_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram951_run (by decide +kernel)

private def box12112_25_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram950_right.bind (run row12112Orientation.signs 32 0xb1a4b4a2a152b13242b1425151baa2b854969586a8b5b863b563b372a1526532b1325132a2b85386a8b5b863b563b263b37286328673b263b3727632a1947283b26372639162927172857683756372639163936265326132))).map Grid.toRows)
private def box12112_25_gram952_run0 : Option (Grid 12) := box12112_25_gram952_run0Rows.map Grid.ofRows
private theorem box12112_25_gram952_run0_eq : (box12112_25_gram950_right.bind (run row12112Orientation.signs 32 0xb1a4b4a2a152b13242b1425151baa2b854969586a8b5b863b563b372a1526532b1325132a2b85386a8b5b863b563b263b37286328673b263b3727632a1947283b26372639162927172857683756372639163936265326132)) = box12112_25_gram952_run0 := by decide +kernel

private def box12112_25_gram952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram952_run0.bind (run row12112Orientation.signs 12 0xb1a4b4a2a152b13242b1425151baa2b854969586a8b5b863))).map Grid.toRows)
private def box12112_25_gram952_run32 : Option (Grid 12) := box12112_25_gram952_run32Rows.map Grid.ofRows
private theorem box12112_25_gram952_run32_eq : (box12112_25_gram952_run0.bind (run row12112Orientation.signs 12 0xb1a4b4a2a152b13242b1425151baa2b854969586a8b5b863)) = box12112_25_gram952_run32 := by decide +kernel

private theorem box12112_25_gram952_run : box12112_25_gram950_right.bind (run row12112Orientation.signs 44 0xb1a4b4a2a152b13242b1425151baa2b854969586a8b5b863b563b372a1526532b1325132a2b85386a8b5b863b563b263b37286328673b263b3727632a1947283b26372639162927172857683756372639163936265326132) = box12112_25_gram952_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a4b4a2a152b13242b1425151baa2b854969586a8b5b863b563b372a1526532b1325132a2b85386a8b5b863b563b263b37286328673b263b3727632a1947283b26372639162927172857683756372639163936265326132 box12112_25_gram952_run0_eq (box12112_25_gram952_run32_eq)

def box12112_25_gram952 : Tree 12 := .close 44 0xb1a4b4a2a152b13242b1425151baa2b854969586a8b5b863b563b372a1526532b1325132a2b85386a8b5b863b563b263b37286328673b263b3727632a1947283b26372639162927172857683756372639163936265326132
private theorem box12112_25_gram952_checked : box12112_25_gram952.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram950_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram952_run (by decide +kernel)

def box12112_25_gram950 : Tree 12 := .split 5 0x92717263b16261322130 3 6 (55104310989342) box12112_25_gram951 box12112_25_gram952
private theorem box12112_25_gram950_checked : box12112_25_gram950.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram949_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram950_run box12112_25_gram950_left_eq box12112_25_gram950_right_eq box12112_25_gram951_checked box12112_25_gram952_checked

private def box12112_25_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram949_right.bind (run row12112Orientation.signs 10 0x916393629271752172834253b162613251322130))).map Grid.toRows)
private def box12112_25_gram953_run0 : Option (Grid 12) := box12112_25_gram953_run0Rows.map Grid.ofRows
private theorem box12112_25_gram953_run0_eq : (box12112_25_gram949_right.bind (run row12112Orientation.signs 10 0x916393629271752172834253b162613251322130)) = box12112_25_gram953_run0 := by decide +kernel

private theorem box12112_25_gram953_run : box12112_25_gram949_right.bind (run row12112Orientation.signs 10 0x916393629271752172834253b162613251322130) = box12112_25_gram953_run0 :=
  box12112_25_gram953_run0_eq

private def box12112_25_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram953_run0 0 0 3 6 (55104310989342) false).map Grid.toRows)
private def box12112_25_gram953_left : Option (Grid 12) := box12112_25_gram953_leftRows.map Grid.ofRows
private theorem box12112_25_gram953_left_eq : splitChild? row12112Orientation.signs box12112_25_gram953_run0 0 0 3 6 (55104310989342) false = box12112_25_gram953_left := by decide +kernel

private def box12112_25_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram953_run0 0 0 3 6 (55104310989342) true).map Grid.toRows)
private def box12112_25_gram953_right : Option (Grid 12) := box12112_25_gram953_rightRows.map Grid.ofRows
private theorem box12112_25_gram953_right_eq : splitChild? row12112Orientation.signs box12112_25_gram953_run0 0 0 3 6 (55104310989342) true = box12112_25_gram953_right := by decide +kernel

private theorem box12112_25_gram954_run : box12112_25_gram953_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram953_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram953_left

private def box12112_25_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram953_left 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram954_left : Option (Grid 12) := box12112_25_gram954_leftRows.map Grid.ofRows
private theorem box12112_25_gram954_left_eq : splitChild? row12112Orientation.signs box12112_25_gram953_left 0 0 2 8 (-106521794291262) false = box12112_25_gram954_left := by decide +kernel

private def box12112_25_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram953_left 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram954_right : Option (Grid 12) := box12112_25_gram954_rightRows.map Grid.ofRows
private theorem box12112_25_gram954_right_eq : splitChild? row12112Orientation.signs box12112_25_gram953_left 0 0 2 8 (-106521794291262) true = box12112_25_gram954_right := by decide +kernel

private def box12112_25_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram954_left.bind (run row12112Orientation.signs 2 0x72857283))).map Grid.toRows)
private def box12112_25_gram955_run0 : Option (Grid 12) := box12112_25_gram955_run0Rows.map Grid.ofRows
private theorem box12112_25_gram955_run0_eq : (box12112_25_gram954_left.bind (run row12112Orientation.signs 2 0x72857283)) = box12112_25_gram955_run0 := by decide +kernel

private theorem box12112_25_gram955_run : box12112_25_gram954_left.bind (run row12112Orientation.signs 2 0x72857283) = box12112_25_gram955_run0 :=
  box12112_25_gram955_run0_eq

private def box12112_25_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram955_run0 0 0 2 3 (82981089910739) false).map Grid.toRows)
private def box12112_25_gram955_left : Option (Grid 12) := box12112_25_gram955_leftRows.map Grid.ofRows
private theorem box12112_25_gram955_left_eq : splitChild? row12112Orientation.signs box12112_25_gram955_run0 0 0 2 3 (82981089910739) false = box12112_25_gram955_left := by decide +kernel

private def box12112_25_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram955_run0 0 0 2 3 (82981089910739) true).map Grid.toRows)
private def box12112_25_gram955_right : Option (Grid 12) := box12112_25_gram955_rightRows.map Grid.ofRows
private theorem box12112_25_gram955_right_eq : splitChild? row12112Orientation.signs box12112_25_gram955_run0 0 0 2 3 (82981089910739) true = box12112_25_gram955_right := by decide +kernel

private def box12112_25_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram955_left.bind (run row12112Orientation.signs 18 0x603163216194643040634031432143914210918393628152813261325132603292712130))).map Grid.toRows)
private def box12112_25_gram956_run0 : Option (Grid 12) := box12112_25_gram956_run0Rows.map Grid.ofRows
private theorem box12112_25_gram956_run0_eq : (box12112_25_gram955_left.bind (run row12112Orientation.signs 18 0x603163216194643040634031432143914210918393628152813261325132603292712130)) = box12112_25_gram956_run0 := by decide +kernel

private theorem box12112_25_gram956_run : box12112_25_gram955_left.bind (run row12112Orientation.signs 18 0x603163216194643040634031432143914210918393628152813261325132603292712130) = box12112_25_gram956_run0 :=
  box12112_25_gram956_run0_eq

def box12112_25_gram956 : Tree 12 := .close 18 0x603163216194643040634031432143914210918393628152813261325132603292712130
private theorem box12112_25_gram956_checked : box12112_25_gram956.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram955_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram956_run (by decide +kernel)

private def box12112_25_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram955_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130))).map Grid.toRows)
private def box12112_25_gram957_run0 : Option (Grid 12) := box12112_25_gram957_run0Rows.map Grid.ofRows
private theorem box12112_25_gram957_run0_eq : (box12112_25_gram955_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130)) = box12112_25_gram957_run0 := by decide +kernel

private theorem box12112_25_gram957_run : box12112_25_gram955_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130) = box12112_25_gram957_run0 :=
  box12112_25_gram957_run0_eq

def box12112_25_gram957 : Tree 12 := .close 13 0x6194643040314321439142109183936281326132603292712130
private theorem box12112_25_gram957_checked : box12112_25_gram957.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram955_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram957_run (by decide +kernel)

def box12112_25_gram955 : Tree 12 := .split 2 0x72857283 2 3 (82981089910739) box12112_25_gram956 box12112_25_gram957
private theorem box12112_25_gram955_checked : box12112_25_gram955.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram954_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram955_run box12112_25_gram955_left_eq box12112_25_gram955_right_eq box12112_25_gram956_checked box12112_25_gram957_checked

private def box12112_25_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram954_right.bind (run row12112Orientation.signs 2 0x72854285))).map Grid.toRows)
private def box12112_25_gram958_run0 : Option (Grid 12) := box12112_25_gram958_run0Rows.map Grid.ofRows
private theorem box12112_25_gram958_run0_eq : (box12112_25_gram954_right.bind (run row12112Orientation.signs 2 0x72854285)) = box12112_25_gram958_run0 := by decide +kernel

private theorem box12112_25_gram958_run : box12112_25_gram954_right.bind (run row12112Orientation.signs 2 0x72854285) = box12112_25_gram958_run0 :=
  box12112_25_gram958_run0_eq

private def box12112_25_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram958_run0 0 0 2 3 (82981089910739) false).map Grid.toRows)
private def box12112_25_gram958_left : Option (Grid 12) := box12112_25_gram958_leftRows.map Grid.ofRows
private theorem box12112_25_gram958_left_eq : splitChild? row12112Orientation.signs box12112_25_gram958_run0 0 0 2 3 (82981089910739) false = box12112_25_gram958_left := by decide +kernel

private def box12112_25_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram958_run0 0 0 2 3 (82981089910739) true).map Grid.toRows)
private def box12112_25_gram958_right : Option (Grid 12) := box12112_25_gram958_rightRows.map Grid.ofRows
private theorem box12112_25_gram958_right_eq : splitChild? row12112Orientation.signs box12112_25_gram958_run0 0 0 2 3 (82981089910739) true = box12112_25_gram958_right := by decide +kernel

private def box12112_25_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram958_left.bind (run row12112Orientation.signs 21 0x71b6b1a5b5635182b372b1727632653281327132a19476837283b2635382916281526132513292712130))).map Grid.toRows)
private def box12112_25_gram959_run0 : Option (Grid 12) := box12112_25_gram959_run0Rows.map Grid.ofRows
private theorem box12112_25_gram959_run0_eq : (box12112_25_gram958_left.bind (run row12112Orientation.signs 21 0x71b6b1a5b5635182b372b1727632653281327132a19476837283b2635382916281526132513292712130)) = box12112_25_gram959_run0 := by decide +kernel

private theorem box12112_25_gram959_run : box12112_25_gram958_left.bind (run row12112Orientation.signs 21 0x71b6b1a5b5635182b372b1727632653281327132a19476837283b2635382916281526132513292712130) = box12112_25_gram959_run0 :=
  box12112_25_gram959_run0_eq

def box12112_25_gram959 : Tree 12 := .close 21 0x71b6b1a5b5635182b372b1727632653281327132a19476837283b2635382916281526132513292712130
private theorem box12112_25_gram959_checked : box12112_25_gram959.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram958_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram959_run (by decide +kernel)

private def box12112_25_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram958_right.bind (run row12112Orientation.signs 13 0x6194643040314321421043919362926191626132603292712130))).map Grid.toRows)
private def box12112_25_gram960_run0 : Option (Grid 12) := box12112_25_gram960_run0Rows.map Grid.ofRows
private theorem box12112_25_gram960_run0_eq : (box12112_25_gram958_right.bind (run row12112Orientation.signs 13 0x6194643040314321421043919362926191626132603292712130)) = box12112_25_gram960_run0 := by decide +kernel

private theorem box12112_25_gram960_run : box12112_25_gram958_right.bind (run row12112Orientation.signs 13 0x6194643040314321421043919362926191626132603292712130) = box12112_25_gram960_run0 :=
  box12112_25_gram960_run0_eq

def box12112_25_gram960 : Tree 12 := .close 13 0x6194643040314321421043919362926191626132603292712130
private theorem box12112_25_gram960_checked : box12112_25_gram960.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram958_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram960_run (by decide +kernel)

def box12112_25_gram958 : Tree 12 := .split 2 0x72854285 2 3 (82981089910739) box12112_25_gram959 box12112_25_gram960
private theorem box12112_25_gram958_checked : box12112_25_gram958.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram954_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram958_run box12112_25_gram958_left_eq box12112_25_gram958_right_eq box12112_25_gram959_checked box12112_25_gram960_checked

def box12112_25_gram954 : Tree 12 := .split 0 0x0 2 8 (-106521794291262) box12112_25_gram955 box12112_25_gram958
private theorem box12112_25_gram954_checked : box12112_25_gram954.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram953_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram954_run box12112_25_gram954_left_eq box12112_25_gram954_right_eq box12112_25_gram955_checked box12112_25_gram958_checked

private def box12112_25_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram953_right.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_25_gram961_run0 : Option (Grid 12) := box12112_25_gram961_run0Rows.map Grid.ofRows
private theorem box12112_25_gram961_run0_eq : (box12112_25_gram953_right.bind (run row12112Orientation.signs 1 0xb263)) = box12112_25_gram961_run0 := by decide +kernel

private theorem box12112_25_gram961_run : box12112_25_gram953_right.bind (run row12112Orientation.signs 1 0xb263) = box12112_25_gram961_run0 :=
  box12112_25_gram961_run0_eq

private def box12112_25_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram961_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram961_left : Option (Grid 12) := box12112_25_gram961_leftRows.map Grid.ofRows
private theorem box12112_25_gram961_left_eq : splitChild? row12112Orientation.signs box12112_25_gram961_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram961_left := by decide +kernel

private def box12112_25_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram961_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram961_right : Option (Grid 12) := box12112_25_gram961_rightRows.map Grid.ofRows
private theorem box12112_25_gram961_right_eq : splitChild? row12112Orientation.signs box12112_25_gram961_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram961_right := by decide +kernel

private def box12112_25_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram961_left.bind (run row12112Orientation.signs 4 0x7285752172857283))).map Grid.toRows)
private def box12112_25_gram962_run0 : Option (Grid 12) := box12112_25_gram962_run0Rows.map Grid.ofRows
private theorem box12112_25_gram962_run0_eq : (box12112_25_gram961_left.bind (run row12112Orientation.signs 4 0x7285752172857283)) = box12112_25_gram962_run0 := by decide +kernel

private theorem box12112_25_gram962_run : box12112_25_gram961_left.bind (run row12112Orientation.signs 4 0x7285752172857283) = box12112_25_gram962_run0 :=
  box12112_25_gram962_run0_eq

private def box12112_25_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram962_run0 0 0 2 3 (82981089910739) false).map Grid.toRows)
private def box12112_25_gram962_left : Option (Grid 12) := box12112_25_gram962_leftRows.map Grid.ofRows
private theorem box12112_25_gram962_left_eq : splitChild? row12112Orientation.signs box12112_25_gram962_run0 0 0 2 3 (82981089910739) false = box12112_25_gram962_left := by decide +kernel

private def box12112_25_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram962_run0 0 0 2 3 (82981089910739) true).map Grid.toRows)
private def box12112_25_gram962_right : Option (Grid 12) := box12112_25_gram962_rightRows.map Grid.ofRows
private theorem box12112_25_gram962_right_eq : splitChild? row12112Orientation.signs box12112_25_gram962_run0 0 0 2 3 (82981089910739) true = box12112_25_gram962_right := by decide +kernel

private def box12112_25_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram962_left.bind (run row12112Orientation.signs 32 0x21b442b3b2634263b163b372b172b342b432432142304296b2634063b3724031432164304210b263b372403143217285b263b37243917521421072837183b263b372936291628152813261325132603292712130))).map Grid.toRows)
private def box12112_25_gram963_run0 : Option (Grid 12) := box12112_25_gram963_run0Rows.map Grid.ofRows
private theorem box12112_25_gram963_run0_eq : (box12112_25_gram962_left.bind (run row12112Orientation.signs 32 0x21b442b3b2634263b163b372b172b342b432432142304296b2634063b3724031432164304210b263b372403143217285b263b37243917521421072837183b263b372936291628152813261325132603292712130)) = box12112_25_gram963_run0 := by decide +kernel

private def box12112_25_gram963_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram963_run0.bind (run row12112Orientation.signs 10 0x21b442b3b2634263b163b372b172b342b4324321))).map Grid.toRows)
private def box12112_25_gram963_run32 : Option (Grid 12) := box12112_25_gram963_run32Rows.map Grid.ofRows
private theorem box12112_25_gram963_run32_eq : (box12112_25_gram963_run0.bind (run row12112Orientation.signs 10 0x21b442b3b2634263b163b372b172b342b4324321)) = box12112_25_gram963_run32 := by decide +kernel

private theorem box12112_25_gram963_run : box12112_25_gram962_left.bind (run row12112Orientation.signs 42 0x21b442b3b2634263b163b372b172b342b432432142304296b2634063b3724031432164304210b263b372403143217285b263b37243917521421072837183b263b372936291628152813261325132603292712130) = box12112_25_gram963_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x21b442b3b2634263b163b372b172b342b432432142304296b2634063b3724031432164304210b263b372403143217285b263b37243917521421072837183b263b372936291628152813261325132603292712130 box12112_25_gram963_run0_eq (box12112_25_gram963_run32_eq)

def box12112_25_gram963 : Tree 12 := .close 42 0x21b442b3b2634263b163b372b172b342b432432142304296b2634063b3724031432164304210b263b372403143217285b263b37243917521421072837183b263b372936291628152813261325132603292712130
private theorem box12112_25_gram963_checked : box12112_25_gram963.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram962_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram963_run (by decide +kernel)

private def box12112_25_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram962_right.bind (run row12112Orientation.signs 15 0x632161946430406340314321439142514210936291626132513260322130))).map Grid.toRows)
private def box12112_25_gram964_run0 : Option (Grid 12) := box12112_25_gram964_run0Rows.map Grid.ofRows
private theorem box12112_25_gram964_run0_eq : (box12112_25_gram962_right.bind (run row12112Orientation.signs 15 0x632161946430406340314321439142514210936291626132513260322130)) = box12112_25_gram964_run0 := by decide +kernel

private theorem box12112_25_gram964_run : box12112_25_gram962_right.bind (run row12112Orientation.signs 15 0x632161946430406340314321439142514210936291626132513260322130) = box12112_25_gram964_run0 :=
  box12112_25_gram964_run0_eq

def box12112_25_gram964 : Tree 12 := .close 15 0x632161946430406340314321439142514210936291626132513260322130
private theorem box12112_25_gram964_checked : box12112_25_gram964.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram962_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram964_run (by decide +kernel)

def box12112_25_gram962 : Tree 12 := .split 4 0x7285752172857283 2 3 (82981089910739) box12112_25_gram963 box12112_25_gram964
private theorem box12112_25_gram962_checked : box12112_25_gram962.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram961_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram962_run box12112_25_gram962_left_eq box12112_25_gram962_right_eq box12112_25_gram963_checked box12112_25_gram964_checked

private def box12112_25_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram961_right.bind (run row12112Orientation.signs 2 0x72854285))).map Grid.toRows)
private def box12112_25_gram965_run0 : Option (Grid 12) := box12112_25_gram965_run0Rows.map Grid.ofRows
private theorem box12112_25_gram965_run0_eq : (box12112_25_gram961_right.bind (run row12112Orientation.signs 2 0x72854285)) = box12112_25_gram965_run0 := by decide +kernel

private theorem box12112_25_gram965_run : box12112_25_gram961_right.bind (run row12112Orientation.signs 2 0x72854285) = box12112_25_gram965_run0 :=
  box12112_25_gram965_run0_eq

private def box12112_25_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram965_run0 0 0 2 3 (82981089910739) false).map Grid.toRows)
private def box12112_25_gram965_left : Option (Grid 12) := box12112_25_gram965_leftRows.map Grid.ofRows
private theorem box12112_25_gram965_left_eq : splitChild? row12112Orientation.signs box12112_25_gram965_run0 0 0 2 3 (82981089910739) false = box12112_25_gram965_left := by decide +kernel

private def box12112_25_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram965_run0 0 0 2 3 (82981089910739) true).map Grid.toRows)
private def box12112_25_gram965_right : Option (Grid 12) := box12112_25_gram965_rightRows.map Grid.ofRows
private theorem box12112_25_gram965_right_eq : splitChild? row12112Orientation.signs box12112_25_gram965_run0 0 0 2 3 (82981089910739) true = box12112_25_gram965_right := by decide +kernel

private def box12112_25_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram965_left.bind (run row12112Orientation.signs 21 0xb1a5a194b56365825182b372b172863265328132713251327283b2638163538291628652653261322130))).map Grid.toRows)
private def box12112_25_gram966_run0 : Option (Grid 12) := box12112_25_gram966_run0Rows.map Grid.ofRows
private theorem box12112_25_gram966_run0_eq : (box12112_25_gram965_left.bind (run row12112Orientation.signs 21 0xb1a5a194b56365825182b372b172863265328132713251327283b2638163538291628652653261322130)) = box12112_25_gram966_run0 := by decide +kernel

private theorem box12112_25_gram966_run : box12112_25_gram965_left.bind (run row12112Orientation.signs 21 0xb1a5a194b56365825182b372b172863265328132713251327283b2638163538291628652653261322130) = box12112_25_gram966_run0 :=
  box12112_25_gram966_run0_eq

def box12112_25_gram966 : Tree 12 := .close 21 0xb1a5a194b56365825182b372b172863265328132713251327283b2638163538291628652653261322130
private theorem box12112_25_gram966_checked : box12112_25_gram966.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram965_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram966_run (by decide +kernel)

private def box12112_25_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram965_right.bind (run row12112Orientation.signs 13 0x6321619464304063403143214391421093629162613260322130))).map Grid.toRows)
private def box12112_25_gram967_run0 : Option (Grid 12) := box12112_25_gram967_run0Rows.map Grid.ofRows
private theorem box12112_25_gram967_run0_eq : (box12112_25_gram965_right.bind (run row12112Orientation.signs 13 0x6321619464304063403143214391421093629162613260322130)) = box12112_25_gram967_run0 := by decide +kernel

private theorem box12112_25_gram967_run : box12112_25_gram965_right.bind (run row12112Orientation.signs 13 0x6321619464304063403143214391421093629162613260322130) = box12112_25_gram967_run0 :=
  box12112_25_gram967_run0_eq

def box12112_25_gram967 : Tree 12 := .close 13 0x6321619464304063403143214391421093629162613260322130
private theorem box12112_25_gram967_checked : box12112_25_gram967.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram965_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram967_run (by decide +kernel)

def box12112_25_gram965 : Tree 12 := .split 2 0x72854285 2 3 (82981089910739) box12112_25_gram966 box12112_25_gram967
private theorem box12112_25_gram965_checked : box12112_25_gram965.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram961_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram965_run box12112_25_gram965_left_eq box12112_25_gram965_right_eq box12112_25_gram966_checked box12112_25_gram967_checked

def box12112_25_gram961 : Tree 12 := .split 1 0xb263 2 8 (-106521794291262) box12112_25_gram962 box12112_25_gram965
private theorem box12112_25_gram961_checked : box12112_25_gram961.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram953_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram961_run box12112_25_gram961_left_eq box12112_25_gram961_right_eq box12112_25_gram962_checked box12112_25_gram965_checked

def box12112_25_gram953 : Tree 12 := .split 10 0x916393629271752172834253b162613251322130 3 6 (55104310989342) box12112_25_gram954 box12112_25_gram961
private theorem box12112_25_gram953_checked : box12112_25_gram953.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram949_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram953_run box12112_25_gram953_left_eq box12112_25_gram953_right_eq box12112_25_gram954_checked box12112_25_gram961_checked

def box12112_25_gram949 : Tree 12 := .split 1 0x5120 2 3 (75003074830787) box12112_25_gram950 box12112_25_gram953
private theorem box12112_25_gram949_checked : box12112_25_gram949.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram948_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram949_run box12112_25_gram949_left_eq box12112_25_gram949_right_eq box12112_25_gram950_checked box12112_25_gram953_checked

private def box12112_25_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram948_right.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_25_gram968_run0 : Option (Grid 12) := box12112_25_gram968_run0Rows.map Grid.ofRows
private theorem box12112_25_gram968_run0_eq : (box12112_25_gram948_right.bind (run row12112Orientation.signs 1 0x5120)) = box12112_25_gram968_run0 := by decide +kernel

private theorem box12112_25_gram968_run : box12112_25_gram948_right.bind (run row12112Orientation.signs 1 0x5120) = box12112_25_gram968_run0 :=
  box12112_25_gram968_run0_eq

private def box12112_25_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram968_run0 0 0 2 3 (75003074830787) false).map Grid.toRows)
private def box12112_25_gram968_left : Option (Grid 12) := box12112_25_gram968_leftRows.map Grid.ofRows
private theorem box12112_25_gram968_left_eq : splitChild? row12112Orientation.signs box12112_25_gram968_run0 0 0 2 3 (75003074830787) false = box12112_25_gram968_left := by decide +kernel

private def box12112_25_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram968_run0 0 0 2 3 (75003074830787) true).map Grid.toRows)
private def box12112_25_gram968_right : Option (Grid 12) := box12112_25_gram968_rightRows.map Grid.ofRows
private theorem box12112_25_gram968_right_eq : splitChild? row12112Orientation.signs box12112_25_gram968_run0 0 0 2 3 (75003074830787) true = box12112_25_gram968_right := by decide +kernel

private def box12112_25_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram968_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_25_gram969_run0 : Option (Grid 12) := box12112_25_gram969_run0Rows.map Grid.ofRows
private theorem box12112_25_gram969_run0_eq : (box12112_25_gram968_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_25_gram969_run0 := by decide +kernel

private theorem box12112_25_gram969_run : box12112_25_gram968_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_25_gram969_run0 :=
  box12112_25_gram969_run0_eq

def box12112_25_gram969 : Tree 12 := .close 3 0x865286326532
private theorem box12112_25_gram969_checked : box12112_25_gram969.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram968_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram969_run (by decide +kernel)

private def box12112_25_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram968_right.bind (run row12112Orientation.signs 21 0x321021866194916264819286846582638163658261828632813263828652815265325132538261322130))).map Grid.toRows)
private def box12112_25_gram970_run0 : Option (Grid 12) := box12112_25_gram970_run0Rows.map Grid.ofRows
private theorem box12112_25_gram970_run0_eq : (box12112_25_gram968_right.bind (run row12112Orientation.signs 21 0x321021866194916264819286846582638163658261828632813263828652815265325132538261322130)) = box12112_25_gram970_run0 := by decide +kernel

private theorem box12112_25_gram970_run : box12112_25_gram968_right.bind (run row12112Orientation.signs 21 0x321021866194916264819286846582638163658261828632813263828652815265325132538261322130) = box12112_25_gram970_run0 :=
  box12112_25_gram970_run0_eq

def box12112_25_gram970 : Tree 12 := .close 21 0x321021866194916264819286846582638163658261828632813263828652815265325132538261322130
private theorem box12112_25_gram970_checked : box12112_25_gram970.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram968_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram970_run (by decide +kernel)

def box12112_25_gram968 : Tree 12 := .split 1 0x5120 2 3 (75003074830787) box12112_25_gram969 box12112_25_gram970
private theorem box12112_25_gram968_checked : box12112_25_gram968.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram948_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram968_run box12112_25_gram968_left_eq box12112_25_gram968_right_eq box12112_25_gram969_checked box12112_25_gram970_checked

def box12112_25_gram948 : Tree 12 := .split 4 0x7683506365326032 2 8 (-95180821442664) box12112_25_gram949 box12112_25_gram968
theorem box12112_25_gram948_checked : box12112_25_gram948.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram908_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram948_run box12112_25_gram948_left_eq box12112_25_gram948_right_eq box12112_25_gram949_checked box12112_25_gram968_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
