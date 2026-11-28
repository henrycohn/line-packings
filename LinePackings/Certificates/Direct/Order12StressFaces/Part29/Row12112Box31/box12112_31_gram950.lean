module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram949_left.bind (run row12112Orientation.signs 4 0x7683516265326132))).map Grid.toRows)
private def box12112_31_gram950_run0 : Option (Grid 12) := box12112_31_gram950_run0Rows.map Grid.ofRows
private theorem box12112_31_gram950_run0_eq : (box12112_31_gram949_left.bind (run row12112Orientation.signs 4 0x7683516265326132)) = box12112_31_gram950_run0 := by decide +kernel

private theorem box12112_31_gram950_run : box12112_31_gram949_left.bind (run row12112Orientation.signs 4 0x7683516265326132) = box12112_31_gram950_run0 :=
  box12112_31_gram950_run0_eq

private def box12112_31_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram950_run0 0 0 2 8 (-142471575078896) false).map Grid.toRows)
private def box12112_31_gram950_left : Option (Grid 12) := box12112_31_gram950_leftRows.map Grid.ofRows
private theorem box12112_31_gram950_left_eq : splitChild? row12112Orientation.signs box12112_31_gram950_run0 0 0 2 8 (-142471575078896) false = box12112_31_gram950_left := by decide +kernel

private def box12112_31_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram950_run0 0 0 2 8 (-142471575078896) true).map Grid.toRows)
private def box12112_31_gram950_right : Option (Grid 12) := box12112_31_gram950_rightRows.map Grid.ofRows
private theorem box12112_31_gram950_right_eq : splitChild? row12112Orientation.signs box12112_31_gram950_run0 0 0 2 8 (-142471575078896) true = box12112_31_gram950_right := by decide +kernel

private def box12112_31_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram950_left.bind (run row12112Orientation.signs 1 0xb162))).map Grid.toRows)
private def box12112_31_gram951_run0 : Option (Grid 12) := box12112_31_gram951_run0Rows.map Grid.ofRows
private theorem box12112_31_gram951_run0_eq : (box12112_31_gram950_left.bind (run row12112Orientation.signs 1 0xb162)) = box12112_31_gram951_run0 := by decide +kernel

private theorem box12112_31_gram951_run : box12112_31_gram950_left.bind (run row12112Orientation.signs 1 0xb162) = box12112_31_gram951_run0 :=
  box12112_31_gram951_run0_eq

private def box12112_31_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram951_run0 0 0 2 3 (65859129172348) false).map Grid.toRows)
private def box12112_31_gram951_left : Option (Grid 12) := box12112_31_gram951_leftRows.map Grid.ofRows
private theorem box12112_31_gram951_left_eq : splitChild? row12112Orientation.signs box12112_31_gram951_run0 0 0 2 3 (65859129172348) false = box12112_31_gram951_left := by decide +kernel

private def box12112_31_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram951_run0 0 0 2 3 (65859129172348) true).map Grid.toRows)
private def box12112_31_gram951_right : Option (Grid 12) := box12112_31_gram951_rightRows.map Grid.ofRows
private theorem box12112_31_gram951_right_eq : splitChild? row12112Orientation.signs box12112_31_gram951_run0 0 0 2 3 (65859129172348) true = box12112_31_gram951_right := by decide +kernel

private def box12112_31_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram951_left.bind (run row12112Orientation.signs 17 0x7285823175218132513292717285718353828231752172838152b832813251322130))).map Grid.toRows)
private def box12112_31_gram952_run0 : Option (Grid 12) := box12112_31_gram952_run0Rows.map Grid.ofRows
private theorem box12112_31_gram952_run0_eq : (box12112_31_gram951_left.bind (run row12112Orientation.signs 17 0x7285823175218132513292717285718353828231752172838152b832813251322130)) = box12112_31_gram952_run0 := by decide +kernel

private theorem box12112_31_gram952_run : box12112_31_gram951_left.bind (run row12112Orientation.signs 17 0x7285823175218132513292717285718353828231752172838152b832813251322130) = box12112_31_gram952_run0 :=
  box12112_31_gram952_run0_eq

private def box12112_31_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram952_run0 0 0 3 6 (80818572367608) false).map Grid.toRows)
private def box12112_31_gram952_left : Option (Grid 12) := box12112_31_gram952_leftRows.map Grid.ofRows
private theorem box12112_31_gram952_left_eq : splitChild? row12112Orientation.signs box12112_31_gram952_run0 0 0 3 6 (80818572367608) false = box12112_31_gram952_left := by decide +kernel

private def box12112_31_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram952_run0 0 0 3 6 (80818572367608) true).map Grid.toRows)
private def box12112_31_gram952_right : Option (Grid 12) := box12112_31_gram952_rightRows.map Grid.ofRows
private theorem box12112_31_gram952_right_eq : splitChild? row12112Orientation.signs box12112_31_gram952_run0 0 0 3 6 (80818572367608) true = box12112_31_gram952_right := by decide +kernel

private theorem box12112_31_gram953_run : box12112_31_gram952_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram952_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram952_left

private def box12112_31_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram952_left 0 0 2 8 (-152284480875995) false).map Grid.toRows)
private def box12112_31_gram953_left : Option (Grid 12) := box12112_31_gram953_leftRows.map Grid.ofRows
private theorem box12112_31_gram953_left_eq : splitChild? row12112Orientation.signs box12112_31_gram952_left 0 0 2 8 (-152284480875995) false = box12112_31_gram953_left := by decide +kernel

private def box12112_31_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram952_left 0 0 2 8 (-152284480875995) true).map Grid.toRows)
private def box12112_31_gram953_right : Option (Grid 12) := box12112_31_gram953_rightRows.map Grid.ofRows
private theorem box12112_31_gram953_right_eq : splitChild? row12112Orientation.signs box12112_31_gram952_left 0 0 2 8 (-152284480875995) true = box12112_31_gram953_right := by decide +kernel

private def box12112_31_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram953_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram954_run0 : Option (Grid 12) := box12112_31_gram954_run0Rows.map Grid.ofRows
private theorem box12112_31_gram954_run0_eq : (box12112_31_gram953_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram954_run0 := by decide +kernel

private theorem box12112_31_gram954_run : box12112_31_gram953_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram954_run0 :=
  box12112_31_gram954_run0_eq

def box12112_31_gram954 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram954_checked : box12112_31_gram954.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram953_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram954_run (by decide +kernel)

private def box12112_31_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram953_right.bind (run row12112Orientation.signs 30 0x425151baa152b132a2b8a8b5b372b563b263b872b3724210b263b372b263b3724391a194b263b372b1729172936265327132513292717285b2635382))).map Grid.toRows)
private def box12112_31_gram955_run0 : Option (Grid 12) := box12112_31_gram955_run0Rows.map Grid.ofRows
private theorem box12112_31_gram955_run0_eq : (box12112_31_gram953_right.bind (run row12112Orientation.signs 30 0x425151baa152b132a2b8a8b5b372b563b263b872b3724210b263b372b263b3724391a194b263b372b1729172936265327132513292717285b2635382)) = box12112_31_gram955_run0 := by decide +kernel

private theorem box12112_31_gram955_run : box12112_31_gram953_right.bind (run row12112Orientation.signs 30 0x425151baa152b132a2b8a8b5b372b563b263b872b3724210b263b372b263b3724391a194b263b372b1729172936265327132513292717285b2635382) = box12112_31_gram955_run0 :=
  box12112_31_gram955_run0_eq

private def box12112_31_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram955_run0 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram955_left : Option (Grid 12) := box12112_31_gram955_leftRows.map Grid.ofRows
private theorem box12112_31_gram955_left_eq : splitChild? row12112Orientation.signs box12112_31_gram955_run0 0 0 2 3 (59953624998288) false = box12112_31_gram955_left := by decide +kernel

private def box12112_31_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram955_run0 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram955_right : Option (Grid 12) := box12112_31_gram955_rightRows.map Grid.ofRows
private theorem box12112_31_gram955_right_eq : splitChild? row12112Orientation.signs box12112_31_gram955_run0 0 0 2 3 (59953624998288) true = box12112_31_gram955_right := by decide +kernel

private def box12112_31_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram955_left.bind (run row12112Orientation.signs 8 0xb1a4a1949162a152b432613243212130))).map Grid.toRows)
private def box12112_31_gram956_run0 : Option (Grid 12) := box12112_31_gram956_run0Rows.map Grid.ofRows
private theorem box12112_31_gram956_run0_eq : (box12112_31_gram955_left.bind (run row12112Orientation.signs 8 0xb1a4a1949162a152b432613243212130)) = box12112_31_gram956_run0 := by decide +kernel

private theorem box12112_31_gram956_run : box12112_31_gram955_left.bind (run row12112Orientation.signs 8 0xb1a4a1949162a152b432613243212130) = box12112_31_gram956_run0 :=
  box12112_31_gram956_run0_eq

def box12112_31_gram956 : Tree 12 := .close 8 0xb1a4a1949162a152b432613243212130
private theorem box12112_31_gram956_checked : box12112_31_gram956.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram955_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram956_run (by decide +kernel)

private def box12112_31_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram955_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram957_run0 : Option (Grid 12) := box12112_31_gram957_run0Rows.map Grid.ofRows
private theorem box12112_31_gram957_run0_eq : (box12112_31_gram955_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram957_run0 := by decide +kernel

private theorem box12112_31_gram957_run : box12112_31_gram955_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram957_run0 :=
  box12112_31_gram957_run0_eq

def box12112_31_gram957 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram957_checked : box12112_31_gram957.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram955_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram957_run (by decide +kernel)

def box12112_31_gram955 : Tree 12 := .split 30 0x425151baa152b132a2b8a8b5b372b563b263b872b3724210b263b372b263b3724391a194b263b372b1729172936265327132513292717285b2635382 2 3 (59953624998288) box12112_31_gram956 box12112_31_gram957
private theorem box12112_31_gram955_checked : box12112_31_gram955.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram953_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram955_run box12112_31_gram955_left_eq box12112_31_gram955_right_eq box12112_31_gram956_checked box12112_31_gram957_checked

def box12112_31_gram953 : Tree 12 := .split 0 0x0 2 8 (-152284480875995) box12112_31_gram954 box12112_31_gram955
private theorem box12112_31_gram953_checked : box12112_31_gram953.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram952_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram953_run box12112_31_gram953_left_eq box12112_31_gram953_right_eq box12112_31_gram954_checked box12112_31_gram955_checked

private def box12112_31_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram952_right.bind (run row12112Orientation.signs 26 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b263b37280628673b263b0629062763261326032))).map Grid.toRows)
private def box12112_31_gram958_run0 : Option (Grid 12) := box12112_31_gram958_run0Rows.map Grid.ofRows
private theorem box12112_31_gram958_run0_eq : (box12112_31_gram952_right.bind (run row12112Orientation.signs 26 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b263b37280628673b263b0629062763261326032)) = box12112_31_gram958_run0 := by decide +kernel

private theorem box12112_31_gram958_run : box12112_31_gram952_right.bind (run row12112Orientation.signs 26 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b263b37280628673b263b0629062763261326032) = box12112_31_gram958_run0 :=
  box12112_31_gram958_run0_eq

private def box12112_31_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram958_run0 0 0 2 8 (-152290728174705) false).map Grid.toRows)
private def box12112_31_gram958_left : Option (Grid 12) := box12112_31_gram958_leftRows.map Grid.ofRows
private theorem box12112_31_gram958_left_eq : splitChild? row12112Orientation.signs box12112_31_gram958_run0 0 0 2 8 (-152290728174705) false = box12112_31_gram958_left := by decide +kernel

private def box12112_31_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram958_run0 0 0 2 8 (-152290728174705) true).map Grid.toRows)
private def box12112_31_gram958_right : Option (Grid 12) := box12112_31_gram958_rightRows.map Grid.ofRows
private theorem box12112_31_gram958_right_eq : splitChild? row12112Orientation.signs box12112_31_gram958_run0 0 0 2 8 (-152290728174705) true = box12112_31_gram958_right := by decide +kernel

private def box12112_31_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram958_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram959_run0 : Option (Grid 12) := box12112_31_gram959_run0Rows.map Grid.ofRows
private theorem box12112_31_gram959_run0_eq : (box12112_31_gram958_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram959_run0 := by decide +kernel

private theorem box12112_31_gram959_run : box12112_31_gram958_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram959_run0 :=
  box12112_31_gram959_run0_eq

def box12112_31_gram959 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram959_checked : box12112_31_gram959.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram958_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram959_run (by decide +kernel)

private def box12112_31_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram958_right.bind (run row12112Orientation.signs 32 0xb32121b7b1a4b263b372a152b4324251432151baa2b84296a8b5b563b263b872b372b362a152b132439164814251813051baa2b893b6a194b563b263b3729172b36293628062a152b1329271b980a2b8a8b58673b563b263b063b872b37291727632653271325132907172857183b263706376b25382b372b362))).map Grid.toRows)
private def box12112_31_gram960_run0 : Option (Grid 12) := box12112_31_gram960_run0Rows.map Grid.ofRows
private theorem box12112_31_gram960_run0_eq : (box12112_31_gram958_right.bind (run row12112Orientation.signs 32 0xb32121b7b1a4b263b372a152b4324251432151baa2b84296a8b5b563b263b872b372b362a152b132439164814251813051baa2b893b6a194b563b263b3729172b36293628062a152b1329271b980a2b8a8b58673b563b263b063b872b37291727632653271325132907172857183b263706376b25382b372b362)) = box12112_31_gram960_run0 := by decide +kernel

private def box12112_31_gram960_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram960_run0.bind (run row12112Orientation.signs 29 0xb32121b7b1a4b263b372a152b4324251432151baa2b84296a8b5b563b263b872b372b362a152b132439164814251813051baa2b893b6a194b563))).map Grid.toRows)
private def box12112_31_gram960_run32 : Option (Grid 12) := box12112_31_gram960_run32Rows.map Grid.ofRows
private theorem box12112_31_gram960_run32_eq : (box12112_31_gram960_run0.bind (run row12112Orientation.signs 29 0xb32121b7b1a4b263b372a152b4324251432151baa2b84296a8b5b563b263b872b372b362a152b132439164814251813051baa2b893b6a194b563)) = box12112_31_gram960_run32 := by decide +kernel

private theorem box12112_31_gram960_run : box12112_31_gram958_right.bind (run row12112Orientation.signs 61 0xb32121b7b1a4b263b372a152b4324251432151baa2b84296a8b5b563b263b872b372b362a152b132439164814251813051baa2b893b6a194b563b263b3729172b36293628062a152b1329271b980a2b8a8b58673b563b263b063b872b37291727632653271325132907172857183b263706376b25382b372b362) = box12112_31_gram960_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb32121b7b1a4b263b372a152b4324251432151baa2b84296a8b5b563b263b872b372b362a152b132439164814251813051baa2b893b6a194b563b263b3729172b36293628062a152b1329271b980a2b8a8b58673b563b263b063b872b37291727632653271325132907172857183b263706376b25382b372b362 box12112_31_gram960_run0_eq (box12112_31_gram960_run32_eq)

def box12112_31_gram960 : Tree 12 := .close 61 0xb32121b7b1a4b263b372a152b4324251432151baa2b84296a8b5b563b263b872b372b362a152b132439164814251813051baa2b893b6a194b563b263b3729172b36293628062a152b1329271b980a2b8a8b58673b563b263b063b872b37291727632653271325132907172857183b263706376b25382b372b362
private theorem box12112_31_gram960_checked : box12112_31_gram960.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram958_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram960_run (by decide +kernel)

def box12112_31_gram958 : Tree 12 := .split 26 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b263b37280628673b263b0629062763261326032 2 8 (-152290728174705) box12112_31_gram959 box12112_31_gram960
private theorem box12112_31_gram958_checked : box12112_31_gram958.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram952_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram958_run box12112_31_gram958_left_eq box12112_31_gram958_right_eq box12112_31_gram959_checked box12112_31_gram960_checked

def box12112_31_gram952 : Tree 12 := .split 17 0x7285823175218132513292717285718353828231752172838152b832813251322130 3 6 (80818572367608) box12112_31_gram953 box12112_31_gram958
private theorem box12112_31_gram952_checked : box12112_31_gram952.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram951_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram952_run box12112_31_gram952_left_eq box12112_31_gram952_right_eq box12112_31_gram953_checked box12112_31_gram958_checked

private def box12112_31_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram951_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram961_run0 : Option (Grid 12) := box12112_31_gram961_run0Rows.map Grid.ofRows
private theorem box12112_31_gram961_run0_eq : (box12112_31_gram951_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram961_run0 := by decide +kernel

private theorem box12112_31_gram961_run : box12112_31_gram951_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram961_run0 :=
  box12112_31_gram961_run0_eq

def box12112_31_gram961 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram961_checked : box12112_31_gram961.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram951_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram961_run (by decide +kernel)

def box12112_31_gram951 : Tree 12 := .split 1 0xb162 2 3 (65859129172348) box12112_31_gram952 box12112_31_gram961
private theorem box12112_31_gram951_checked : box12112_31_gram951.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram950_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram951_run box12112_31_gram951_left_eq box12112_31_gram951_right_eq box12112_31_gram952_checked box12112_31_gram961_checked

private theorem box12112_31_gram962_run : box12112_31_gram950_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram950_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram950_right

private def box12112_31_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram950_right 0 0 2 3 (65859129172348) false).map Grid.toRows)
private def box12112_31_gram962_left : Option (Grid 12) := box12112_31_gram962_leftRows.map Grid.ofRows
private theorem box12112_31_gram962_left_eq : splitChild? row12112Orientation.signs box12112_31_gram950_right 0 0 2 3 (65859129172348) false = box12112_31_gram962_left := by decide +kernel

private def box12112_31_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram950_right 0 0 2 3 (65859129172348) true).map Grid.toRows)
private def box12112_31_gram962_right : Option (Grid 12) := box12112_31_gram962_rightRows.map Grid.ofRows
private theorem box12112_31_gram962_right_eq : splitChild? row12112Orientation.signs box12112_31_gram950_right 0 0 2 3 (65859129172348) true = box12112_31_gram962_right := by decide +kernel

private def box12112_31_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram962_left.bind (run row12112Orientation.signs 11 0x927191629271b160728572837563b063613260322130))).map Grid.toRows)
private def box12112_31_gram963_run0 : Option (Grid 12) := box12112_31_gram963_run0Rows.map Grid.ofRows
private theorem box12112_31_gram963_run0_eq : (box12112_31_gram962_left.bind (run row12112Orientation.signs 11 0x927191629271b160728572837563b063613260322130)) = box12112_31_gram963_run0 := by decide +kernel

private theorem box12112_31_gram963_run : box12112_31_gram962_left.bind (run row12112Orientation.signs 11 0x927191629271b160728572837563b063613260322130) = box12112_31_gram963_run0 :=
  box12112_31_gram963_run0_eq

private def box12112_31_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram963_run0 0 0 3 6 (80818572367608) false).map Grid.toRows)
private def box12112_31_gram963_left : Option (Grid 12) := box12112_31_gram963_leftRows.map Grid.ofRows
private theorem box12112_31_gram963_left_eq : splitChild? row12112Orientation.signs box12112_31_gram963_run0 0 0 3 6 (80818572367608) false = box12112_31_gram963_left := by decide +kernel

private def box12112_31_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram963_run0 0 0 3 6 (80818572367608) true).map Grid.toRows)
private def box12112_31_gram963_right : Option (Grid 12) := box12112_31_gram963_rightRows.map Grid.ofRows
private theorem box12112_31_gram963_right_eq : splitChild? row12112Orientation.signs box12112_31_gram963_run0 0 0 3 6 (80818572367608) true = box12112_31_gram963_right := by decide +kernel

private def box12112_31_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram963_left.bind (run row12112Orientation.signs 5 0x72857563726376836532))).map Grid.toRows)
private def box12112_31_gram964_run0 : Option (Grid 12) := box12112_31_gram964_run0Rows.map Grid.ofRows
private theorem box12112_31_gram964_run0_eq : (box12112_31_gram963_left.bind (run row12112Orientation.signs 5 0x72857563726376836532)) = box12112_31_gram964_run0 := by decide +kernel

private theorem box12112_31_gram964_run : box12112_31_gram963_left.bind (run row12112Orientation.signs 5 0x72857563726376836532) = box12112_31_gram964_run0 :=
  box12112_31_gram964_run0_eq

private def box12112_31_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram964_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram964_left : Option (Grid 12) := box12112_31_gram964_leftRows.map Grid.ofRows
private theorem box12112_31_gram964_left_eq : splitChild? row12112Orientation.signs box12112_31_gram964_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram964_left := by decide +kernel

private def box12112_31_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram964_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram964_right : Option (Grid 12) := box12112_31_gram964_rightRows.map Grid.ofRows
private theorem box12112_31_gram964_right_eq : splitChild? row12112Orientation.signs box12112_31_gram964_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram964_right := by decide +kernel

private def box12112_31_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram964_left.bind (run row12112Orientation.signs 14 0xb372b263b372b362b263b372b263b372b263b372713272857283b263))).map Grid.toRows)
private def box12112_31_gram965_run0 : Option (Grid 12) := box12112_31_gram965_run0Rows.map Grid.ofRows
private theorem box12112_31_gram965_run0_eq : (box12112_31_gram964_left.bind (run row12112Orientation.signs 14 0xb372b263b372b362b263b372b263b372b263b372713272857283b263)) = box12112_31_gram965_run0 := by decide +kernel

private theorem box12112_31_gram965_run : box12112_31_gram964_left.bind (run row12112Orientation.signs 14 0xb372b263b372b362b263b372b263b372b263b372713272857283b263) = box12112_31_gram965_run0 :=
  box12112_31_gram965_run0_eq

private def box12112_31_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram965_run0 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram965_left : Option (Grid 12) := box12112_31_gram965_leftRows.map Grid.ofRows
private theorem box12112_31_gram965_left_eq : splitChild? row12112Orientation.signs box12112_31_gram965_run0 0 0 2 3 (59953624998288) false = box12112_31_gram965_left := by decide +kernel

private def box12112_31_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram965_run0 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram965_right : Option (Grid 12) := box12112_31_gram965_rightRows.map Grid.ofRows
private theorem box12112_31_gram965_right_eq : splitChild? row12112Orientation.signs box12112_31_gram965_run0 0 0 2 3 (59953624998288) true = box12112_31_gram965_right := by decide +kernel

private def box12112_31_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram965_left.bind (run row12112Orientation.signs 28 0xb142b43242b14251432154ba51ba42a5a152b432b132a2b143914210b1a5a194b563b263b372b362936291626532b1326132513292712130))).map Grid.toRows)
private def box12112_31_gram966_run0 : Option (Grid 12) := box12112_31_gram966_run0Rows.map Grid.ofRows
private theorem box12112_31_gram966_run0_eq : (box12112_31_gram965_left.bind (run row12112Orientation.signs 28 0xb142b43242b14251432154ba51ba42a5a152b432b132a2b143914210b1a5a194b563b263b372b362936291626532b1326132513292712130)) = box12112_31_gram966_run0 := by decide +kernel

private theorem box12112_31_gram966_run : box12112_31_gram965_left.bind (run row12112Orientation.signs 28 0xb142b43242b14251432154ba51ba42a5a152b432b132a2b143914210b1a5a194b563b263b372b362936291626532b1326132513292712130) = box12112_31_gram966_run0 :=
  box12112_31_gram966_run0_eq

def box12112_31_gram966 : Tree 12 := .close 28 0xb142b43242b14251432154ba51ba42a5a152b432b132a2b143914210b1a5a194b563b263b372b362936291626532b1326132513292712130
private theorem box12112_31_gram966_checked : box12112_31_gram966.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram965_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram966_run (by decide +kernel)

private def box12112_31_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram965_right.bind (run row12112Orientation.signs 32 0x917491837183817374b271b2b142b432743242b14351425154ba51bab1a49362a152b432b1325132a2b1439192714210b1a5a19472837183b563b26342535382b3629362916281526532b13281326132513292712130))).map Grid.toRows)
private def box12112_31_gram967_run0 : Option (Grid 12) := box12112_31_gram967_run0Rows.map Grid.ofRows
private theorem box12112_31_gram967_run0_eq : (box12112_31_gram965_right.bind (run row12112Orientation.signs 32 0x917491837183817374b271b2b142b432743242b14351425154ba51bab1a49362a152b432b1325132a2b1439192714210b1a5a19472837183b563b26342535382b3629362916281526532b13281326132513292712130)) = box12112_31_gram967_run0 := by decide +kernel

private def box12112_31_gram967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram967_run0.bind (run row12112Orientation.signs 11 0x917491837183817374b271b2b142b432743242b14351))).map Grid.toRows)
private def box12112_31_gram967_run32 : Option (Grid 12) := box12112_31_gram967_run32Rows.map Grid.ofRows
private theorem box12112_31_gram967_run32_eq : (box12112_31_gram967_run0.bind (run row12112Orientation.signs 11 0x917491837183817374b271b2b142b432743242b14351)) = box12112_31_gram967_run32 := by decide +kernel

private theorem box12112_31_gram967_run : box12112_31_gram965_right.bind (run row12112Orientation.signs 43 0x917491837183817374b271b2b142b432743242b14351425154ba51bab1a49362a152b432b1325132a2b1439192714210b1a5a19472837183b563b26342535382b3629362916281526532b13281326132513292712130) = box12112_31_gram967_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x917491837183817374b271b2b142b432743242b14351425154ba51bab1a49362a152b432b1325132a2b1439192714210b1a5a19472837183b563b26342535382b3629362916281526532b13281326132513292712130 box12112_31_gram967_run0_eq (box12112_31_gram967_run32_eq)

def box12112_31_gram967 : Tree 12 := .close 43 0x917491837183817374b271b2b142b432743242b14351425154ba51bab1a49362a152b432b1325132a2b1439192714210b1a5a19472837183b563b26342535382b3629362916281526532b13281326132513292712130
private theorem box12112_31_gram967_checked : box12112_31_gram967.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram965_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram967_run (by decide +kernel)

def box12112_31_gram965 : Tree 12 := .split 14 0xb372b263b372b362b263b372b263b372b263b372713272857283b263 2 3 (59953624998288) box12112_31_gram966 box12112_31_gram967
private theorem box12112_31_gram965_checked : box12112_31_gram965.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram964_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram965_run box12112_31_gram965_left_eq box12112_31_gram965_right_eq box12112_31_gram966_checked box12112_31_gram967_checked

private def box12112_31_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram964_right.bind (run row12112Orientation.signs 18 0x9273a2b893b6a8b5b863b563b263b372b362b263b372b3628173b263b37271327283b263))).map Grid.toRows)
private def box12112_31_gram968_run0 : Option (Grid 12) := box12112_31_gram968_run0Rows.map Grid.ofRows
private theorem box12112_31_gram968_run0_eq : (box12112_31_gram964_right.bind (run row12112Orientation.signs 18 0x9273a2b893b6a8b5b863b563b263b372b362b263b372b3628173b263b37271327283b263)) = box12112_31_gram968_run0 := by decide +kernel

private theorem box12112_31_gram968_run : box12112_31_gram964_right.bind (run row12112Orientation.signs 18 0x9273a2b893b6a8b5b863b563b263b372b362b263b372b3628173b263b37271327283b263) = box12112_31_gram968_run0 :=
  box12112_31_gram968_run0_eq

private def box12112_31_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram968_run0 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram968_left : Option (Grid 12) := box12112_31_gram968_leftRows.map Grid.ofRows
private theorem box12112_31_gram968_left_eq : splitChild? row12112Orientation.signs box12112_31_gram968_run0 0 0 2 3 (59953624998288) false = box12112_31_gram968_left := by decide +kernel

private def box12112_31_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram968_run0 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram968_right : Option (Grid 12) := box12112_31_gram968_rightRows.map Grid.ofRows
private theorem box12112_31_gram968_right_eq : splitChild? row12112Orientation.signs box12112_31_gram968_run0 0 0 2 3 (59953624998288) true = box12112_31_gram968_right := by decide +kernel

private def box12112_31_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram968_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563518291626532b1328132613251322130))).map Grid.toRows)
private def box12112_31_gram969_run0 : Option (Grid 12) := box12112_31_gram969_run0Rows.map Grid.ofRows
private theorem box12112_31_gram969_run0_eq : (box12112_31_gram968_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563518291626532b1328132613251322130)) = box12112_31_gram969_run0 := by decide +kernel

private theorem box12112_31_gram969_run : box12112_31_gram968_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563518291626532b1328132613251322130) = box12112_31_gram969_run0 :=
  box12112_31_gram969_run0_eq

def box12112_31_gram969 : Tree 12 := .close 11 0xb1a5a194b563518291626532b1328132613251322130
private theorem box12112_31_gram969_checked : box12112_31_gram969.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram968_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram969_run (by decide +kernel)

private def box12112_31_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram968_right.bind (run row12112Orientation.signs 23 0xb142b43242b14391425151ba54969586b1a5a1948673b5635382b36293629162a15276326532b132613251322130))).map Grid.toRows)
private def box12112_31_gram970_run0 : Option (Grid 12) := box12112_31_gram970_run0Rows.map Grid.ofRows
private theorem box12112_31_gram970_run0_eq : (box12112_31_gram968_right.bind (run row12112Orientation.signs 23 0xb142b43242b14391425151ba54969586b1a5a1948673b5635382b36293629162a15276326532b132613251322130)) = box12112_31_gram970_run0 := by decide +kernel

private theorem box12112_31_gram970_run : box12112_31_gram968_right.bind (run row12112Orientation.signs 23 0xb142b43242b14391425151ba54969586b1a5a1948673b5635382b36293629162a15276326532b132613251322130) = box12112_31_gram970_run0 :=
  box12112_31_gram970_run0_eq

def box12112_31_gram970 : Tree 12 := .close 23 0xb142b43242b14391425151ba54969586b1a5a1948673b5635382b36293629162a15276326532b132613251322130
private theorem box12112_31_gram970_checked : box12112_31_gram970.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram968_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram970_run (by decide +kernel)

def box12112_31_gram968 : Tree 12 := .split 18 0x9273a2b893b6a8b5b863b563b263b372b362b263b372b3628173b263b37271327283b263 2 3 (59953624998288) box12112_31_gram969 box12112_31_gram970
private theorem box12112_31_gram968_checked : box12112_31_gram968.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram964_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram968_run box12112_31_gram968_left_eq box12112_31_gram968_right_eq box12112_31_gram969_checked box12112_31_gram970_checked

def box12112_31_gram964 : Tree 12 := .split 5 0x72857563726376836532 2 8 (-131267027983806) box12112_31_gram965 box12112_31_gram968
private theorem box12112_31_gram964_checked : box12112_31_gram964.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram963_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram964_run box12112_31_gram964_left_eq box12112_31_gram964_right_eq box12112_31_gram965_checked box12112_31_gram968_checked

private def box12112_31_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram963_right.bind (run row12112Orientation.signs 19 0xb263b372b362b263b3727563b2637263b3727285a19476837563b26391629062653261326032))).map Grid.toRows)
private def box12112_31_gram971_run0 : Option (Grid 12) := box12112_31_gram971_run0Rows.map Grid.ofRows
private theorem box12112_31_gram971_run0_eq : (box12112_31_gram963_right.bind (run row12112Orientation.signs 19 0xb263b372b362b263b3727563b2637263b3727285a19476837563b26391629062653261326032)) = box12112_31_gram971_run0 := by decide +kernel

private theorem box12112_31_gram971_run : box12112_31_gram963_right.bind (run row12112Orientation.signs 19 0xb263b372b362b263b3727563b2637263b3727285a19476837563b26391629062653261326032) = box12112_31_gram971_run0 :=
  box12112_31_gram971_run0_eq

private def box12112_31_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram971_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram971_left : Option (Grid 12) := box12112_31_gram971_leftRows.map Grid.ofRows
private theorem box12112_31_gram971_left_eq : splitChild? row12112Orientation.signs box12112_31_gram971_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram971_left := by decide +kernel

private def box12112_31_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram971_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram971_right : Option (Grid 12) := box12112_31_gram971_rightRows.map Grid.ofRows
private theorem box12112_31_gram971_right_eq : splitChild? row12112Orientation.signs box12112_31_gram971_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram971_right := by decide +kernel

private def box12112_31_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram971_left.bind (run row12112Orientation.signs 32 0x42a54391a2b893b6a8b5b873b263b582b372b36293629271b98072b3b873b563b263b372b36280627132b0328673b263b37272b3b263b372b362b263b063b37276327285))).map Grid.toRows)
private def box12112_31_gram972_run0 : Option (Grid 12) := box12112_31_gram972_run0Rows.map Grid.ofRows
private theorem box12112_31_gram972_run0_eq : (box12112_31_gram971_left.bind (run row12112Orientation.signs 32 0x42a54391a2b893b6a8b5b873b263b582b372b36293629271b98072b3b873b563b263b372b36280627132b0328673b263b37272b3b263b372b362b263b063b37276327285)) = box12112_31_gram972_run0 := by decide +kernel

private def box12112_31_gram972_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram972_run0.bind (run row12112Orientation.signs 2 0x42a54391))).map Grid.toRows)
private def box12112_31_gram972_run32 : Option (Grid 12) := box12112_31_gram972_run32Rows.map Grid.ofRows
private theorem box12112_31_gram972_run32_eq : (box12112_31_gram972_run0.bind (run row12112Orientation.signs 2 0x42a54391)) = box12112_31_gram972_run32 := by decide +kernel

private theorem box12112_31_gram972_run : box12112_31_gram971_left.bind (run row12112Orientation.signs 34 0x42a54391a2b893b6a8b5b873b263b582b372b36293629271b98072b3b873b563b263b372b36280627132b0328673b263b37272b3b263b372b362b263b063b37276327285) = box12112_31_gram972_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x42a54391a2b893b6a8b5b873b263b582b372b36293629271b98072b3b873b563b263b372b36280627132b0328673b263b37272b3b263b372b362b263b063b37276327285 box12112_31_gram972_run0_eq (box12112_31_gram972_run32_eq)

private def box12112_31_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram972_run32 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram972_left : Option (Grid 12) := box12112_31_gram972_leftRows.map Grid.ofRows
private theorem box12112_31_gram972_left_eq : splitChild? row12112Orientation.signs box12112_31_gram972_run32 0 0 2 3 (59953624998288) false = box12112_31_gram972_left := by decide +kernel

private def box12112_31_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram972_run32 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram972_right : Option (Grid 12) := box12112_31_gram972_rightRows.map Grid.ofRows
private theorem box12112_31_gram972_right_eq : splitChild? row12112Orientation.signs box12112_31_gram972_run32 0 0 2 3 (59953624998288) true = box12112_31_gram972_right := by decide +kernel

private def box12112_31_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram972_left.bind (run row12112Orientation.signs 8 0xb1a4a152b432b1325132432121304210))).map Grid.toRows)
private def box12112_31_gram973_run0 : Option (Grid 12) := box12112_31_gram973_run0Rows.map Grid.ofRows
private theorem box12112_31_gram973_run0_eq : (box12112_31_gram972_left.bind (run row12112Orientation.signs 8 0xb1a4a152b432b1325132432121304210)) = box12112_31_gram973_run0 := by decide +kernel

private theorem box12112_31_gram973_run : box12112_31_gram972_left.bind (run row12112Orientation.signs 8 0xb1a4a152b432b1325132432121304210) = box12112_31_gram973_run0 :=
  box12112_31_gram973_run0_eq

def box12112_31_gram973 : Tree 12 := .close 8 0xb1a4a152b432b1325132432121304210
private theorem box12112_31_gram973_checked : box12112_31_gram973.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram972_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram973_run (by decide +kernel)

private def box12112_31_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram972_right.bind (run row12112Orientation.signs 8 0xb1a4a152b432b1325132432121304210))).map Grid.toRows)
private def box12112_31_gram974_run0 : Option (Grid 12) := box12112_31_gram974_run0Rows.map Grid.ofRows
private theorem box12112_31_gram974_run0_eq : (box12112_31_gram972_right.bind (run row12112Orientation.signs 8 0xb1a4a152b432b1325132432121304210)) = box12112_31_gram974_run0 := by decide +kernel

private theorem box12112_31_gram974_run : box12112_31_gram972_right.bind (run row12112Orientation.signs 8 0xb1a4a152b432b1325132432121304210) = box12112_31_gram974_run0 :=
  box12112_31_gram974_run0_eq

def box12112_31_gram974 : Tree 12 := .close 8 0xb1a4a152b432b1325132432121304210
private theorem box12112_31_gram974_checked : box12112_31_gram974.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram972_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram974_run (by decide +kernel)

def box12112_31_gram972 : Tree 12 := .split 34 0x42a54391a2b893b6a8b5b873b263b582b372b36293629271b98072b3b873b563b263b372b36280627132b0328673b263b37272b3b263b372b362b263b063b37276327285 2 3 (59953624998288) box12112_31_gram973 box12112_31_gram974
private theorem box12112_31_gram972_checked : box12112_31_gram972.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram971_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram972_run box12112_31_gram972_left_eq box12112_31_gram972_right_eq box12112_31_gram973_checked box12112_31_gram974_checked

private def box12112_31_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram971_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432713243914251213051baa2b8429793b632b672b3b8739273b563b263b972b3729372b172a1526532b13271325132a2b8a8b57283b873b563b2635382b372b3629362))).map Grid.toRows)
private def box12112_31_gram975_run0 : Option (Grid 12) := box12112_31_gram975_run0Rows.map Grid.ofRows
private theorem box12112_31_gram975_run0_eq : (box12112_31_gram971_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432713243914251213051baa2b8429793b632b672b3b8739273b563b263b972b3729372b172a1526532b13271325132a2b8a8b57283b873b563b2635382b372b3629362)) = box12112_31_gram975_run0 := by decide +kernel

private def box12112_31_gram975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram975_run0.bind (run row12112Orientation.signs 7 0xb1a4a194b1729172a152b4327132))).map Grid.toRows)
private def box12112_31_gram975_run32 : Option (Grid 12) := box12112_31_gram975_run32Rows.map Grid.ofRows
private theorem box12112_31_gram975_run32_eq : (box12112_31_gram975_run0.bind (run row12112Orientation.signs 7 0xb1a4a194b1729172a152b4327132)) = box12112_31_gram975_run32 := by decide +kernel

private theorem box12112_31_gram975_run : box12112_31_gram971_right.bind (run row12112Orientation.signs 39 0xb1a4a194b1729172a152b432713243914251213051baa2b8429793b632b672b3b8739273b563b263b972b3729372b172a1526532b13271325132a2b8a8b57283b873b563b2635382b372b3629362) = box12112_31_gram975_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a4a194b1729172a152b432713243914251213051baa2b8429793b632b672b3b8739273b563b263b972b3729372b172a1526532b13271325132a2b8a8b57283b873b563b2635382b372b3629362 box12112_31_gram975_run0_eq (box12112_31_gram975_run32_eq)

def box12112_31_gram975 : Tree 12 := .close 39 0xb1a4a194b1729172a152b432713243914251213051baa2b8429793b632b672b3b8739273b563b263b972b3729372b172a1526532b13271325132a2b8a8b57283b873b563b2635382b372b3629362
private theorem box12112_31_gram975_checked : box12112_31_gram975.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram971_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram975_run (by decide +kernel)

def box12112_31_gram971 : Tree 12 := .split 19 0xb263b372b362b263b3727563b2637263b3727285a19476837563b26391629062653261326032 2 8 (-131267027983806) box12112_31_gram972 box12112_31_gram975
private theorem box12112_31_gram971_checked : box12112_31_gram971.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram963_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram971_run box12112_31_gram971_left_eq box12112_31_gram971_right_eq box12112_31_gram972_checked box12112_31_gram975_checked

def box12112_31_gram963 : Tree 12 := .split 11 0x927191629271b160728572837563b063613260322130 3 6 (80818572367608) box12112_31_gram964 box12112_31_gram971
private theorem box12112_31_gram963_checked : box12112_31_gram963.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram962_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram963_run box12112_31_gram963_left_eq box12112_31_gram963_right_eq box12112_31_gram964_checked box12112_31_gram971_checked

private def box12112_31_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram962_right.bind (run row12112Orientation.signs 13 0x7521728592717521b160728572837563b0634253513260322130))).map Grid.toRows)
private def box12112_31_gram976_run0 : Option (Grid 12) := box12112_31_gram976_run0Rows.map Grid.ofRows
private theorem box12112_31_gram976_run0_eq : (box12112_31_gram962_right.bind (run row12112Orientation.signs 13 0x7521728592717521b160728572837563b0634253513260322130)) = box12112_31_gram976_run0 := by decide +kernel

private theorem box12112_31_gram976_run : box12112_31_gram962_right.bind (run row12112Orientation.signs 13 0x7521728592717521b160728572837563b0634253513260322130) = box12112_31_gram976_run0 :=
  box12112_31_gram976_run0_eq

private def box12112_31_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram976_run0 0 0 3 6 (80818572367608) false).map Grid.toRows)
private def box12112_31_gram976_left : Option (Grid 12) := box12112_31_gram976_leftRows.map Grid.ofRows
private theorem box12112_31_gram976_left_eq : splitChild? row12112Orientation.signs box12112_31_gram976_run0 0 0 3 6 (80818572367608) false = box12112_31_gram976_left := by decide +kernel

private def box12112_31_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram976_run0 0 0 3 6 (80818572367608) true).map Grid.toRows)
private def box12112_31_gram976_right : Option (Grid 12) := box12112_31_gram976_rightRows.map Grid.ofRows
private theorem box12112_31_gram976_right_eq : splitChild? row12112Orientation.signs box12112_31_gram976_run0 0 0 3 6 (80818572367608) true = box12112_31_gram976_right := by decide +kernel

private def box12112_31_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram976_left.bind (run row12112Orientation.signs 2 0x91626132))).map Grid.toRows)
private def box12112_31_gram977_run0 : Option (Grid 12) := box12112_31_gram977_run0Rows.map Grid.ofRows
private theorem box12112_31_gram977_run0_eq : (box12112_31_gram976_left.bind (run row12112Orientation.signs 2 0x91626132)) = box12112_31_gram977_run0 := by decide +kernel

private theorem box12112_31_gram977_run : box12112_31_gram976_left.bind (run row12112Orientation.signs 2 0x91626132) = box12112_31_gram977_run0 :=
  box12112_31_gram977_run0_eq

private def box12112_31_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram977_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram977_left : Option (Grid 12) := box12112_31_gram977_leftRows.map Grid.ofRows
private theorem box12112_31_gram977_left_eq : splitChild? row12112Orientation.signs box12112_31_gram977_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram977_left := by decide +kernel

private def box12112_31_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram977_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram977_right : Option (Grid 12) := box12112_31_gram977_rightRows.map Grid.ofRows
private theorem box12112_31_gram977_right_eq : splitChild? row12112Orientation.signs box12112_31_gram977_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram977_right := by decide +kernel

private def box12112_31_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram977_left.bind (run row12112Orientation.signs 19 0xb263b372b263b3724210b263b3724391b263b372917293627132927172857283b26342535382))).map Grid.toRows)
private def box12112_31_gram978_run0 : Option (Grid 12) := box12112_31_gram978_run0Rows.map Grid.ofRows
private theorem box12112_31_gram978_run0_eq : (box12112_31_gram977_left.bind (run row12112Orientation.signs 19 0xb263b372b263b3724210b263b3724391b263b372917293627132927172857283b26342535382)) = box12112_31_gram978_run0 := by decide +kernel

private theorem box12112_31_gram978_run : box12112_31_gram977_left.bind (run row12112Orientation.signs 19 0xb263b372b263b3724210b263b3724391b263b372917293627132927172857283b26342535382) = box12112_31_gram978_run0 :=
  box12112_31_gram978_run0_eq

private def box12112_31_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram978_run0 0 0 2 3 (71764633346408) false).map Grid.toRows)
private def box12112_31_gram978_left : Option (Grid 12) := box12112_31_gram978_leftRows.map Grid.ofRows
private theorem box12112_31_gram978_left_eq : splitChild? row12112Orientation.signs box12112_31_gram978_run0 0 0 2 3 (71764633346408) false = box12112_31_gram978_left := by decide +kernel

private def box12112_31_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram978_run0 0 0 2 3 (71764633346408) true).map Grid.toRows)
private def box12112_31_gram978_right : Option (Grid 12) := box12112_31_gram978_rightRows.map Grid.ofRows
private theorem box12112_31_gram978_right_eq : splitChild? row12112Orientation.signs box12112_31_gram978_run0 0 0 2 3 (71764633346408) true = box12112_31_gram978_right := by decide +kernel

private def box12112_31_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram978_left.bind (run row12112Orientation.signs 25 0x6194917474b2b432743264514351425154ba748372837183b563b2638453425353825182b3726532b4328132513243212130))).map Grid.toRows)
private def box12112_31_gram979_run0 : Option (Grid 12) := box12112_31_gram979_run0Rows.map Grid.ofRows
private theorem box12112_31_gram979_run0_eq : (box12112_31_gram978_left.bind (run row12112Orientation.signs 25 0x6194917474b2b432743264514351425154ba748372837183b563b2638453425353825182b3726532b4328132513243212130)) = box12112_31_gram979_run0 := by decide +kernel

private theorem box12112_31_gram979_run : box12112_31_gram978_left.bind (run row12112Orientation.signs 25 0x6194917474b2b432743264514351425154ba748372837183b563b2638453425353825182b3726532b4328132513243212130) = box12112_31_gram979_run0 :=
  box12112_31_gram979_run0_eq

def box12112_31_gram979 : Tree 12 := .close 25 0x6194917474b2b432743264514351425154ba748372837183b563b2638453425353825182b3726532b4328132513243212130
private theorem box12112_31_gram979_checked : box12112_31_gram979.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram978_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram979_run (by decide +kernel)

private def box12112_31_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram978_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram980_run0 : Option (Grid 12) := box12112_31_gram980_run0Rows.map Grid.ofRows
private theorem box12112_31_gram980_run0_eq : (box12112_31_gram978_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram980_run0 := by decide +kernel

private theorem box12112_31_gram980_run : box12112_31_gram978_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram980_run0 :=
  box12112_31_gram980_run0_eq

def box12112_31_gram980 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram980_checked : box12112_31_gram980.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram978_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram980_run (by decide +kernel)

def box12112_31_gram978 : Tree 12 := .split 19 0xb263b372b263b3724210b263b3724391b263b372917293627132927172857283b26342535382 2 3 (71764633346408) box12112_31_gram979 box12112_31_gram980
private theorem box12112_31_gram978_checked : box12112_31_gram978.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram977_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram978_run box12112_31_gram978_left_eq box12112_31_gram978_right_eq box12112_31_gram979_checked box12112_31_gram980_checked

private def box12112_31_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram977_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b3729362927172857183b26381528132))).map Grid.toRows)
private def box12112_31_gram981_run0 : Option (Grid 12) := box12112_31_gram981_run0Rows.map Grid.ofRows
private theorem box12112_31_gram981_run0_eq : (box12112_31_gram977_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b3729362927172857183b26381528132)) = box12112_31_gram981_run0 := by decide +kernel

private theorem box12112_31_gram981_run : box12112_31_gram977_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b3729362927172857183b26381528132) = box12112_31_gram981_run0 :=
  box12112_31_gram981_run0_eq

private def box12112_31_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram981_run0 0 0 2 3 (71764633346408) false).map Grid.toRows)
private def box12112_31_gram981_left : Option (Grid 12) := box12112_31_gram981_leftRows.map Grid.ofRows
private theorem box12112_31_gram981_left_eq : splitChild? row12112Orientation.signs box12112_31_gram981_run0 0 0 2 3 (71764633346408) false = box12112_31_gram981_left := by decide +kernel

private def box12112_31_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram981_run0 0 0 2 3 (71764633346408) true).map Grid.toRows)
private def box12112_31_gram981_right : Option (Grid 12) := box12112_31_gram981_rightRows.map Grid.ofRows
private theorem box12112_31_gram981_right_eq : splitChild? row12112Orientation.signs box12112_31_gram981_run0 0 0 2 3 (71764633346408) true = box12112_31_gram981_right := by decide +kernel

private def box12112_31_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram981_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1949164a954b432b132645142514321421054ba4296b563b263b372b172b432645142514031432154bab563b2639582b372b4324391926142107283b263b3729362916265326132513292712130))).map Grid.toRows)
private def box12112_31_gram982_run0 : Option (Grid 12) := box12112_31_gram982_run0Rows.map Grid.ofRows
private theorem box12112_31_gram982_run0_eq : (box12112_31_gram981_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1949164a954b432b132645142514321421054ba4296b563b263b372b172b432645142514031432154bab563b2639582b372b4324391926142107283b263b3729362916265326132513292712130)) = box12112_31_gram982_run0 := by decide +kernel

private def box12112_31_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram982_run0.bind (run row12112Orientation.signs 9 0xb1a5a1b4a1949164a954b432b13264514251))).map Grid.toRows)
private def box12112_31_gram982_run32 : Option (Grid 12) := box12112_31_gram982_run32Rows.map Grid.ofRows
private theorem box12112_31_gram982_run32_eq : (box12112_31_gram982_run0.bind (run row12112Orientation.signs 9 0xb1a5a1b4a1949164a954b432b13264514251)) = box12112_31_gram982_run32 := by decide +kernel

private theorem box12112_31_gram982_run : box12112_31_gram981_left.bind (run row12112Orientation.signs 41 0xb1a5a1b4a1949164a954b432b132645142514321421054ba4296b563b263b372b172b432645142514031432154bab563b2639582b372b4324391926142107283b263b3729362916265326132513292712130) = box12112_31_gram982_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a5a1b4a1949164a954b432b132645142514321421054ba4296b563b263b372b172b432645142514031432154bab563b2639582b372b4324391926142107283b263b3729362916265326132513292712130 box12112_31_gram982_run0_eq (box12112_31_gram982_run32_eq)

def box12112_31_gram982 : Tree 12 := .close 41 0xb1a5a1b4a1949164a954b432b132645142514321421054ba4296b563b263b372b172b432645142514031432154bab563b2639582b372b4324391926142107283b263b3729362916265326132513292712130
private theorem box12112_31_gram982_checked : box12112_31_gram982.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram981_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram982_run (by decide +kernel)

private def box12112_31_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram981_right.bind (run row12112Orientation.signs 20 0xb241b4214296b1326451425154bab563b372b4324321b263b372439142107283b263916251322130))).map Grid.toRows)
private def box12112_31_gram983_run0 : Option (Grid 12) := box12112_31_gram983_run0Rows.map Grid.ofRows
private theorem box12112_31_gram983_run0_eq : (box12112_31_gram981_right.bind (run row12112Orientation.signs 20 0xb241b4214296b1326451425154bab563b372b4324321b263b372439142107283b263916251322130)) = box12112_31_gram983_run0 := by decide +kernel

private theorem box12112_31_gram983_run : box12112_31_gram981_right.bind (run row12112Orientation.signs 20 0xb241b4214296b1326451425154bab563b372b4324321b263b372439142107283b263916251322130) = box12112_31_gram983_run0 :=
  box12112_31_gram983_run0_eq

def box12112_31_gram983 : Tree 12 := .close 20 0xb241b4214296b1326451425154bab563b372b4324321b263b372439142107283b263916251322130
private theorem box12112_31_gram983_checked : box12112_31_gram983.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram981_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram983_run (by decide +kernel)

def box12112_31_gram981 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b3729362927172857183b26381528132 2 3 (71764633346408) box12112_31_gram982 box12112_31_gram983
private theorem box12112_31_gram981_checked : box12112_31_gram981.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram977_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram981_run box12112_31_gram981_left_eq box12112_31_gram981_right_eq box12112_31_gram982_checked box12112_31_gram983_checked

def box12112_31_gram977 : Tree 12 := .split 2 0x91626132 2 8 (-131267027983806) box12112_31_gram978 box12112_31_gram981
private theorem box12112_31_gram977_checked : box12112_31_gram977.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram976_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram977_run box12112_31_gram977_left_eq box12112_31_gram977_right_eq box12112_31_gram978_checked box12112_31_gram981_checked

private def box12112_31_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram976_right.bind (run row12112Orientation.signs 16 0xb263b372b362b263b372b26372637063b3727683b2639162b062906261326032))).map Grid.toRows)
private def box12112_31_gram984_run0 : Option (Grid 12) := box12112_31_gram984_run0Rows.map Grid.ofRows
private theorem box12112_31_gram984_run0_eq : (box12112_31_gram976_right.bind (run row12112Orientation.signs 16 0xb263b372b362b263b372b26372637063b3727683b2639162b062906261326032)) = box12112_31_gram984_run0 := by decide +kernel

private theorem box12112_31_gram984_run : box12112_31_gram976_right.bind (run row12112Orientation.signs 16 0xb263b372b362b263b372b26372637063b3727683b2639162b062906261326032) = box12112_31_gram984_run0 :=
  box12112_31_gram984_run0_eq

private def box12112_31_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram984_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram984_left : Option (Grid 12) := box12112_31_gram984_leftRows.map Grid.ofRows
private theorem box12112_31_gram984_left_eq : splitChild? row12112Orientation.signs box12112_31_gram984_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram984_left := by decide +kernel

private def box12112_31_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram984_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram984_right : Option (Grid 12) := box12112_31_gram984_rightRows.map Grid.ofRows
private theorem box12112_31_gram984_right_eq : splitChild? row12112Orientation.signs box12112_31_gram984_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram984_right := by decide +kernel

private def box12112_31_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram984_left.bind (run row12112Orientation.signs 32 0x71b2b14242b1b241b4214296b194b432b13242b1645143514251b98054bab563b263b063b872b372b172b43243214210b263b37280624391907140318673b263b3729362b8327632653271325132703243919271728572837183b26342535382b372b3629362813292717280))).map Grid.toRows)
private def box12112_31_gram985_run0 : Option (Grid 12) := box12112_31_gram985_run0Rows.map Grid.ofRows
private theorem box12112_31_gram985_run0_eq : (box12112_31_gram984_left.bind (run row12112Orientation.signs 32 0x71b2b14242b1b241b4214296b194b432b13242b1645143514251b98054bab563b263b063b872b372b172b43243214210b263b37280624391907140318673b263b3729362b8327632653271325132703243919271728572837183b26342535382b372b3629362813292717280)) = box12112_31_gram985_run0 := by decide +kernel

private def box12112_31_gram985_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram985_run0.bind (run row12112Orientation.signs 22 0x71b2b14242b1b241b4214296b194b432b13242b1645143514251b98054bab563b263b063b872b372b172b432))).map Grid.toRows)
private def box12112_31_gram985_run32 : Option (Grid 12) := box12112_31_gram985_run32Rows.map Grid.ofRows
private theorem box12112_31_gram985_run32_eq : (box12112_31_gram985_run0.bind (run row12112Orientation.signs 22 0x71b2b14242b1b241b4214296b194b432b13242b1645143514251b98054bab563b263b063b872b372b172b432)) = box12112_31_gram985_run32 := by decide +kernel

private theorem box12112_31_gram985_run : box12112_31_gram984_left.bind (run row12112Orientation.signs 54 0x71b2b14242b1b241b4214296b194b432b13242b1645143514251b98054bab563b263b063b872b372b172b43243214210b263b37280624391907140318673b263b3729362b8327632653271325132703243919271728572837183b26342535382b372b3629362813292717280) = box12112_31_gram985_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x71b2b14242b1b241b4214296b194b432b13242b1645143514251b98054bab563b263b063b872b372b172b43243214210b263b37280624391907140318673b263b3729362b8327632653271325132703243919271728572837183b26342535382b372b3629362813292717280 box12112_31_gram985_run0_eq (box12112_31_gram985_run32_eq)

def box12112_31_gram985 : Tree 12 := .close 54 0x71b2b14242b1b241b4214296b194b432b13242b1645143514251b98054bab563b263b063b872b372b172b43243214210b263b37280624391907140318673b263b3729362b8327632653271325132703243919271728572837183b26342535382b372b3629362813292717280
private theorem box12112_31_gram985_checked : box12112_31_gram985.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram984_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram985_run (by decide +kernel)

private def box12112_31_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram984_right.bind (run row12112Orientation.signs 7 0x4031b263b3724391936292717285))).map Grid.toRows)
private def box12112_31_gram986_run0 : Option (Grid 12) := box12112_31_gram986_run0Rows.map Grid.ofRows
private theorem box12112_31_gram986_run0_eq : (box12112_31_gram984_right.bind (run row12112Orientation.signs 7 0x4031b263b3724391936292717285)) = box12112_31_gram986_run0 := by decide +kernel

private theorem box12112_31_gram986_run : box12112_31_gram984_right.bind (run row12112Orientation.signs 7 0x4031b263b3724391936292717285) = box12112_31_gram986_run0 :=
  box12112_31_gram986_run0_eq

private def box12112_31_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram986_run0 0 0 2 3 (71764633346408) false).map Grid.toRows)
private def box12112_31_gram986_left : Option (Grid 12) := box12112_31_gram986_leftRows.map Grid.ofRows
private theorem box12112_31_gram986_left_eq : splitChild? row12112Orientation.signs box12112_31_gram986_run0 0 0 2 3 (71764633346408) false = box12112_31_gram986_left := by decide +kernel

private def box12112_31_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram986_run0 0 0 2 3 (71764633346408) true).map Grid.toRows)
private def box12112_31_gram986_right : Option (Grid 12) := box12112_31_gram986_rightRows.map Grid.ofRows
private theorem box12112_31_gram986_right_eq : splitChild? row12112Orientation.signs box12112_31_gram986_run0 0 0 2 3 (71764633346408) true = box12112_31_gram986_right := by decide +kernel

private def box12112_31_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram986_left.bind (run row12112Orientation.signs 26 0xb241b4214296b432b1326451425154bab563b263b372b362b43243914210b2637263b372b3629362916265326132513292712130))).map Grid.toRows)
private def box12112_31_gram987_run0 : Option (Grid 12) := box12112_31_gram987_run0Rows.map Grid.ofRows
private theorem box12112_31_gram987_run0_eq : (box12112_31_gram986_left.bind (run row12112Orientation.signs 26 0xb241b4214296b432b1326451425154bab563b263b372b362b43243914210b2637263b372b3629362916265326132513292712130)) = box12112_31_gram987_run0 := by decide +kernel

private theorem box12112_31_gram987_run : box12112_31_gram986_left.bind (run row12112Orientation.signs 26 0xb241b4214296b432b1326451425154bab563b263b372b362b43243914210b2637263b372b3629362916265326132513292712130) = box12112_31_gram987_run0 :=
  box12112_31_gram987_run0_eq

def box12112_31_gram987 : Tree 12 := .close 26 0xb241b4214296b432b1326451425154bab563b263b372b362b43243914210b2637263b372b3629362916265326132513292712130
private theorem box12112_31_gram987_checked : box12112_31_gram987.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram986_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram987_run (by decide +kernel)

private def box12112_31_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram986_right.bind (run row12112Orientation.signs 16 0xb241b42142966451425154bab432b13243214210b56342536532613251322130))).map Grid.toRows)
private def box12112_31_gram988_run0 : Option (Grid 12) := box12112_31_gram988_run0Rows.map Grid.ofRows
private theorem box12112_31_gram988_run0_eq : (box12112_31_gram986_right.bind (run row12112Orientation.signs 16 0xb241b42142966451425154bab432b13243214210b56342536532613251322130)) = box12112_31_gram988_run0 := by decide +kernel

private theorem box12112_31_gram988_run : box12112_31_gram986_right.bind (run row12112Orientation.signs 16 0xb241b42142966451425154bab432b13243214210b56342536532613251322130) = box12112_31_gram988_run0 :=
  box12112_31_gram988_run0_eq

def box12112_31_gram988 : Tree 12 := .close 16 0xb241b42142966451425154bab432b13243214210b56342536532613251322130
private theorem box12112_31_gram988_checked : box12112_31_gram988.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram986_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram988_run (by decide +kernel)

def box12112_31_gram986 : Tree 12 := .split 7 0x4031b263b3724391936292717285 2 3 (71764633346408) box12112_31_gram987 box12112_31_gram988
private theorem box12112_31_gram986_checked : box12112_31_gram986.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram984_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram986_run box12112_31_gram986_left_eq box12112_31_gram986_right_eq box12112_31_gram987_checked box12112_31_gram988_checked

def box12112_31_gram984 : Tree 12 := .split 16 0xb263b372b362b263b372b26372637063b3727683b2639162b062906261326032 2 8 (-131267027983806) box12112_31_gram985 box12112_31_gram986
private theorem box12112_31_gram984_checked : box12112_31_gram984.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram976_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram984_run box12112_31_gram984_left_eq box12112_31_gram984_right_eq box12112_31_gram985_checked box12112_31_gram986_checked

def box12112_31_gram976 : Tree 12 := .split 13 0x7521728592717521b160728572837563b0634253513260322130 3 6 (80818572367608) box12112_31_gram977 box12112_31_gram984
private theorem box12112_31_gram976_checked : box12112_31_gram976.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram962_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram976_run box12112_31_gram976_left_eq box12112_31_gram976_right_eq box12112_31_gram977_checked box12112_31_gram984_checked

def box12112_31_gram962 : Tree 12 := .split 0 0x0 2 3 (65859129172348) box12112_31_gram963 box12112_31_gram976
private theorem box12112_31_gram962_checked : box12112_31_gram962.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram950_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram962_run box12112_31_gram962_left_eq box12112_31_gram962_right_eq box12112_31_gram963_checked box12112_31_gram976_checked

def box12112_31_gram950 : Tree 12 := .split 4 0x7683516265326132 2 8 (-142471575078896) box12112_31_gram951 box12112_31_gram962
theorem box12112_31_gram950_checked : box12112_31_gram950.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram949_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram950_run box12112_31_gram950_left_eq box12112_31_gram950_right_eq box12112_31_gram951_checked box12112_31_gram962_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
