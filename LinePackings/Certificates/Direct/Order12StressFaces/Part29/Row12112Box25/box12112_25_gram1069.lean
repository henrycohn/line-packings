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
private theorem box12112_25_gram1069_run : box12112_25_gram1068_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram1068_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram1068_left

private def box12112_25_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1068_left 0 0 2 3 (77778685121952) false).map Grid.toRows)
private def box12112_25_gram1069_left : Option (Grid 12) := box12112_25_gram1069_leftRows.map Grid.ofRows
private theorem box12112_25_gram1069_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1068_left 0 0 2 3 (77778685121952) false = box12112_25_gram1069_left := by decide +kernel

private def box12112_25_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1068_left 0 0 2 3 (77778685121952) true).map Grid.toRows)
private def box12112_25_gram1069_right : Option (Grid 12) := box12112_25_gram1069_rightRows.map Grid.ofRows
private theorem box12112_25_gram1069_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1068_left 0 0 2 3 (77778685121952) true = box12112_25_gram1069_right := by decide +kernel

private theorem box12112_25_gram1070_run : box12112_25_gram1069_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram1069_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram1069_left

private def box12112_25_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1069_left 0 0 3 6 (161364014870394) false).map Grid.toRows)
private def box12112_25_gram1070_left : Option (Grid 12) := box12112_25_gram1070_leftRows.map Grid.ofRows
private theorem box12112_25_gram1070_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1069_left 0 0 3 6 (161364014870394) false = box12112_25_gram1070_left := by decide +kernel

private def box12112_25_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1069_left 0 0 3 6 (161364014870394) true).map Grid.toRows)
private def box12112_25_gram1070_right : Option (Grid 12) := box12112_25_gram1070_rightRows.map Grid.ofRows
private theorem box12112_25_gram1070_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1069_left 0 0 3 6 (161364014870394) true = box12112_25_gram1070_right := by decide +kernel

private def box12112_25_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1070_left.bind (run row12112Orientation.signs 27 0xb263b38732b6b873b387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263))).map Grid.toRows)
private def box12112_25_gram1071_run0 : Option (Grid 12) := box12112_25_gram1071_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1071_run0_eq : (box12112_25_gram1070_left.bind (run row12112Orientation.signs 27 0xb263b38732b6b873b387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263)) = box12112_25_gram1071_run0 := by decide +kernel

private theorem box12112_25_gram1071_run : box12112_25_gram1070_left.bind (run row12112Orientation.signs 27 0xb263b38732b6b873b387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263) = box12112_25_gram1071_run0 :=
  box12112_25_gram1071_run0_eq

private def box12112_25_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1071_run0 0 0 2 8 (-163226658534250) false).map Grid.toRows)
private def box12112_25_gram1071_left : Option (Grid 12) := box12112_25_gram1071_leftRows.map Grid.ofRows
private theorem box12112_25_gram1071_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1071_run0 0 0 2 8 (-163226658534250) false = box12112_25_gram1071_left := by decide +kernel

private def box12112_25_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1071_run0 0 0 2 8 (-163226658534250) true).map Grid.toRows)
private def box12112_25_gram1071_right : Option (Grid 12) := box12112_25_gram1071_rightRows.map Grid.ofRows
private theorem box12112_25_gram1071_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1071_run0 0 0 2 8 (-163226658534250) true = box12112_25_gram1071_right := by decide +kernel

private def box12112_25_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1071_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280))).map Grid.toRows)
private def box12112_25_gram1072_run0 : Option (Grid 12) := box12112_25_gram1072_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1072_run0_eq : (box12112_25_gram1071_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280)) = box12112_25_gram1072_run0 := by decide +kernel

private theorem box12112_25_gram1072_run : box12112_25_gram1071_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280) = box12112_25_gram1072_run0 :=
  box12112_25_gram1072_run0_eq

def box12112_25_gram1072 : Tree 12 := .close 6 0x803232b6b387b873b3623280
private theorem box12112_25_gram1072_checked : box12112_25_gram1072.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1071_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1072_run (by decide +kernel)

private def box12112_25_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1071_right.bind (run row12112Orientation.signs 12 0xb38732b6b873b263b362b38732b6b873b387b8736582b362))).map Grid.toRows)
private def box12112_25_gram1073_run0 : Option (Grid 12) := box12112_25_gram1073_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1073_run0_eq : (box12112_25_gram1071_right.bind (run row12112Orientation.signs 12 0xb38732b6b873b263b362b38732b6b873b387b8736582b362)) = box12112_25_gram1073_run0 := by decide +kernel

private theorem box12112_25_gram1073_run : box12112_25_gram1071_right.bind (run row12112Orientation.signs 12 0xb38732b6b873b263b362b38732b6b873b387b8736582b362) = box12112_25_gram1073_run0 :=
  box12112_25_gram1073_run0_eq

private def box12112_25_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1073_run0 0 0 3 6 (137750747341271) false).map Grid.toRows)
private def box12112_25_gram1073_left : Option (Grid 12) := box12112_25_gram1073_leftRows.map Grid.ofRows
private theorem box12112_25_gram1073_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1073_run0 0 0 3 6 (137750747341271) false = box12112_25_gram1073_left := by decide +kernel

private def box12112_25_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1073_run0 0 0 3 6 (137750747341271) true).map Grid.toRows)
private def box12112_25_gram1073_right : Option (Grid 12) := box12112_25_gram1073_rightRows.map Grid.ofRows
private theorem box12112_25_gram1073_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1073_run0 0 0 3 6 (137750747341271) true = box12112_25_gram1073_right := by decide +kernel

private def box12112_25_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1073_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b36276326532613221305120b38732b67285b8737563b26372635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b67683b873b263b3626130))).map Grid.toRows)
private def box12112_25_gram1074_run0 : Option (Grid 12) := box12112_25_gram1074_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1074_run0_eq : (box12112_25_gram1073_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b36276326532613221305120b38732b67285b8737563b26372635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b67683b873b263b3626130)) = box12112_25_gram1074_run0 := by decide +kernel

private def box12112_25_gram1074_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1074_run0.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b36276326532613221305120b387))).map Grid.toRows)
private def box12112_25_gram1074_run32 : Option (Grid 12) := box12112_25_gram1074_run32Rows.map Grid.ofRows
private theorem box12112_25_gram1074_run32_eq : (box12112_25_gram1074_run0.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b36276326532613221305120b387)) = box12112_25_gram1074_run32 := by decide +kernel

private def box12112_25_gram1074_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1074_run32.bind (run row12112Orientation.signs 4 0xb38732b6b873b263))).map Grid.toRows)
private def box12112_25_gram1074_run64 : Option (Grid 12) := box12112_25_gram1074_run64Rows.map Grid.ofRows
private theorem box12112_25_gram1074_run64_eq : (box12112_25_gram1074_run32.bind (run row12112Orientation.signs 4 0xb38732b6b873b263)) = box12112_25_gram1074_run64 := by decide +kernel

private theorem box12112_25_gram1074_run : box12112_25_gram1073_left.bind (run row12112Orientation.signs 68 0xb38732b6b873b263b362b38732b6b873b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b36276326532613221305120b38732b67285b8737563b26372635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b67683b873b263b3626130) = box12112_25_gram1074_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0xb38732b6b873b263b362b38732b6b873b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b36276326532613221305120b38732b67285b8737563b26372635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b67683b873b263b3626130 box12112_25_gram1074_run0_eq (run_from_eq row12112Orientation.signs 32 4 0xb38732b6b873b263b362b38732b6b873b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b36276326532613221305120b387 box12112_25_gram1074_run32_eq (box12112_25_gram1074_run64_eq))

private def box12112_25_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1074_run64 0 0 2 8 (-140544712837055) false).map Grid.toRows)
private def box12112_25_gram1074_left : Option (Grid 12) := box12112_25_gram1074_leftRows.map Grid.ofRows
private theorem box12112_25_gram1074_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1074_run64 0 0 2 8 (-140544712837055) false = box12112_25_gram1074_left := by decide +kernel

private def box12112_25_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1074_run64 0 0 2 8 (-140544712837055) true).map Grid.toRows)
private def box12112_25_gram1074_right : Option (Grid 12) := box12112_25_gram1074_rightRows.map Grid.ofRows
private theorem box12112_25_gram1074_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1074_run64 0 0 2 8 (-140544712837055) true = box12112_25_gram1074_right := by decide +kernel

private def box12112_25_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1074_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_25_gram1075_run0 : Option (Grid 12) := box12112_25_gram1075_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1075_run0_eq : (box12112_25_gram1074_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_25_gram1075_run0 := by decide +kernel

private theorem box12112_25_gram1075_run : box12112_25_gram1074_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_25_gram1075_run0 :=
  box12112_25_gram1075_run0_eq

private def box12112_25_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1075_run0 0 0 2 3 (65770215662130) false).map Grid.toRows)
private def box12112_25_gram1075_left : Option (Grid 12) := box12112_25_gram1075_leftRows.map Grid.ofRows
private theorem box12112_25_gram1075_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1075_run0 0 0 2 3 (65770215662130) false = box12112_25_gram1075_left := by decide +kernel

private def box12112_25_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1075_run0 0 0 2 3 (65770215662130) true).map Grid.toRows)
private def box12112_25_gram1075_right : Option (Grid 12) := box12112_25_gram1075_rightRows.map Grid.ofRows
private theorem box12112_25_gram1075_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1075_run0 0 0 2 3 (65770215662130) true = box12112_25_gram1075_right := by decide +kernel

private def box12112_25_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1075_left.bind (run row12112Orientation.signs 3 0x32b6b273b362))).map Grid.toRows)
private def box12112_25_gram1076_run0 : Option (Grid 12) := box12112_25_gram1076_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1076_run0_eq : (box12112_25_gram1075_left.bind (run row12112Orientation.signs 3 0x32b6b273b362)) = box12112_25_gram1076_run0 := by decide +kernel

private theorem box12112_25_gram1076_run : box12112_25_gram1075_left.bind (run row12112Orientation.signs 3 0x32b6b273b362) = box12112_25_gram1076_run0 :=
  box12112_25_gram1076_run0_eq

def box12112_25_gram1076 : Tree 12 := .close 3 0x32b6b273b362
private theorem box12112_25_gram1076_checked : box12112_25_gram1076.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1075_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1076_run (by decide +kernel)

private def box12112_25_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1075_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram1077_run0 : Option (Grid 12) := box12112_25_gram1077_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1077_run0_eq : (box12112_25_gram1075_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram1077_run0 := by decide +kernel

private theorem box12112_25_gram1077_run : box12112_25_gram1075_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram1077_run0 :=
  box12112_25_gram1077_run0_eq

def box12112_25_gram1077 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram1077_checked : box12112_25_gram1077.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1075_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1077_run (by decide +kernel)

def box12112_25_gram1075 : Tree 12 := .split 1 0x7285 2 3 (65770215662130) box12112_25_gram1076 box12112_25_gram1077
private theorem box12112_25_gram1075_checked : box12112_25_gram1075.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1074_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1075_run box12112_25_gram1075_left_eq box12112_25_gram1075_right_eq box12112_25_gram1076_checked box12112_25_gram1077_checked

private def box12112_25_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1074_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b1729162a352a152b432b13271326132513243212130a3b853b8a2b8429793b632b6a8b542a574659273b263b9827582b372b3627632b5324391a2b8a3b793b632b6a8b572b37493b5839583b873b263b982b37293729172b362b53271329271213093b632b6728572b3b263b362))).map Grid.toRows)
private def box12112_25_gram1078_run0 : Option (Grid 12) := box12112_25_gram1078_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1078_run0_eq : (box12112_25_gram1074_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b1729162a352a152b432b13271326132513243212130a3b853b8a2b8429793b632b6a8b542a574659273b263b9827582b372b3627632b5324391a2b8a3b793b632b6a8b572b37493b5839583b873b263b982b37293729172b362b53271329271213093b632b6728572b3b263b362)) = box12112_25_gram1078_run0 := by decide +kernel

private def box12112_25_gram1078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1078_run0.bind (run row12112Orientation.signs 26 0xb1a4a194a953b1729162a352a152b432b13271326132513243212130a3b853b8a2b8429793b632b6a8b542a574659273b263b982))).map Grid.toRows)
private def box12112_25_gram1078_run32 : Option (Grid 12) := box12112_25_gram1078_run32Rows.map Grid.ofRows
private theorem box12112_25_gram1078_run32_eq : (box12112_25_gram1078_run0.bind (run row12112Orientation.signs 26 0xb1a4a194a953b1729162a352a152b432b13271326132513243212130a3b853b8a2b8429793b632b6a8b542a574659273b263b982)) = box12112_25_gram1078_run32 := by decide +kernel

private theorem box12112_25_gram1078_run : box12112_25_gram1074_right.bind (run row12112Orientation.signs 58 0xb1a4a194a953b1729162a352a152b432b13271326132513243212130a3b853b8a2b8429793b632b6a8b542a574659273b263b9827582b372b3627632b5324391a2b8a3b793b632b6a8b572b37493b5839583b873b263b982b37293729172b362b53271329271213093b632b6728572b3b263b362) = box12112_25_gram1078_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb1a4a194a953b1729162a352a152b432b13271326132513243212130a3b853b8a2b8429793b632b6a8b542a574659273b263b9827582b372b3627632b5324391a2b8a3b793b632b6a8b572b37493b5839583b873b263b982b37293729172b362b53271329271213093b632b6728572b3b263b362 box12112_25_gram1078_run0_eq (box12112_25_gram1078_run32_eq)

def box12112_25_gram1078 : Tree 12 := .close 58 0xb1a4a194a953b1729162a352a152b432b13271326132513243212130a3b853b8a2b8429793b632b6a8b542a574659273b263b9827582b372b3627632b5324391a2b8a3b793b632b6a8b572b37493b5839583b873b263b982b37293729172b362b53271329271213093b632b6728572b3b263b362
private theorem box12112_25_gram1078_checked : box12112_25_gram1078.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1074_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1078_run (by decide +kernel)

def box12112_25_gram1074 : Tree 12 := .split 68 0xb38732b6b873b263b362b38732b6b873b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b36276326532613221305120b38732b67285b8737563b26372635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b67683b873b263b3626130 2 8 (-140544712837055) box12112_25_gram1075 box12112_25_gram1078
private theorem box12112_25_gram1074_checked : box12112_25_gram1074.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1073_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1074_run box12112_25_gram1074_left_eq box12112_25_gram1074_right_eq box12112_25_gram1075_checked box12112_25_gram1078_checked

private def box12112_25_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1073_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_25_gram1079_run0 : Option (Grid 12) := box12112_25_gram1079_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1079_run0_eq : (box12112_25_gram1073_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_25_gram1079_run0 := by decide +kernel

private theorem box12112_25_gram1079_run : box12112_25_gram1073_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_25_gram1079_run0 :=
  box12112_25_gram1079_run0_eq

def box12112_25_gram1079 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_25_gram1079_checked : box12112_25_gram1079.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1073_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1079_run (by decide +kernel)

def box12112_25_gram1073 : Tree 12 := .split 12 0xb38732b6b873b263b362b38732b6b873b387b8736582b362 3 6 (137750747341271) box12112_25_gram1074 box12112_25_gram1079
private theorem box12112_25_gram1073_checked : box12112_25_gram1073.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1071_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1073_run box12112_25_gram1073_left_eq box12112_25_gram1073_right_eq box12112_25_gram1074_checked box12112_25_gram1079_checked

def box12112_25_gram1071 : Tree 12 := .split 27 0xb263b38732b6b873b387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263 2 8 (-163226658534250) box12112_25_gram1072 box12112_25_gram1073
private theorem box12112_25_gram1071_checked : box12112_25_gram1071.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1070_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1071_run box12112_25_gram1071_left_eq box12112_25_gram1071_right_eq box12112_25_gram1072_checked box12112_25_gram1073_checked

private def box12112_25_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1070_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_25_gram1080_run0 : Option (Grid 12) := box12112_25_gram1080_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1080_run0_eq : (box12112_25_gram1070_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_25_gram1080_run0 := by decide +kernel

private theorem box12112_25_gram1080_run : box12112_25_gram1070_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_25_gram1080_run0 :=
  box12112_25_gram1080_run0_eq

def box12112_25_gram1080 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_25_gram1080_checked : box12112_25_gram1080.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1070_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1080_run (by decide +kernel)

def box12112_25_gram1070 : Tree 12 := .split 0 0x0 3 6 (161364014870394) box12112_25_gram1071 box12112_25_gram1080
private theorem box12112_25_gram1070_checked : box12112_25_gram1070.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1069_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1070_run box12112_25_gram1070_left_eq box12112_25_gram1070_right_eq box12112_25_gram1071_checked box12112_25_gram1080_checked

private def box12112_25_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1069_right.bind (run row12112Orientation.signs 13 0x3210728365828632213061203210213032104253823172302130))).map Grid.toRows)
private def box12112_25_gram1081_run0 : Option (Grid 12) := box12112_25_gram1081_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1081_run0_eq : (box12112_25_gram1069_right.bind (run row12112Orientation.signs 13 0x3210728365828632213061203210213032104253823172302130)) = box12112_25_gram1081_run0 := by decide +kernel

private theorem box12112_25_gram1081_run : box12112_25_gram1069_right.bind (run row12112Orientation.signs 13 0x3210728365828632213061203210213032104253823172302130) = box12112_25_gram1081_run0 :=
  box12112_25_gram1081_run0_eq

private def box12112_25_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1081_run0 0 0 3 6 (161364014870394) false).map Grid.toRows)
private def box12112_25_gram1081_left : Option (Grid 12) := box12112_25_gram1081_leftRows.map Grid.ofRows
private theorem box12112_25_gram1081_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1081_run0 0 0 3 6 (161364014870394) false = box12112_25_gram1081_left := by decide +kernel

private def box12112_25_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1081_run0 0 0 3 6 (161364014870394) true).map Grid.toRows)
private def box12112_25_gram1081_right : Option (Grid 12) := box12112_25_gram1081_rightRows.map Grid.ofRows
private theorem box12112_25_gram1081_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1081_run0 0 0 3 6 (161364014870394) true = box12112_25_gram1081_right := by decide +kernel

private def box12112_25_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1081_left.bind (run row12112Orientation.signs 23 0xb387b873b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263))).map Grid.toRows)
private def box12112_25_gram1082_run0 : Option (Grid 12) := box12112_25_gram1082_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1082_run0_eq : (box12112_25_gram1081_left.bind (run row12112Orientation.signs 23 0xb387b873b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263)) = box12112_25_gram1082_run0 := by decide +kernel

private theorem box12112_25_gram1082_run : box12112_25_gram1081_left.bind (run row12112Orientation.signs 23 0xb387b873b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263) = box12112_25_gram1082_run0 :=
  box12112_25_gram1082_run0_eq

private def box12112_25_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1082_run0 0 0 3 6 (137750747341271) false).map Grid.toRows)
private def box12112_25_gram1082_left : Option (Grid 12) := box12112_25_gram1082_leftRows.map Grid.ofRows
private theorem box12112_25_gram1082_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1082_run0 0 0 3 6 (137750747341271) false = box12112_25_gram1082_left := by decide +kernel

private def box12112_25_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1082_run0 0 0 3 6 (137750747341271) true).map Grid.toRows)
private def box12112_25_gram1082_right : Option (Grid 12) := box12112_25_gram1082_rightRows.map Grid.ofRows
private theorem box12112_25_gram1082_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1082_run0 0 0 3 6 (137750747341271) true = box12112_25_gram1082_right := by decide +kernel

private def box12112_25_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1082_left.bind (run row12112Orientation.signs 6 0xb1207683b063516261326032))).map Grid.toRows)
private def box12112_25_gram1083_run0 : Option (Grid 12) := box12112_25_gram1083_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1083_run0_eq : (box12112_25_gram1082_left.bind (run row12112Orientation.signs 6 0xb1207683b063516261326032)) = box12112_25_gram1083_run0 := by decide +kernel

private theorem box12112_25_gram1083_run : box12112_25_gram1082_left.bind (run row12112Orientation.signs 6 0xb1207683b063516261326032) = box12112_25_gram1083_run0 :=
  box12112_25_gram1083_run0_eq

private def box12112_25_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1083_run0 0 0 2 8 (-134338315037572) false).map Grid.toRows)
private def box12112_25_gram1083_left : Option (Grid 12) := box12112_25_gram1083_leftRows.map Grid.ofRows
private theorem box12112_25_gram1083_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1083_run0 0 0 2 8 (-134338315037572) false = box12112_25_gram1083_left := by decide +kernel

private def box12112_25_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1083_run0 0 0 2 8 (-134338315037572) true).map Grid.toRows)
private def box12112_25_gram1083_right : Option (Grid 12) := box12112_25_gram1083_rightRows.map Grid.ofRows
private theorem box12112_25_gram1083_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1083_run0 0 0 2 8 (-134338315037572) true = box12112_25_gram1083_right := by decide +kernel

private def box12112_25_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1083_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram1084_run0 : Option (Grid 12) := box12112_25_gram1084_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1084_run0_eq : (box12112_25_gram1083_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram1084_run0 := by decide +kernel

private theorem box12112_25_gram1084_run : box12112_25_gram1083_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram1084_run0 :=
  box12112_25_gram1084_run0_eq

def box12112_25_gram1084 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram1084_checked : box12112_25_gram1084.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1083_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1084_run (by decide +kernel)

private def box12112_25_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1083_right.bind (run row12112Orientation.signs 14 0xb3875186b8738673b362763272857563b263658286737621b3628132))).map Grid.toRows)
private def box12112_25_gram1085_run0 : Option (Grid 12) := box12112_25_gram1085_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1085_run0_eq : (box12112_25_gram1083_right.bind (run row12112Orientation.signs 14 0xb3875186b8738673b362763272857563b263658286737621b3628132)) = box12112_25_gram1085_run0 := by decide +kernel

private theorem box12112_25_gram1085_run : box12112_25_gram1083_right.bind (run row12112Orientation.signs 14 0xb3875186b8738673b362763272857563b263658286737621b3628132) = box12112_25_gram1085_run0 :=
  box12112_25_gram1085_run0_eq

private def box12112_25_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1085_run0 0 0 2 3 (92788420506728) false).map Grid.toRows)
private def box12112_25_gram1085_left : Option (Grid 12) := box12112_25_gram1085_leftRows.map Grid.ofRows
private theorem box12112_25_gram1085_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1085_run0 0 0 2 3 (92788420506728) false = box12112_25_gram1085_left := by decide +kernel

private def box12112_25_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1085_run0 0 0 2 3 (92788420506728) true).map Grid.toRows)
private def box12112_25_gram1085_right : Option (Grid 12) := box12112_25_gram1085_rightRows.map Grid.ofRows
private theorem box12112_25_gram1085_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1085_run0 0 0 2 3 (92788420506728) true = box12112_25_gram1085_right := by decide +kernel

private def box12112_25_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1085_left.bind (run row12112Orientation.signs 32 0xb194917474b2b982b17242b19271b241b4217421429672b37483b873b2638453b372b172b362b1326451423054bab263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b36240314321b263b372b3624391652142107285728371837563b263b36293629162653281326132513292712130))).map Grid.toRows)
private def box12112_25_gram1086_run0 : Option (Grid 12) := box12112_25_gram1086_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1086_run0_eq : (box12112_25_gram1085_left.bind (run row12112Orientation.signs 32 0xb194917474b2b982b17242b19271b241b4217421429672b37483b873b2638453b372b172b362b1326451423054bab263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b36240314321b263b372b3624391652142107285728371837563b263b36293629162653281326132513292712130)) = box12112_25_gram1086_run0 := by decide +kernel

private def box12112_25_gram1086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1086_run0.bind (run row12112Orientation.signs 31 0xb194917474b2b982b17242b19271b241b4217421429672b37483b873b2638453b372b172b362b1326451423054bab263b582b372b362b432403143214230))).map Grid.toRows)
private def box12112_25_gram1086_run32 : Option (Grid 12) := box12112_25_gram1086_run32Rows.map Grid.ofRows
private theorem box12112_25_gram1086_run32_eq : (box12112_25_gram1086_run0.bind (run row12112Orientation.signs 31 0xb194917474b2b982b17242b19271b241b4217421429672b37483b873b2638453b372b172b362b1326451423054bab263b582b372b362b432403143214230)) = box12112_25_gram1086_run32 := by decide +kernel

private theorem box12112_25_gram1086_run : box12112_25_gram1085_left.bind (run row12112Orientation.signs 63 0xb194917474b2b982b17242b19271b241b4217421429672b37483b873b2638453b372b172b362b1326451423054bab263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b36240314321b263b372b3624391652142107285728371837563b263b36293629162653281326132513292712130) = box12112_25_gram1086_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0xb194917474b2b982b17242b19271b241b4217421429672b37483b873b2638453b372b172b362b1326451423054bab263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b36240314321b263b372b3624391652142107285728371837563b263b36293629162653281326132513292712130 box12112_25_gram1086_run0_eq (box12112_25_gram1086_run32_eq)

def box12112_25_gram1086 : Tree 12 := .close 63 0xb194917474b2b982b17242b19271b241b4217421429672b37483b873b2638453b372b172b362b1326451423054bab263b582b372b362b432403143214230b873b263b372b362403143214210b263b372b36240314321b263b372b3624391652142107285728371837563b263b36293629162653281326132513292712130
private theorem box12112_25_gram1086_checked : box12112_25_gram1086.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1085_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1086_run (by decide +kernel)

private def box12112_25_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1085_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram1087_run0 : Option (Grid 12) := box12112_25_gram1087_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1087_run0_eq : (box12112_25_gram1085_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram1087_run0 := by decide +kernel

private theorem box12112_25_gram1087_run : box12112_25_gram1085_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram1087_run0 :=
  box12112_25_gram1087_run0_eq

def box12112_25_gram1087 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram1087_checked : box12112_25_gram1087.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1085_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1087_run (by decide +kernel)

def box12112_25_gram1085 : Tree 12 := .split 14 0xb3875186b8738673b362763272857563b263658286737621b3628132 2 3 (92788420506728) box12112_25_gram1086 box12112_25_gram1087
private theorem box12112_25_gram1085_checked : box12112_25_gram1085.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1083_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1085_run box12112_25_gram1085_left_eq box12112_25_gram1085_right_eq box12112_25_gram1086_checked box12112_25_gram1087_checked

def box12112_25_gram1083 : Tree 12 := .split 6 0xb1207683b063516261326032 2 8 (-134338315037572) box12112_25_gram1084 box12112_25_gram1085
private theorem box12112_25_gram1083_checked : box12112_25_gram1083.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1082_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1083_run box12112_25_gram1083_left_eq box12112_25_gram1083_right_eq box12112_25_gram1084_checked box12112_25_gram1085_checked

private def box12112_25_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1082_right.bind (run row12112Orientation.signs 18 0x803232b6b387b873b362b387b286b873867382317621b387b386b87386738163b3626132))).map Grid.toRows)
private def box12112_25_gram1088_run0 : Option (Grid 12) := box12112_25_gram1088_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1088_run0_eq : (box12112_25_gram1082_right.bind (run row12112Orientation.signs 18 0x803232b6b387b873b362b387b286b873867382317621b387b386b87386738163b3626132)) = box12112_25_gram1088_run0 := by decide +kernel

private theorem box12112_25_gram1088_run : box12112_25_gram1082_right.bind (run row12112Orientation.signs 18 0x803232b6b387b873b362b387b286b873867382317621b387b386b87386738163b3626132) = box12112_25_gram1088_run0 :=
  box12112_25_gram1088_run0_eq

def box12112_25_gram1088 : Tree 12 := .close 18 0x803232b6b387b873b362b387b286b873867382317621b387b386b87386738163b3626132
private theorem box12112_25_gram1088_checked : box12112_25_gram1088.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1082_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1088_run (by decide +kernel)

def box12112_25_gram1082 : Tree 12 := .split 23 0xb387b873b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263 3 6 (137750747341271) box12112_25_gram1083 box12112_25_gram1088
private theorem box12112_25_gram1082_checked : box12112_25_gram1082.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1081_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1082_run box12112_25_gram1082_left_eq box12112_25_gram1082_right_eq box12112_25_gram1083_checked box12112_25_gram1088_checked

private def box12112_25_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1081_right.bind (run row12112Orientation.signs 1 0x6283))).map Grid.toRows)
private def box12112_25_gram1089_run0 : Option (Grid 12) := box12112_25_gram1089_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1089_run0_eq : (box12112_25_gram1081_right.bind (run row12112Orientation.signs 1 0x6283)) = box12112_25_gram1089_run0 := by decide +kernel

private theorem box12112_25_gram1089_run : box12112_25_gram1081_right.bind (run row12112Orientation.signs 1 0x6283) = box12112_25_gram1089_run0 :=
  box12112_25_gram1089_run0_eq

def box12112_25_gram1089 : Tree 12 := .close 1 0x6283
private theorem box12112_25_gram1089_checked : box12112_25_gram1089.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1081_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1089_run (by decide +kernel)

def box12112_25_gram1081 : Tree 12 := .split 13 0x3210728365828632213061203210213032104253823172302130 3 6 (161364014870394) box12112_25_gram1082 box12112_25_gram1089
private theorem box12112_25_gram1081_checked : box12112_25_gram1081.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1069_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1081_run box12112_25_gram1081_left_eq box12112_25_gram1081_right_eq box12112_25_gram1082_checked box12112_25_gram1089_checked

def box12112_25_gram1069 : Tree 12 := .split 0 0x0 2 3 (77778685121952) box12112_25_gram1070 box12112_25_gram1081
theorem box12112_25_gram1069_checked : box12112_25_gram1069.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1068_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1069_run box12112_25_gram1069_left_eq box12112_25_gram1069_right_eq box12112_25_gram1070_checked box12112_25_gram1081_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
