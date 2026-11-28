module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box06.Bounds

/-! # Gram checks for row 21110 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21110_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram18_right.bind (run row21110Orientation.signs 18 0x843021305410321084638671762180215021213071203210803282718231213071203210))).map Grid.toRows)
private def box21110_6_gram36_run0 : Option (Grid 12) := box21110_6_gram36_run0Rows.map Grid.ofRows
private theorem box21110_6_gram36_run0_eq : (box21110_6_gram18_right.bind (run row21110Orientation.signs 18 0x843021305410321084638671762180215021213071203210803282718231213071203210)) = box21110_6_gram36_run0 := by decide +kernel

private theorem box21110_6_gram36_run : box21110_6_gram18_right.bind (run row21110Orientation.signs 18 0x843021305410321084638671762180215021213071203210803282718231213071203210) = box21110_6_gram36_run0 :=
  box21110_6_gram36_run0_eq

private def box21110_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram36_run0 0 0 0 7 (186437713389444) false).map Grid.toRows)
private def box21110_6_gram36_left : Option (Grid 12) := box21110_6_gram36_leftRows.map Grid.ofRows
private theorem box21110_6_gram36_left_eq : splitChild? row21110Orientation.signs box21110_6_gram36_run0 0 0 0 7 (186437713389444) false = box21110_6_gram36_left := by decide +kernel

private def box21110_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram36_run0 0 0 0 7 (186437713389444) true).map Grid.toRows)
private def box21110_6_gram36_right : Option (Grid 12) := box21110_6_gram36_rightRows.map Grid.ofRows
private theorem box21110_6_gram36_right_eq : splitChild? row21110Orientation.signs box21110_6_gram36_run0 0 0 0 7 (186437713389444) true = box21110_6_gram36_right := by decide +kernel

private def box21110_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram36_left.bind (run row21110Orientation.signs 10 0x9041913292739253654395737532732173207120))).map Grid.toRows)
private def box21110_6_gram37_run0 : Option (Grid 12) := box21110_6_gram37_run0Rows.map Grid.ofRows
private theorem box21110_6_gram37_run0_eq : (box21110_6_gram36_left.bind (run row21110Orientation.signs 10 0x9041913292739253654395737532732173207120)) = box21110_6_gram37_run0 := by decide +kernel

private theorem box21110_6_gram37_run : box21110_6_gram36_left.bind (run row21110Orientation.signs 10 0x9041913292739253654395737532732173207120) = box21110_6_gram37_run0 :=
  box21110_6_gram37_run0_eq

private def box21110_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram37_run0 0 0 1 2 (91402475622385) false).map Grid.toRows)
private def box21110_6_gram37_left : Option (Grid 12) := box21110_6_gram37_leftRows.map Grid.ofRows
private theorem box21110_6_gram37_left_eq : splitChild? row21110Orientation.signs box21110_6_gram37_run0 0 0 1 2 (91402475622385) false = box21110_6_gram37_left := by decide +kernel

private def box21110_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram37_run0 0 0 1 2 (91402475622385) true).map Grid.toRows)
private def box21110_6_gram37_right : Option (Grid 12) := box21110_6_gram37_rightRows.map Grid.ofRows
private theorem box21110_6_gram37_right_eq : splitChild? row21110Orientation.signs box21110_6_gram37_run0 0 0 1 2 (91402475622385) true = box21110_6_gram37_right := by decide +kernel

private def box21110_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram37_left.bind (run row21110Orientation.signs 28 0x907665439640634090766052a05176219640a154a05465439042a45163406140541092736052654242316521732153215021712042103210))).map Grid.toRows)
private def box21110_6_gram38_run0 : Option (Grid 12) := box21110_6_gram38_run0Rows.map Grid.ofRows
private theorem box21110_6_gram38_run0_eq : (box21110_6_gram37_left.bind (run row21110Orientation.signs 28 0x907665439640634090766052a05176219640a154a05465439042a45163406140541092736052654242316521732153215021712042103210)) = box21110_6_gram38_run0 := by decide +kernel

private theorem box21110_6_gram38_run : box21110_6_gram37_left.bind (run row21110Orientation.signs 28 0x907665439640634090766052a05176219640a154a05465439042a45163406140541092736052654242316521732153215021712042103210) = box21110_6_gram38_run0 :=
  box21110_6_gram38_run0_eq

private def box21110_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram38_run0 0 0 0 7 (176469602840645) false).map Grid.toRows)
private def box21110_6_gram38_left : Option (Grid 12) := box21110_6_gram38_leftRows.map Grid.ofRows
private theorem box21110_6_gram38_left_eq : splitChild? row21110Orientation.signs box21110_6_gram38_run0 0 0 0 7 (176469602840645) false = box21110_6_gram38_left := by decide +kernel

private def box21110_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram38_run0 0 0 0 7 (176469602840645) true).map Grid.toRows)
private def box21110_6_gram38_right : Option (Grid 12) := box21110_6_gram38_rightRows.map Grid.ofRows
private theorem box21110_6_gram38_right_eq : splitChild? row21110Orientation.signs box21110_6_gram38_run0 0 0 0 7 (176469602840645) true = box21110_6_gram38_right := by decide +kernel

private def box21110_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram38_left.bind (run row21110Orientation.signs 32 0xa8b6a854a690a490964086baa6b8a8b6907685a4a854a0548532843286718271a690a490964086409076a05484328132803282717621a4909640614090766052813282717621964061407120))).map Grid.toRows)
private def box21110_6_gram39_run0 : Option (Grid 12) := box21110_6_gram39_run0Rows.map Grid.ofRows
private theorem box21110_6_gram39_run0_eq : (box21110_6_gram38_left.bind (run row21110Orientation.signs 32 0xa8b6a854a690a490964086baa6b8a8b6907685a4a854a0548532843286718271a690a490964086409076a05484328132803282717621a4909640614090766052813282717621964061407120)) = box21110_6_gram39_run0 := by decide +kernel

private def box21110_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram39_run0.bind (run row21110Orientation.signs 6 0xa8b6a854a690a490964086ba))).map Grid.toRows)
private def box21110_6_gram39_run32 : Option (Grid 12) := box21110_6_gram39_run32Rows.map Grid.ofRows
private theorem box21110_6_gram39_run32_eq : (box21110_6_gram39_run0.bind (run row21110Orientation.signs 6 0xa8b6a854a690a490964086ba)) = box21110_6_gram39_run32 := by decide +kernel

private theorem box21110_6_gram39_run : box21110_6_gram38_left.bind (run row21110Orientation.signs 38 0xa8b6a854a690a490964086baa6b8a8b6907685a4a854a0548532843286718271a690a490964086409076a05484328132803282717621a4909640614090766052813282717621964061407120) = box21110_6_gram39_run32 :=
  run_from_eq row21110Orientation.signs 32 6 0xa8b6a854a690a490964086baa6b8a8b6907685a4a854a0548532843286718271a690a490964086409076a05484328132803282717621a4909640614090766052813282717621964061407120 box21110_6_gram39_run0_eq (box21110_6_gram39_run32_eq)

def box21110_6_gram39 : Tree 12 := .close 38 0xa8b6a854a690a490964086baa6b8a8b6907685a4a854a0548532843286718271a690a490964086409076a05484328132803282717621a4909640614090766052813282717621964061407120
private theorem box21110_6_gram39_checked : box21110_6_gram39.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box21110_6_gram39_run (by decide +kernel)

private theorem box21110_6_gram40_run : box21110_6_gram38_right.bind (run row21110Orientation.signs 0 0x0) = box21110_6_gram38_right :=
  run_from_zero row21110Orientation.signs 0 box21110_6_gram38_right

private def box21110_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram38_right 0 0 1 2 (86299022865953) false).map Grid.toRows)
private def box21110_6_gram40_left : Option (Grid 12) := box21110_6_gram40_leftRows.map Grid.ofRows
private theorem box21110_6_gram40_left_eq : splitChild? row21110Orientation.signs box21110_6_gram38_right 0 0 1 2 (86299022865953) false = box21110_6_gram40_left := by decide +kernel

private def box21110_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram38_right 0 0 1 2 (86299022865953) true).map Grid.toRows)
private def box21110_6_gram40_right : Option (Grid 12) := box21110_6_gram40_rightRows.map Grid.ofRows
private theorem box21110_6_gram40_right_eq : splitChild? row21110Orientation.signs box21110_6_gram38_right 0 0 1 2 (86299022865953) true = box21110_6_gram40_right := by decide +kernel

private def box21110_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram40_left.bind (run row21110Orientation.signs 32 0xb9a0b96096409076b084b064a05460528432803282717621a490964061405410b486907665436352605265428432813286718271a0514231762153215021712042103210))).map Grid.toRows)
private def box21110_6_gram41_run0 : Option (Grid 12) := box21110_6_gram41_run0Rows.map Grid.ofRows
private theorem box21110_6_gram41_run0_eq : (box21110_6_gram40_left.bind (run row21110Orientation.signs 32 0xb9a0b96096409076b084b064a05460528432803282717621a490964061405410b486907665436352605265428432813286718271a0514231762153215021712042103210)) = box21110_6_gram41_run0 := by decide +kernel

private def box21110_6_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram41_run0.bind (run row21110Orientation.signs 2 0xb9a0b960))).map Grid.toRows)
private def box21110_6_gram41_run32 : Option (Grid 12) := box21110_6_gram41_run32Rows.map Grid.ofRows
private theorem box21110_6_gram41_run32_eq : (box21110_6_gram41_run0.bind (run row21110Orientation.signs 2 0xb9a0b960)) = box21110_6_gram41_run32 := by decide +kernel

private theorem box21110_6_gram41_run : box21110_6_gram40_left.bind (run row21110Orientation.signs 34 0xb9a0b96096409076b084b064a05460528432803282717621a490964061405410b486907665436352605265428432813286718271a0514231762153215021712042103210) = box21110_6_gram41_run32 :=
  run_from_eq row21110Orientation.signs 32 2 0xb9a0b96096409076b084b064a05460528432803282717621a490964061405410b486907665436352605265428432813286718271a0514231762153215021712042103210 box21110_6_gram41_run0_eq (box21110_6_gram41_run32_eq)

def box21110_6_gram41 : Tree 12 := .close 34 0xb9a0b96096409076b084b064a05460528432803282717621a490964061405410b486907665436352605265428432813286718271a0514231762153215021712042103210
private theorem box21110_6_gram41_checked : box21110_6_gram41.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box21110_6_gram41_run (by decide +kernel)

private def box21110_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram40_right.bind (run row21110Orientation.signs 30 0xb9a0b96096409076b084b064a054605284328032827176216521a49096406140b4869076605265428432813286718271a05142317621502171203210))).map Grid.toRows)
private def box21110_6_gram42_run0 : Option (Grid 12) := box21110_6_gram42_run0Rows.map Grid.ofRows
private theorem box21110_6_gram42_run0_eq : (box21110_6_gram40_right.bind (run row21110Orientation.signs 30 0xb9a0b96096409076b084b064a054605284328032827176216521a49096406140b4869076605265428432813286718271a05142317621502171203210)) = box21110_6_gram42_run0 := by decide +kernel

private theorem box21110_6_gram42_run : box21110_6_gram40_right.bind (run row21110Orientation.signs 30 0xb9a0b96096409076b084b064a054605284328032827176216521a49096406140b4869076605265428432813286718271a05142317621502171203210) = box21110_6_gram42_run0 :=
  box21110_6_gram42_run0_eq

def box21110_6_gram42 : Tree 12 := .close 30 0xb9a0b96096409076b084b064a054605284328032827176216521a49096406140b4869076605265428432813286718271a05142317621502171203210
private theorem box21110_6_gram42_checked : box21110_6_gram42.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box21110_6_gram42_run (by decide +kernel)

def box21110_6_gram40 : Tree 12 := .split 0 0x0 1 2 (86299022865953) box21110_6_gram41 box21110_6_gram42
private theorem box21110_6_gram40_checked : box21110_6_gram40.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box21110_6_gram40_run box21110_6_gram40_left_eq box21110_6_gram40_right_eq box21110_6_gram41_checked box21110_6_gram42_checked

def box21110_6_gram38 : Tree 12 := .split 28 0x907665439640634090766052a05176219640a154a05465439042a45163406140541092736052654242316521732153215021712042103210 0 7 (176469602840645) box21110_6_gram39 box21110_6_gram40
private theorem box21110_6_gram38_checked : box21110_6_gram38.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box21110_6_gram38_run box21110_6_gram38_left_eq box21110_6_gram38_right_eq box21110_6_gram39_checked box21110_6_gram40_checked

private def box21110_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram37_right.bind (run row21110Orientation.signs 32 0x95bab5a9b9a5b584953285325321b960b46096408540b084b0649273605293429042b486927384328032867182717621652173218640614021307120541042103210605265428432813282716521802150212130712042103210))).map Grid.toRows)
private def box21110_6_gram43_run0 : Option (Grid 12) := box21110_6_gram43_run0Rows.map Grid.ofRows
private theorem box21110_6_gram43_run0_eq : (box21110_6_gram37_right.bind (run row21110Orientation.signs 32 0x95bab5a9b9a5b584953285325321b960b46096408540b084b0649273605293429042b486927384328032867182717621652173218640614021307120541042103210605265428432813282716521802150212130712042103210)) = box21110_6_gram43_run0 := by decide +kernel

private def box21110_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram43_run0.bind (run row21110Orientation.signs 13 0x95bab5a9b9a5b584953285325321b960b46096408540b084b064))).map Grid.toRows)
private def box21110_6_gram43_run32 : Option (Grid 12) := box21110_6_gram43_run32Rows.map Grid.ofRows
private theorem box21110_6_gram43_run32_eq : (box21110_6_gram43_run0.bind (run row21110Orientation.signs 13 0x95bab5a9b9a5b584953285325321b960b46096408540b084b064)) = box21110_6_gram43_run32 := by decide +kernel

private theorem box21110_6_gram43_run : box21110_6_gram37_right.bind (run row21110Orientation.signs 45 0x95bab5a9b9a5b584953285325321b960b46096408540b084b0649273605293429042b486927384328032867182717621652173218640614021307120541042103210605265428432813282716521802150212130712042103210) = box21110_6_gram43_run32 :=
  run_from_eq row21110Orientation.signs 32 13 0x95bab5a9b9a5b584953285325321b960b46096408540b084b0649273605293429042b486927384328032867182717621652173218640614021307120541042103210605265428432813282716521802150212130712042103210 box21110_6_gram43_run0_eq (box21110_6_gram43_run32_eq)

def box21110_6_gram43 : Tree 12 := .close 45 0x95bab5a9b9a5b584953285325321b960b46096408540b084b0649273605293429042b486927384328032867182717621652173218640614021307120541042103210605265428432813282716521802150212130712042103210
private theorem box21110_6_gram43_checked : box21110_6_gram43.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box21110_6_gram43_run (by decide +kernel)

def box21110_6_gram37 : Tree 12 := .split 10 0x9041913292739253654395737532732173207120 1 2 (91402475622385) box21110_6_gram38 box21110_6_gram43
private theorem box21110_6_gram37_checked : box21110_6_gram37.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box21110_6_gram37_run box21110_6_gram37_left_eq box21110_6_gram37_right_eq box21110_6_gram38_checked box21110_6_gram43_checked

private def box21110_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram36_right.bind (run row21110Orientation.signs 1 0x6543))).map Grid.toRows)
private def box21110_6_gram44_run0 : Option (Grid 12) := box21110_6_gram44_run0Rows.map Grid.ofRows
private theorem box21110_6_gram44_run0_eq : (box21110_6_gram36_right.bind (run row21110Orientation.signs 1 0x6543)) = box21110_6_gram44_run0 := by decide +kernel

private theorem box21110_6_gram44_run : box21110_6_gram36_right.bind (run row21110Orientation.signs 1 0x6543) = box21110_6_gram44_run0 :=
  box21110_6_gram44_run0_eq

private def box21110_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram44_run0 0 0 1 2 (91402475622385) false).map Grid.toRows)
private def box21110_6_gram44_left : Option (Grid 12) := box21110_6_gram44_leftRows.map Grid.ofRows
private theorem box21110_6_gram44_left_eq : splitChild? row21110Orientation.signs box21110_6_gram44_run0 0 0 1 2 (91402475622385) false = box21110_6_gram44_left := by decide +kernel

private def box21110_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram44_run0 0 0 1 2 (91402475622385) true).map Grid.toRows)
private def box21110_6_gram44_right : Option (Grid 12) := box21110_6_gram44_rightRows.map Grid.ofRows
private theorem box21110_6_gram44_right_eq : splitChild? row21110Orientation.signs box21110_6_gram44_run0 0 0 1 2 (91402475622385) true = box21110_6_gram44_right := by decide +kernel

private def box21110_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram44_left.bind (run row21110Orientation.signs 32 0xb486926481328671827196409076964090769640907676219640614090766052843281328271762196406140908765439832813280328271634054109253605265428132827142316521732153215021712042103210))).map Grid.toRows)
private def box21110_6_gram45_run0 : Option (Grid 12) := box21110_6_gram45_run0Rows.map Grid.ofRows
private theorem box21110_6_gram45_run0_eq : (box21110_6_gram44_left.bind (run row21110Orientation.signs 32 0xb486926481328671827196409076964090769640907676219640614090766052843281328271762196406140908765439832813280328271634054109253605265428132827142316521732153215021712042103210)) = box21110_6_gram45_run0 := by decide +kernel

private def box21110_6_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram45_run0.bind (run row21110Orientation.signs 11 0xb4869264813286718271964090769640907696409076))).map Grid.toRows)
private def box21110_6_gram45_run32 : Option (Grid 12) := box21110_6_gram45_run32Rows.map Grid.ofRows
private theorem box21110_6_gram45_run32_eq : (box21110_6_gram45_run0.bind (run row21110Orientation.signs 11 0xb4869264813286718271964090769640907696409076)) = box21110_6_gram45_run32 := by decide +kernel

private theorem box21110_6_gram45_run : box21110_6_gram44_left.bind (run row21110Orientation.signs 43 0xb486926481328671827196409076964090769640907676219640614090766052843281328271762196406140908765439832813280328271634054109253605265428132827142316521732153215021712042103210) = box21110_6_gram45_run32 :=
  run_from_eq row21110Orientation.signs 32 11 0xb486926481328671827196409076964090769640907676219640614090766052843281328271762196406140908765439832813280328271634054109253605265428132827142316521732153215021712042103210 box21110_6_gram45_run0_eq (box21110_6_gram45_run32_eq)

private def box21110_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram45_run32 0 0 0 7 (196405823938243) false).map Grid.toRows)
private def box21110_6_gram45_left : Option (Grid 12) := box21110_6_gram45_leftRows.map Grid.ofRows
private theorem box21110_6_gram45_left_eq : splitChild? row21110Orientation.signs box21110_6_gram45_run32 0 0 0 7 (196405823938243) false = box21110_6_gram45_left := by decide +kernel

private def box21110_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_6_gram45_run32 0 0 0 7 (196405823938243) true).map Grid.toRows)
private def box21110_6_gram45_right : Option (Grid 12) := box21110_6_gram45_rightRows.map Grid.ofRows
private theorem box21110_6_gram45_right_eq : splitChild? row21110Orientation.signs box21110_6_gram45_run32 0 0 0 7 (196405823938243) true = box21110_6_gram45_right := by decide +kernel

private def box21110_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram45_left.bind (run row21110Orientation.signs 32 0x95bab5a9b9a5b584b960b4609640954095ba9076b9a5b584b084b0549532b960b460964095409076b584b084b064927380438532843280328271762173217120))).map Grid.toRows)
private def box21110_6_gram46_run0 : Option (Grid 12) := box21110_6_gram46_run0Rows.map Grid.ofRows
private theorem box21110_6_gram46_run0_eq : (box21110_6_gram45_left.bind (run row21110Orientation.signs 32 0x95bab5a9b9a5b584b960b4609640954095ba9076b9a5b584b084b0549532b960b460964095409076b584b084b064927380438532843280328271762173217120)) = box21110_6_gram46_run0 := by decide +kernel

private theorem box21110_6_gram46_run : box21110_6_gram45_left.bind (run row21110Orientation.signs 32 0x95bab5a9b9a5b584b960b4609640954095ba9076b9a5b584b084b0549532b960b460964095409076b584b084b064927380438532843280328271762173217120) = box21110_6_gram46_run0 :=
  box21110_6_gram46_run0_eq

def box21110_6_gram46 : Tree 12 := .close 32 0x95bab5a9b9a5b584b960b4609640954095ba9076b9a5b584b084b0549532b960b460964095409076b584b084b064927380438532843280328271762173217120
private theorem box21110_6_gram46_checked : box21110_6_gram46.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box21110_6_gram46_run (by decide +kernel)

private def box21110_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram45_right.bind (run row21110Orientation.signs 32 0x987585b4985484535490b46095ba9087b9a5b48585b4b584b0848021b960b460964095409087b084b054983285328032827198418021b4609176b584b084b064927385328432813280328271802173207120))).map Grid.toRows)
private def box21110_6_gram47_run0 : Option (Grid 12) := box21110_6_gram47_run0Rows.map Grid.ofRows
private theorem box21110_6_gram47_run0_eq : (box21110_6_gram45_right.bind (run row21110Orientation.signs 32 0x987585b4985484535490b46095ba9087b9a5b48585b4b584b0848021b960b460964095409087b084b054983285328032827198418021b4609176b584b084b064927385328432813280328271802173207120)) = box21110_6_gram47_run0 := by decide +kernel

private def box21110_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram47_run0.bind (run row21110Orientation.signs 9 0x987585b4985484535490b46095ba9087b9a5))).map Grid.toRows)
private def box21110_6_gram47_run32 : Option (Grid 12) := box21110_6_gram47_run32Rows.map Grid.ofRows
private theorem box21110_6_gram47_run32_eq : (box21110_6_gram47_run0.bind (run row21110Orientation.signs 9 0x987585b4985484535490b46095ba9087b9a5)) = box21110_6_gram47_run32 := by decide +kernel

private theorem box21110_6_gram47_run : box21110_6_gram45_right.bind (run row21110Orientation.signs 41 0x987585b4985484535490b46095ba9087b9a5b48585b4b584b0848021b960b460964095409087b084b054983285328032827198418021b4609176b584b084b064927385328432813280328271802173207120) = box21110_6_gram47_run32 :=
  run_from_eq row21110Orientation.signs 32 9 0x987585b4985484535490b46095ba9087b9a5b48585b4b584b0848021b960b460964095409087b084b054983285328032827198418021b4609176b584b084b064927385328432813280328271802173207120 box21110_6_gram47_run0_eq (box21110_6_gram47_run32_eq)

def box21110_6_gram47 : Tree 12 := .close 41 0x987585b4985484535490b46095ba9087b9a5b48585b4b584b0848021b960b460964095409087b084b054983285328032827198418021b4609176b584b084b064927385328432813280328271802173207120
private theorem box21110_6_gram47_checked : box21110_6_gram47.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box21110_6_gram47_run (by decide +kernel)

def box21110_6_gram45 : Tree 12 := .split 43 0xb486926481328671827196409076964090769640907676219640614090766052843281328271762196406140908765439832813280328271634054109253605265428132827142316521732153215021712042103210 0 7 (196405823938243) box21110_6_gram46 box21110_6_gram47
private theorem box21110_6_gram45_checked : box21110_6_gram45.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box21110_6_gram45_run box21110_6_gram45_left_eq box21110_6_gram45_right_eq box21110_6_gram46_checked box21110_6_gram47_checked

private def box21110_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram44_right.bind (run row21110Orientation.signs 32 0x95bab5a9b9a5b58485325321b960b4609640954095ba9076b584b084b05460528032827176216521b960b4609640614054109076b584b084b06460528532762165218021502196406140213071203210b486907696746052904284328132803286718271423176216521502196406140213074207120421032106052654281328271423165215021213071203210))).map Grid.toRows)
private def box21110_6_gram48_run0 : Option (Grid 12) := box21110_6_gram48_run0Rows.map Grid.ofRows
private theorem box21110_6_gram48_run0_eq : (box21110_6_gram44_right.bind (run row21110Orientation.signs 32 0x95bab5a9b9a5b58485325321b960b4609640954095ba9076b584b084b05460528032827176216521b960b4609640614054109076b584b084b06460528532762165218021502196406140213071203210b486907696746052904284328132803286718271423176216521502196406140213074207120421032106052654281328271423165215021213071203210)) = box21110_6_gram48_run0 := by decide +kernel

private def box21110_6_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram48_run0.bind (run row21110Orientation.signs 32 0x95bab5a9b9a5b58485325321b960b4609640954095ba9076b584b084b05460528032827176216521b960b4609640614054109076b584b084b0646052853276216521802150219640614021307120))).map Grid.toRows)
private def box21110_6_gram48_run32 : Option (Grid 12) := box21110_6_gram48_run32Rows.map Grid.ofRows
private theorem box21110_6_gram48_run32_eq : (box21110_6_gram48_run0.bind (run row21110Orientation.signs 32 0x95bab5a9b9a5b58485325321b960b4609640954095ba9076b584b084b05460528032827176216521b960b4609640614054109076b584b084b0646052853276216521802150219640614021307120)) = box21110_6_gram48_run32 := by decide +kernel

private def box21110_6_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_6_gram48_run32.bind (run row21110Orientation.signs 7 0x95bab5a9b9a5b58485325321b960))).map Grid.toRows)
private def box21110_6_gram48_run64 : Option (Grid 12) := box21110_6_gram48_run64Rows.map Grid.ofRows
private theorem box21110_6_gram48_run64_eq : (box21110_6_gram48_run32.bind (run row21110Orientation.signs 7 0x95bab5a9b9a5b58485325321b960)) = box21110_6_gram48_run64 := by decide +kernel

private theorem box21110_6_gram48_run : box21110_6_gram44_right.bind (run row21110Orientation.signs 71 0x95bab5a9b9a5b58485325321b960b4609640954095ba9076b584b084b05460528032827176216521b960b4609640614054109076b584b084b06460528532762165218021502196406140213071203210b486907696746052904284328132803286718271423176216521502196406140213074207120421032106052654281328271423165215021213071203210) = box21110_6_gram48_run64 :=
  run_from_eq row21110Orientation.signs 32 39 0x95bab5a9b9a5b58485325321b960b4609640954095ba9076b584b084b05460528032827176216521b960b4609640614054109076b584b084b06460528532762165218021502196406140213071203210b486907696746052904284328132803286718271423176216521502196406140213074207120421032106052654281328271423165215021213071203210 box21110_6_gram48_run0_eq (run_from_eq row21110Orientation.signs 32 7 0x95bab5a9b9a5b58485325321b960b4609640954095ba9076b584b084b05460528032827176216521b960b4609640614054109076b584b084b0646052853276216521802150219640614021307120 box21110_6_gram48_run32_eq (box21110_6_gram48_run64_eq))

def box21110_6_gram48 : Tree 12 := .close 71 0x95bab5a9b9a5b58485325321b960b4609640954095ba9076b584b084b05460528032827176216521b960b4609640614054109076b584b084b06460528532762165218021502196406140213071203210b486907696746052904284328132803286718271423176216521502196406140213074207120421032106052654281328271423165215021213071203210
private theorem box21110_6_gram48_checked : box21110_6_gram48.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box21110_6_gram48_run (by decide +kernel)

def box21110_6_gram44 : Tree 12 := .split 1 0x6543 1 2 (91402475622385) box21110_6_gram45 box21110_6_gram48
private theorem box21110_6_gram44_checked : box21110_6_gram44.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box21110_6_gram44_run box21110_6_gram44_left_eq box21110_6_gram44_right_eq box21110_6_gram45_checked box21110_6_gram48_checked

def box21110_6_gram36 : Tree 12 := .split 18 0x843021305410321084638671762180215021213071203210803282718231213071203210 0 7 (186437713389444) box21110_6_gram37 box21110_6_gram44
theorem box21110_6_gram36_checked : box21110_6_gram36.checkToFrom row21110Orientation.signs (fun _ => false) box21110_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box21110_6_gram36_run box21110_6_gram36_left_eq box21110_6_gram36_right_eq box21110_6_gram37_checked box21110_6_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
