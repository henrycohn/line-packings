module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.Bounds

/-! # Gram checks for row 12898 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12898_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram39_left.bind (run row12898Orientation.signs 1 0x61a7))).map Grid.toRows)
private def box12898_13_gram40_run0 : Option (Grid 12) := box12898_13_gram40_run0Rows.map Grid.ofRows
private theorem box12898_13_gram40_run0_eq : (box12898_13_gram39_left.bind (run row12898Orientation.signs 1 0x61a7)) = box12898_13_gram40_run0 := by decide +kernel

private theorem box12898_13_gram40_run : box12898_13_gram39_left.bind (run row12898Orientation.signs 1 0x61a7) = box12898_13_gram40_run0 :=
  box12898_13_gram40_run0_eq

private def box12898_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram40_run0 0 0 7 8 (138592707811007) false).map Grid.toRows)
private def box12898_13_gram40_left : Option (Grid 12) := box12898_13_gram40_leftRows.map Grid.ofRows
private theorem box12898_13_gram40_left_eq : splitChild? row12898Orientation.signs box12898_13_gram40_run0 0 0 7 8 (138592707811007) false = box12898_13_gram40_left := by decide +kernel

private def box12898_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram40_run0 0 0 7 8 (138592707811007) true).map Grid.toRows)
private def box12898_13_gram40_right : Option (Grid 12) := box12898_13_gram40_rightRows.map Grid.ofRows
private theorem box12898_13_gram40_right_eq : splitChild? row12898Orientation.signs box12898_13_gram40_run0 0 0 7 8 (138592707811007) true = box12898_13_gram40_right := by decide +kernel

private def box12898_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram40_left.bind (run row12898Orientation.signs 3 0x978393b8b387))).map Grid.toRows)
private def box12898_13_gram41_run0 : Option (Grid 12) := box12898_13_gram41_run0Rows.map Grid.ofRows
private theorem box12898_13_gram41_run0_eq : (box12898_13_gram40_left.bind (run row12898Orientation.signs 3 0x978393b8b387)) = box12898_13_gram41_run0 := by decide +kernel

private theorem box12898_13_gram41_run : box12898_13_gram40_left.bind (run row12898Orientation.signs 3 0x978393b8b387) = box12898_13_gram41_run0 :=
  box12898_13_gram41_run0_eq

private def box12898_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram41_run0 0 0 6 7 (39012147960655) false).map Grid.toRows)
private def box12898_13_gram41_left : Option (Grid 12) := box12898_13_gram41_leftRows.map Grid.ofRows
private theorem box12898_13_gram41_left_eq : splitChild? row12898Orientation.signs box12898_13_gram41_run0 0 0 6 7 (39012147960655) false = box12898_13_gram41_left := by decide +kernel

private def box12898_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram41_run0 0 0 6 7 (39012147960655) true).map Grid.toRows)
private def box12898_13_gram41_right : Option (Grid 12) := box12898_13_gram41_rightRows.map Grid.ofRows
private theorem box12898_13_gram41_right_eq : splitChild? row12898Orientation.signs box12898_13_gram41_run0 0 0 6 7 (39012147960655) true = box12898_13_gram41_right := by decide +kernel

private def box12898_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram41_left.bind (run row12898Orientation.signs 32 0x32b882b7827672b5b295b273827372637592321075b972b992762176b295729597a474837263716361722130321075b972b9619784969276217697a474837263716321303210649861a761978496217672637163326021306498609861a7619784967163603290313260649860986197849691769076619490316498849674969176619464a364988496a976a37693769176619464a37063917272b963b861a7b68772a69786a376b673))).map Grid.toRows)
private def box12898_13_gram42_run0 : Option (Grid 12) := box12898_13_gram42_run0Rows.map Grid.ofRows
private theorem box12898_13_gram42_run0_eq : (box12898_13_gram41_left.bind (run row12898Orientation.signs 32 0x32b882b7827672b5b295b273827372637592321075b972b992762176b295729597a474837263716361722130321075b972b9619784969276217697a474837263716321303210649861a761978496217672637163326021306498609861a7619784967163603290313260649860986197849691769076619490316498849674969176619464a364988496a976a37693769176619464a37063917272b963b861a7b68772a69786a376b673)) = box12898_13_gram42_run0 := by decide +kernel

private def box12898_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram42_run0.bind (run row12898Orientation.signs 32 0x32b882b7827672b5b295b273827372637592321075b972b992762176b295729597a474837263716361722130321075b972b9619784969276217697a474837263716321303210649861a761978496217672637163326021306498609861a7619784967163603290313260))).map Grid.toRows)
private def box12898_13_gram42_run32 : Option (Grid 12) := box12898_13_gram42_run32Rows.map Grid.ofRows
private theorem box12898_13_gram42_run32_eq : (box12898_13_gram42_run0.bind (run row12898Orientation.signs 32 0x32b882b7827672b5b295b273827372637592321075b972b992762176b295729597a474837263716361722130321075b972b9619784969276217697a474837263716321303210649861a761978496217672637163326021306498609861a7619784967163603290313260)) = box12898_13_gram42_run32 := by decide +kernel

private def box12898_13_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram42_run32.bind (run row12898Orientation.signs 21 0x32b882b7827672b5b295b273827372637592321075b972b992762176b295729597a47483726371636172))).map Grid.toRows)
private def box12898_13_gram42_run64 : Option (Grid 12) := box12898_13_gram42_run64Rows.map Grid.ofRows
private theorem box12898_13_gram42_run64_eq : (box12898_13_gram42_run32.bind (run row12898Orientation.signs 21 0x32b882b7827672b5b295b273827372637592321075b972b992762176b295729597a47483726371636172)) = box12898_13_gram42_run64 := by decide +kernel

private theorem box12898_13_gram42_run : box12898_13_gram41_left.bind (run row12898Orientation.signs 85 0x32b882b7827672b5b295b273827372637592321075b972b992762176b295729597a474837263716361722130321075b972b9619784969276217697a474837263716321303210649861a761978496217672637163326021306498609861a7619784967163603290313260649860986197849691769076619490316498849674969176619464a364988496a976a37693769176619464a37063917272b963b861a7b68772a69786a376b673) = box12898_13_gram42_run64 :=
  run_from_eq row12898Orientation.signs 32 53 0x32b882b7827672b5b295b273827372637592321075b972b992762176b295729597a474837263716361722130321075b972b9619784969276217697a474837263716321303210649861a761978496217672637163326021306498609861a7619784967163603290313260649860986197849691769076619490316498849674969176619464a364988496a976a37693769176619464a37063917272b963b861a7b68772a69786a376b673 box12898_13_gram42_run0_eq (run_from_eq row12898Orientation.signs 32 21 0x32b882b7827672b5b295b273827372637592321075b972b992762176b295729597a474837263716361722130321075b972b9619784969276217697a474837263716321303210649861a761978496217672637163326021306498609861a7619784967163603290313260 box12898_13_gram42_run32_eq (box12898_13_gram42_run64_eq))

def box12898_13_gram42 : Tree 12 := .close 85 0x32b882b7827672b5b295b273827372637592321075b972b992762176b295729597a474837263716361722130321075b972b9619784969276217697a474837263716321303210649861a761978496217672637163326021306498609861a7619784967163603290313260649860986197849691769076619490316498849674969176619464a364988496a976a37693769176619464a37063917272b963b861a7b68772a69786a376b673
private theorem box12898_13_gram42_checked : box12898_13_gram42.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram42_run (by decide +kernel)

private theorem box12898_13_gram43_run : box12898_13_gram41_right.bind (run row12898Orientation.signs 0 0x0) = box12898_13_gram41_right :=
  run_from_zero row12898Orientation.signs 0 box12898_13_gram41_right

private def box12898_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram41_right 0 0 7 8 (127901813244113) false).map Grid.toRows)
private def box12898_13_gram43_left : Option (Grid 12) := box12898_13_gram43_leftRows.map Grid.ofRows
private theorem box12898_13_gram43_left_eq : splitChild? row12898Orientation.signs box12898_13_gram41_right 0 0 7 8 (127901813244113) false = box12898_13_gram43_left := by decide +kernel

private def box12898_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram41_right 0 0 7 8 (127901813244113) true).map Grid.toRows)
private def box12898_13_gram43_right : Option (Grid 12) := box12898_13_gram43_rightRows.map Grid.ofRows
private theorem box12898_13_gram43_right_eq : splitChild? row12898Orientation.signs box12898_13_gram41_right 0 0 7 8 (127901813244113) true = box12898_13_gram43_right := by decide +kernel

private def box12898_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram43_left.bind (run row12898Orientation.signs 32 0x209882b7907672b590b5b2958273b07380737563b263726370635063b09250925362b062653260329031321075b953b953b76597219782b6b98693769276917690767295619464a3b6737263917290623260613075b972b963b8b687608797a6a976a3767263706364a7b697b3876387749697867083))).map Grid.toRows)
private def box12898_13_gram44_run0 : Option (Grid 12) := box12898_13_gram44_run0Rows.map Grid.ofRows
private theorem box12898_13_gram44_run0_eq : (box12898_13_gram43_left.bind (run row12898Orientation.signs 32 0x209882b7907672b590b5b2958273b07380737563b263726370635063b09250925362b062653260329031321075b953b953b76597219782b6b98693769276917690767295619464a3b6737263917290623260613075b972b963b8b687608797a6a976a3767263706364a7b697b3876387749697867083)) = box12898_13_gram44_run0 := by decide +kernel

private def box12898_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram44_run0.bind (run row12898Orientation.signs 27 0x209882b7907672b590b5b2958273b07380737563b263726370635063b09250925362b062653260329031321075b953b953b765972197))).map Grid.toRows)
private def box12898_13_gram44_run32 : Option (Grid 12) := box12898_13_gram44_run32Rows.map Grid.ofRows
private theorem box12898_13_gram44_run32_eq : (box12898_13_gram44_run0.bind (run row12898Orientation.signs 27 0x209882b7907672b590b5b2958273b07380737563b263726370635063b09250925362b062653260329031321075b953b953b765972197)) = box12898_13_gram44_run32 := by decide +kernel

private theorem box12898_13_gram44_run : box12898_13_gram43_left.bind (run row12898Orientation.signs 59 0x209882b7907672b590b5b2958273b07380737563b263726370635063b09250925362b062653260329031321075b953b953b76597219782b6b98693769276917690767295619464a3b6737263917290623260613075b972b963b8b687608797a6a976a3767263706364a7b697b3876387749697867083) = box12898_13_gram44_run32 :=
  run_from_eq row12898Orientation.signs 32 27 0x209882b7907672b590b5b2958273b07380737563b263726370635063b09250925362b062653260329031321075b953b953b76597219782b6b98693769276917690767295619464a3b6737263917290623260613075b972b963b8b687608797a6a976a3767263706364a7b697b3876387749697867083 box12898_13_gram44_run0_eq (box12898_13_gram44_run32_eq)

def box12898_13_gram44 : Tree 12 := .close 59 0x209882b7907672b590b5b2958273b07380737563b263726370635063b09250925362b062653260329031321075b953b953b76597219782b6b98693769276917690767295619464a3b6737263917290623260613075b972b963b8b687608797a6a976a3767263706364a7b697b3876387749697867083
private theorem box12898_13_gram44_checked : box12898_13_gram44.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram44_run (by decide +kernel)

private def box12898_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram43_right.bind (run row12898Orientation.signs 28 0x32b7b286b295729582737263321072b921979276b29572632130321075b972b92197b986726372b963b8b68797869783b67393b8b3876387))).map Grid.toRows)
private def box12898_13_gram45_run0 : Option (Grid 12) := box12898_13_gram45_run0Rows.map Grid.ofRows
private theorem box12898_13_gram45_run0_eq : (box12898_13_gram43_right.bind (run row12898Orientation.signs 28 0x32b7b286b295729582737263321072b921979276b29572632130321075b972b92197b986726372b963b8b68797869783b67393b8b3876387)) = box12898_13_gram45_run0 := by decide +kernel

private theorem box12898_13_gram45_run : box12898_13_gram43_right.bind (run row12898Orientation.signs 28 0x32b7b286b295729582737263321072b921979276b29572632130321075b972b92197b986726372b963b8b68797869783b67393b8b3876387) = box12898_13_gram45_run0 :=
  box12898_13_gram45_run0_eq

def box12898_13_gram45 : Tree 12 := .close 28 0x32b7b286b295729582737263321072b921979276b29572632130321075b972b92197b986726372b963b8b68797869783b67393b8b3876387
private theorem box12898_13_gram45_checked : box12898_13_gram45.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram45_run (by decide +kernel)

def box12898_13_gram43 : Tree 12 := .split 0 0x0 7 8 (127901813244113) box12898_13_gram44 box12898_13_gram45
private theorem box12898_13_gram43_checked : box12898_13_gram43.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram41_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram43_run box12898_13_gram43_left_eq box12898_13_gram43_right_eq box12898_13_gram44_checked box12898_13_gram45_checked

def box12898_13_gram41 : Tree 12 := .split 3 0x978393b8b387 6 7 (39012147960655) box12898_13_gram42 box12898_13_gram43
private theorem box12898_13_gram41_checked : box12898_13_gram41.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram41_run box12898_13_gram41_left_eq box12898_13_gram41_right_eq box12898_13_gram42_checked box12898_13_gram43_checked

private def box12898_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram40_right.bind (run row12898Orientation.signs 2 0x93b8b387))).map Grid.toRows)
private def box12898_13_gram46_run0 : Option (Grid 12) := box12898_13_gram46_run0Rows.map Grid.ofRows
private theorem box12898_13_gram46_run0_eq : (box12898_13_gram40_right.bind (run row12898Orientation.signs 2 0x93b8b387)) = box12898_13_gram46_run0 := by decide +kernel

private theorem box12898_13_gram46_run : box12898_13_gram40_right.bind (run row12898Orientation.signs 2 0x93b8b387) = box12898_13_gram46_run0 :=
  box12898_13_gram46_run0_eq

private def box12898_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram46_run0 0 0 6 7 (39012147960655) false).map Grid.toRows)
private def box12898_13_gram46_left : Option (Grid 12) := box12898_13_gram46_leftRows.map Grid.ofRows
private theorem box12898_13_gram46_left_eq : splitChild? row12898Orientation.signs box12898_13_gram46_run0 0 0 6 7 (39012147960655) false = box12898_13_gram46_left := by decide +kernel

private def box12898_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram46_run0 0 0 6 7 (39012147960655) true).map Grid.toRows)
private def box12898_13_gram46_right : Option (Grid 12) := box12898_13_gram46_rightRows.map Grid.ofRows
private theorem box12898_13_gram46_right_eq : splitChild? row12898Orientation.signs box12898_13_gram46_run0 0 0 6 7 (39012147960655) true = box12898_13_gram46_right := by decide +kernel

private def box12898_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram46_left.bind (run row12898Orientation.signs 22 0x61949176619472b99176619497836498849693769783917272b964988496937664a3978361a772a69786a376))).map Grid.toRows)
private def box12898_13_gram47_run0 : Option (Grid 12) := box12898_13_gram47_run0Rows.map Grid.ofRows
private theorem box12898_13_gram47_run0_eq : (box12898_13_gram46_left.bind (run row12898Orientation.signs 22 0x61949176619472b99176619497836498849693769783917272b964988496937664a3978361a772a69786a376)) = box12898_13_gram47_run0 := by decide +kernel

private theorem box12898_13_gram47_run : box12898_13_gram46_left.bind (run row12898Orientation.signs 22 0x61949176619472b99176619497836498849693769783917272b964988496937664a3978361a772a69786a376) = box12898_13_gram47_run0 :=
  box12898_13_gram47_run0_eq

private def box12898_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram47_run0 0 0 7 8 (149283602377901) false).map Grid.toRows)
private def box12898_13_gram47_left : Option (Grid 12) := box12898_13_gram47_leftRows.map Grid.ofRows
private theorem box12898_13_gram47_left_eq : splitChild? row12898Orientation.signs box12898_13_gram47_run0 0 0 7 8 (149283602377901) false = box12898_13_gram47_left := by decide +kernel

private def box12898_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram47_run0 0 0 7 8 (149283602377901) true).map Grid.toRows)
private def box12898_13_gram47_right : Option (Grid 12) := box12898_13_gram47_rightRows.map Grid.ofRows
private theorem box12898_13_gram47_right_eq : splitChild? row12898Orientation.signs box12898_13_gram47_run0 0 0 7 8 (149283602377901) true = box12898_13_gram47_right := by decide +kernel

private def box12898_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram47_left.bind (run row12898Orientation.signs 17 0xb362b6323210b297b6879276217672632130321072b9b69761972197b38763879786))).map Grid.toRows)
private def box12898_13_gram48_run0 : Option (Grid 12) := box12898_13_gram48_run0Rows.map Grid.ofRows
private theorem box12898_13_gram48_run0_eq : (box12898_13_gram47_left.bind (run row12898Orientation.signs 17 0xb362b6323210b297b6879276217672632130321072b9b69761972197b38763879786)) = box12898_13_gram48_run0 := by decide +kernel

private theorem box12898_13_gram48_run : box12898_13_gram47_left.bind (run row12898Orientation.signs 17 0xb362b6323210b297b6879276217672632130321072b9b69761972197b38763879786) = box12898_13_gram48_run0 :=
  box12898_13_gram48_run0_eq

def box12898_13_gram48 : Tree 12 := .close 17 0xb362b6323210b297b6879276217672632130321072b9b69761972197b38763879786
private theorem box12898_13_gram48_checked : box12898_13_gram48.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram48_run (by decide +kernel)

private def box12898_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram47_right.bind (run row12898Orientation.signs 19 0x9752726197212130321075b961979276217697837263321021a69376a27672b9619797869176))).map Grid.toRows)
private def box12898_13_gram49_run0 : Option (Grid 12) := box12898_13_gram49_run0Rows.map Grid.ofRows
private theorem box12898_13_gram49_run0_eq : (box12898_13_gram47_right.bind (run row12898Orientation.signs 19 0x9752726197212130321075b961979276217697837263321021a69376a27672b9619797869176)) = box12898_13_gram49_run0 := by decide +kernel

private theorem box12898_13_gram49_run : box12898_13_gram47_right.bind (run row12898Orientation.signs 19 0x9752726197212130321075b961979276217697837263321021a69376a27672b9619797869176) = box12898_13_gram49_run0 :=
  box12898_13_gram49_run0_eq

def box12898_13_gram49 : Tree 12 := .close 19 0x9752726197212130321075b961979276217697837263321021a69376a27672b9619797869176
private theorem box12898_13_gram49_checked : box12898_13_gram49.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram49_run (by decide +kernel)

def box12898_13_gram47 : Tree 12 := .split 22 0x61949176619472b99176619497836498849693769783917272b964988496937664a3978361a772a69786a376 7 8 (149283602377901) box12898_13_gram48 box12898_13_gram49
private theorem box12898_13_gram47_checked : box12898_13_gram47.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram47_run box12898_13_gram47_left_eq box12898_13_gram47_right_eq box12898_13_gram48_checked box12898_13_gram49_checked

private def box12898_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram46_right.bind (run row12898Orientation.signs 1 0x9786))).map Grid.toRows)
private def box12898_13_gram50_run0 : Option (Grid 12) := box12898_13_gram50_run0Rows.map Grid.ofRows
private theorem box12898_13_gram50_run0_eq : (box12898_13_gram46_right.bind (run row12898Orientation.signs 1 0x9786)) = box12898_13_gram50_run0 := by decide +kernel

private theorem box12898_13_gram50_run : box12898_13_gram46_right.bind (run row12898Orientation.signs 1 0x9786) = box12898_13_gram50_run0 :=
  box12898_13_gram50_run0_eq

private def box12898_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram50_run0 0 0 7 8 (149283602377901) false).map Grid.toRows)
private def box12898_13_gram50_left : Option (Grid 12) := box12898_13_gram50_leftRows.map Grid.ofRows
private theorem box12898_13_gram50_left_eq : splitChild? row12898Orientation.signs box12898_13_gram50_run0 0 0 7 8 (149283602377901) false = box12898_13_gram50_left := by decide +kernel

private def box12898_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram50_run0 0 0 7 8 (149283602377901) true).map Grid.toRows)
private def box12898_13_gram50_right : Option (Grid 12) := box12898_13_gram50_rightRows.map Grid.ofRows
private theorem box12898_13_gram50_right_eq : splitChild? row12898Orientation.signs box12898_13_gram50_run0 0 0 7 8 (149283602377901) true = box12898_13_gram50_right := by decide +kernel

private def box12898_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram50_left.bind (run row12898Orientation.signs 12 0x72b99783937697832130326063b893b7b687b38797838173))).map Grid.toRows)
private def box12898_13_gram51_run0 : Option (Grid 12) := box12898_13_gram51_run0Rows.map Grid.ofRows
private theorem box12898_13_gram51_run0_eq : (box12898_13_gram50_left.bind (run row12898Orientation.signs 12 0x72b99783937697832130326063b893b7b687b38797838173)) = box12898_13_gram51_run0 := by decide +kernel

private theorem box12898_13_gram51_run : box12898_13_gram50_left.bind (run row12898Orientation.signs 12 0x72b99783937697832130326063b893b7b687b38797838173) = box12898_13_gram51_run0 :=
  box12898_13_gram51_run0_eq

private def box12898_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram51_run0 0 0 6 7 (44677075889819) false).map Grid.toRows)
private def box12898_13_gram51_left : Option (Grid 12) := box12898_13_gram51_leftRows.map Grid.ofRows
private theorem box12898_13_gram51_left_eq : splitChild? row12898Orientation.signs box12898_13_gram51_run0 0 0 6 7 (44677075889819) false = box12898_13_gram51_left := by decide +kernel

private def box12898_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram51_run0 0 0 6 7 (44677075889819) true).map Grid.toRows)
private def box12898_13_gram51_right : Option (Grid 12) := box12898_13_gram51_rightRows.map Grid.ofRows
private theorem box12898_13_gram51_right_eq : splitChild? row12898Orientation.signs box12898_13_gram51_run0 0 0 6 7 (44677075889819) true = box12898_13_gram51_right := by decide +kernel

private def box12898_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram51_left.bind (run row12898Orientation.signs 19 0xb63232106398b2972197b6879376927672632130321072b9639893b7b697219772a697869376))).map Grid.toRows)
private def box12898_13_gram52_run0 : Option (Grid 12) := box12898_13_gram52_run0Rows.map Grid.ofRows
private theorem box12898_13_gram52_run0_eq : (box12898_13_gram51_left.bind (run row12898Orientation.signs 19 0xb63232106398b2972197b6879376927672632130321072b9639893b7b697219772a697869376)) = box12898_13_gram52_run0 := by decide +kernel

private theorem box12898_13_gram52_run : box12898_13_gram51_left.bind (run row12898Orientation.signs 19 0xb63232106398b2972197b6879376927672632130321072b9639893b7b697219772a697869376) = box12898_13_gram52_run0 :=
  box12898_13_gram52_run0_eq

def box12898_13_gram52 : Tree 12 := .close 19 0xb63232106398b2972197b6879376927672632130321072b9639893b7b697219772a697869376
private theorem box12898_13_gram52_checked : box12898_13_gram52.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram52_run (by decide +kernel)

private def box12898_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram51_right.bind (run row12898Orientation.signs 25 0x619891766198917661989176619891766198917661989176619481a39183a376937664a3978363b8b6879786a876a3769376))).map Grid.toRows)
private def box12898_13_gram53_run0 : Option (Grid 12) := box12898_13_gram53_run0Rows.map Grid.ofRows
private theorem box12898_13_gram53_run0_eq : (box12898_13_gram51_right.bind (run row12898Orientation.signs 25 0x619891766198917661989176619891766198917661989176619481a39183a376937664a3978363b8b6879786a876a3769376)) = box12898_13_gram53_run0 := by decide +kernel

private theorem box12898_13_gram53_run : box12898_13_gram51_right.bind (run row12898Orientation.signs 25 0x619891766198917661989176619891766198917661989176619481a39183a376937664a3978363b8b6879786a876a3769376) = box12898_13_gram53_run0 :=
  box12898_13_gram53_run0_eq

private def box12898_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram53_run0 0 0 7 8 (143938155094454) false).map Grid.toRows)
private def box12898_13_gram53_left : Option (Grid 12) := box12898_13_gram53_leftRows.map Grid.ofRows
private theorem box12898_13_gram53_left_eq : splitChild? row12898Orientation.signs box12898_13_gram53_run0 0 0 7 8 (143938155094454) false = box12898_13_gram53_left := by decide +kernel

private def box12898_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram53_run0 0 0 7 8 (143938155094454) true).map Grid.toRows)
private def box12898_13_gram53_right : Option (Grid 12) := box12898_13_gram53_rightRows.map Grid.ofRows
private theorem box12898_13_gram53_right_eq : splitChild? row12898Orientation.signs box12898_13_gram53_run0 0 0 7 8 (143938155094454) true = box12898_13_gram53_right := by decide +kernel

private def box12898_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram53_left.bind (run row12898Orientation.signs 14 0x3120217672957263321075b9639893b761972197b987b38793879786))).map Grid.toRows)
private def box12898_13_gram54_run0 : Option (Grid 12) := box12898_13_gram54_run0Rows.map Grid.ofRows
private theorem box12898_13_gram54_run0_eq : (box12898_13_gram53_left.bind (run row12898Orientation.signs 14 0x3120217672957263321075b9639893b761972197b987b38793879786)) = box12898_13_gram54_run0 := by decide +kernel

private theorem box12898_13_gram54_run : box12898_13_gram53_left.bind (run row12898Orientation.signs 14 0x3120217672957263321075b9639893b761972197b987b38793879786) = box12898_13_gram54_run0 :=
  box12898_13_gram54_run0_eq

def box12898_13_gram54 : Tree 12 := .close 14 0x3120217672957263321075b9639893b761972197b987b38793879786
private theorem box12898_13_gram54_checked : box12898_13_gram54.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram54_run (by decide +kernel)

private def box12898_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram53_right.bind (run row12898Orientation.signs 10 0x31202176726332102176729572b9619797869176))).map Grid.toRows)
private def box12898_13_gram55_run0 : Option (Grid 12) := box12898_13_gram55_run0Rows.map Grid.ofRows
private theorem box12898_13_gram55_run0_eq : (box12898_13_gram53_right.bind (run row12898Orientation.signs 10 0x31202176726332102176729572b9619797869176)) = box12898_13_gram55_run0 := by decide +kernel

private theorem box12898_13_gram55_run : box12898_13_gram53_right.bind (run row12898Orientation.signs 10 0x31202176726332102176729572b9619797869176) = box12898_13_gram55_run0 :=
  box12898_13_gram55_run0_eq

def box12898_13_gram55 : Tree 12 := .close 10 0x31202176726332102176729572b9619797869176
private theorem box12898_13_gram55_checked : box12898_13_gram55.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram55_run (by decide +kernel)

def box12898_13_gram53 : Tree 12 := .split 25 0x619891766198917661989176619891766198917661989176619481a39183a376937664a3978363b8b6879786a876a3769376 7 8 (143938155094454) box12898_13_gram54 box12898_13_gram55
private theorem box12898_13_gram53_checked : box12898_13_gram53.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram53_run box12898_13_gram53_left_eq box12898_13_gram53_right_eq box12898_13_gram54_checked box12898_13_gram55_checked

def box12898_13_gram51 : Tree 12 := .split 12 0x72b99783937697832130326063b893b7b687b38797838173 6 7 (44677075889819) box12898_13_gram52 box12898_13_gram53
private theorem box12898_13_gram51_checked : box12898_13_gram51.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram51_run box12898_13_gram51_left_eq box12898_13_gram51_right_eq box12898_13_gram52_checked box12898_13_gram53_checked

private def box12898_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram50_right.bind (run row12898Orientation.signs 32 0xb26565b3b2737263b6535362b63265325320321072b992762176726321303210b697659721762130321061972197917661949783213072b964a8649853b7849693769176619497839172326075b972b964a864988496937672959783603263b864a893b7b687b3879786a876))).map Grid.toRows)
private def box12898_13_gram56_run0 : Option (Grid 12) := box12898_13_gram56_run0Rows.map Grid.ofRows
private theorem box12898_13_gram56_run0_eq : (box12898_13_gram50_right.bind (run row12898Orientation.signs 32 0xb26565b3b2737263b6535362b63265325320321072b992762176726321303210b697659721762130321061972197917661949783213072b964a8649853b7849693769176619497839172326075b972b964a864988496937672959783603263b864a893b7b687b3879786a876)) = box12898_13_gram56_run0 := by decide +kernel

private def box12898_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram56_run0.bind (run row12898Orientation.signs 22 0xb26565b3b2737263b6535362b63265325320321072b992762176726321303210b69765972176213032106197))).map Grid.toRows)
private def box12898_13_gram56_run32 : Option (Grid 12) := box12898_13_gram56_run32Rows.map Grid.ofRows
private theorem box12898_13_gram56_run32_eq : (box12898_13_gram56_run0.bind (run row12898Orientation.signs 22 0xb26565b3b2737263b6535362b63265325320321072b992762176726321303210b69765972176213032106197)) = box12898_13_gram56_run32 := by decide +kernel

private theorem box12898_13_gram56_run : box12898_13_gram50_right.bind (run row12898Orientation.signs 54 0xb26565b3b2737263b6535362b63265325320321072b992762176726321303210b697659721762130321061972197917661949783213072b964a8649853b7849693769176619497839172326075b972b964a864988496937672959783603263b864a893b7b687b3879786a876) = box12898_13_gram56_run32 :=
  run_from_eq row12898Orientation.signs 32 22 0xb26565b3b2737263b6535362b63265325320321072b992762176726321303210b697659721762130321061972197917661949783213072b964a8649853b7849693769176619497839172326075b972b964a864988496937672959783603263b864a893b7b687b3879786a876 box12898_13_gram56_run0_eq (box12898_13_gram56_run32_eq)

def box12898_13_gram56 : Tree 12 := .close 54 0xb26565b3b2737263b6535362b63265325320321072b992762176726321303210b697659721762130321061972197917661949783213072b964a8649853b7849693769176619497839172326075b972b964a864988496937672959783603263b864a893b7b687b3879786a876
private theorem box12898_13_gram56_checked : box12898_13_gram56.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram56_run (by decide +kernel)

def box12898_13_gram50 : Tree 12 := .split 1 0x9786 7 8 (149283602377901) box12898_13_gram51 box12898_13_gram56
private theorem box12898_13_gram50_checked : box12898_13_gram50.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram50_run box12898_13_gram50_left_eq box12898_13_gram50_right_eq box12898_13_gram51_checked box12898_13_gram56_checked

def box12898_13_gram46 : Tree 12 := .split 2 0x93b8b387 6 7 (39012147960655) box12898_13_gram47 box12898_13_gram50
private theorem box12898_13_gram46_checked : box12898_13_gram46.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram46_run box12898_13_gram46_left_eq box12898_13_gram46_right_eq box12898_13_gram47_checked box12898_13_gram50_checked

def box12898_13_gram40 : Tree 12 := .split 1 0x61a7 7 8 (138592707811007) box12898_13_gram41 box12898_13_gram46
theorem box12898_13_gram40_checked : box12898_13_gram40.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram40_run box12898_13_gram40_left_eq box12898_13_gram40_right_eq box12898_13_gram41_checked box12898_13_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
