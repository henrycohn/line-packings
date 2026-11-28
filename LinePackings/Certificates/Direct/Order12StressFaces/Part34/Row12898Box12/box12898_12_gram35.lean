module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box12.Bounds

/-! # Gram checks for row 12898 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12898_12_gram35_run : box12898_12_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_12_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_12_gram1_right

private def box12898_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram1_right 0 0 6 7 (72088758595503) false).map Grid.toRows)
private def box12898_12_gram35_left : Option (Grid 12) := box12898_12_gram35_leftRows.map Grid.ofRows
private theorem box12898_12_gram35_left_eq : splitChild? row12898Orientation.signs box12898_12_gram1_right 0 0 6 7 (72088758595503) false = box12898_12_gram35_left := by decide +kernel

private def box12898_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram1_right 0 0 6 7 (72088758595503) true).map Grid.toRows)
private def box12898_12_gram35_right : Option (Grid 12) := box12898_12_gram35_rightRows.map Grid.ofRows
private theorem box12898_12_gram35_right_eq : splitChild? row12898Orientation.signs box12898_12_gram1_right 0 0 6 7 (72088758595503) true = box12898_12_gram35_right := by decide +kernel

private theorem box12898_12_gram36_run : box12898_12_gram35_left.bind (run row12898Orientation.signs 0 0x0) = box12898_12_gram35_left :=
  run_from_zero row12898Orientation.signs 0 box12898_12_gram35_left

private def box12898_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram35_left 0 0 7 8 (160423391992112) false).map Grid.toRows)
private def box12898_12_gram36_left : Option (Grid 12) := box12898_12_gram36_leftRows.map Grid.ofRows
private theorem box12898_12_gram36_left_eq : splitChild? row12898Orientation.signs box12898_12_gram35_left 0 0 7 8 (160423391992112) false = box12898_12_gram36_left := by decide +kernel

private def box12898_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram35_left 0 0 7 8 (160423391992112) true).map Grid.toRows)
private def box12898_12_gram36_right : Option (Grid 12) := box12898_12_gram36_rightRows.map Grid.ofRows
private theorem box12898_12_gram36_right_eq : splitChild? row12898Orientation.signs box12898_12_gram35_left 0 0 7 8 (160423391992112) true = box12898_12_gram36_right := by decide +kernel

private def box12898_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram36_left.bind (run row12898Orientation.signs 1 0x8173))).map Grid.toRows)
private def box12898_12_gram37_run0 : Option (Grid 12) := box12898_12_gram37_run0Rows.map Grid.ofRows
private theorem box12898_12_gram37_run0_eq : (box12898_12_gram36_left.bind (run row12898Orientation.signs 1 0x8173)) = box12898_12_gram37_run0 := by decide +kernel

private theorem box12898_12_gram37_run : box12898_12_gram36_left.bind (run row12898Orientation.signs 1 0x8173) = box12898_12_gram37_run0 :=
  box12898_12_gram37_run0_eq

private def box12898_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram37_run0 0 0 6 7 (49338460039980) false).map Grid.toRows)
private def box12898_12_gram37_left : Option (Grid 12) := box12898_12_gram37_leftRows.map Grid.ofRows
private theorem box12898_12_gram37_left_eq : splitChild? row12898Orientation.signs box12898_12_gram37_run0 0 0 6 7 (49338460039980) false = box12898_12_gram37_left := by decide +kernel

private def box12898_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram37_run0 0 0 6 7 (49338460039980) true).map Grid.toRows)
private def box12898_12_gram37_right : Option (Grid 12) := box12898_12_gram37_rightRows.map Grid.ofRows
private theorem box12898_12_gram37_right_eq : splitChild? row12898Orientation.signs box12898_12_gram37_run0 0 0 6 7 (49338460039980) true = box12898_12_gram37_right := by decide +kernel

private def box12898_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram37_left.bind (run row12898Orientation.signs 1 0x61a7))).map Grid.toRows)
private def box12898_12_gram38_run0 : Option (Grid 12) := box12898_12_gram38_run0Rows.map Grid.ofRows
private theorem box12898_12_gram38_run0_eq : (box12898_12_gram37_left.bind (run row12898Orientation.signs 1 0x61a7)) = box12898_12_gram38_run0 := by decide +kernel

private theorem box12898_12_gram38_run : box12898_12_gram37_left.bind (run row12898Orientation.signs 1 0x61a7) = box12898_12_gram38_run0 :=
  box12898_12_gram38_run0_eq

private def box12898_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram38_run0 0 0 7 8 (138794929577721) false).map Grid.toRows)
private def box12898_12_gram38_left : Option (Grid 12) := box12898_12_gram38_leftRows.map Grid.ofRows
private theorem box12898_12_gram38_left_eq : splitChild? row12898Orientation.signs box12898_12_gram38_run0 0 0 7 8 (138794929577721) false = box12898_12_gram38_left := by decide +kernel

private def box12898_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram38_run0 0 0 7 8 (138794929577721) true).map Grid.toRows)
private def box12898_12_gram38_right : Option (Grid 12) := box12898_12_gram38_rightRows.map Grid.ofRows
private theorem box12898_12_gram38_right_eq : splitChild? row12898Orientation.signs box12898_12_gram38_run0 0 0 7 8 (138794929577721) true = box12898_12_gram38_right := by decide +kernel

private def box12898_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram38_left.bind (run row12898Orientation.signs 3 0x978393b8b387))).map Grid.toRows)
private def box12898_12_gram39_run0 : Option (Grid 12) := box12898_12_gram39_run0Rows.map Grid.ofRows
private theorem box12898_12_gram39_run0_eq : (box12898_12_gram38_left.bind (run row12898Orientation.signs 3 0x978393b8b387)) = box12898_12_gram39_run0 := by decide +kernel

private theorem box12898_12_gram39_run : box12898_12_gram38_left.bind (run row12898Orientation.signs 3 0x978393b8b387) = box12898_12_gram39_run0 :=
  box12898_12_gram39_run0_eq

private def box12898_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram39_run0 0 0 6 7 (37963310762219) false).map Grid.toRows)
private def box12898_12_gram39_left : Option (Grid 12) := box12898_12_gram39_leftRows.map Grid.ofRows
private theorem box12898_12_gram39_left_eq : splitChild? row12898Orientation.signs box12898_12_gram39_run0 0 0 6 7 (37963310762219) false = box12898_12_gram39_left := by decide +kernel

private def box12898_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram39_run0 0 0 6 7 (37963310762219) true).map Grid.toRows)
private def box12898_12_gram39_right : Option (Grid 12) := box12898_12_gram39_rightRows.map Grid.ofRows
private theorem box12898_12_gram39_right_eq : splitChild? row12898Orientation.signs box12898_12_gram39_run0 0 0 6 7 (37963310762219) true = box12898_12_gram39_right := by decide +kernel

private def box12898_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram39_left.bind (run row12898Orientation.signs 32 0x82b7827672b5b295b273827372637592321072b9b297927621767263716361722130321061972176726371633260213060986197907661949031649884969176619464a364988496a37693769176619464a37063917275b972b963b861a7b68772a69786a376b673))).map Grid.toRows)
private def box12898_12_gram40_run0 : Option (Grid 12) := box12898_12_gram40_run0Rows.map Grid.ofRows
private theorem box12898_12_gram40_run0_eq : (box12898_12_gram39_left.bind (run row12898Orientation.signs 32 0x82b7827672b5b295b273827372637592321072b9b297927621767263716361722130321061972176726371633260213060986197907661949031649884969176619464a364988496a37693769176619464a37063917275b972b963b861a7b68772a69786a376b673)) = box12898_12_gram40_run0 := by decide +kernel

private def box12898_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram40_run0.bind (run row12898Orientation.signs 20 0x82b7827672b5b295b273827372637592321072b9b297927621767263716361722130321061972176))).map Grid.toRows)
private def box12898_12_gram40_run32 : Option (Grid 12) := box12898_12_gram40_run32Rows.map Grid.ofRows
private theorem box12898_12_gram40_run32_eq : (box12898_12_gram40_run0.bind (run row12898Orientation.signs 20 0x82b7827672b5b295b273827372637592321072b9b297927621767263716361722130321061972176)) = box12898_12_gram40_run32 := by decide +kernel

private theorem box12898_12_gram40_run : box12898_12_gram39_left.bind (run row12898Orientation.signs 52 0x82b7827672b5b295b273827372637592321072b9b297927621767263716361722130321061972176726371633260213060986197907661949031649884969176619464a364988496a37693769176619464a37063917275b972b963b861a7b68772a69786a376b673) = box12898_12_gram40_run32 :=
  run_from_eq row12898Orientation.signs 32 20 0x82b7827672b5b295b273827372637592321072b9b297927621767263716361722130321061972176726371633260213060986197907661949031649884969176619464a364988496a37693769176619464a37063917275b972b963b861a7b68772a69786a376b673 box12898_12_gram40_run0_eq (box12898_12_gram40_run32_eq)

def box12898_12_gram40 : Tree 12 := .close 52 0x82b7827672b5b295b273827372637592321072b9b297927621767263716361722130321061972176726371633260213060986197907661949031649884969176619464a364988496a37693769176619464a37063917275b972b963b861a7b68772a69786a376b673
private theorem box12898_12_gram40_checked : box12898_12_gram40.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram40_run (by decide +kernel)

private def box12898_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram39_right.bind (run row12898Orientation.signs 1 0xb673))).map Grid.toRows)
private def box12898_12_gram41_run0 : Option (Grid 12) := box12898_12_gram41_run0Rows.map Grid.ofRows
private theorem box12898_12_gram41_run0_eq : (box12898_12_gram39_right.bind (run row12898Orientation.signs 1 0xb673)) = box12898_12_gram41_run0 := by decide +kernel

private theorem box12898_12_gram41_run : box12898_12_gram39_right.bind (run row12898Orientation.signs 1 0xb673) = box12898_12_gram41_run0 :=
  box12898_12_gram41_run0_eq

private def box12898_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram41_run0 0 0 7 8 (127980698370526) false).map Grid.toRows)
private def box12898_12_gram41_left : Option (Grid 12) := box12898_12_gram41_leftRows.map Grid.ofRows
private theorem box12898_12_gram41_left_eq : splitChild? row12898Orientation.signs box12898_12_gram41_run0 0 0 7 8 (127980698370526) false = box12898_12_gram41_left := by decide +kernel

private def box12898_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram41_run0 0 0 7 8 (127980698370526) true).map Grid.toRows)
private def box12898_12_gram41_right : Option (Grid 12) := box12898_12_gram41_rightRows.map Grid.ofRows
private theorem box12898_12_gram41_right_eq : splitChild? row12898Orientation.signs box12898_12_gram41_run0 0 0 7 8 (127980698370526) true = box12898_12_gram41_right := by decide +kernel

private def box12898_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram41_left.bind (run row12898Orientation.signs 27 0x32b882b7b29572958273b2637263321075b972b9219782b697a6b986a976927672957183b67372638163613075b963b8b687b3879786))).map Grid.toRows)
private def box12898_12_gram42_run0 : Option (Grid 12) := box12898_12_gram42_run0Rows.map Grid.ofRows
private theorem box12898_12_gram42_run0_eq : (box12898_12_gram41_left.bind (run row12898Orientation.signs 27 0x32b882b7b29572958273b2637263321075b972b9219782b697a6b986a976927672957183b67372638163613075b963b8b687b3879786)) = box12898_12_gram42_run0 := by decide +kernel

private theorem box12898_12_gram42_run : box12898_12_gram41_left.bind (run row12898Orientation.signs 27 0x32b882b7b29572958273b2637263321075b972b9219782b697a6b986a976927672957183b67372638163613075b963b8b687b3879786) = box12898_12_gram42_run0 :=
  box12898_12_gram42_run0_eq

def box12898_12_gram42 : Tree 12 := .close 27 0x32b882b7b29572958273b2637263321075b972b9219782b697a6b986a976927672957183b67372638163613075b963b8b687b3879786
private theorem box12898_12_gram42_checked : box12898_12_gram42.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram42_run (by decide +kernel)

private def box12898_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram41_right.bind (run row12898Orientation.signs 17 0xb632321021979276b263726332102197726372b963b8b68797869783b67393b8b387))).map Grid.toRows)
private def box12898_12_gram43_run0 : Option (Grid 12) := box12898_12_gram43_run0Rows.map Grid.ofRows
private theorem box12898_12_gram43_run0_eq : (box12898_12_gram41_right.bind (run row12898Orientation.signs 17 0xb632321021979276b263726332102197726372b963b8b68797869783b67393b8b387)) = box12898_12_gram43_run0 := by decide +kernel

private theorem box12898_12_gram43_run : box12898_12_gram41_right.bind (run row12898Orientation.signs 17 0xb632321021979276b263726332102197726372b963b8b68797869783b67393b8b387) = box12898_12_gram43_run0 :=
  box12898_12_gram43_run0_eq

def box12898_12_gram43 : Tree 12 := .close 17 0xb632321021979276b263726332102197726372b963b8b68797869783b67393b8b387
private theorem box12898_12_gram43_checked : box12898_12_gram43.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram43_run (by decide +kernel)

def box12898_12_gram41 : Tree 12 := .split 1 0xb673 7 8 (127980698370526) box12898_12_gram42 box12898_12_gram43
private theorem box12898_12_gram41_checked : box12898_12_gram41.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram41_run box12898_12_gram41_left_eq box12898_12_gram41_right_eq box12898_12_gram42_checked box12898_12_gram43_checked

def box12898_12_gram39 : Tree 12 := .split 3 0x978393b8b387 6 7 (37963310762219) box12898_12_gram40 box12898_12_gram41
private theorem box12898_12_gram39_checked : box12898_12_gram39.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram39_run box12898_12_gram39_left_eq box12898_12_gram39_right_eq box12898_12_gram40_checked box12898_12_gram41_checked

private def box12898_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram38_right.bind (run row12898Orientation.signs 2 0x93b8b387))).map Grid.toRows)
private def box12898_12_gram44_run0 : Option (Grid 12) := box12898_12_gram44_run0Rows.map Grid.ofRows
private theorem box12898_12_gram44_run0_eq : (box12898_12_gram38_right.bind (run row12898Orientation.signs 2 0x93b8b387)) = box12898_12_gram44_run0 := by decide +kernel

private theorem box12898_12_gram44_run : box12898_12_gram38_right.bind (run row12898Orientation.signs 2 0x93b8b387) = box12898_12_gram44_run0 :=
  box12898_12_gram44_run0_eq

private def box12898_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram44_run0 0 0 6 7 (37963310762219) false).map Grid.toRows)
private def box12898_12_gram44_left : Option (Grid 12) := box12898_12_gram44_leftRows.map Grid.ofRows
private theorem box12898_12_gram44_left_eq : splitChild? row12898Orientation.signs box12898_12_gram44_run0 0 0 6 7 (37963310762219) false = box12898_12_gram44_left := by decide +kernel

private def box12898_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram44_run0 0 0 6 7 (37963310762219) true).map Grid.toRows)
private def box12898_12_gram44_right : Option (Grid 12) := box12898_12_gram44_rightRows.map Grid.ofRows
private theorem box12898_12_gram44_right_eq : splitChild? row12898Orientation.signs box12898_12_gram44_run0 0 0 6 7 (37963310762219) true = box12898_12_gram44_right := by decide +kernel

private def box12898_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram44_left.bind (run row12898Orientation.signs 22 0x6498937691766194978372b984969376917661949783917272b964988496937664a3978361a772a69786a376))).map Grid.toRows)
private def box12898_12_gram45_run0 : Option (Grid 12) := box12898_12_gram45_run0Rows.map Grid.ofRows
private theorem box12898_12_gram45_run0_eq : (box12898_12_gram44_left.bind (run row12898Orientation.signs 22 0x6498937691766194978372b984969376917661949783917272b964988496937664a3978361a772a69786a376)) = box12898_12_gram45_run0 := by decide +kernel

private theorem box12898_12_gram45_run : box12898_12_gram44_left.bind (run row12898Orientation.signs 22 0x6498937691766194978372b984969376917661949783917272b964988496937664a3978361a772a69786a376) = box12898_12_gram45_run0 :=
  box12898_12_gram45_run0_eq

private def box12898_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram45_run0 0 0 7 8 (149609160784916) false).map Grid.toRows)
private def box12898_12_gram45_left : Option (Grid 12) := box12898_12_gram45_leftRows.map Grid.ofRows
private theorem box12898_12_gram45_left_eq : splitChild? row12898Orientation.signs box12898_12_gram45_run0 0 0 7 8 (149609160784916) false = box12898_12_gram45_left := by decide +kernel

private def box12898_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram45_run0 0 0 7 8 (149609160784916) true).map Grid.toRows)
private def box12898_12_gram45_right : Option (Grid 12) := box12898_12_gram45_rightRows.map Grid.ofRows
private theorem box12898_12_gram45_right_eq : splitChild? row12898Orientation.signs box12898_12_gram45_run0 0 0 7 8 (149609160784916) true = box12898_12_gram45_right := by decide +kernel

private def box12898_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram45_left.bind (run row12898Orientation.signs 16 0x932121303210937692769176217672632130321072b961972197638797866194))).map Grid.toRows)
private def box12898_12_gram46_run0 : Option (Grid 12) := box12898_12_gram46_run0Rows.map Grid.ofRows
private theorem box12898_12_gram46_run0_eq : (box12898_12_gram45_left.bind (run row12898Orientation.signs 16 0x932121303210937692769176217672632130321072b961972197638797866194)) = box12898_12_gram46_run0 := by decide +kernel

private theorem box12898_12_gram46_run : box12898_12_gram45_left.bind (run row12898Orientation.signs 16 0x932121303210937692769176217672632130321072b961972197638797866194) = box12898_12_gram46_run0 :=
  box12898_12_gram46_run0_eq

def box12898_12_gram46 : Tree 12 := .close 16 0x932121303210937692769176217672632130321072b961972197638797866194
private theorem box12898_12_gram46_checked : box12898_12_gram46.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram46_run (by decide +kernel)

private def box12898_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram45_right.bind (run row12898Orientation.signs 20 0x76212130321072b9619792762176978372632130321072b921a69376a27661979786917661949783))).map Grid.toRows)
private def box12898_12_gram47_run0 : Option (Grid 12) := box12898_12_gram47_run0Rows.map Grid.ofRows
private theorem box12898_12_gram47_run0_eq : (box12898_12_gram45_right.bind (run row12898Orientation.signs 20 0x76212130321072b9619792762176978372632130321072b921a69376a27661979786917661949783)) = box12898_12_gram47_run0 := by decide +kernel

private theorem box12898_12_gram47_run : box12898_12_gram45_right.bind (run row12898Orientation.signs 20 0x76212130321072b9619792762176978372632130321072b921a69376a27661979786917661949783) = box12898_12_gram47_run0 :=
  box12898_12_gram47_run0_eq

def box12898_12_gram47 : Tree 12 := .close 20 0x76212130321072b9619792762176978372632130321072b921a69376a27661979786917661949783
private theorem box12898_12_gram47_checked : box12898_12_gram47.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram47_run (by decide +kernel)

def box12898_12_gram45 : Tree 12 := .split 22 0x6498937691766194978372b984969376917661949783917272b964988496937664a3978361a772a69786a376 7 8 (149609160784916) box12898_12_gram46 box12898_12_gram47
private theorem box12898_12_gram45_checked : box12898_12_gram45.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram45_run box12898_12_gram45_left_eq box12898_12_gram45_right_eq box12898_12_gram46_checked box12898_12_gram47_checked

private def box12898_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram44_right.bind (run row12898Orientation.signs 3 0x849664a39786))).map Grid.toRows)
private def box12898_12_gram48_run0 : Option (Grid 12) := box12898_12_gram48_run0Rows.map Grid.ofRows
private theorem box12898_12_gram48_run0_eq : (box12898_12_gram44_right.bind (run row12898Orientation.signs 3 0x849664a39786)) = box12898_12_gram48_run0 := by decide +kernel

private theorem box12898_12_gram48_run : box12898_12_gram44_right.bind (run row12898Orientation.signs 3 0x849664a39786) = box12898_12_gram48_run0 :=
  box12898_12_gram48_run0_eq

private def box12898_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram48_run0 0 0 7 8 (149609160784916) false).map Grid.toRows)
private def box12898_12_gram48_left : Option (Grid 12) := box12898_12_gram48_leftRows.map Grid.ofRows
private theorem box12898_12_gram48_left_eq : splitChild? row12898Orientation.signs box12898_12_gram48_run0 0 0 7 8 (149609160784916) false = box12898_12_gram48_left := by decide +kernel

private def box12898_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram48_run0 0 0 7 8 (149609160784916) true).map Grid.toRows)
private def box12898_12_gram48_right : Option (Grid 12) := box12898_12_gram48_rightRows.map Grid.ofRows
private theorem box12898_12_gram48_right_eq : splitChild? row12898Orientation.signs box12898_12_gram48_run0 0 0 7 8 (149609160784916) true = box12898_12_gram48_right := by decide +kernel

private def box12898_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram48_left.bind (run row12898Orientation.signs 6 0x978372b9b387937697838173))).map Grid.toRows)
private def box12898_12_gram49_run0 : Option (Grid 12) := box12898_12_gram49_run0Rows.map Grid.ofRows
private theorem box12898_12_gram49_run0_eq : (box12898_12_gram48_left.bind (run row12898Orientation.signs 6 0x978372b9b387937697838173)) = box12898_12_gram49_run0 := by decide +kernel

private theorem box12898_12_gram49_run : box12898_12_gram48_left.bind (run row12898Orientation.signs 6 0x978372b9b387937697838173) = box12898_12_gram49_run0 :=
  box12898_12_gram49_run0_eq

private def box12898_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram49_run0 0 0 6 7 (43650885401099) false).map Grid.toRows)
private def box12898_12_gram49_left : Option (Grid 12) := box12898_12_gram49_leftRows.map Grid.ofRows
private theorem box12898_12_gram49_left_eq : splitChild? row12898Orientation.signs box12898_12_gram49_run0 0 0 6 7 (43650885401099) false = box12898_12_gram49_left := by decide +kernel

private def box12898_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram49_run0 0 0 6 7 (43650885401099) true).map Grid.toRows)
private def box12898_12_gram49_right : Option (Grid 12) := box12898_12_gram49_rightRows.map Grid.ofRows
private theorem box12898_12_gram49_right_eq : splitChild? row12898Orientation.signs box12898_12_gram49_run0 0 0 6 7 (43650885401099) true = box12898_12_gram49_right := by decide +kernel

private def box12898_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram49_left.bind (run row12898Orientation.signs 9 0x3120219792767263321072b9219772a69786))).map Grid.toRows)
private def box12898_12_gram50_run0 : Option (Grid 12) := box12898_12_gram50_run0Rows.map Grid.ofRows
private theorem box12898_12_gram50_run0_eq : (box12898_12_gram49_left.bind (run row12898Orientation.signs 9 0x3120219792767263321072b9219772a69786)) = box12898_12_gram50_run0 := by decide +kernel

private theorem box12898_12_gram50_run : box12898_12_gram49_left.bind (run row12898Orientation.signs 9 0x3120219792767263321072b9219772a69786) = box12898_12_gram50_run0 :=
  box12898_12_gram50_run0_eq

def box12898_12_gram50 : Tree 12 := .close 9 0x3120219792767263321072b9219772a69786
private theorem box12898_12_gram50_checked : box12898_12_gram50.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram50_run (by decide +kernel)

private def box12898_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram49_right.bind (run row12898Orientation.signs 32 0x31202197927672633210217672633210217661976198917661989176619891766198917661989176619464a381a39183a3769376978372b963b8b68772a69786a8769376))).map Grid.toRows)
private def box12898_12_gram51_run0 : Option (Grid 12) := box12898_12_gram51_run0Rows.map Grid.ofRows
private theorem box12898_12_gram51_run0_eq : (box12898_12_gram49_right.bind (run row12898Orientation.signs 32 0x31202197927672633210217672633210217661976198917661989176619891766198917661989176619464a381a39183a3769376978372b963b8b68772a69786a8769376)) = box12898_12_gram51_run0 := by decide +kernel

private def box12898_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram51_run0.bind (run row12898Orientation.signs 2 0x31202197))).map Grid.toRows)
private def box12898_12_gram51_run32 : Option (Grid 12) := box12898_12_gram51_run32Rows.map Grid.ofRows
private theorem box12898_12_gram51_run32_eq : (box12898_12_gram51_run0.bind (run row12898Orientation.signs 2 0x31202197)) = box12898_12_gram51_run32 := by decide +kernel

private theorem box12898_12_gram51_run : box12898_12_gram49_right.bind (run row12898Orientation.signs 34 0x31202197927672633210217672633210217661976198917661989176619891766198917661989176619464a381a39183a3769376978372b963b8b68772a69786a8769376) = box12898_12_gram51_run32 :=
  run_from_eq row12898Orientation.signs 32 2 0x31202197927672633210217672633210217661976198917661989176619891766198917661989176619464a381a39183a3769376978372b963b8b68772a69786a8769376 box12898_12_gram51_run0_eq (box12898_12_gram51_run32_eq)

def box12898_12_gram51 : Tree 12 := .close 34 0x31202197927672633210217672633210217661976198917661989176619891766198917661989176619464a381a39183a3769376978372b963b8b68772a69786a8769376
private theorem box12898_12_gram51_checked : box12898_12_gram51.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram51_run (by decide +kernel)

def box12898_12_gram49 : Tree 12 := .split 6 0x978372b9b387937697838173 6 7 (43650885401099) box12898_12_gram50 box12898_12_gram51
private theorem box12898_12_gram49_checked : box12898_12_gram49.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram49_run box12898_12_gram49_left_eq box12898_12_gram49_right_eq box12898_12_gram50_checked box12898_12_gram51_checked

private def box12898_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram48_right.bind (run row12898Orientation.signs 32 0x312021767263321021767263213032106197917661942130321064a8649821978496917661949783918372b964a86498849693767295978363b864a893b7b687b3879786a876))).map Grid.toRows)
private def box12898_12_gram52_run0 : Option (Grid 12) := box12898_12_gram52_run0Rows.map Grid.ofRows
private theorem box12898_12_gram52_run0_eq : (box12898_12_gram48_right.bind (run row12898Orientation.signs 32 0x312021767263321021767263213032106197917661942130321064a8649821978496917661949783918372b964a86498849693767295978363b864a893b7b687b3879786a876)) = box12898_12_gram52_run0 := by decide +kernel

private def box12898_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram52_run0.bind (run row12898Orientation.signs 3 0x312021767263))).map Grid.toRows)
private def box12898_12_gram52_run32 : Option (Grid 12) := box12898_12_gram52_run32Rows.map Grid.ofRows
private theorem box12898_12_gram52_run32_eq : (box12898_12_gram52_run0.bind (run row12898Orientation.signs 3 0x312021767263)) = box12898_12_gram52_run32 := by decide +kernel

private theorem box12898_12_gram52_run : box12898_12_gram48_right.bind (run row12898Orientation.signs 35 0x312021767263321021767263213032106197917661942130321064a8649821978496917661949783918372b964a86498849693767295978363b864a893b7b687b3879786a876) = box12898_12_gram52_run32 :=
  run_from_eq row12898Orientation.signs 32 3 0x312021767263321021767263213032106197917661942130321064a8649821978496917661949783918372b964a86498849693767295978363b864a893b7b687b3879786a876 box12898_12_gram52_run0_eq (box12898_12_gram52_run32_eq)

def box12898_12_gram52 : Tree 12 := .close 35 0x312021767263321021767263213032106197917661942130321064a8649821978496917661949783918372b964a86498849693767295978363b864a893b7b687b3879786a876
private theorem box12898_12_gram52_checked : box12898_12_gram52.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram52_run (by decide +kernel)

def box12898_12_gram48 : Tree 12 := .split 3 0x849664a39786 7 8 (149609160784916) box12898_12_gram49 box12898_12_gram52
private theorem box12898_12_gram48_checked : box12898_12_gram48.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram48_run box12898_12_gram48_left_eq box12898_12_gram48_right_eq box12898_12_gram49_checked box12898_12_gram52_checked

def box12898_12_gram44 : Tree 12 := .split 2 0x93b8b387 6 7 (37963310762219) box12898_12_gram45 box12898_12_gram48
private theorem box12898_12_gram44_checked : box12898_12_gram44.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram44_run box12898_12_gram44_left_eq box12898_12_gram44_right_eq box12898_12_gram45_checked box12898_12_gram48_checked

def box12898_12_gram38 : Tree 12 := .split 1 0x61a7 7 8 (138794929577721) box12898_12_gram39 box12898_12_gram44
private theorem box12898_12_gram38_checked : box12898_12_gram38.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram38_run box12898_12_gram38_left_eq box12898_12_gram38_right_eq box12898_12_gram39_checked box12898_12_gram44_checked

private theorem box12898_12_gram53_run : box12898_12_gram37_right.bind (run row12898Orientation.signs 0 0x0) = box12898_12_gram37_right :=
  run_from_zero row12898Orientation.signs 0 box12898_12_gram37_right

private def box12898_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram37_right 0 0 7 8 (138794929577721) false).map Grid.toRows)
private def box12898_12_gram53_left : Option (Grid 12) := box12898_12_gram53_leftRows.map Grid.ofRows
private theorem box12898_12_gram53_left_eq : splitChild? row12898Orientation.signs box12898_12_gram37_right 0 0 7 8 (138794929577721) false = box12898_12_gram53_left := by decide +kernel

private def box12898_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram37_right 0 0 7 8 (138794929577721) true).map Grid.toRows)
private def box12898_12_gram53_right : Option (Grid 12) := box12898_12_gram53_rightRows.map Grid.ofRows
private theorem box12898_12_gram53_right_eq : splitChild? row12898Orientation.signs box12898_12_gram37_right 0 0 7 8 (138794929577721) true = box12898_12_gram53_right := by decide +kernel

private def box12898_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram53_left.bind (run row12898Orientation.signs 1 0x8173))).map Grid.toRows)
private def box12898_12_gram54_run0 : Option (Grid 12) := box12898_12_gram54_run0Rows.map Grid.ofRows
private theorem box12898_12_gram54_run0_eq : (box12898_12_gram53_left.bind (run row12898Orientation.signs 1 0x8173)) = box12898_12_gram54_run0 := by decide +kernel

private theorem box12898_12_gram54_run : box12898_12_gram53_left.bind (run row12898Orientation.signs 1 0x8173) = box12898_12_gram54_run0 :=
  box12898_12_gram54_run0_eq

private def box12898_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram54_run0 0 0 6 7 (60713609317741) false).map Grid.toRows)
private def box12898_12_gram54_left : Option (Grid 12) := box12898_12_gram54_leftRows.map Grid.ofRows
private theorem box12898_12_gram54_left_eq : splitChild? row12898Orientation.signs box12898_12_gram54_run0 0 0 6 7 (60713609317741) false = box12898_12_gram54_left := by decide +kernel

private def box12898_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram54_run0 0 0 6 7 (60713609317741) true).map Grid.toRows)
private def box12898_12_gram54_right : Option (Grid 12) := box12898_12_gram54_rightRows.map Grid.ofRows
private theorem box12898_12_gram54_right_eq : splitChild? row12898Orientation.signs box12898_12_gram54_run0 0 0 6 7 (60713609317741) true = box12898_12_gram54_right := by decide +kernel

private def box12898_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram54_left.bind (run row12898Orientation.signs 1 0x9786))).map Grid.toRows)
private def box12898_12_gram55_run0 : Option (Grid 12) := box12898_12_gram55_run0Rows.map Grid.ofRows
private theorem box12898_12_gram55_run0_eq : (box12898_12_gram54_left.bind (run row12898Orientation.signs 1 0x9786)) = box12898_12_gram55_run0 := by decide +kernel

private theorem box12898_12_gram55_run : box12898_12_gram54_left.bind (run row12898Orientation.signs 1 0x9786) = box12898_12_gram55_run0 :=
  box12898_12_gram55_run0_eq

private def box12898_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram55_run0 0 0 7 8 (127980698370526) false).map Grid.toRows)
private def box12898_12_gram55_left : Option (Grid 12) := box12898_12_gram55_leftRows.map Grid.ofRows
private theorem box12898_12_gram55_left_eq : splitChild? row12898Orientation.signs box12898_12_gram55_run0 0 0 7 8 (127980698370526) false = box12898_12_gram55_left := by decide +kernel

private def box12898_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram55_run0 0 0 7 8 (127980698370526) true).map Grid.toRows)
private def box12898_12_gram55_right : Option (Grid 12) := box12898_12_gram55_rightRows.map Grid.ofRows
private theorem box12898_12_gram55_right_eq : splitChild? row12898Orientation.signs box12898_12_gram55_run0 0 0 7 8 (127980698370526) true = box12898_12_gram55_right := by decide +kernel

private def box12898_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram55_left.bind (run row12898Orientation.signs 32 0x93212130321093b7219793769276917672956183726361722130321075b972b9219797a6b986a97681a3726372b963b8b6879786a3769783b673613093b7b3876387))).map Grid.toRows)
private def box12898_12_gram56_run0 : Option (Grid 12) := box12898_12_gram56_run0Rows.map Grid.ofRows
private theorem box12898_12_gram56_run0_eq : (box12898_12_gram55_left.bind (run row12898Orientation.signs 32 0x93212130321093b7219793769276917672956183726361722130321075b972b9219797a6b986a97681a3726372b963b8b6879786a3769783b673613093b7b3876387)) = box12898_12_gram56_run0 := by decide +kernel

private def box12898_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram56_run0.bind (run row12898Orientation.signs 1 0x9321))).map Grid.toRows)
private def box12898_12_gram56_run32 : Option (Grid 12) := box12898_12_gram56_run32Rows.map Grid.ofRows
private theorem box12898_12_gram56_run32_eq : (box12898_12_gram56_run0.bind (run row12898Orientation.signs 1 0x9321)) = box12898_12_gram56_run32 := by decide +kernel

private theorem box12898_12_gram56_run : box12898_12_gram55_left.bind (run row12898Orientation.signs 33 0x93212130321093b7219793769276917672956183726361722130321075b972b9219797a6b986a97681a3726372b963b8b6879786a3769783b673613093b7b3876387) = box12898_12_gram56_run32 :=
  run_from_eq row12898Orientation.signs 32 1 0x93212130321093b7219793769276917672956183726361722130321075b972b9219797a6b986a97681a3726372b963b8b6879786a3769783b673613093b7b3876387 box12898_12_gram56_run0_eq (box12898_12_gram56_run32_eq)

def box12898_12_gram56 : Tree 12 := .close 33 0x93212130321093b7219793769276917672956183726361722130321075b972b9219797a6b986a97681a3726372b963b8b6879786a3769783b673613093b7b3876387
private theorem box12898_12_gram56_checked : box12898_12_gram56.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram56_run (by decide +kernel)

private def box12898_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram55_right.bind (run row12898Orientation.signs 11 0x72b9978393769783937697839376978393b7b3879786))).map Grid.toRows)
private def box12898_12_gram57_run0 : Option (Grid 12) := box12898_12_gram57_run0Rows.map Grid.ofRows
private theorem box12898_12_gram57_run0_eq : (box12898_12_gram55_right.bind (run row12898Orientation.signs 11 0x72b9978393769783937697839376978393b7b3879786)) = box12898_12_gram57_run0 := by decide +kernel

private theorem box12898_12_gram57_run : box12898_12_gram55_right.bind (run row12898Orientation.signs 11 0x72b9978393769783937697839376978393b7b3879786) = box12898_12_gram57_run0 :=
  box12898_12_gram57_run0_eq

private def box12898_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram57_run0 0 0 6 7 (55026034678860) false).map Grid.toRows)
private def box12898_12_gram57_left : Option (Grid 12) := box12898_12_gram57_leftRows.map Grid.ofRows
private theorem box12898_12_gram57_left_eq : splitChild? row12898Orientation.signs box12898_12_gram57_run0 0 0 6 7 (55026034678860) false = box12898_12_gram57_left := by decide +kernel

private def box12898_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram57_run0 0 0 6 7 (55026034678860) true).map Grid.toRows)
private def box12898_12_gram57_right : Option (Grid 12) := box12898_12_gram57_rightRows.map Grid.ofRows
private theorem box12898_12_gram57_right_eq : splitChild? row12898Orientation.signs box12898_12_gram57_run0 0 0 6 7 (55026034678860) true = box12898_12_gram57_right := by decide +kernel

private def box12898_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram57_left.bind (run row12898Orientation.signs 26 0x65b3b653536265325320321053b9639853b7659721979376927672632130321075b972b963b893b7b6972197b687638772a69786))).map Grid.toRows)
private def box12898_12_gram58_run0 : Option (Grid 12) := box12898_12_gram58_run0Rows.map Grid.ofRows
private theorem box12898_12_gram58_run0_eq : (box12898_12_gram57_left.bind (run row12898Orientation.signs 26 0x65b3b653536265325320321053b9639853b7659721979376927672632130321075b972b963b893b7b6972197b687638772a69786)) = box12898_12_gram58_run0 := by decide +kernel

private theorem box12898_12_gram58_run : box12898_12_gram57_left.bind (run row12898Orientation.signs 26 0x65b3b653536265325320321053b9639853b7659721979376927672632130321075b972b963b893b7b6972197b687638772a69786) = box12898_12_gram58_run0 :=
  box12898_12_gram58_run0_eq

def box12898_12_gram58 : Tree 12 := .close 26 0x65b3b653536265325320321053b9639853b7659721979376927672632130321075b972b963b893b7b6972197b687638772a69786
private theorem box12898_12_gram58_checked : box12898_12_gram58.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram58_run (by decide +kernel)

private def box12898_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram57_right.bind (run row12898Orientation.signs 18 0x91766198917681a3918361839786a376729581a3978372b963b8b6879786a37693766173))).map Grid.toRows)
private def box12898_12_gram59_run0 : Option (Grid 12) := box12898_12_gram59_run0Rows.map Grid.ofRows
private theorem box12898_12_gram59_run0_eq : (box12898_12_gram57_right.bind (run row12898Orientation.signs 18 0x91766198917681a3918361839786a376729581a3978372b963b8b6879786a37693766173)) = box12898_12_gram59_run0 := by decide +kernel

private theorem box12898_12_gram59_run : box12898_12_gram57_right.bind (run row12898Orientation.signs 18 0x91766198917681a3918361839786a376729581a3978372b963b8b6879786a37693766173) = box12898_12_gram59_run0 :=
  box12898_12_gram59_run0_eq

private def box12898_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram59_run0 0 0 7 8 (133387813974123) false).map Grid.toRows)
private def box12898_12_gram59_left : Option (Grid 12) := box12898_12_gram59_leftRows.map Grid.ofRows
private theorem box12898_12_gram59_left_eq : splitChild? row12898Orientation.signs box12898_12_gram59_run0 0 0 7 8 (133387813974123) false = box12898_12_gram59_left := by decide +kernel

private def box12898_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram59_run0 0 0 7 8 (133387813974123) true).map Grid.toRows)
private def box12898_12_gram59_right : Option (Grid 12) := box12898_12_gram59_rightRows.map Grid.ofRows
private theorem box12898_12_gram59_right_eq : splitChild? row12898Orientation.signs box12898_12_gram59_run0 0 0 7 8 (133387813974123) true = box12898_12_gram59_right := by decide +kernel

private def box12898_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram59_left.bind (run row12898Orientation.signs 10 0x3120217672957263321075b96197219763879786))).map Grid.toRows)
private def box12898_12_gram60_run0 : Option (Grid 12) := box12898_12_gram60_run0Rows.map Grid.ofRows
private theorem box12898_12_gram60_run0_eq : (box12898_12_gram59_left.bind (run row12898Orientation.signs 10 0x3120217672957263321075b96197219763879786)) = box12898_12_gram60_run0 := by decide +kernel

private theorem box12898_12_gram60_run : box12898_12_gram59_left.bind (run row12898Orientation.signs 10 0x3120217672957263321075b96197219763879786) = box12898_12_gram60_run0 :=
  box12898_12_gram60_run0_eq

def box12898_12_gram60 : Tree 12 := .close 10 0x3120217672957263321075b96197219763879786
private theorem box12898_12_gram60_checked : box12898_12_gram60.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram60_run (by decide +kernel)

private def box12898_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram59_right.bind (run row12898Orientation.signs 11 0x312021767263321021767263321072b9619721979786))).map Grid.toRows)
private def box12898_12_gram61_run0 : Option (Grid 12) := box12898_12_gram61_run0Rows.map Grid.ofRows
private theorem box12898_12_gram61_run0_eq : (box12898_12_gram59_right.bind (run row12898Orientation.signs 11 0x312021767263321021767263321072b9619721979786)) = box12898_12_gram61_run0 := by decide +kernel

private theorem box12898_12_gram61_run : box12898_12_gram59_right.bind (run row12898Orientation.signs 11 0x312021767263321021767263321072b9619721979786) = box12898_12_gram61_run0 :=
  box12898_12_gram61_run0_eq

def box12898_12_gram61 : Tree 12 := .close 11 0x312021767263321021767263321072b9619721979786
private theorem box12898_12_gram61_checked : box12898_12_gram61.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram61_run (by decide +kernel)

def box12898_12_gram59 : Tree 12 := .split 18 0x91766198917681a3918361839786a376729581a3978372b963b8b6879786a37693766173 7 8 (133387813974123) box12898_12_gram60 box12898_12_gram61
private theorem box12898_12_gram59_checked : box12898_12_gram59.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram59_run box12898_12_gram59_left_eq box12898_12_gram59_right_eq box12898_12_gram60_checked box12898_12_gram61_checked

def box12898_12_gram57 : Tree 12 := .split 11 0x72b9978393769783937697839376978393b7b3879786 6 7 (55026034678860) box12898_12_gram58 box12898_12_gram59
private theorem box12898_12_gram57_checked : box12898_12_gram57.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram57_run box12898_12_gram57_left_eq box12898_12_gram57_right_eq box12898_12_gram58_checked box12898_12_gram59_checked

def box12898_12_gram55 : Tree 12 := .split 1 0x9786 7 8 (127980698370526) box12898_12_gram56 box12898_12_gram57
private theorem box12898_12_gram55_checked : box12898_12_gram55.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram55_run box12898_12_gram55_left_eq box12898_12_gram55_right_eq box12898_12_gram56_checked box12898_12_gram57_checked

private def box12898_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram54_right.bind (run row12898Orientation.signs 2 0x81a3a376))).map Grid.toRows)
private def box12898_12_gram62_run0 : Option (Grid 12) := box12898_12_gram62_run0Rows.map Grid.ofRows
private theorem box12898_12_gram62_run0_eq : (box12898_12_gram54_right.bind (run row12898Orientation.signs 2 0x81a3a376)) = box12898_12_gram62_run0 := by decide +kernel

private theorem box12898_12_gram62_run : box12898_12_gram54_right.bind (run row12898Orientation.signs 2 0x81a3a376) = box12898_12_gram62_run0 :=
  box12898_12_gram62_run0_eq

private def box12898_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram62_run0 0 0 7 8 (127980698370526) false).map Grid.toRows)
private def box12898_12_gram62_left : Option (Grid 12) := box12898_12_gram62_leftRows.map Grid.ofRows
private theorem box12898_12_gram62_left_eq : splitChild? row12898Orientation.signs box12898_12_gram62_run0 0 0 7 8 (127980698370526) false = box12898_12_gram62_left := by decide +kernel

private def box12898_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram62_run0 0 0 7 8 (127980698370526) true).map Grid.toRows)
private def box12898_12_gram62_right : Option (Grid 12) := box12898_12_gram62_rightRows.map Grid.ofRows
private theorem box12898_12_gram62_right_eq : splitChild? row12898Orientation.signs box12898_12_gram62_run0 0 0 7 8 (127980698370526) true = box12898_12_gram62_right := by decide +kernel

private def box12898_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram62_left.bind (run row12898Orientation.signs 7 0x978391b293b6b183b673b687b387))).map Grid.toRows)
private def box12898_12_gram63_run0 : Option (Grid 12) := box12898_12_gram63_run0Rows.map Grid.ofRows
private theorem box12898_12_gram63_run0_eq : (box12898_12_gram62_left.bind (run row12898Orientation.signs 7 0x978391b293b6b183b673b687b387)) = box12898_12_gram63_run0 := by decide +kernel

private theorem box12898_12_gram63_run : box12898_12_gram62_left.bind (run row12898Orientation.signs 7 0x978391b293b6b183b673b687b387) = box12898_12_gram63_run0 :=
  box12898_12_gram63_run0_eq

private def box12898_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram63_run0 0 0 6 7 (66401183956622) false).map Grid.toRows)
private def box12898_12_gram63_left : Option (Grid 12) := box12898_12_gram63_leftRows.map Grid.ofRows
private theorem box12898_12_gram63_left_eq : splitChild? row12898Orientation.signs box12898_12_gram63_run0 0 0 6 7 (66401183956622) false = box12898_12_gram63_left := by decide +kernel

private def box12898_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram63_run0 0 0 6 7 (66401183956622) true).map Grid.toRows)
private def box12898_12_gram63_right : Option (Grid 12) := box12898_12_gram63_rightRows.map Grid.ofRows
private theorem box12898_12_gram63_right_eq : splitChild? row12898Orientation.signs box12898_12_gram63_run0 0 0 6 7 (66401183956622) true = box12898_12_gram63_right := by decide +kernel

private def box12898_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram63_left.bind (run row12898Orientation.signs 22 0x3120219797a692767295a9837263321075b963b82197b687938797a6a983b673726372b993b763879786a376))).map Grid.toRows)
private def box12898_12_gram64_run0 : Option (Grid 12) := box12898_12_gram64_run0Rows.map Grid.ofRows
private theorem box12898_12_gram64_run0_eq : (box12898_12_gram63_left.bind (run row12898Orientation.signs 22 0x3120219797a692767295a9837263321075b963b82197b687938797a6a983b673726372b993b763879786a376)) = box12898_12_gram64_run0 := by decide +kernel

private theorem box12898_12_gram64_run : box12898_12_gram63_left.bind (run row12898Orientation.signs 22 0x3120219797a692767295a9837263321075b963b82197b687938797a6a983b673726372b993b763879786a376) = box12898_12_gram64_run0 :=
  box12898_12_gram64_run0_eq

def box12898_12_gram64 : Tree 12 := .close 22 0x3120219797a692767295a9837263321075b963b82197b687938797a6a983b673726372b993b763879786a376
private theorem box12898_12_gram64_checked : box12898_12_gram64.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram64_run (by decide +kernel)

private def box12898_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram63_right.bind (run row12898Orientation.signs 32 0x632121306120321021767263603260312130321072b9639893b7938797a697862176a9839783726321303210937621767295978372b961a797a69376a98397837183619893b797a681a3a98393b79786a3766173))).map Grid.toRows)
private def box12898_12_gram65_run0 : Option (Grid 12) := box12898_12_gram65_run0Rows.map Grid.ofRows
private theorem box12898_12_gram65_run0_eq : (box12898_12_gram63_right.bind (run row12898Orientation.signs 32 0x632121306120321021767263603260312130321072b9639893b7938797a697862176a9839783726321303210937621767295978372b961a797a69376a98397837183619893b797a681a3a98393b79786a3766173)) = box12898_12_gram65_run0 := by decide +kernel

private def box12898_12_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram65_run0.bind (run row12898Orientation.signs 10 0x6321213061203210217672636032603121303210))).map Grid.toRows)
private def box12898_12_gram65_run32 : Option (Grid 12) := box12898_12_gram65_run32Rows.map Grid.ofRows
private theorem box12898_12_gram65_run32_eq : (box12898_12_gram65_run0.bind (run row12898Orientation.signs 10 0x6321213061203210217672636032603121303210)) = box12898_12_gram65_run32 := by decide +kernel

private theorem box12898_12_gram65_run : box12898_12_gram63_right.bind (run row12898Orientation.signs 42 0x632121306120321021767263603260312130321072b9639893b7938797a697862176a9839783726321303210937621767295978372b961a797a69376a98397837183619893b797a681a3a98393b79786a3766173) = box12898_12_gram65_run32 :=
  run_from_eq row12898Orientation.signs 32 10 0x632121306120321021767263603260312130321072b9639893b7938797a697862176a9839783726321303210937621767295978372b961a797a69376a98397837183619893b797a681a3a98393b79786a3766173 box12898_12_gram65_run0_eq (box12898_12_gram65_run32_eq)

def box12898_12_gram65 : Tree 12 := .close 42 0x632121306120321021767263603260312130321072b9639893b7938797a697862176a9839783726321303210937621767295978372b961a797a69376a98397837183619893b797a681a3a98393b79786a3766173
private theorem box12898_12_gram65_checked : box12898_12_gram65.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram65_run (by decide +kernel)

def box12898_12_gram63 : Tree 12 := .split 7 0x978391b293b6b183b673b687b387 6 7 (66401183956622) box12898_12_gram64 box12898_12_gram65
private theorem box12898_12_gram63_checked : box12898_12_gram63.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram63_run box12898_12_gram63_left_eq box12898_12_gram63_right_eq box12898_12_gram64_checked box12898_12_gram65_checked

private def box12898_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram62_right.bind (run row12898Orientation.signs 18 0x213061a7326061989176619881a397839183a3769376978363b893b7b687b38761879786))).map Grid.toRows)
private def box12898_12_gram66_run0 : Option (Grid 12) := box12898_12_gram66_run0Rows.map Grid.ofRows
private theorem box12898_12_gram66_run0_eq : (box12898_12_gram62_right.bind (run row12898Orientation.signs 18 0x213061a7326061989176619881a397839183a3769376978363b893b7b687b38761879786)) = box12898_12_gram66_run0 := by decide +kernel

private theorem box12898_12_gram66_run : box12898_12_gram62_right.bind (run row12898Orientation.signs 18 0x213061a7326061989176619881a397839183a3769376978363b893b7b687b38761879786) = box12898_12_gram66_run0 :=
  box12898_12_gram66_run0_eq

private def box12898_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram66_run0 0 0 6 7 (66401183956622) false).map Grid.toRows)
private def box12898_12_gram66_left : Option (Grid 12) := box12898_12_gram66_leftRows.map Grid.ofRows
private theorem box12898_12_gram66_left_eq : splitChild? row12898Orientation.signs box12898_12_gram66_run0 0 0 6 7 (66401183956622) false = box12898_12_gram66_left := by decide +kernel

private def box12898_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram66_run0 0 0 6 7 (66401183956622) true).map Grid.toRows)
private def box12898_12_gram66_right : Option (Grid 12) := box12898_12_gram66_rightRows.map Grid.ofRows
private theorem box12898_12_gram66_right_eq : splitChild? row12898Orientation.signs box12898_12_gram66_run0 0 0 6 7 (66401183956622) true = box12898_12_gram66_right := by decide +kernel

private def box12898_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram66_left.bind (run row12898Orientation.signs 24 0x97527261972121303210927691762176726361722130321021767263321021767263213032102176729575b972b99786))).map Grid.toRows)
private def box12898_12_gram67_run0 : Option (Grid 12) := box12898_12_gram67_run0Rows.map Grid.ofRows
private theorem box12898_12_gram67_run0_eq : (box12898_12_gram66_left.bind (run row12898Orientation.signs 24 0x97527261972121303210927691762176726361722130321021767263321021767263213032102176729575b972b99786)) = box12898_12_gram67_run0 := by decide +kernel

private theorem box12898_12_gram67_run : box12898_12_gram66_left.bind (run row12898Orientation.signs 24 0x97527261972121303210927691762176726361722130321021767263321021767263213032102176729575b972b99786) = box12898_12_gram67_run0 :=
  box12898_12_gram67_run0_eq

def box12898_12_gram67 : Tree 12 := .close 24 0x97527261972121303210927691762176726361722130321021767263321021767263213032102176729575b972b99786
private theorem box12898_12_gram67_checked : box12898_12_gram67.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram66_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram67_run (by decide +kernel)

private def box12898_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram66_right.bind (run row12898Orientation.signs 15 0x6321213061203210217672636031213032102176729575b961a761879786))).map Grid.toRows)
private def box12898_12_gram68_run0 : Option (Grid 12) := box12898_12_gram68_run0Rows.map Grid.ofRows
private theorem box12898_12_gram68_run0_eq : (box12898_12_gram66_right.bind (run row12898Orientation.signs 15 0x6321213061203210217672636031213032102176729575b961a761879786)) = box12898_12_gram68_run0 := by decide +kernel

private theorem box12898_12_gram68_run : box12898_12_gram66_right.bind (run row12898Orientation.signs 15 0x6321213061203210217672636031213032102176729575b961a761879786) = box12898_12_gram68_run0 :=
  box12898_12_gram68_run0_eq

def box12898_12_gram68 : Tree 12 := .close 15 0x6321213061203210217672636031213032102176729575b961a761879786
private theorem box12898_12_gram68_checked : box12898_12_gram68.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram68_run (by decide +kernel)

def box12898_12_gram66 : Tree 12 := .split 18 0x213061a7326061989176619881a397839183a3769376978363b893b7b687b38761879786 6 7 (66401183956622) box12898_12_gram67 box12898_12_gram68
private theorem box12898_12_gram66_checked : box12898_12_gram66.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram66_run box12898_12_gram66_left_eq box12898_12_gram66_right_eq box12898_12_gram67_checked box12898_12_gram68_checked

def box12898_12_gram62 : Tree 12 := .split 2 0x81a3a376 7 8 (127980698370526) box12898_12_gram63 box12898_12_gram66
private theorem box12898_12_gram62_checked : box12898_12_gram62.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram62_run box12898_12_gram62_left_eq box12898_12_gram62_right_eq box12898_12_gram63_checked box12898_12_gram66_checked

def box12898_12_gram54 : Tree 12 := .split 1 0x8173 6 7 (60713609317741) box12898_12_gram55 box12898_12_gram62
private theorem box12898_12_gram54_checked : box12898_12_gram54.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram54_run box12898_12_gram54_left_eq box12898_12_gram54_right_eq box12898_12_gram55_checked box12898_12_gram62_checked

private def box12898_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram53_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_12_gram69_run0 : Option (Grid 12) := box12898_12_gram69_run0Rows.map Grid.ofRows
private theorem box12898_12_gram69_run0_eq : (box12898_12_gram53_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_12_gram69_run0 := by decide +kernel

private theorem box12898_12_gram69_run : box12898_12_gram53_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_12_gram69_run0 :=
  box12898_12_gram69_run0_eq

private def box12898_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram69_run0 0 0 6 7 (60713609317741) false).map Grid.toRows)
private def box12898_12_gram69_left : Option (Grid 12) := box12898_12_gram69_leftRows.map Grid.ofRows
private theorem box12898_12_gram69_left_eq : splitChild? row12898Orientation.signs box12898_12_gram69_run0 0 0 6 7 (60713609317741) false = box12898_12_gram69_left := by decide +kernel

private def box12898_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram69_run0 0 0 6 7 (60713609317741) true).map Grid.toRows)
private def box12898_12_gram69_right : Option (Grid 12) := box12898_12_gram69_rightRows.map Grid.ofRows
private theorem box12898_12_gram69_right_eq : splitChild? row12898Orientation.signs box12898_12_gram69_run0 0 0 6 7 (60713609317741) true = box12898_12_gram69_right := by decide +kernel

private def box12898_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram69_left.bind (run row12898Orientation.signs 17 0x917272b997832130937675b997838496a3769376729564a3978363b893b7b6879786))).map Grid.toRows)
private def box12898_12_gram70_run0 : Option (Grid 12) := box12898_12_gram70_run0Rows.map Grid.ofRows
private theorem box12898_12_gram70_run0_eq : (box12898_12_gram69_left.bind (run row12898Orientation.signs 17 0x917272b997832130937675b997838496a3769376729564a3978363b893b7b6879786)) = box12898_12_gram70_run0 := by decide +kernel

private theorem box12898_12_gram70_run : box12898_12_gram69_left.bind (run row12898Orientation.signs 17 0x917272b997832130937675b997838496a3769376729564a3978363b893b7b6879786) = box12898_12_gram70_run0 :=
  box12898_12_gram70_run0_eq

private def box12898_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram70_run0 0 0 7 8 (149609160784916) false).map Grid.toRows)
private def box12898_12_gram70_left : Option (Grid 12) := box12898_12_gram70_leftRows.map Grid.ofRows
private theorem box12898_12_gram70_left_eq : splitChild? row12898Orientation.signs box12898_12_gram70_run0 0 0 7 8 (149609160784916) false = box12898_12_gram70_left := by decide +kernel

private def box12898_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram70_run0 0 0 7 8 (149609160784916) true).map Grid.toRows)
private def box12898_12_gram70_right : Option (Grid 12) := box12898_12_gram70_rightRows.map Grid.ofRows
private theorem box12898_12_gram70_right_eq : splitChild? row12898Orientation.signs box12898_12_gram70_run0 0 0 7 8 (149609160784916) true = box12898_12_gram70_right := by decide +kernel

private def box12898_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram70_left.bind (run row12898Orientation.signs 6 0x72b963b8b687b38797838173))).map Grid.toRows)
private def box12898_12_gram71_run0 : Option (Grid 12) := box12898_12_gram71_run0Rows.map Grid.ofRows
private theorem box12898_12_gram71_run0_eq : (box12898_12_gram70_left.bind (run row12898Orientation.signs 6 0x72b963b8b687b38797838173)) = box12898_12_gram71_run0 := by decide +kernel

private theorem box12898_12_gram71_run : box12898_12_gram70_left.bind (run row12898Orientation.signs 6 0x72b963b8b687b38797838173) = box12898_12_gram71_run0 :=
  box12898_12_gram71_run0_eq

private def box12898_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram71_run0 0 0 6 7 (55026034678860) false).map Grid.toRows)
private def box12898_12_gram71_left : Option (Grid 12) := box12898_12_gram71_leftRows.map Grid.ofRows
private theorem box12898_12_gram71_left_eq : splitChild? row12898Orientation.signs box12898_12_gram71_run0 0 0 6 7 (55026034678860) false = box12898_12_gram71_left := by decide +kernel

private def box12898_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram71_run0 0 0 6 7 (55026034678860) true).map Grid.toRows)
private def box12898_12_gram71_right : Option (Grid 12) := box12898_12_gram71_rightRows.map Grid.ofRows
private theorem box12898_12_gram71_right_eq : splitChild? row12898Orientation.signs box12898_12_gram71_run0 0 0 6 7 (55026034678860) true = box12898_12_gram71_right := by decide +kernel

private def box12898_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram71_left.bind (run row12898Orientation.signs 22 0x3120217672633210217672633210619791762130321061982197729581a39183617372b99786a876a3769376))).map Grid.toRows)
private def box12898_12_gram72_run0 : Option (Grid 12) := box12898_12_gram72_run0Rows.map Grid.ofRows
private theorem box12898_12_gram72_run0_eq : (box12898_12_gram71_left.bind (run row12898Orientation.signs 22 0x3120217672633210217672633210619791762130321061982197729581a39183617372b99786a876a3769376)) = box12898_12_gram72_run0 := by decide +kernel

private theorem box12898_12_gram72_run : box12898_12_gram71_left.bind (run row12898Orientation.signs 22 0x3120217672633210217672633210619791762130321061982197729581a39183617372b99786a876a3769376) = box12898_12_gram72_run0 :=
  box12898_12_gram72_run0_eq

def box12898_12_gram72 : Tree 12 := .close 22 0x3120217672633210217672633210619791762130321061982197729581a39183617372b99786a876a3769376
private theorem box12898_12_gram72_checked : box12898_12_gram72.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram72_run (by decide +kernel)

private def box12898_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram71_right.bind (run row12898Orientation.signs 23 0x63212130321061972197927672636172213032106198219781a3918372632130321072b92197938761879786a876))).map Grid.toRows)
private def box12898_12_gram73_run0 : Option (Grid 12) := box12898_12_gram73_run0Rows.map Grid.ofRows
private theorem box12898_12_gram73_run0_eq : (box12898_12_gram71_right.bind (run row12898Orientation.signs 23 0x63212130321061972197927672636172213032106198219781a3918372632130321072b92197938761879786a876)) = box12898_12_gram73_run0 := by decide +kernel

private theorem box12898_12_gram73_run : box12898_12_gram71_right.bind (run row12898Orientation.signs 23 0x63212130321061972197927672636172213032106198219781a3918372632130321072b92197938761879786a876) = box12898_12_gram73_run0 :=
  box12898_12_gram73_run0_eq

def box12898_12_gram73 : Tree 12 := .close 23 0x63212130321061972197927672636172213032106198219781a3918372632130321072b92197938761879786a876
private theorem box12898_12_gram73_checked : box12898_12_gram73.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram73_run (by decide +kernel)

def box12898_12_gram71 : Tree 12 := .split 6 0x72b963b8b687b38797838173 6 7 (55026034678860) box12898_12_gram72 box12898_12_gram73
private theorem box12898_12_gram71_checked : box12898_12_gram71.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram71_run box12898_12_gram71_left_eq box12898_12_gram71_right_eq box12898_12_gram72_checked box12898_12_gram73_checked

private def box12898_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram70_right.bind (run row12898Orientation.signs 32 0x874374827261824143212130321084a9439881976197219732b692a6a89684969386a976a27682764276b2957295917561948193a9839783b68391832130321075b963b864a8a3b751972197ba87b987b687b38793876187a9869786a8769783))).map Grid.toRows)
private def box12898_12_gram74_run0 : Option (Grid 12) := box12898_12_gram74_run0Rows.map Grid.ofRows
private theorem box12898_12_gram74_run0_eq : (box12898_12_gram70_right.bind (run row12898Orientation.signs 32 0x874374827261824143212130321084a9439881976197219732b692a6a89684969386a976a27682764276b2957295917561948193a9839783b68391832130321075b963b864a8a3b751972197ba87b987b687b38793876187a9869786a8769783)) = box12898_12_gram74_run0 := by decide +kernel

private def box12898_12_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram74_run0.bind (run row12898Orientation.signs 16 0x874374827261824143212130321084a9439881976197219732b692a6a8968496))).map Grid.toRows)
private def box12898_12_gram74_run32 : Option (Grid 12) := box12898_12_gram74_run32Rows.map Grid.ofRows
private theorem box12898_12_gram74_run32_eq : (box12898_12_gram74_run0.bind (run row12898Orientation.signs 16 0x874374827261824143212130321084a9439881976197219732b692a6a8968496)) = box12898_12_gram74_run32 := by decide +kernel

private theorem box12898_12_gram74_run : box12898_12_gram70_right.bind (run row12898Orientation.signs 48 0x874374827261824143212130321084a9439881976197219732b692a6a89684969386a976a27682764276b2957295917561948193a9839783b68391832130321075b963b864a8a3b751972197ba87b987b687b38793876187a9869786a8769783) = box12898_12_gram74_run32 :=
  run_from_eq row12898Orientation.signs 32 16 0x874374827261824143212130321084a9439881976197219732b692a6a89684969386a976a27682764276b2957295917561948193a9839783b68391832130321075b963b864a8a3b751972197ba87b987b687b38793876187a9869786a8769783 box12898_12_gram74_run0_eq (box12898_12_gram74_run32_eq)

def box12898_12_gram74 : Tree 12 := .close 48 0x874374827261824143212130321084a9439881976197219732b692a6a89684969386a976a27682764276b2957295917561948193a9839783b68391832130321075b963b864a8a3b751972197ba87b987b687b38793876187a9869786a8769783
private theorem box12898_12_gram74_checked : box12898_12_gram74.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram74_run (by decide +kernel)

def box12898_12_gram70 : Tree 12 := .split 17 0x917272b997832130937675b997838496a3769376729564a3978363b893b7b6879786 7 8 (149609160784916) box12898_12_gram71 box12898_12_gram74
private theorem box12898_12_gram70_checked : box12898_12_gram70.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram69_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram70_run box12898_12_gram70_left_eq box12898_12_gram70_right_eq box12898_12_gram71_checked box12898_12_gram74_checked

private def box12898_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram69_right.bind (run row12898Orientation.signs 16 0x312021979286827372633210219772632130321021977295978372b993b79786))).map Grid.toRows)
private def box12898_12_gram75_run0 : Option (Grid 12) := box12898_12_gram75_run0Rows.map Grid.ofRows
private theorem box12898_12_gram75_run0_eq : (box12898_12_gram69_right.bind (run row12898Orientation.signs 16 0x312021979286827372633210219772632130321021977295978372b993b79786)) = box12898_12_gram75_run0 := by decide +kernel

private theorem box12898_12_gram75_run : box12898_12_gram69_right.bind (run row12898Orientation.signs 16 0x312021979286827372633210219772632130321021977295978372b993b79786) = box12898_12_gram75_run0 :=
  box12898_12_gram75_run0_eq

def box12898_12_gram75 : Tree 12 := .close 16 0x312021979286827372633210219772632130321021977295978372b993b79786
private theorem box12898_12_gram75_checked : box12898_12_gram75.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram75_run (by decide +kernel)

def box12898_12_gram69 : Tree 12 := .split 1 0xb387 6 7 (60713609317741) box12898_12_gram70 box12898_12_gram75
private theorem box12898_12_gram69_checked : box12898_12_gram69.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram69_run box12898_12_gram69_left_eq box12898_12_gram69_right_eq box12898_12_gram70_checked box12898_12_gram75_checked

def box12898_12_gram53 : Tree 12 := .split 0 0x0 7 8 (138794929577721) box12898_12_gram54 box12898_12_gram69
private theorem box12898_12_gram53_checked : box12898_12_gram53.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram53_run box12898_12_gram53_left_eq box12898_12_gram53_right_eq box12898_12_gram54_checked box12898_12_gram69_checked

def box12898_12_gram37 : Tree 12 := .split 1 0x8173 6 7 (49338460039980) box12898_12_gram38 box12898_12_gram53
private theorem box12898_12_gram37_checked : box12898_12_gram37.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram37_run box12898_12_gram37_left_eq box12898_12_gram37_right_eq box12898_12_gram38_checked box12898_12_gram53_checked

private theorem box12898_12_gram76_run : box12898_12_gram36_right.bind (run row12898Orientation.signs 0 0x0) = box12898_12_gram36_right :=
  run_from_zero row12898Orientation.signs 0 box12898_12_gram36_right

private def box12898_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram36_right 0 0 6 7 (49338460039980) false).map Grid.toRows)
private def box12898_12_gram76_left : Option (Grid 12) := box12898_12_gram76_leftRows.map Grid.ofRows
private theorem box12898_12_gram76_left_eq : splitChild? row12898Orientation.signs box12898_12_gram36_right 0 0 6 7 (49338460039980) false = box12898_12_gram76_left := by decide +kernel

private def box12898_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram36_right 0 0 6 7 (49338460039980) true).map Grid.toRows)
private def box12898_12_gram76_right : Option (Grid 12) := box12898_12_gram76_rightRows.map Grid.ofRows
private theorem box12898_12_gram76_right_eq : splitChild? row12898Orientation.signs box12898_12_gram36_right 0 0 6 7 (49338460039980) true = box12898_12_gram76_right := by decide +kernel

private def box12898_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram76_left.bind (run row12898Orientation.signs 1 0xa876))).map Grid.toRows)
private def box12898_12_gram77_run0 : Option (Grid 12) := box12898_12_gram77_run0Rows.map Grid.ofRows
private theorem box12898_12_gram77_run0_eq : (box12898_12_gram76_left.bind (run row12898Orientation.signs 1 0xa876)) = box12898_12_gram77_run0 := by decide +kernel

private theorem box12898_12_gram77_run : box12898_12_gram76_left.bind (run row12898Orientation.signs 1 0xa876) = box12898_12_gram77_run0 :=
  box12898_12_gram77_run0_eq

private def box12898_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram77_run0 0 0 7 8 (182051854406503) false).map Grid.toRows)
private def box12898_12_gram77_left : Option (Grid 12) := box12898_12_gram77_leftRows.map Grid.ofRows
private theorem box12898_12_gram77_left_eq : splitChild? row12898Orientation.signs box12898_12_gram77_run0 0 0 7 8 (182051854406503) false = box12898_12_gram77_left := by decide +kernel

private def box12898_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram77_run0 0 0 7 8 (182051854406503) true).map Grid.toRows)
private def box12898_12_gram77_right : Option (Grid 12) := box12898_12_gram77_rightRows.map Grid.ofRows
private theorem box12898_12_gram77_right_eq : splitChild? row12898Orientation.signs box12898_12_gram77_run0 0 0 7 8 (182051854406503) true = box12898_12_gram77_right := by decide +kernel

private def box12898_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram77_left.bind (run row12898Orientation.signs 10 0x64a86498849664a864988496978393b864a8b387))).map Grid.toRows)
private def box12898_12_gram78_run0 : Option (Grid 12) := box12898_12_gram78_run0Rows.map Grid.ofRows
private theorem box12898_12_gram78_run0_eq : (box12898_12_gram77_left.bind (run row12898Orientation.signs 10 0x64a86498849664a864988496978393b864a8b387)) = box12898_12_gram78_run0 := by decide +kernel

private theorem box12898_12_gram78_run : box12898_12_gram77_left.bind (run row12898Orientation.signs 10 0x64a86498849664a864988496978393b864a8b387) = box12898_12_gram78_run0 :=
  box12898_12_gram78_run0_eq

private def box12898_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram78_run0 0 0 6 7 (37963310762219) false).map Grid.toRows)
private def box12898_12_gram78_left : Option (Grid 12) := box12898_12_gram78_leftRows.map Grid.ofRows
private theorem box12898_12_gram78_left_eq : splitChild? row12898Orientation.signs box12898_12_gram78_run0 0 0 6 7 (37963310762219) false = box12898_12_gram78_left := by decide +kernel

private def box12898_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram78_run0 0 0 6 7 (37963310762219) true).map Grid.toRows)
private def box12898_12_gram78_right : Option (Grid 12) := box12898_12_gram78_rightRows.map Grid.ofRows
private theorem box12898_12_gram78_right_eq : splitChild? row12898Orientation.signs box12898_12_gram78_run0 0 0 6 7 (37963310762219) true = box12898_12_gram78_right := by decide +kernel

private def box12898_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram78_left.bind (run row12898Orientation.signs 31 0x312021767263321072b9619721766194978364a8649872a6849693769176a29461949783917272b964a842a8649893b761a772a68496a9869786a876a276))).map Grid.toRows)
private def box12898_12_gram79_run0 : Option (Grid 12) := box12898_12_gram79_run0Rows.map Grid.ofRows
private theorem box12898_12_gram79_run0_eq : (box12898_12_gram78_left.bind (run row12898Orientation.signs 31 0x312021767263321072b9619721766194978364a8649872a6849693769176a29461949783917272b964a842a8649893b761a772a68496a9869786a876a276)) = box12898_12_gram79_run0 := by decide +kernel

private theorem box12898_12_gram79_run : box12898_12_gram78_left.bind (run row12898Orientation.signs 31 0x312021767263321072b9619721766194978364a8649872a6849693769176a29461949783917272b964a842a8649893b761a772a68496a9869786a876a276) = box12898_12_gram79_run0 :=
  box12898_12_gram79_run0_eq

def box12898_12_gram79 : Tree 12 := .close 31 0x312021767263321072b9619721766194978364a8649872a6849693769176a29461949783917272b964a842a8649893b761a772a68496a9869786a876a276
private theorem box12898_12_gram79_checked : box12898_12_gram79.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram78_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram79_run (by decide +kernel)

private def box12898_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram78_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_12_gram80_run0 : Option (Grid 12) := box12898_12_gram80_run0Rows.map Grid.ofRows
private theorem box12898_12_gram80_run0_eq : (box12898_12_gram78_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_12_gram80_run0 := by decide +kernel

private theorem box12898_12_gram80_run : box12898_12_gram78_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_12_gram80_run0 :=
  box12898_12_gram80_run0_eq

def box12898_12_gram80 : Tree 12 := .close 1 0x8076
private theorem box12898_12_gram80_checked : box12898_12_gram80.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram80_run (by decide +kernel)

def box12898_12_gram78 : Tree 12 := .split 10 0x64a86498849664a864988496978393b864a8b387 6 7 (37963310762219) box12898_12_gram79 box12898_12_gram80
private theorem box12898_12_gram78_checked : box12898_12_gram78.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram77_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram78_run box12898_12_gram78_left_eq box12898_12_gram78_right_eq box12898_12_gram79_checked box12898_12_gram80_checked

private def box12898_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram77_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_12_gram81_run0 : Option (Grid 12) := box12898_12_gram81_run0Rows.map Grid.ofRows
private theorem box12898_12_gram81_run0_eq : (box12898_12_gram77_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_12_gram81_run0 := by decide +kernel

private theorem box12898_12_gram81_run : box12898_12_gram77_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_12_gram81_run0 :=
  box12898_12_gram81_run0_eq

def box12898_12_gram81 : Tree 12 := .close 1 0x8076
private theorem box12898_12_gram81_checked : box12898_12_gram81.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram81_run (by decide +kernel)

def box12898_12_gram77 : Tree 12 := .split 1 0xa876 7 8 (182051854406503) box12898_12_gram78 box12898_12_gram81
private theorem box12898_12_gram77_checked : box12898_12_gram77.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram76_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram77_run box12898_12_gram77_left_eq box12898_12_gram77_right_eq box12898_12_gram78_checked box12898_12_gram81_checked

private def box12898_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram76_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_12_gram82_run0 : Option (Grid 12) := box12898_12_gram82_run0Rows.map Grid.ofRows
private theorem box12898_12_gram82_run0_eq : (box12898_12_gram76_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_12_gram82_run0 := by decide +kernel

private theorem box12898_12_gram82_run : box12898_12_gram76_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_12_gram82_run0 :=
  box12898_12_gram82_run0_eq

def box12898_12_gram82 : Tree 12 := .close 1 0x8076
private theorem box12898_12_gram82_checked : box12898_12_gram82.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram82_run (by decide +kernel)

def box12898_12_gram76 : Tree 12 := .split 0 0x0 6 7 (49338460039980) box12898_12_gram77 box12898_12_gram82
private theorem box12898_12_gram76_checked : box12898_12_gram76.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram76_run box12898_12_gram76_left_eq box12898_12_gram76_right_eq box12898_12_gram77_checked box12898_12_gram82_checked

def box12898_12_gram36 : Tree 12 := .split 0 0x0 7 8 (160423391992112) box12898_12_gram37 box12898_12_gram76
private theorem box12898_12_gram36_checked : box12898_12_gram36.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram36_run box12898_12_gram36_left_eq box12898_12_gram36_right_eq box12898_12_gram37_checked box12898_12_gram76_checked

private def box12898_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram35_right.bind (run row12898Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12898_12_gram83_run0 : Option (Grid 12) := box12898_12_gram83_run0Rows.map Grid.ofRows
private theorem box12898_12_gram83_run0_eq : (box12898_12_gram35_right.bind (run row12898Orientation.signs 1 0x6173)) = box12898_12_gram83_run0 := by decide +kernel

private theorem box12898_12_gram83_run : box12898_12_gram35_right.bind (run row12898Orientation.signs 1 0x6173) = box12898_12_gram83_run0 :=
  box12898_12_gram83_run0_eq

private def box12898_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram83_run0 0 0 7 8 (143326151570298) false).map Grid.toRows)
private def box12898_12_gram83_left : Option (Grid 12) := box12898_12_gram83_leftRows.map Grid.ofRows
private theorem box12898_12_gram83_left_eq : splitChild? row12898Orientation.signs box12898_12_gram83_run0 0 0 7 8 (143326151570298) false = box12898_12_gram83_left := by decide +kernel

private def box12898_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram83_run0 0 0 7 8 (143326151570298) true).map Grid.toRows)
private def box12898_12_gram83_right : Option (Grid 12) := box12898_12_gram83_rightRows.map Grid.ofRows
private theorem box12898_12_gram83_right_eq : splitChild? row12898Orientation.signs box12898_12_gram83_run0 0 0 7 8 (143326151570298) true = box12898_12_gram83_right := by decide +kernel

private theorem box12898_12_gram84_run : box12898_12_gram83_left.bind (run row12898Orientation.signs 0 0x0) = box12898_12_gram83_left :=
  run_from_zero row12898Orientation.signs 0 box12898_12_gram83_left

private def box12898_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram83_left 0 0 6 7 (94839057151026) false).map Grid.toRows)
private def box12898_12_gram84_left : Option (Grid 12) := box12898_12_gram84_leftRows.map Grid.ofRows
private theorem box12898_12_gram84_left_eq : splitChild? row12898Orientation.signs box12898_12_gram83_left 0 0 6 7 (94839057151026) false = box12898_12_gram84_left := by decide +kernel

private def box12898_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram83_left 0 0 6 7 (94839057151026) true).map Grid.toRows)
private def box12898_12_gram84_right : Option (Grid 12) := box12898_12_gram84_rightRows.map Grid.ofRows
private theorem box12898_12_gram84_right_eq : splitChild? row12898Orientation.signs box12898_12_gram83_left 0 0 6 7 (94839057151026) true = box12898_12_gram84_right := by decide +kernel

private theorem box12898_12_gram85_run : box12898_12_gram84_left.bind (run row12898Orientation.signs 0 0x0) = box12898_12_gram84_left :=
  run_from_zero row12898Orientation.signs 0 box12898_12_gram84_left

private def box12898_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram84_left 0 0 7 8 (130246309366814) false).map Grid.toRows)
private def box12898_12_gram85_left : Option (Grid 12) := box12898_12_gram85_leftRows.map Grid.ofRows
private theorem box12898_12_gram85_left_eq : splitChild? row12898Orientation.signs box12898_12_gram84_left 0 0 7 8 (130246309366814) false = box12898_12_gram85_left := by decide +kernel

private def box12898_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram84_left 0 0 7 8 (130246309366814) true).map Grid.toRows)
private def box12898_12_gram85_right : Option (Grid 12) := box12898_12_gram85_rightRows.map Grid.ofRows
private theorem box12898_12_gram85_right_eq : splitChild? row12898Orientation.signs box12898_12_gram84_left 0 0 7 8 (130246309366814) true = box12898_12_gram85_right := by decide +kernel

private def box12898_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram85_left.bind (run row12898Orientation.signs 6 0x978393b6b183b687b3878173))).map Grid.toRows)
private def box12898_12_gram86_run0 : Option (Grid 12) := box12898_12_gram86_run0Rows.map Grid.ofRows
private theorem box12898_12_gram86_run0_eq : (box12898_12_gram85_left.bind (run row12898Orientation.signs 6 0x978393b6b183b687b3878173)) = box12898_12_gram86_run0 := by decide +kernel

private theorem box12898_12_gram86_run : box12898_12_gram85_left.bind (run row12898Orientation.signs 6 0x978393b6b183b687b3878173) = box12898_12_gram86_run0 :=
  box12898_12_gram86_run0_eq

private def box12898_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram86_run0 0 0 6 7 (83463907873264) false).map Grid.toRows)
private def box12898_12_gram86_left : Option (Grid 12) := box12898_12_gram86_leftRows.map Grid.ofRows
private theorem box12898_12_gram86_left_eq : splitChild? row12898Orientation.signs box12898_12_gram86_run0 0 0 6 7 (83463907873264) false = box12898_12_gram86_left := by decide +kernel

private def box12898_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram86_run0 0 0 6 7 (83463907873264) true).map Grid.toRows)
private def box12898_12_gram86_right : Option (Grid 12) := box12898_12_gram86_rightRows.map Grid.ofRows
private theorem box12898_12_gram86_right_eq : splitChild? row12898Orientation.signs box12898_12_gram86_run0 0 0 6 7 (83463907873264) true = box12898_12_gram86_right := by decide +kernel

private def box12898_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram86_left.bind (run row12898Orientation.signs 30 0x60212130321061a771a621a6a176a26361326032a231603121306120321021767263213032102176603161a772b9619891b2b187729581a39786a376))).map Grid.toRows)
private def box12898_12_gram87_run0 : Option (Grid 12) := box12898_12_gram87_run0Rows.map Grid.ofRows
private theorem box12898_12_gram87_run0_eq : (box12898_12_gram86_left.bind (run row12898Orientation.signs 30 0x60212130321061a771a621a6a176a26361326032a231603121306120321021767263213032102176603161a772b9619891b2b187729581a39786a376)) = box12898_12_gram87_run0 := by decide +kernel

private theorem box12898_12_gram87_run : box12898_12_gram86_left.bind (run row12898Orientation.signs 30 0x60212130321061a771a621a6a176a26361326032a231603121306120321021767263213032102176603161a772b9619891b2b187729581a39786a376) = box12898_12_gram87_run0 :=
  box12898_12_gram87_run0_eq

def box12898_12_gram87 : Tree 12 := .close 30 0x60212130321061a771a621a6a176a26361326032a231603121306120321021767263213032102176603161a772b9619891b2b187729581a39786a376
private theorem box12898_12_gram87_checked : box12898_12_gram87.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram86_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram87_run (by decide +kernel)

private def box12898_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram86_right.bind (run row12898Orientation.signs 24 0x31202176726332a1a2612130321061a72197a27672632130321061982197729581a39783918375b9938761879786a376))).map Grid.toRows)
private def box12898_12_gram88_run0 : Option (Grid 12) := box12898_12_gram88_run0Rows.map Grid.ofRows
private theorem box12898_12_gram88_run0_eq : (box12898_12_gram86_right.bind (run row12898Orientation.signs 24 0x31202176726332a1a2612130321061a72197a27672632130321061982197729581a39783918375b9938761879786a376)) = box12898_12_gram88_run0 := by decide +kernel

private theorem box12898_12_gram88_run : box12898_12_gram86_right.bind (run row12898Orientation.signs 24 0x31202176726332a1a2612130321061a72197a27672632130321061982197729581a39783918375b9938761879786a376) = box12898_12_gram88_run0 :=
  box12898_12_gram88_run0_eq

def box12898_12_gram88 : Tree 12 := .close 24 0x31202176726332a1a2612130321061a72197a27672632130321061982197729581a39783918375b9938761879786a376
private theorem box12898_12_gram88_checked : box12898_12_gram88.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram86_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram88_run (by decide +kernel)

def box12898_12_gram86 : Tree 12 := .split 6 0x978393b6b183b687b3878173 6 7 (83463907873264) box12898_12_gram87 box12898_12_gram88
private theorem box12898_12_gram86_checked : box12898_12_gram86.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram85_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram86_run box12898_12_gram86_left_eq box12898_12_gram86_right_eq box12898_12_gram87_checked box12898_12_gram88_checked

private def box12898_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram85_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_12_gram89_run0 : Option (Grid 12) := box12898_12_gram89_run0Rows.map Grid.ofRows
private theorem box12898_12_gram89_run0_eq : (box12898_12_gram85_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_12_gram89_run0 := by decide +kernel

private theorem box12898_12_gram89_run : box12898_12_gram85_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_12_gram89_run0 :=
  box12898_12_gram89_run0_eq

def box12898_12_gram89 : Tree 12 := .close 1 0x8076
private theorem box12898_12_gram89_checked : box12898_12_gram89.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram85_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram89_run (by decide +kernel)

def box12898_12_gram85 : Tree 12 := .split 0 0x0 7 8 (130246309366814) box12898_12_gram86 box12898_12_gram89
private theorem box12898_12_gram85_checked : box12898_12_gram85.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram84_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram85_run box12898_12_gram85_left_eq box12898_12_gram85_right_eq box12898_12_gram86_checked box12898_12_gram89_checked

private def box12898_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram84_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_12_gram90_run0 : Option (Grid 12) := box12898_12_gram90_run0Rows.map Grid.ofRows
private theorem box12898_12_gram90_run0_eq : (box12898_12_gram84_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_12_gram90_run0 := by decide +kernel

private theorem box12898_12_gram90_run : box12898_12_gram84_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_12_gram90_run0 :=
  box12898_12_gram90_run0_eq

def box12898_12_gram90 : Tree 12 := .close 1 0x8076
private theorem box12898_12_gram90_checked : box12898_12_gram90.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram90_run (by decide +kernel)

def box12898_12_gram84 : Tree 12 := .split 0 0x0 6 7 (94839057151026) box12898_12_gram85 box12898_12_gram90
private theorem box12898_12_gram84_checked : box12898_12_gram84.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram83_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram84_run box12898_12_gram84_left_eq box12898_12_gram84_right_eq box12898_12_gram85_checked box12898_12_gram90_checked

private def box12898_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram83_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_12_gram91_run0 : Option (Grid 12) := box12898_12_gram91_run0Rows.map Grid.ofRows
private theorem box12898_12_gram91_run0_eq : (box12898_12_gram83_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_12_gram91_run0 := by decide +kernel

private theorem box12898_12_gram91_run : box12898_12_gram83_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_12_gram91_run0 :=
  box12898_12_gram91_run0_eq

def box12898_12_gram91 : Tree 12 := .close 1 0x8076
private theorem box12898_12_gram91_checked : box12898_12_gram91.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram83_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram91_run (by decide +kernel)

def box12898_12_gram83 : Tree 12 := .split 1 0x6173 7 8 (143326151570298) box12898_12_gram84 box12898_12_gram91
private theorem box12898_12_gram83_checked : box12898_12_gram83.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram83_run box12898_12_gram83_left_eq box12898_12_gram83_right_eq box12898_12_gram84_checked box12898_12_gram91_checked

def box12898_12_gram35 : Tree 12 := .split 0 0x0 6 7 (72088758595503) box12898_12_gram36 box12898_12_gram83
theorem box12898_12_gram35_checked : box12898_12_gram35.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram35_run box12898_12_gram35_left_eq box12898_12_gram35_right_eq box12898_12_gram36_checked box12898_12_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
