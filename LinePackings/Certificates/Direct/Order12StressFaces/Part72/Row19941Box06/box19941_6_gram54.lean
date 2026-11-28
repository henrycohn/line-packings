module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

/-! # Gram checks for row 19941 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_6_gram54_run : box19941_6_gram16_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram16_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram16_right

private def box19941_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram16_right 0 0 1 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram54_left : Option (Grid 12) := box19941_6_gram54_leftRows.map Grid.ofRows
private theorem box19941_6_gram54_left_eq : splitChild? row19941Orientation.signs box19941_6_gram16_right 0 0 1 11 (40359845613659) false = box19941_6_gram54_left := by decide +kernel

private def box19941_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram16_right 0 0 1 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram54_right : Option (Grid 12) := box19941_6_gram54_rightRows.map Grid.ofRows
private theorem box19941_6_gram54_right_eq : splitChild? row19941Orientation.signs box19941_6_gram16_right 0 0 1 11 (40359845613659) true = box19941_6_gram54_right := by decide +kernel

private def box19941_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram54_left.bind (run row19941Orientation.signs 3 0xa1b4b251b731))).map Grid.toRows)
private def box19941_6_gram55_run0 : Option (Grid 12) := box19941_6_gram55_run0Rows.map Grid.ofRows
private theorem box19941_6_gram55_run0_eq : (box19941_6_gram54_left.bind (run row19941Orientation.signs 3 0xa1b4b251b731)) = box19941_6_gram55_run0 := by decide +kernel

private theorem box19941_6_gram55_run : box19941_6_gram54_left.bind (run row19941Orientation.signs 3 0xa1b4b251b731) = box19941_6_gram55_run0 :=
  box19941_6_gram55_run0_eq

private def box19941_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram55_run0 0 0 3 11 (-134486167441727) false).map Grid.toRows)
private def box19941_6_gram55_left : Option (Grid 12) := box19941_6_gram55_leftRows.map Grid.ofRows
private theorem box19941_6_gram55_left_eq : splitChild? row19941Orientation.signs box19941_6_gram55_run0 0 0 3 11 (-134486167441727) false = box19941_6_gram55_left := by decide +kernel

private def box19941_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram55_run0 0 0 3 11 (-134486167441727) true).map Grid.toRows)
private def box19941_6_gram55_right : Option (Grid 12) := box19941_6_gram55_rightRows.map Grid.ofRows
private theorem box19941_6_gram55_right_eq : splitChild? row19941Orientation.signs box19941_6_gram55_run0 0 0 3 11 (-134486167441727) true = box19941_6_gram55_right := by decide +kernel

private def box19941_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram55_left.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_6_gram56_run0 : Option (Grid 12) := box19941_6_gram56_run0Rows.map Grid.ofRows
private theorem box19941_6_gram56_run0_eq : (box19941_6_gram55_left.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71bab731)) = box19941_6_gram56_run0 := by decide +kernel

private theorem box19941_6_gram56_run : box19941_6_gram55_left.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71bab731) = box19941_6_gram56_run0 :=
  box19941_6_gram56_run0_eq

def box19941_6_gram56 : Tree 12 := .close 5 0xb7a1b74174ba71bab731
private theorem box19941_6_gram56_checked : box19941_6_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram55_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram56_run (by decide +kernel)

private theorem box19941_6_gram57_run : box19941_6_gram55_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram55_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram55_right

private def box19941_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram55_right 0 0 4 11 (87423006527693) false).map Grid.toRows)
private def box19941_6_gram57_left : Option (Grid 12) := box19941_6_gram57_leftRows.map Grid.ofRows
private theorem box19941_6_gram57_left_eq : splitChild? row19941Orientation.signs box19941_6_gram55_right 0 0 4 11 (87423006527693) false = box19941_6_gram57_left := by decide +kernel

private def box19941_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram55_right 0 0 4 11 (87423006527693) true).map Grid.toRows)
private def box19941_6_gram57_right : Option (Grid 12) := box19941_6_gram57_rightRows.map Grid.ofRows
private theorem box19941_6_gram57_right_eq : splitChild? row19941Orientation.signs box19941_6_gram55_right 0 0 4 11 (87423006527693) true = box19941_6_gram57_right := by decide +kernel

private def box19941_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram57_left.bind (run row19941Orientation.signs 15 0xb052b210b07370b1b7a1b052b210b07370b1b05243b771b3b7a1a1b474b1))).map Grid.toRows)
private def box19941_6_gram58_run0 : Option (Grid 12) := box19941_6_gram58_run0Rows.map Grid.ofRows
private theorem box19941_6_gram58_run0_eq : (box19941_6_gram57_left.bind (run row19941Orientation.signs 15 0xb052b210b07370b1b7a1b052b210b07370b1b05243b771b3b7a1a1b474b1)) = box19941_6_gram58_run0 := by decide +kernel

private theorem box19941_6_gram58_run : box19941_6_gram57_left.bind (run row19941Orientation.signs 15 0xb052b210b07370b1b7a1b052b210b07370b1b05243b771b3b7a1a1b474b1) = box19941_6_gram58_run0 :=
  box19941_6_gram58_run0_eq

private def box19941_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram58_run0 0 0 1 11 (28594055385150) false).map Grid.toRows)
private def box19941_6_gram58_left : Option (Grid 12) := box19941_6_gram58_leftRows.map Grid.ofRows
private theorem box19941_6_gram58_left_eq : splitChild? row19941Orientation.signs box19941_6_gram58_run0 0 0 1 11 (28594055385150) false = box19941_6_gram58_left := by decide +kernel

private def box19941_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram58_run0 0 0 1 11 (28594055385150) true).map Grid.toRows)
private def box19941_6_gram58_right : Option (Grid 12) := box19941_6_gram58_rightRows.map Grid.ofRows
private theorem box19941_6_gram58_right_eq : splitChild? row19941Orientation.signs box19941_6_gram58_run0 0 0 1 11 (28594055385150) true = box19941_6_gram58_right := by decide +kernel

private def box19941_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram58_left.bind (run row19941Orientation.signs 32 0x634242b121b043606340b24032406498849642768675869460436052653272b142b140b1502184b021b0643032106498849686756375869472532153b05260526532603240b1502184b021b06430321064988496867563758694b253b05260526532603240b1502184b021b06430321085b7849686756375869487b3b2532153b05260526532603240b1502184b021b06430321075ba85b76375b2532153b05260526532603240b1b7a1502121b032106375b2532153b052653221b0321075ba637587b374b371b3b2532153b0526532b7a121b06320321075ba71b3b253b0526052a5b1b7a1504121b0b210a1b471b3b05254b143b140b1b731b031b210))).map Grid.toRows)
private def box19941_6_gram59_run0 : Option (Grid 12) := box19941_6_gram59_run0Rows.map Grid.ofRows
private theorem box19941_6_gram59_run0_eq : (box19941_6_gram58_left.bind (run row19941Orientation.signs 32 0x634242b121b043606340b24032406498849642768675869460436052653272b142b140b1502184b021b0643032106498849686756375869472532153b05260526532603240b1502184b021b06430321064988496867563758694b253b05260526532603240b1502184b021b06430321085b7849686756375869487b3b2532153b05260526532603240b1502184b021b06430321075ba85b76375b2532153b05260526532603240b1b7a1502121b032106375b2532153b052653221b0321075ba637587b374b371b3b2532153b0526532b7a121b06320321075ba71b3b253b0526052a5b1b7a1504121b0b210a1b471b3b05254b143b140b1b731b031b210)) = box19941_6_gram59_run0 := by decide +kernel

private def box19941_6_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram59_run0.bind (run row19941Orientation.signs 32 0x634242b121b043606340b24032406498849642768675869460436052653272b142b140b1502184b021b0643032106498849686756375869472532153b05260526532603240b1502184b021b06430321064988496867563758694b253b05260526532603240b1502184b021b06430321085b7849686756375869487b3b2532153b05260526532603240b1502184b021b06430321075ba85b76375b2532153b05260526532603240b1b7a1502121b032106375b2532153b052653221b03210))).map Grid.toRows)
private def box19941_6_gram59_run32 : Option (Grid 12) := box19941_6_gram59_run32Rows.map Grid.ofRows
private theorem box19941_6_gram59_run32_eq : (box19941_6_gram59_run0.bind (run row19941Orientation.signs 32 0x634242b121b043606340b24032406498849642768675869460436052653272b142b140b1502184b021b0643032106498849686756375869472532153b05260526532603240b1502184b021b06430321064988496867563758694b253b05260526532603240b1502184b021b06430321085b7849686756375869487b3b2532153b05260526532603240b1502184b021b06430321075ba85b76375b2532153b05260526532603240b1b7a1502121b032106375b2532153b052653221b03210)) = box19941_6_gram59_run32 := by decide +kernel

private def box19941_6_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram59_run32.bind (run row19941Orientation.signs 32 0x634242b121b043606340b24032406498849642768675869460436052653272b142b140b1502184b021b0643032106498849686756375869472532153b05260526532603240b1502184b021b06430321064988496867563758694b253b05260526532603240b1502184b021b06430321085b7849686756375869487b3b253))).map Grid.toRows)
private def box19941_6_gram59_run64 : Option (Grid 12) := box19941_6_gram59_run64Rows.map Grid.ofRows
private theorem box19941_6_gram59_run64_eq : (box19941_6_gram59_run32.bind (run row19941Orientation.signs 32 0x634242b121b043606340b24032406498849642768675869460436052653272b142b140b1502184b021b0643032106498849686756375869472532153b05260526532603240b1502184b021b06430321064988496867563758694b253b05260526532603240b1502184b021b06430321085b7849686756375869487b3b253)) = box19941_6_gram59_run64 := by decide +kernel

private def box19941_6_gram59_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram59_run64.bind (run row19941Orientation.signs 31 0x634242b121b043606340b24032406498849642768675869460436052653272b142b140b1502184b021b0643032106498849686756375869472532153b052))).map Grid.toRows)
private def box19941_6_gram59_run96 : Option (Grid 12) := box19941_6_gram59_run96Rows.map Grid.ofRows
private theorem box19941_6_gram59_run96_eq : (box19941_6_gram59_run64.bind (run row19941Orientation.signs 31 0x634242b121b043606340b24032406498849642768675869460436052653272b142b140b1502184b021b0643032106498849686756375869472532153b052)) = box19941_6_gram59_run96 := by decide +kernel

private theorem box19941_6_gram59_run : box19941_6_gram58_left.bind (run row19941Orientation.signs 127 0x634242b121b043606340b24032406498849642768675869460436052653272b142b140b1502184b021b0643032106498849686756375869472532153b05260526532603240b1502184b021b06430321064988496867563758694b253b05260526532603240b1502184b021b06430321085b7849686756375869487b3b2532153b05260526532603240b1502184b021b06430321075ba85b76375b2532153b05260526532603240b1b7a1502121b032106375b2532153b052653221b0321075ba637587b374b371b3b2532153b0526532b7a121b06320321075ba71b3b253b0526052a5b1b7a1504121b0b210a1b471b3b05254b143b140b1b731b031b210) = box19941_6_gram59_run96 :=
  run_from_eq row19941Orientation.signs 32 95 0x634242b121b043606340b24032406498849642768675869460436052653272b142b140b1502184b021b0643032106498849686756375869472532153b05260526532603240b1502184b021b06430321064988496867563758694b253b05260526532603240b1502184b021b06430321085b7849686756375869487b3b2532153b05260526532603240b1502184b021b06430321075ba85b76375b2532153b05260526532603240b1b7a1502121b032106375b2532153b052653221b0321075ba637587b374b371b3b2532153b0526532b7a121b06320321075ba71b3b253b0526052a5b1b7a1504121b0b210a1b471b3b05254b143b140b1b731b031b210 box19941_6_gram59_run0_eq (run_from_eq row19941Orientation.signs 32 63 0x634242b121b043606340b24032406498849642768675869460436052653272b142b140b1502184b021b0643032106498849686756375869472532153b05260526532603240b1502184b021b06430321064988496867563758694b253b05260526532603240b1502184b021b06430321085b7849686756375869487b3b2532153b05260526532603240b1502184b021b06430321075ba85b76375b2532153b05260526532603240b1b7a1502121b032106375b2532153b052653221b03210 box19941_6_gram59_run32_eq (run_from_eq row19941Orientation.signs 32 31 0x634242b121b043606340b24032406498849642768675869460436052653272b142b140b1502184b021b0643032106498849686756375869472532153b05260526532603240b1502184b021b06430321064988496867563758694b253b05260526532603240b1502184b021b06430321085b7849686756375869487b3b253 box19941_6_gram59_run64_eq (box19941_6_gram59_run96_eq)))

def box19941_6_gram59 : Tree 12 := .close 127 0x634242b121b043606340b24032406498849642768675869460436052653272b142b140b1502184b021b0643032106498849686756375869472532153b05260526532603240b1502184b021b06430321064988496867563758694b253b05260526532603240b1502184b021b06430321085b7849686756375869487b3b2532153b05260526532603240b1502184b021b06430321075ba85b76375b2532153b05260526532603240b1b7a1502121b032106375b2532153b052653221b0321075ba637587b374b371b3b2532153b0526532b7a121b06320321075ba71b3b253b0526052a5b1b7a1504121b0b210a1b471b3b05254b143b140b1b731b031b210
private theorem box19941_6_gram59_checked : box19941_6_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram58_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram59_run (by decide +kernel)

private def box19941_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram58_right.bind (run row19941Orientation.signs 4 0x73b0b73070b1b051))).map Grid.toRows)
private def box19941_6_gram60_run0 : Option (Grid 12) := box19941_6_gram60_run0Rows.map Grid.ofRows
private theorem box19941_6_gram60_run0_eq : (box19941_6_gram58_right.bind (run row19941Orientation.signs 4 0x73b0b73070b1b051)) = box19941_6_gram60_run0 := by decide +kernel

private theorem box19941_6_gram60_run : box19941_6_gram58_right.bind (run row19941Orientation.signs 4 0x73b0b73070b1b051) = box19941_6_gram60_run0 :=
  box19941_6_gram60_run0_eq

def box19941_6_gram60 : Tree 12 := .close 4 0x73b0b73070b1b051
private theorem box19941_6_gram60_checked : box19941_6_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram58_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram60_run (by decide +kernel)

def box19941_6_gram58 : Tree 12 := .split 15 0xb052b210b07370b1b7a1b052b210b07370b1b05243b771b3b7a1a1b474b1 1 11 (28594055385150) box19941_6_gram59 box19941_6_gram60
private theorem box19941_6_gram58_checked : box19941_6_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram57_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram58_run box19941_6_gram58_left_eq box19941_6_gram58_right_eq box19941_6_gram59_checked box19941_6_gram60_checked

private def box19941_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram57_right.bind (run row19941Orientation.signs 14 0x43a7a387637575b487b371b3b073753274b172b1b7a174baa1b454b1))).map Grid.toRows)
private def box19941_6_gram61_run0 : Option (Grid 12) := box19941_6_gram61_run0Rows.map Grid.ofRows
private theorem box19941_6_gram61_run0_eq : (box19941_6_gram57_right.bind (run row19941Orientation.signs 14 0x43a7a387637575b487b371b3b073753274b172b1b7a174baa1b454b1)) = box19941_6_gram61_run0 := by decide +kernel

private theorem box19941_6_gram61_run : box19941_6_gram57_right.bind (run row19941Orientation.signs 14 0x43a7a387637575b487b371b3b073753274b172b1b7a174baa1b454b1) = box19941_6_gram61_run0 :=
  box19941_6_gram61_run0_eq

private def box19941_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram61_run0 0 0 1 11 (28594055385150) false).map Grid.toRows)
private def box19941_6_gram61_left : Option (Grid 12) := box19941_6_gram61_leftRows.map Grid.ofRows
private theorem box19941_6_gram61_left_eq : splitChild? row19941Orientation.signs box19941_6_gram61_run0 0 0 1 11 (28594055385150) false = box19941_6_gram61_left := by decide +kernel

private def box19941_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram61_run0 0 0 1 11 (28594055385150) true).map Grid.toRows)
private def box19941_6_gram61_right : Option (Grid 12) := box19941_6_gram61_rightRows.map Grid.ofRows
private theorem box19941_6_gram61_right_eq : splitChild? row19941Orientation.signs box19941_6_gram61_run0 0 0 1 11 (28594055385150) true = box19941_6_gram61_right := by decide +kernel

private def box19941_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram61_left.bind (run row19941Orientation.signs 28 0x649884968675869484536532643075ba85b784b7637575b487b360526532a5b174b1b7a1504174ba637575b4a1b4653243b140b1b731b031))).map Grid.toRows)
private def box19941_6_gram62_run0 : Option (Grid 12) := box19941_6_gram62_run0Rows.map Grid.ofRows
private theorem box19941_6_gram62_run0_eq : (box19941_6_gram61_left.bind (run row19941Orientation.signs 28 0x649884968675869484536532643075ba85b784b7637575b487b360526532a5b174b1b7a1504174ba637575b4a1b4653243b140b1b731b031)) = box19941_6_gram62_run0 := by decide +kernel

private theorem box19941_6_gram62_run : box19941_6_gram61_left.bind (run row19941Orientation.signs 28 0x649884968675869484536532643075ba85b784b7637575b487b360526532a5b174b1b7a1504174ba637575b4a1b4653243b140b1b731b031) = box19941_6_gram62_run0 :=
  box19941_6_gram62_run0_eq

def box19941_6_gram62 : Tree 12 := .close 28 0x649884968675869484536532643075ba85b784b7637575b487b360526532a5b174b1b7a1504174ba637575b4a1b4653243b140b1b731b031
private theorem box19941_6_gram62_checked : box19941_6_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram61_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram62_run (by decide +kernel)

private def box19941_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram61_right.bind (run row19941Orientation.signs 5 0xb75475b154b1b7a1b731))).map Grid.toRows)
private def box19941_6_gram63_run0 : Option (Grid 12) := box19941_6_gram63_run0Rows.map Grid.ofRows
private theorem box19941_6_gram63_run0_eq : (box19941_6_gram61_right.bind (run row19941Orientation.signs 5 0xb75475b154b1b7a1b731)) = box19941_6_gram63_run0 := by decide +kernel

private theorem box19941_6_gram63_run : box19941_6_gram61_right.bind (run row19941Orientation.signs 5 0xb75475b154b1b7a1b731) = box19941_6_gram63_run0 :=
  box19941_6_gram63_run0_eq

def box19941_6_gram63 : Tree 12 := .close 5 0xb75475b154b1b7a1b731
private theorem box19941_6_gram63_checked : box19941_6_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram63_run (by decide +kernel)

def box19941_6_gram61 : Tree 12 := .split 14 0x43a7a387637575b487b371b3b073753274b172b1b7a174baa1b454b1 1 11 (28594055385150) box19941_6_gram62 box19941_6_gram63
private theorem box19941_6_gram61_checked : box19941_6_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram57_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram61_run box19941_6_gram61_left_eq box19941_6_gram61_right_eq box19941_6_gram62_checked box19941_6_gram63_checked

def box19941_6_gram57 : Tree 12 := .split 0 0x0 4 11 (87423006527693) box19941_6_gram58 box19941_6_gram61
private theorem box19941_6_gram57_checked : box19941_6_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram55_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram57_run box19941_6_gram57_left_eq box19941_6_gram57_right_eq box19941_6_gram58_checked box19941_6_gram61_checked

def box19941_6_gram55 : Tree 12 := .split 3 0xa1b4b251b731 3 11 (-134486167441727) box19941_6_gram56 box19941_6_gram57
private theorem box19941_6_gram55_checked : box19941_6_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram54_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram55_run box19941_6_gram55_left_eq box19941_6_gram55_right_eq box19941_6_gram56_checked box19941_6_gram57_checked

private def box19941_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram54_right.bind (run row19941Orientation.signs 18 0xb74174ba71b575b1b75175b474b1b7a175bab7a474b1b7a4a5b174baa1b474b154b1b731))).map Grid.toRows)
private def box19941_6_gram64_run0 : Option (Grid 12) := box19941_6_gram64_run0Rows.map Grid.ofRows
private theorem box19941_6_gram64_run0_eq : (box19941_6_gram54_right.bind (run row19941Orientation.signs 18 0xb74174ba71b575b1b75175b474b1b7a175bab7a474b1b7a4a5b174baa1b474b154b1b731)) = box19941_6_gram64_run0 := by decide +kernel

private theorem box19941_6_gram64_run : box19941_6_gram54_right.bind (run row19941Orientation.signs 18 0xb74174ba71b575b1b75175b474b1b7a175bab7a474b1b7a4a5b174baa1b474b154b1b731) = box19941_6_gram64_run0 :=
  box19941_6_gram64_run0_eq

def box19941_6_gram64 : Tree 12 := .close 18 0xb74174ba71b575b1b75175b474b1b7a175bab7a474b1b7a4a5b174baa1b474b154b1b731
private theorem box19941_6_gram64_checked : box19941_6_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram64_run (by decide +kernel)

def box19941_6_gram54 : Tree 12 := .split 0 0x0 1 11 (40359845613659) box19941_6_gram55 box19941_6_gram64
theorem box19941_6_gram54_checked : box19941_6_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram54_run box19941_6_gram54_left_eq box19941_6_gram54_right_eq box19941_6_gram55_checked box19941_6_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
