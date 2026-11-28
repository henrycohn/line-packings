module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

/-! # Gram checks for row 19941 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_8_gram60_run : box19941_8_gram16_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram16_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram16_right

private def box19941_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram16_right 0 0 1 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram60_left : Option (Grid 12) := box19941_8_gram60_leftRows.map Grid.ofRows
private theorem box19941_8_gram60_left_eq : splitChild? row19941Orientation.signs box19941_8_gram16_right 0 0 1 11 (41348115526885) false = box19941_8_gram60_left := by decide +kernel

private def box19941_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram16_right 0 0 1 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram60_right : Option (Grid 12) := box19941_8_gram60_rightRows.map Grid.ofRows
private theorem box19941_8_gram60_right_eq : splitChild? row19941Orientation.signs box19941_8_gram16_right 0 0 1 11 (41348115526885) true = box19941_8_gram60_right := by decide +kernel

private def box19941_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram60_left.bind (run row19941Orientation.signs 4 0x74baa1b4b251b731))).map Grid.toRows)
private def box19941_8_gram61_run0 : Option (Grid 12) := box19941_8_gram61_run0Rows.map Grid.ofRows
private theorem box19941_8_gram61_run0_eq : (box19941_8_gram60_left.bind (run row19941Orientation.signs 4 0x74baa1b4b251b731)) = box19941_8_gram61_run0 := by decide +kernel

private theorem box19941_8_gram61_run : box19941_8_gram60_left.bind (run row19941Orientation.signs 4 0x74baa1b4b251b731) = box19941_8_gram61_run0 :=
  box19941_8_gram61_run0_eq

private def box19941_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram61_run0 0 0 3 11 (-135120817922786) false).map Grid.toRows)
private def box19941_8_gram61_left : Option (Grid 12) := box19941_8_gram61_leftRows.map Grid.ofRows
private theorem box19941_8_gram61_left_eq : splitChild? row19941Orientation.signs box19941_8_gram61_run0 0 0 3 11 (-135120817922786) false = box19941_8_gram61_left := by decide +kernel

private def box19941_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram61_run0 0 0 3 11 (-135120817922786) true).map Grid.toRows)
private def box19941_8_gram61_right : Option (Grid 12) := box19941_8_gram61_rightRows.map Grid.ofRows
private theorem box19941_8_gram61_right_eq : splitChild? row19941Orientation.signs box19941_8_gram61_run0 0 0 3 11 (-135120817922786) true = box19941_8_gram61_right := by decide +kernel

private def box19941_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram61_left.bind (run row19941Orientation.signs 7 0xb7a1b74174ba71bab7a474b1b731))).map Grid.toRows)
private def box19941_8_gram62_run0 : Option (Grid 12) := box19941_8_gram62_run0Rows.map Grid.ofRows
private theorem box19941_8_gram62_run0_eq : (box19941_8_gram61_left.bind (run row19941Orientation.signs 7 0xb7a1b74174ba71bab7a474b1b731)) = box19941_8_gram62_run0 := by decide +kernel

private theorem box19941_8_gram62_run : box19941_8_gram61_left.bind (run row19941Orientation.signs 7 0xb7a1b74174ba71bab7a474b1b731) = box19941_8_gram62_run0 :=
  box19941_8_gram62_run0_eq

def box19941_8_gram62 : Tree 12 := .close 7 0xb7a1b74174ba71bab7a474b1b731
private theorem box19941_8_gram62_checked : box19941_8_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram61_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram62_run (by decide +kernel)

private theorem box19941_8_gram63_run : box19941_8_gram61_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram61_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram61_right

private def box19941_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram61_right 0 0 4 11 (88234466724835) false).map Grid.toRows)
private def box19941_8_gram63_left : Option (Grid 12) := box19941_8_gram63_leftRows.map Grid.ofRows
private theorem box19941_8_gram63_left_eq : splitChild? row19941Orientation.signs box19941_8_gram61_right 0 0 4 11 (88234466724835) false = box19941_8_gram63_left := by decide +kernel

private def box19941_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram61_right 0 0 4 11 (88234466724835) true).map Grid.toRows)
private def box19941_8_gram63_right : Option (Grid 12) := box19941_8_gram63_rightRows.map Grid.ofRows
private theorem box19941_8_gram63_right_eq : splitChild? row19941Orientation.signs box19941_8_gram61_right 0 0 4 11 (88234466724835) true = box19941_8_gram63_right := by decide +kernel

private def box19941_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram63_left.bind (run row19941Orientation.signs 8 0xb07370b1657143b7b073b7a1a1b474b1))).map Grid.toRows)
private def box19941_8_gram64_run0 : Option (Grid 12) := box19941_8_gram64_run0Rows.map Grid.ofRows
private theorem box19941_8_gram64_run0_eq : (box19941_8_gram63_left.bind (run row19941Orientation.signs 8 0xb07370b1657143b7b073b7a1a1b474b1)) = box19941_8_gram64_run0 := by decide +kernel

private theorem box19941_8_gram64_run : box19941_8_gram63_left.bind (run row19941Orientation.signs 8 0xb07370b1657143b7b073b7a1a1b474b1) = box19941_8_gram64_run0 :=
  box19941_8_gram64_run0_eq

private def box19941_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram64_run0 0 0 1 11 (29626527727397) false).map Grid.toRows)
private def box19941_8_gram64_left : Option (Grid 12) := box19941_8_gram64_leftRows.map Grid.ofRows
private theorem box19941_8_gram64_left_eq : splitChild? row19941Orientation.signs box19941_8_gram64_run0 0 0 1 11 (29626527727397) false = box19941_8_gram64_left := by decide +kernel

private def box19941_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram64_run0 0 0 1 11 (29626527727397) true).map Grid.toRows)
private def box19941_8_gram64_right : Option (Grid 12) := box19941_8_gram64_rightRows.map Grid.ofRows
private theorem box19941_8_gram64_right_eq : splitChild? row19941Orientation.signs box19941_8_gram64_run0 0 0 1 11 (29626527727397) true = box19941_8_gram64_right := by decide +kernel

private def box19941_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram64_left.bind (run row19941Orientation.signs 32 0x63756532603263752153b052653232106375653240b121b0b210321063752153b052653263756532b210321063752153b052653221b0b210321075ba85b763752153b0526532b7a1b2103210637587b371b3653221b06320b21075bab05260526532a5b1b7a150416320b210a1b471b3b052605254b143b150b140b1b731b031))).map Grid.toRows)
private def box19941_8_gram65_run0 : Option (Grid 12) := box19941_8_gram65_run0Rows.map Grid.ofRows
private theorem box19941_8_gram65_run0_eq : (box19941_8_gram64_left.bind (run row19941Orientation.signs 32 0x63756532603263752153b052653232106375653240b121b0b210321063752153b052653263756532b210321063752153b052653221b0b210321075ba85b763752153b0526532b7a1b2103210637587b371b3653221b06320b21075bab05260526532a5b1b7a150416320b210a1b471b3b052605254b143b150b140b1b731b031)) = box19941_8_gram65_run0 := by decide +kernel

private def box19941_8_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram65_run0.bind (run row19941Orientation.signs 32 0x63756532603263752153b052653232106375653240b121b0b210321063752153b052653263756532b210321063752153b052653221b0b210321075ba85b76375))).map Grid.toRows)
private def box19941_8_gram65_run32 : Option (Grid 12) := box19941_8_gram65_run32Rows.map Grid.ofRows
private theorem box19941_8_gram65_run32_eq : (box19941_8_gram65_run0.bind (run row19941Orientation.signs 32 0x63756532603263752153b052653232106375653240b121b0b210321063752153b052653263756532b210321063752153b052653221b0b210321075ba85b76375)) = box19941_8_gram65_run32 := by decide +kernel

private theorem box19941_8_gram65_run : box19941_8_gram64_left.bind (run row19941Orientation.signs 64 0x63756532603263752153b052653232106375653240b121b0b210321063752153b052653263756532b210321063752153b052653221b0b210321075ba85b763752153b0526532b7a1b2103210637587b371b3653221b06320b21075bab05260526532a5b1b7a150416320b210a1b471b3b052605254b143b150b140b1b731b031) = box19941_8_gram65_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x63756532603263752153b052653232106375653240b121b0b210321063752153b052653263756532b210321063752153b052653221b0b210321075ba85b763752153b0526532b7a1b2103210637587b371b3653221b06320b21075bab05260526532a5b1b7a150416320b210a1b471b3b052605254b143b150b140b1b731b031 box19941_8_gram65_run0_eq (box19941_8_gram65_run32_eq)

private def box19941_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram65_run32 0 0 3 11 (-123399230123299) false).map Grid.toRows)
private def box19941_8_gram65_left : Option (Grid 12) := box19941_8_gram65_leftRows.map Grid.ofRows
private theorem box19941_8_gram65_left_eq : splitChild? row19941Orientation.signs box19941_8_gram65_run32 0 0 3 11 (-123399230123299) false = box19941_8_gram65_left := by decide +kernel

private def box19941_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram65_run32 0 0 3 11 (-123399230123299) true).map Grid.toRows)
private def box19941_8_gram65_right : Option (Grid 12) := box19941_8_gram65_rightRows.map Grid.ofRows
private theorem box19941_8_gram65_right_eq : splitChild? row19941Orientation.signs box19941_8_gram65_run32 0 0 3 11 (-123399230123299) true = box19941_8_gram65_right := by decide +kernel

private def box19941_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram65_left.bind (run row19941Orientation.signs 32 0x807686758765869487b360436342653242b170b140b1b7a121b06430b210321075ba649885b7a1b7849686756375869487b384b371b3b07342532153b0526532603243b170b140b1b7316430b2103210))).map Grid.toRows)
private def box19941_8_gram66_run0 : Option (Grid 12) := box19941_8_gram66_run0Rows.map Grid.ofRows
private theorem box19941_8_gram66_run0_eq : (box19941_8_gram65_left.bind (run row19941Orientation.signs 32 0x807686758765869487b360436342653242b170b140b1b7a121b06430b210321075ba649885b7a1b7849686756375869487b384b371b3b07342532153b0526532603243b170b140b1b7316430b2103210)) = box19941_8_gram66_run0 := by decide +kernel

private def box19941_8_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram66_run0.bind (run row19941Orientation.signs 8 0x807686758765869487b3604363426532))).map Grid.toRows)
private def box19941_8_gram66_run32 : Option (Grid 12) := box19941_8_gram66_run32Rows.map Grid.ofRows
private theorem box19941_8_gram66_run32_eq : (box19941_8_gram66_run0.bind (run row19941Orientation.signs 8 0x807686758765869487b3604363426532)) = box19941_8_gram66_run32 := by decide +kernel

private theorem box19941_8_gram66_run : box19941_8_gram65_left.bind (run row19941Orientation.signs 40 0x807686758765869487b360436342653242b170b140b1b7a121b06430b210321075ba649885b7a1b7849686756375869487b384b371b3b07342532153b0526532603243b170b140b1b7316430b2103210) = box19941_8_gram66_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x807686758765869487b360436342653242b170b140b1b7a121b06430b210321075ba649885b7a1b7849686756375869487b384b371b3b07342532153b0526532603243b170b140b1b7316430b2103210 box19941_8_gram66_run0_eq (box19941_8_gram66_run32_eq)

def box19941_8_gram66 : Tree 12 := .close 40 0x807686758765869487b360436342653242b170b140b1b7a121b06430b210321075ba649885b7a1b7849686756375869487b384b371b3b07342532153b0526532603243b170b140b1b7316430b2103210
private theorem box19941_8_gram66_checked : box19941_8_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram65_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram66_run (by decide +kernel)

private def box19941_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram65_right.bind (run row19941Orientation.signs 18 0x5362634242b13251532121b064988675869487b384b3b2534253653253b143b1b0316430))).map Grid.toRows)
private def box19941_8_gram67_run0 : Option (Grid 12) := box19941_8_gram67_run0Rows.map Grid.ofRows
private theorem box19941_8_gram67_run0_eq : (box19941_8_gram65_right.bind (run row19941Orientation.signs 18 0x5362634242b13251532121b064988675869487b384b3b2534253653253b143b1b0316430)) = box19941_8_gram67_run0 := by decide +kernel

private theorem box19941_8_gram67_run : box19941_8_gram65_right.bind (run row19941Orientation.signs 18 0x5362634242b13251532121b064988675869487b384b3b2534253653253b143b1b0316430) = box19941_8_gram67_run0 :=
  box19941_8_gram67_run0_eq

def box19941_8_gram67 : Tree 12 := .close 18 0x5362634242b13251532121b064988675869487b384b3b2534253653253b143b1b0316430
private theorem box19941_8_gram67_checked : box19941_8_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram65_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram67_run (by decide +kernel)

def box19941_8_gram65 : Tree 12 := .split 64 0x63756532603263752153b052653232106375653240b121b0b210321063752153b052653263756532b210321063752153b052653221b0b210321075ba85b763752153b0526532b7a1b2103210637587b371b3653221b06320b21075bab05260526532a5b1b7a150416320b210a1b471b3b052605254b143b150b140b1b731b031 3 11 (-123399230123299) box19941_8_gram66 box19941_8_gram67
private theorem box19941_8_gram65_checked : box19941_8_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram64_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram65_run box19941_8_gram65_left_eq box19941_8_gram65_right_eq box19941_8_gram66_checked box19941_8_gram67_checked

private def box19941_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram64_right.bind (run row19941Orientation.signs 14 0xb7a1b751753171b0713075baa1b470b3b073a5b170b1b7a1b051b731))).map Grid.toRows)
private def box19941_8_gram68_run0 : Option (Grid 12) := box19941_8_gram68_run0Rows.map Grid.ofRows
private theorem box19941_8_gram68_run0_eq : (box19941_8_gram64_right.bind (run row19941Orientation.signs 14 0xb7a1b751753171b0713075baa1b470b3b073a5b170b1b7a1b051b731)) = box19941_8_gram68_run0 := by decide +kernel

private theorem box19941_8_gram68_run : box19941_8_gram64_right.bind (run row19941Orientation.signs 14 0xb7a1b751753171b0713075baa1b470b3b073a5b170b1b7a1b051b731) = box19941_8_gram68_run0 :=
  box19941_8_gram68_run0_eq

def box19941_8_gram68 : Tree 12 := .close 14 0xb7a1b751753171b0713075baa1b470b3b073a5b170b1b7a1b051b731
private theorem box19941_8_gram68_checked : box19941_8_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram68_run (by decide +kernel)

def box19941_8_gram64 : Tree 12 := .split 8 0xb07370b1657143b7b073b7a1a1b474b1 1 11 (29626527727397) box19941_8_gram65 box19941_8_gram68
private theorem box19941_8_gram64_checked : box19941_8_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram64_run box19941_8_gram64_left_eq box19941_8_gram64_right_eq box19941_8_gram65_checked box19941_8_gram68_checked

private def box19941_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram63_right.bind (run row19941Orientation.signs 32 0x63756532637565326375b0526532637565326375653263756532637575b4653274b1b7a154b775b471b3b7a1657154b743b771b3753274b172b1b7a174baa1b4))).map Grid.toRows)
private def box19941_8_gram69_run0 : Option (Grid 12) := box19941_8_gram69_run0Rows.map Grid.ofRows
private theorem box19941_8_gram69_run0_eq : (box19941_8_gram63_right.bind (run row19941Orientation.signs 32 0x63756532637565326375b0526532637565326375653263756532637575b4653274b1b7a154b775b471b3b7a1657154b743b771b3753274b172b1b7a174baa1b4)) = box19941_8_gram69_run0 := by decide +kernel

private theorem box19941_8_gram69_run : box19941_8_gram63_right.bind (run row19941Orientation.signs 32 0x63756532637565326375b0526532637565326375653263756532637575b4653274b1b7a154b775b471b3b7a1657154b743b771b3753274b172b1b7a174baa1b4) = box19941_8_gram69_run0 :=
  box19941_8_gram69_run0_eq

private def box19941_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram69_run0 0 0 1 11 (29626527727397) false).map Grid.toRows)
private def box19941_8_gram69_left : Option (Grid 12) := box19941_8_gram69_leftRows.map Grid.ofRows
private theorem box19941_8_gram69_left_eq : splitChild? row19941Orientation.signs box19941_8_gram69_run0 0 0 1 11 (29626527727397) false = box19941_8_gram69_left := by decide +kernel

private def box19941_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram69_run0 0 0 1 11 (29626527727397) true).map Grid.toRows)
private def box19941_8_gram69_right : Option (Grid 12) := box19941_8_gram69_rightRows.map Grid.ofRows
private theorem box19941_8_gram69_right_eq : splitChild? row19941Orientation.signs box19941_8_gram69_run0 0 0 1 11 (29626527727397) true = box19941_8_gram69_right := by decide +kernel

private def box19941_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram69_left.bind (run row19941Orientation.signs 32 0x649884968675869487b384536532b7a13240643075ba649885b784b78675637575b487b371b3425360526532a5b174b1b7a15041324074ba85b7637575b4a1b487b384b34253653274b154b143b140b1b731b031))).map Grid.toRows)
private def box19941_8_gram70_run0 : Option (Grid 12) := box19941_8_gram70_run0Rows.map Grid.ofRows
private theorem box19941_8_gram70_run0_eq : (box19941_8_gram69_left.bind (run row19941Orientation.signs 32 0x649884968675869487b384536532b7a13240643075ba649885b784b78675637575b487b371b3425360526532a5b174b1b7a15041324074ba85b7637575b4a1b487b384b34253653274b154b143b140b1b731b031)) = box19941_8_gram70_run0 := by decide +kernel

private def box19941_8_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram70_run0.bind (run row19941Orientation.signs 10 0x649884968675869487b384536532b7a132406430))).map Grid.toRows)
private def box19941_8_gram70_run32 : Option (Grid 12) := box19941_8_gram70_run32Rows.map Grid.ofRows
private theorem box19941_8_gram70_run32_eq : (box19941_8_gram70_run0.bind (run row19941Orientation.signs 10 0x649884968675869487b384536532b7a132406430)) = box19941_8_gram70_run32 := by decide +kernel

private theorem box19941_8_gram70_run : box19941_8_gram69_left.bind (run row19941Orientation.signs 42 0x649884968675869487b384536532b7a13240643075ba649885b784b78675637575b487b371b3425360526532a5b174b1b7a15041324074ba85b7637575b4a1b487b384b34253653274b154b143b140b1b731b031) = box19941_8_gram70_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x649884968675869487b384536532b7a13240643075ba649885b784b78675637575b487b371b3425360526532a5b174b1b7a15041324074ba85b7637575b4a1b487b384b34253653274b154b143b140b1b731b031 box19941_8_gram70_run0_eq (box19941_8_gram70_run32_eq)

def box19941_8_gram70 : Tree 12 := .close 42 0x649884968675869487b384536532b7a13240643075ba649885b784b78675637575b487b371b3425360526532a5b174b1b7a15041324074ba85b7637575b4a1b487b384b34253653274b154b143b140b1b731b031
private theorem box19941_8_gram70_checked : box19941_8_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram69_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram70_run (by decide +kernel)

private def box19941_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram69_right.bind (run row19941Orientation.signs 3 0x71b575b454b1))).map Grid.toRows)
private def box19941_8_gram71_run0 : Option (Grid 12) := box19941_8_gram71_run0Rows.map Grid.ofRows
private theorem box19941_8_gram71_run0_eq : (box19941_8_gram69_right.bind (run row19941Orientation.signs 3 0x71b575b454b1)) = box19941_8_gram71_run0 := by decide +kernel

private theorem box19941_8_gram71_run : box19941_8_gram69_right.bind (run row19941Orientation.signs 3 0x71b575b454b1) = box19941_8_gram71_run0 :=
  box19941_8_gram71_run0_eq

def box19941_8_gram71 : Tree 12 := .close 3 0x71b575b454b1
private theorem box19941_8_gram71_checked : box19941_8_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram69_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram71_run (by decide +kernel)

def box19941_8_gram69 : Tree 12 := .split 32 0x63756532637565326375b0526532637565326375653263756532637575b4653274b1b7a154b775b471b3b7a1657154b743b771b3753274b172b1b7a174baa1b4 1 11 (29626527727397) box19941_8_gram70 box19941_8_gram71
private theorem box19941_8_gram69_checked : box19941_8_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram63_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram69_run box19941_8_gram69_left_eq box19941_8_gram69_right_eq box19941_8_gram70_checked box19941_8_gram71_checked

def box19941_8_gram63 : Tree 12 := .split 0 0x0 4 11 (88234466724835) box19941_8_gram64 box19941_8_gram69
private theorem box19941_8_gram63_checked : box19941_8_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram61_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram63_run box19941_8_gram63_left_eq box19941_8_gram63_right_eq box19941_8_gram64_checked box19941_8_gram69_checked

def box19941_8_gram61 : Tree 12 := .split 4 0x74baa1b4b251b731 3 11 (-135120817922786) box19941_8_gram62 box19941_8_gram63
private theorem box19941_8_gram61_checked : box19941_8_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram60_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram61_run box19941_8_gram61_left_eq box19941_8_gram61_right_eq box19941_8_gram62_checked box19941_8_gram63_checked

private def box19941_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram60_right.bind (run row19941Orientation.signs 30 0xb17575b471b4b7a474b154b1b471b74174ba71baa1b7b7a1b751a1b775b471b474b1b7a175bab7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731))).map Grid.toRows)
private def box19941_8_gram72_run0 : Option (Grid 12) := box19941_8_gram72_run0Rows.map Grid.ofRows
private theorem box19941_8_gram72_run0_eq : (box19941_8_gram60_right.bind (run row19941Orientation.signs 30 0xb17575b471b4b7a474b154b1b471b74174ba71baa1b7b7a1b751a1b775b471b474b1b7a175bab7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731)) = box19941_8_gram72_run0 := by decide +kernel

private theorem box19941_8_gram72_run : box19941_8_gram60_right.bind (run row19941Orientation.signs 30 0xb17575b471b4b7a474b154b1b471b74174ba71baa1b7b7a1b751a1b775b471b474b1b7a175bab7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731) = box19941_8_gram72_run0 :=
  box19941_8_gram72_run0_eq

def box19941_8_gram72 : Tree 12 := .close 30 0xb17575b471b4b7a474b154b1b471b74174ba71baa1b7b7a1b751a1b775b471b474b1b7a175bab7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731
private theorem box19941_8_gram72_checked : box19941_8_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram60_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram72_run (by decide +kernel)

def box19941_8_gram60 : Tree 12 := .split 0 0x0 1 11 (41348115526885) box19941_8_gram61 box19941_8_gram72
theorem box19941_8_gram60_checked : box19941_8_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram60_run box19941_8_gram60_left_eq box19941_8_gram60_right_eq box19941_8_gram61_checked box19941_8_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
