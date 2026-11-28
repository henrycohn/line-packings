module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

/-! # Gram checks for row 19941 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_5_gram56_run : box19941_5_gram18_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram18_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram18_right

private def box19941_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram18_right 0 0 1 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram56_left : Option (Grid 12) := box19941_5_gram56_leftRows.map Grid.ofRows
private theorem box19941_5_gram56_left_eq : splitChild? row19941Orientation.signs box19941_5_gram18_right 0 0 1 11 (39866347068118) false = box19941_5_gram56_left := by decide +kernel

private def box19941_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram18_right 0 0 1 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram56_right : Option (Grid 12) := box19941_5_gram56_rightRows.map Grid.ofRows
private theorem box19941_5_gram56_right_eq : splitChild? row19941Orientation.signs box19941_5_gram18_right 0 0 1 11 (39866347068118) true = box19941_5_gram56_right := by decide +kernel

private def box19941_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram56_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b4b251b731))).map Grid.toRows)
private def box19941_5_gram57_run0 : Option (Grid 12) := box19941_5_gram57_run0Rows.map Grid.ofRows
private theorem box19941_5_gram57_run0_eq : (box19941_5_gram56_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b4b251b731)) = box19941_5_gram57_run0 := by decide +kernel

private theorem box19941_5_gram57_run : box19941_5_gram56_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b4b251b731) = box19941_5_gram57_run0 :=
  box19941_5_gram57_run0_eq

private def box19941_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram57_run0 0 0 3 11 (-134169114948801) false).map Grid.toRows)
private def box19941_5_gram57_left : Option (Grid 12) := box19941_5_gram57_leftRows.map Grid.ofRows
private theorem box19941_5_gram57_left_eq : splitChild? row19941Orientation.signs box19941_5_gram57_run0 0 0 3 11 (-134169114948801) false = box19941_5_gram57_left := by decide +kernel

private def box19941_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram57_run0 0 0 3 11 (-134169114948801) true).map Grid.toRows)
private def box19941_5_gram57_right : Option (Grid 12) := box19941_5_gram57_rightRows.map Grid.ofRows
private theorem box19941_5_gram57_right_eq : splitChild? row19941Orientation.signs box19941_5_gram57_run0 0 0 3 11 (-134169114948801) true = box19941_5_gram57_right := by decide +kernel

private def box19941_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram57_left.bind (run row19941Orientation.signs 3 0xb74174bab731))).map Grid.toRows)
private def box19941_5_gram58_run0 : Option (Grid 12) := box19941_5_gram58_run0Rows.map Grid.ofRows
private theorem box19941_5_gram58_run0_eq : (box19941_5_gram57_left.bind (run row19941Orientation.signs 3 0xb74174bab731)) = box19941_5_gram58_run0 := by decide +kernel

private theorem box19941_5_gram58_run : box19941_5_gram57_left.bind (run row19941Orientation.signs 3 0xb74174bab731) = box19941_5_gram58_run0 :=
  box19941_5_gram58_run0_eq

def box19941_5_gram58 : Tree 12 := .close 3 0xb74174bab731
private theorem box19941_5_gram58_checked : box19941_5_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram57_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram58_run (by decide +kernel)

private theorem box19941_5_gram59_run : box19941_5_gram57_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram57_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram57_right

private def box19941_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram57_right 0 0 4 11 (87017731008459) false).map Grid.toRows)
private def box19941_5_gram59_left : Option (Grid 12) := box19941_5_gram59_leftRows.map Grid.ofRows
private theorem box19941_5_gram59_left_eq : splitChild? row19941Orientation.signs box19941_5_gram57_right 0 0 4 11 (87017731008459) false = box19941_5_gram59_left := by decide +kernel

private def box19941_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram57_right 0 0 4 11 (87017731008459) true).map Grid.toRows)
private def box19941_5_gram59_right : Option (Grid 12) := box19941_5_gram59_rightRows.map Grid.ofRows
private theorem box19941_5_gram59_right_eq : splitChild? row19941Orientation.signs box19941_5_gram57_right 0 0 4 11 (87017731008459) true = box19941_5_gram59_right := by decide +kernel

private def box19941_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram59_left.bind (run row19941Orientation.signs 26 0x70b1a8b0b052a0b1b210b052b21085b7a073b052b21075baa3b787b3b07370b171b3b073b05270b1b7a171b3b073a5b1b7a1a1b4))).map Grid.toRows)
private def box19941_5_gram60_run0 : Option (Grid 12) := box19941_5_gram60_run0Rows.map Grid.ofRows
private theorem box19941_5_gram60_run0_eq : (box19941_5_gram59_left.bind (run row19941Orientation.signs 26 0x70b1a8b0b052a0b1b210b052b21085b7a073b052b21075baa3b787b3b07370b171b3b073b05270b1b7a171b3b073a5b1b7a1a1b4)) = box19941_5_gram60_run0 := by decide +kernel

private theorem box19941_5_gram60_run : box19941_5_gram59_left.bind (run row19941Orientation.signs 26 0x70b1a8b0b052a0b1b210b052b21085b7a073b052b21075baa3b787b3b07370b171b3b073b05270b1b7a171b3b073a5b1b7a1a1b4) = box19941_5_gram60_run0 :=
  box19941_5_gram60_run0_eq

private def box19941_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram60_run0 0 0 3 11 (-122381268963716) false).map Grid.toRows)
private def box19941_5_gram60_left : Option (Grid 12) := box19941_5_gram60_leftRows.map Grid.ofRows
private theorem box19941_5_gram60_left_eq : splitChild? row19941Orientation.signs box19941_5_gram60_run0 0 0 3 11 (-122381268963716) false = box19941_5_gram60_left := by decide +kernel

private def box19941_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram60_run0 0 0 3 11 (-122381268963716) true).map Grid.toRows)
private def box19941_5_gram60_right : Option (Grid 12) := box19941_5_gram60_rightRows.map Grid.ofRows
private theorem box19941_5_gram60_right_eq : splitChild? row19941Orientation.signs box19941_5_gram60_run0 0 0 3 11 (-122381268963716) true = box19941_5_gram60_right := by decide +kernel

private def box19941_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram60_left.bind (run row19941Orientation.signs 32 0x64306498849686756375869487b360436052653240b1b7a1502121b06430321075ba649885b784b78675637587b371b3b0732153b052605265326032a5b174b170b140b1b7a1502121b0321075ba85b7a1b7a5876375b073b253b052b7a1703121b0b21075ba74baa8b7a587a8b387b384b371b3b073a3b143b1b731))).map Grid.toRows)
private def box19941_5_gram61_run0 : Option (Grid 12) := box19941_5_gram61_run0Rows.map Grid.ofRows
private theorem box19941_5_gram61_run0_eq : (box19941_5_gram60_left.bind (run row19941Orientation.signs 32 0x64306498849686756375869487b360436052653240b1b7a1502121b06430321075ba649885b784b78675637587b371b3b0732153b052605265326032a5b174b170b140b1b7a1502121b0321075ba85b7a1b7a5876375b073b253b052b7a1703121b0b21075ba74baa8b7a587a8b387b384b371b3b073a3b143b1b731)) = box19941_5_gram61_run0 := by decide +kernel

private def box19941_5_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram61_run0.bind (run row19941Orientation.signs 30 0x64306498849686756375869487b360436052653240b1b7a1502121b06430321075ba649885b784b78675637587b371b3b0732153b052605265326032))).map Grid.toRows)
private def box19941_5_gram61_run32 : Option (Grid 12) := box19941_5_gram61_run32Rows.map Grid.ofRows
private theorem box19941_5_gram61_run32_eq : (box19941_5_gram61_run0.bind (run row19941Orientation.signs 30 0x64306498849686756375869487b360436052653240b1b7a1502121b06430321075ba649885b784b78675637587b371b3b0732153b052605265326032)) = box19941_5_gram61_run32 := by decide +kernel

private theorem box19941_5_gram61_run : box19941_5_gram60_left.bind (run row19941Orientation.signs 62 0x64306498849686756375869487b360436052653240b1b7a1502121b06430321075ba649885b784b78675637587b371b3b0732153b052605265326032a5b174b170b140b1b7a1502121b0321075ba85b7a1b7a5876375b073b253b052b7a1703121b0b21075ba74baa8b7a587a8b387b384b371b3b073a3b143b1b731) = box19941_5_gram61_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x64306498849686756375869487b360436052653240b1b7a1502121b06430321075ba649885b784b78675637587b371b3b0732153b052605265326032a5b174b170b140b1b7a1502121b0321075ba85b7a1b7a5876375b073b253b052b7a1703121b0b21075ba74baa8b7a587a8b387b384b371b3b073a3b143b1b731 box19941_5_gram61_run0_eq (box19941_5_gram61_run32_eq)

def box19941_5_gram61 : Tree 12 := .close 62 0x64306498849686756375869487b360436052653240b1b7a1502121b06430321075ba649885b784b78675637587b371b3b0732153b052605265326032a5b174b170b140b1b7a1502121b0321075ba85b7a1b7a5876375b073b253b052b7a1703121b0b21075ba74baa8b7a587a8b387b384b371b3b073a3b143b1b731
private theorem box19941_5_gram61_checked : box19941_5_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram61_run (by decide +kernel)

private def box19941_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram60_right.bind (run row19941Orientation.signs 32 0x643043ba6498a3b78496608586756375869487b385b375b384b380b3b0736052653243b140b1b7a1752184b021b06370b7306430b130713063205310321080b370b3b07350b2b052605272b170b140b1b7a1502121b071b3b073b25343b1))).map Grid.toRows)
private def box19941_5_gram62_run0 : Option (Grid 12) := box19941_5_gram62_run0Rows.map Grid.ofRows
private theorem box19941_5_gram62_run0_eq : (box19941_5_gram60_right.bind (run row19941Orientation.signs 32 0x643043ba6498a3b78496608586756375869487b385b375b384b380b3b0736052653243b140b1b7a1752184b021b06370b7306430b130713063205310321080b370b3b07350b2b052605272b170b140b1b7a1502121b071b3b073b25343b1)) = box19941_5_gram62_run0 := by decide +kernel

private def box19941_5_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram62_run0.bind (run row19941Orientation.signs 15 0x643043ba6498a3b78496608586756375869487b385b375b384b380b3b073))).map Grid.toRows)
private def box19941_5_gram62_run32 : Option (Grid 12) := box19941_5_gram62_run32Rows.map Grid.ofRows
private theorem box19941_5_gram62_run32_eq : (box19941_5_gram62_run0.bind (run row19941Orientation.signs 15 0x643043ba6498a3b78496608586756375869487b385b375b384b380b3b073)) = box19941_5_gram62_run32 := by decide +kernel

private theorem box19941_5_gram62_run : box19941_5_gram60_right.bind (run row19941Orientation.signs 47 0x643043ba6498a3b78496608586756375869487b385b375b384b380b3b0736052653243b140b1b7a1752184b021b06370b7306430b130713063205310321080b370b3b07350b2b052605272b170b140b1b7a1502121b071b3b073b25343b1) = box19941_5_gram62_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x643043ba6498a3b78496608586756375869487b385b375b384b380b3b0736052653243b140b1b7a1752184b021b06370b7306430b130713063205310321080b370b3b07350b2b052605272b170b140b1b7a1502121b071b3b073b25343b1 box19941_5_gram62_run0_eq (box19941_5_gram62_run32_eq)

def box19941_5_gram62 : Tree 12 := .close 47 0x643043ba6498a3b78496608586756375869487b385b375b384b380b3b0736052653243b140b1b7a1752184b021b06370b7306430b130713063205310321080b370b3b07350b2b052605272b170b140b1b7a1502121b071b3b073b25343b1
private theorem box19941_5_gram62_checked : box19941_5_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram60_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram62_run (by decide +kernel)

def box19941_5_gram60 : Tree 12 := .split 26 0x70b1a8b0b052a0b1b210b052b21085b7a073b052b21075baa3b787b3b07370b171b3b073b05270b1b7a171b3b073a5b1b7a1a1b4 3 11 (-122381268963716) box19941_5_gram61 box19941_5_gram62
private theorem box19941_5_gram60_checked : box19941_5_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram60_run box19941_5_gram60_left_eq box19941_5_gram60_right_eq box19941_5_gram61_checked box19941_5_gram62_checked

private def box19941_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram59_right.bind (run row19941Orientation.signs 32 0x6375b0526532b2106375b073653270b1637565326375b073b05265326375653270b1b7a185b7a3b7637575b487b374b371b3b0737532a5b174b172b1b7a1a1b454b1))).map Grid.toRows)
private def box19941_5_gram63_run0 : Option (Grid 12) := box19941_5_gram63_run0Rows.map Grid.ofRows
private theorem box19941_5_gram63_run0_eq : (box19941_5_gram59_right.bind (run row19941Orientation.signs 32 0x6375b0526532b2106375b073653270b1637565326375b073b05265326375653270b1b7a185b7a3b7637575b487b374b371b3b0737532a5b174b172b1b7a1a1b454b1)) = box19941_5_gram63_run0 := by decide +kernel

private def box19941_5_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram63_run0.bind (run row19941Orientation.signs 1 0x6375))).map Grid.toRows)
private def box19941_5_gram63_run32 : Option (Grid 12) := box19941_5_gram63_run32Rows.map Grid.ofRows
private theorem box19941_5_gram63_run32_eq : (box19941_5_gram63_run0.bind (run row19941Orientation.signs 1 0x6375)) = box19941_5_gram63_run32 := by decide +kernel

private theorem box19941_5_gram63_run : box19941_5_gram59_right.bind (run row19941Orientation.signs 33 0x6375b0526532b2106375b073653270b1637565326375b073b05265326375653270b1b7a185b7a3b7637575b487b374b371b3b0737532a5b174b172b1b7a1a1b454b1) = box19941_5_gram63_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x6375b0526532b2106375b073653270b1637565326375b073b05265326375653270b1b7a185b7a3b7637575b487b374b371b3b0737532a5b174b172b1b7a1a1b454b1 box19941_5_gram63_run0_eq (box19941_5_gram63_run32_eq)

private def box19941_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram63_run32 0 0 3 11 (-122381268963716) false).map Grid.toRows)
private def box19941_5_gram63_left : Option (Grid 12) := box19941_5_gram63_leftRows.map Grid.ofRows
private theorem box19941_5_gram63_left_eq : splitChild? row19941Orientation.signs box19941_5_gram63_run32 0 0 3 11 (-122381268963716) false = box19941_5_gram63_left := by decide +kernel

private def box19941_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram63_run32 0 0 3 11 (-122381268963716) true).map Grid.toRows)
private def box19941_5_gram63_right : Option (Grid 12) := box19941_5_gram63_rightRows.map Grid.ofRows
private theorem box19941_5_gram63_right_eq : splitChild? row19941Orientation.signs box19941_5_gram63_run32 0 0 3 11 (-122381268963716) true = box19941_5_gram63_right := by decide +kernel

private def box19941_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram63_left.bind (run row19941Orientation.signs 10 0x754175ba74ba54b7a58775b4a8b374b371b3b731))).map Grid.toRows)
private def box19941_5_gram64_run0 : Option (Grid 12) := box19941_5_gram64_run0Rows.map Grid.ofRows
private theorem box19941_5_gram64_run0_eq : (box19941_5_gram63_left.bind (run row19941Orientation.signs 10 0x754175ba74ba54b7a58775b4a8b374b371b3b731)) = box19941_5_gram64_run0 := by decide +kernel

private theorem box19941_5_gram64_run : box19941_5_gram63_left.bind (run row19941Orientation.signs 10 0x754175ba74ba54b7a58775b4a8b374b371b3b731) = box19941_5_gram64_run0 :=
  box19941_5_gram64_run0_eq

def box19941_5_gram64 : Tree 12 := .close 10 0x754175ba74ba54b7a58775b4a8b374b371b3b731
private theorem box19941_5_gram64_checked : box19941_5_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram63_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram64_run (by decide +kernel)

private def box19941_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram63_right.bind (run row19941Orientation.signs 32 0x64988496867575b4869487b384b36532643274b1b7a142b03240649885b743b542b58675637575b4869487b384b374b354b371b3b0736453b253653243b170b140b1b031))).map Grid.toRows)
private def box19941_5_gram65_run0 : Option (Grid 12) := box19941_5_gram65_run0Rows.map Grid.ofRows
private theorem box19941_5_gram65_run0_eq : (box19941_5_gram63_right.bind (run row19941Orientation.signs 32 0x64988496867575b4869487b384b36532643274b1b7a142b03240649885b743b542b58675637575b4869487b384b374b354b371b3b0736453b253653243b170b140b1b031)) = box19941_5_gram65_run0 := by decide +kernel

private def box19941_5_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram65_run0.bind (run row19941Orientation.signs 2 0x64988496))).map Grid.toRows)
private def box19941_5_gram65_run32 : Option (Grid 12) := box19941_5_gram65_run32Rows.map Grid.ofRows
private theorem box19941_5_gram65_run32_eq : (box19941_5_gram65_run0.bind (run row19941Orientation.signs 2 0x64988496)) = box19941_5_gram65_run32 := by decide +kernel

private theorem box19941_5_gram65_run : box19941_5_gram63_right.bind (run row19941Orientation.signs 34 0x64988496867575b4869487b384b36532643274b1b7a142b03240649885b743b542b58675637575b4869487b384b374b354b371b3b0736453b253653243b170b140b1b031) = box19941_5_gram65_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x64988496867575b4869487b384b36532643274b1b7a142b03240649885b743b542b58675637575b4869487b384b374b354b371b3b0736453b253653243b170b140b1b031 box19941_5_gram65_run0_eq (box19941_5_gram65_run32_eq)

def box19941_5_gram65 : Tree 12 := .close 34 0x64988496867575b4869487b384b36532643274b1b7a142b03240649885b743b542b58675637575b4869487b384b374b354b371b3b0736453b253653243b170b140b1b031
private theorem box19941_5_gram65_checked : box19941_5_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram63_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram65_run (by decide +kernel)

def box19941_5_gram63 : Tree 12 := .split 33 0x6375b0526532b2106375b073653270b1637565326375b073b05265326375653270b1b7a185b7a3b7637575b487b374b371b3b0737532a5b174b172b1b7a1a1b454b1 3 11 (-122381268963716) box19941_5_gram64 box19941_5_gram65
private theorem box19941_5_gram63_checked : box19941_5_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram59_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram63_run box19941_5_gram63_left_eq box19941_5_gram63_right_eq box19941_5_gram64_checked box19941_5_gram65_checked

def box19941_5_gram59 : Tree 12 := .split 0 0x0 4 11 (87017731008459) box19941_5_gram60 box19941_5_gram63
private theorem box19941_5_gram59_checked : box19941_5_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram57_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram59_run box19941_5_gram59_left_eq box19941_5_gram59_right_eq box19941_5_gram60_checked box19941_5_gram63_checked

def box19941_5_gram57 : Tree 12 := .split 6 0x43b774b1b7a1a1b4b251b731 3 11 (-134169114948801) box19941_5_gram58 box19941_5_gram59
private theorem box19941_5_gram57_checked : box19941_5_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram56_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram57_run box19941_5_gram57_left_eq box19941_5_gram57_right_eq box19941_5_gram58_checked box19941_5_gram59_checked

private def box19941_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram56_right.bind (run row19941Orientation.signs 20 0x753171b575b1b7a1b751a1b775b471b475a474b1b7a1b7a474b1b7a4a5b174baa1b474b154b1b731))).map Grid.toRows)
private def box19941_5_gram66_run0 : Option (Grid 12) := box19941_5_gram66_run0Rows.map Grid.ofRows
private theorem box19941_5_gram66_run0_eq : (box19941_5_gram56_right.bind (run row19941Orientation.signs 20 0x753171b575b1b7a1b751a1b775b471b475a474b1b7a1b7a474b1b7a4a5b174baa1b474b154b1b731)) = box19941_5_gram66_run0 := by decide +kernel

private theorem box19941_5_gram66_run : box19941_5_gram56_right.bind (run row19941Orientation.signs 20 0x753171b575b1b7a1b751a1b775b471b475a474b1b7a1b7a474b1b7a4a5b174baa1b474b154b1b731) = box19941_5_gram66_run0 :=
  box19941_5_gram66_run0_eq

def box19941_5_gram66 : Tree 12 := .close 20 0x753171b575b1b7a1b751a1b775b471b475a474b1b7a1b7a474b1b7a4a5b174baa1b474b154b1b731
private theorem box19941_5_gram66_checked : box19941_5_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram56_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram66_run (by decide +kernel)

def box19941_5_gram56 : Tree 12 := .split 0 0x0 1 11 (39866347068118) box19941_5_gram57 box19941_5_gram66
theorem box19941_5_gram56_checked : box19941_5_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram56_run box19941_5_gram56_left_eq box19941_5_gram56_right_eq box19941_5_gram57_checked box19941_5_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
