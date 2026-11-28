module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.Bounds

/-! # Gram checks for row 27702 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27702_14_gram35_run : box27702_14_gram34_left.bind (run row27702Orientation.signs 0 0x0) = box27702_14_gram34_left :=
  run_from_zero row27702Orientation.signs 0 box27702_14_gram34_left

private def box27702_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram34_left 0 0 3 11 (-110618550653804) false).map Grid.toRows)
private def box27702_14_gram35_left : Option (Grid 12) := box27702_14_gram35_leftRows.map Grid.ofRows
private theorem box27702_14_gram35_left_eq : splitChild? row27702Orientation.signs box27702_14_gram34_left 0 0 3 11 (-110618550653804) false = box27702_14_gram35_left := by decide +kernel

private def box27702_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram34_left 0 0 3 11 (-110618550653804) true).map Grid.toRows)
private def box27702_14_gram35_right : Option (Grid 12) := box27702_14_gram35_rightRows.map Grid.ofRows
private theorem box27702_14_gram35_right_eq : splitChild? row27702Orientation.signs box27702_14_gram34_left 0 0 3 11 (-110618550653804) true = box27702_14_gram35_right := by decide +kernel

private def box27702_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram35_left.bind (run row27702Orientation.signs 6 0x63b9a3b8a6b598b365b3ba53))).map Grid.toRows)
private def box27702_14_gram36_run0 : Option (Grid 12) := box27702_14_gram36_run0Rows.map Grid.ofRows
private theorem box27702_14_gram36_run0_eq : (box27702_14_gram35_left.bind (run row27702Orientation.signs 6 0x63b9a3b8a6b598b365b3ba53)) = box27702_14_gram36_run0 := by decide +kernel

private theorem box27702_14_gram36_run : box27702_14_gram35_left.bind (run row27702Orientation.signs 6 0x63b9a3b8a6b598b365b3ba53) = box27702_14_gram36_run0 :=
  box27702_14_gram36_run0_eq

private def box27702_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram36_run0 0 0 1 11 (48341067640379) false).map Grid.toRows)
private def box27702_14_gram36_left : Option (Grid 12) := box27702_14_gram36_leftRows.map Grid.ofRows
private theorem box27702_14_gram36_left_eq : splitChild? row27702Orientation.signs box27702_14_gram36_run0 0 0 1 11 (48341067640379) false = box27702_14_gram36_left := by decide +kernel

private def box27702_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram36_run0 0 0 1 11 (48341067640379) true).map Grid.toRows)
private def box27702_14_gram36_right : Option (Grid 12) := box27702_14_gram36_rightRows.map Grid.ofRows
private theorem box27702_14_gram36_right_eq : splitChild? row27702Orientation.signs box27702_14_gram36_run0 0 0 1 11 (48341067640379) true = box27702_14_gram36_right := by decide +kernel

private def box27702_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram36_left.bind (run row27702Orientation.signs 31 0x3261613221b03210b261326121b06132b26121b03210b2636132326121b03210b26121b0b263b261326161b382a36193321091b321b091b8849343b1b031))).map Grid.toRows)
private def box27702_14_gram37_run0 : Option (Grid 12) := box27702_14_gram37_run0Rows.map Grid.ofRows
private theorem box27702_14_gram37_run0_eq : (box27702_14_gram36_left.bind (run row27702Orientation.signs 31 0x3261613221b03210b261326121b06132b26121b03210b2636132326121b03210b26121b0b263b261326161b382a36193321091b321b091b8849343b1b031)) = box27702_14_gram37_run0 := by decide +kernel

private theorem box27702_14_gram37_run : box27702_14_gram36_left.bind (run row27702Orientation.signs 31 0x3261613221b03210b261326121b06132b26121b03210b2636132326121b03210b26121b0b263b261326161b382a36193321091b321b091b8849343b1b031) = box27702_14_gram37_run0 :=
  box27702_14_gram37_run0_eq

private def box27702_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram37_run0 0 0 3 11 (-120489637762674) false).map Grid.toRows)
private def box27702_14_gram37_left : Option (Grid 12) := box27702_14_gram37_leftRows.map Grid.ofRows
private theorem box27702_14_gram37_left_eq : splitChild? row27702Orientation.signs box27702_14_gram37_run0 0 0 3 11 (-120489637762674) false = box27702_14_gram37_left := by decide +kernel

private def box27702_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram37_run0 0 0 3 11 (-120489637762674) true).map Grid.toRows)
private def box27702_14_gram37_right : Option (Grid 12) := box27702_14_gram37_rightRows.map Grid.ofRows
private theorem box27702_14_gram37_right_eq : splitChild? row27702Orientation.signs box27702_14_gram37_run0 0 0 3 11 (-120489637762674) true = box27702_14_gram37_right := by decide +kernel

private def box27702_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram37_left.bind (run row27702Orientation.signs 20 0x613221b03210a9b88193ba83a283b2618261326121b086b963b9a3b898b391b38163ba53b261b031))).map Grid.toRows)
private def box27702_14_gram38_run0 : Option (Grid 12) := box27702_14_gram38_run0Rows.map Grid.ofRows
private theorem box27702_14_gram38_run0_eq : (box27702_14_gram37_left.bind (run row27702Orientation.signs 20 0x613221b03210a9b88193ba83a283b2618261326121b086b963b9a3b898b391b38163ba53b261b031)) = box27702_14_gram38_run0 := by decide +kernel

private theorem box27702_14_gram38_run : box27702_14_gram37_left.bind (run row27702Orientation.signs 20 0x613221b03210a9b88193ba83a283b2618261326121b086b963b9a3b898b391b38163ba53b261b031) = box27702_14_gram38_run0 :=
  box27702_14_gram38_run0_eq

private def box27702_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram38_run0 0 0 1 11 (38559714949544) false).map Grid.toRows)
private def box27702_14_gram38_left : Option (Grid 12) := box27702_14_gram38_leftRows.map Grid.ofRows
private theorem box27702_14_gram38_left_eq : splitChild? row27702Orientation.signs box27702_14_gram38_run0 0 0 1 11 (38559714949544) false = box27702_14_gram38_left := by decide +kernel

private def box27702_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram38_run0 0 0 1 11 (38559714949544) true).map Grid.toRows)
private def box27702_14_gram38_right : Option (Grid 12) := box27702_14_gram38_rightRows.map Grid.ofRows
private theorem box27702_14_gram38_right_eq : splitChild? row27702Orientation.signs box27702_14_gram38_run0 0 0 1 11 (38559714949544) true = box27702_14_gram38_right := by decide +kernel

private def box27702_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram38_left.bind (run row27702Orientation.signs 12 0x94314321213042a7a4b391b3a28343b182b142b132b1b261))).map Grid.toRows)
private def box27702_14_gram39_run0 : Option (Grid 12) := box27702_14_gram39_run0Rows.map Grid.ofRows
private theorem box27702_14_gram39_run0_eq : (box27702_14_gram38_left.bind (run row27702Orientation.signs 12 0x94314321213042a7a4b391b3a28343b182b142b132b1b261)) = box27702_14_gram39_run0 := by decide +kernel

private theorem box27702_14_gram39_run : box27702_14_gram38_left.bind (run row27702Orientation.signs 12 0x94314321213042a7a4b391b3a28343b182b142b132b1b261) = box27702_14_gram39_run0 :=
  box27702_14_gram39_run0_eq

def box27702_14_gram39 : Tree 12 := .close 12 0x94314321213042a7a4b391b3a28343b182b142b132b1b261
private theorem box27702_14_gram39_checked : box27702_14_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram39_run (by decide +kernel)

private def box27702_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram38_right.bind (run row27702Orientation.signs 18 0xb42121b0b490b24042a7a4939083a263a653a63265b143b142b132b180b140b1b261b031))).map Grid.toRows)
private def box27702_14_gram40_run0 : Option (Grid 12) := box27702_14_gram40_run0Rows.map Grid.ofRows
private theorem box27702_14_gram40_run0_eq : (box27702_14_gram38_right.bind (run row27702Orientation.signs 18 0xb42121b0b490b24042a7a4939083a263a653a63265b143b142b132b180b140b1b261b031)) = box27702_14_gram40_run0 := by decide +kernel

private theorem box27702_14_gram40_run : box27702_14_gram38_right.bind (run row27702Orientation.signs 18 0xb42121b0b490b24042a7a4939083a263a653a63265b143b142b132b180b140b1b261b031) = box27702_14_gram40_run0 :=
  box27702_14_gram40_run0_eq

def box27702_14_gram40 : Tree 12 := .close 18 0xb42121b0b490b24042a7a4939083a263a653a63265b143b142b132b180b140b1b261b031
private theorem box27702_14_gram40_checked : box27702_14_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram40_run (by decide +kernel)

def box27702_14_gram38 : Tree 12 := .split 20 0x613221b03210a9b88193ba83a283b2618261326121b086b963b9a3b898b391b38163ba53b261b031 1 11 (38559714949544) box27702_14_gram39 box27702_14_gram40
private theorem box27702_14_gram38_checked : box27702_14_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram38_run box27702_14_gram38_left_eq box27702_14_gram38_right_eq box27702_14_gram39_checked box27702_14_gram40_checked

private def box27702_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram37_right.bind (run row27702Orientation.signs 32 0xa186a16561b365a3a673a65373b27382b7427642a632613286b165b182b142b132b16481b261b231b32153212130321042a7a4b3a2b38193526343b291b2b132613265b184b152b142b1b26132612130b720321042a786b3a2b381936132b26132612130321063b998b3a4b391b361b3613243b132b1b261b03121303210))).map Grid.toRows)
private def box27702_14_gram41_run0 : Option (Grid 12) := box27702_14_gram41_run0Rows.map Grid.ofRows
private theorem box27702_14_gram41_run0_eq : (box27702_14_gram37_right.bind (run row27702Orientation.signs 32 0xa186a16561b365a3a673a65373b27382b7427642a632613286b165b182b142b132b16481b261b231b32153212130321042a7a4b3a2b38193526343b291b2b132613265b184b152b142b1b26132612130b720321042a786b3a2b381936132b26132612130321063b998b3a4b391b361b3613243b132b1b261b03121303210)) = box27702_14_gram41_run0 := by decide +kernel

private def box27702_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram41_run0.bind (run row27702Orientation.signs 31 0xa186a16561b365a3a673a65373b27382b7427642a632613286b165b182b142b132b16481b261b231b32153212130321042a7a4b3a2b38193526343b291b2))).map Grid.toRows)
private def box27702_14_gram41_run32 : Option (Grid 12) := box27702_14_gram41_run32Rows.map Grid.ofRows
private theorem box27702_14_gram41_run32_eq : (box27702_14_gram41_run0.bind (run row27702Orientation.signs 31 0xa186a16561b365a3a673a65373b27382b7427642a632613286b165b182b142b132b16481b261b231b32153212130321042a7a4b3a2b38193526343b291b2)) = box27702_14_gram41_run32 := by decide +kernel

private theorem box27702_14_gram41_run : box27702_14_gram37_right.bind (run row27702Orientation.signs 63 0xa186a16561b365a3a673a65373b27382b7427642a632613286b165b182b142b132b16481b261b231b32153212130321042a7a4b3a2b38193526343b291b2b132613265b184b152b142b1b26132612130b720321042a786b3a2b381936132b26132612130321063b998b3a4b391b361b3613243b132b1b261b03121303210) = box27702_14_gram41_run32 :=
  run_from_eq row27702Orientation.signs 32 31 0xa186a16561b365a3a673a65373b27382b7427642a632613286b165b182b142b132b16481b261b231b32153212130321042a7a4b3a2b38193526343b291b2b132613265b184b152b142b1b26132612130b720321042a786b3a2b381936132b26132612130321063b998b3a4b391b361b3613243b132b1b261b03121303210 box27702_14_gram41_run0_eq (box27702_14_gram41_run32_eq)

def box27702_14_gram41 : Tree 12 := .close 63 0xa186a16561b365a3a673a65373b27382b7427642a632613286b165b182b142b132b16481b261b231b32153212130321042a7a4b3a2b38193526343b291b2b132613265b184b152b142b1b26132612130b720321042a786b3a2b381936132b26132612130321063b998b3a4b391b361b3613243b132b1b261b03121303210
private theorem box27702_14_gram41_checked : box27702_14_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram41_run (by decide +kernel)

def box27702_14_gram37 : Tree 12 := .split 31 0x3261613221b03210b261326121b06132b26121b03210b2636132326121b03210b26121b0b263b261326161b382a36193321091b321b091b8849343b1b031 3 11 (-120489637762674) box27702_14_gram38 box27702_14_gram41
private theorem box27702_14_gram37_checked : box27702_14_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram37_run box27702_14_gram37_left_eq box27702_14_gram37_right_eq box27702_14_gram38_checked box27702_14_gram41_checked

private def box27702_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram36_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_14_gram42_run0 : Option (Grid 12) := box27702_14_gram42_run0Rows.map Grid.ofRows
private theorem box27702_14_gram42_run0_eq : (box27702_14_gram36_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_14_gram42_run0 := by decide +kernel

private theorem box27702_14_gram42_run : box27702_14_gram36_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_14_gram42_run0 :=
  box27702_14_gram42_run0_eq

private def box27702_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram42_run0 0 0 3 11 (-120489637762674) false).map Grid.toRows)
private def box27702_14_gram42_left : Option (Grid 12) := box27702_14_gram42_leftRows.map Grid.ofRows
private theorem box27702_14_gram42_left_eq : splitChild? row27702Orientation.signs box27702_14_gram42_run0 0 0 3 11 (-120489637762674) false = box27702_14_gram42_left := by decide +kernel

private def box27702_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram42_run0 0 0 3 11 (-120489637762674) true).map Grid.toRows)
private def box27702_14_gram42_right : Option (Grid 12) := box27702_14_gram42_rightRows.map Grid.ofRows
private theorem box27702_14_gram42_right_eq : splitChild? row27702Orientation.signs box27702_14_gram42_run0 0 0 3 11 (-120489637762674) true = box27702_14_gram42_right := by decide +kernel

private def box27702_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram42_left.bind (run row27702Orientation.signs 5 0x61b386b963b9a3b898b3))).map Grid.toRows)
private def box27702_14_gram43_run0 : Option (Grid 12) := box27702_14_gram43_run0Rows.map Grid.ofRows
private theorem box27702_14_gram43_run0_eq : (box27702_14_gram42_left.bind (run row27702Orientation.signs 5 0x61b386b963b9a3b898b3)) = box27702_14_gram43_run0 := by decide +kernel

private theorem box27702_14_gram43_run : box27702_14_gram42_left.bind (run row27702Orientation.signs 5 0x61b386b963b9a3b898b3) = box27702_14_gram43_run0 :=
  box27702_14_gram43_run0_eq

private def box27702_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram43_run0 0 0 1 11 (58122420331214) false).map Grid.toRows)
private def box27702_14_gram43_left : Option (Grid 12) := box27702_14_gram43_leftRows.map Grid.ofRows
private theorem box27702_14_gram43_left_eq : splitChild? row27702Orientation.signs box27702_14_gram43_run0 0 0 1 11 (58122420331214) false = box27702_14_gram43_left := by decide +kernel

private def box27702_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram43_run0 0 0 1 11 (58122420331214) true).map Grid.toRows)
private def box27702_14_gram43_right : Option (Grid 12) := box27702_14_gram43_rightRows.map Grid.ofRows
private theorem box27702_14_gram43_right_eq : splitChild? row27702Orientation.signs box27702_14_gram43_run0 0 0 1 11 (58122420331214) true = box27702_14_gram43_right := by decide +kernel

private def box27702_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram43_left.bind (run row27702Orientation.signs 32 0xb42042a7a25352b1b2613261403152b021b03210a4b861b3849343b1b26121b0b49061b991b3908380b1b261403161b021b091b881b3608384b143b180b150b1b031))).map Grid.toRows)
private def box27702_14_gram44_run0 : Option (Grid 12) := box27702_14_gram44_run0Rows.map Grid.ofRows
private theorem box27702_14_gram44_run0_eq : (box27702_14_gram43_left.bind (run row27702Orientation.signs 32 0xb42042a7a25352b1b2613261403152b021b03210a4b861b3849343b1b26121b0b49061b991b3908380b1b261403161b021b091b881b3608384b143b180b150b1b031)) = box27702_14_gram44_run0 := by decide +kernel

private def box27702_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram44_run0.bind (run row27702Orientation.signs 1 0xb420))).map Grid.toRows)
private def box27702_14_gram44_run32 : Option (Grid 12) := box27702_14_gram44_run32Rows.map Grid.ofRows
private theorem box27702_14_gram44_run32_eq : (box27702_14_gram44_run0.bind (run row27702Orientation.signs 1 0xb420)) = box27702_14_gram44_run32 := by decide +kernel

private theorem box27702_14_gram44_run : box27702_14_gram43_left.bind (run row27702Orientation.signs 33 0xb42042a7a25352b1b2613261403152b021b03210a4b861b3849343b1b26121b0b49061b991b3908380b1b261403161b021b091b881b3608384b143b180b150b1b031) = box27702_14_gram44_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0xb42042a7a25352b1b2613261403152b021b03210a4b861b3849343b1b26121b0b49061b991b3908380b1b261403161b021b091b881b3608384b143b180b150b1b031 box27702_14_gram44_run0_eq (box27702_14_gram44_run32_eq)

def box27702_14_gram44 : Tree 12 := .close 33 0xb42042a7a25352b1b2613261403152b021b03210a4b861b3849343b1b26121b0b49061b991b3908380b1b261403161b021b091b881b3608384b143b180b150b1b031
private theorem box27702_14_gram44_checked : box27702_14_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram44_run (by decide +kernel)

private def box27702_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram43_right.bind (run row27702Orientation.signs 16 0x52b0534154b1b4905490321080b3908380b150b1b031b0626083809191b343b1))).map Grid.toRows)
private def box27702_14_gram45_run0 : Option (Grid 12) := box27702_14_gram45_run0Rows.map Grid.ofRows
private theorem box27702_14_gram45_run0_eq : (box27702_14_gram43_right.bind (run row27702Orientation.signs 16 0x52b0534154b1b4905490321080b3908380b150b1b031b0626083809191b343b1)) = box27702_14_gram45_run0 := by decide +kernel

private theorem box27702_14_gram45_run : box27702_14_gram43_right.bind (run row27702Orientation.signs 16 0x52b0534154b1b4905490321080b3908380b150b1b031b0626083809191b343b1) = box27702_14_gram45_run0 :=
  box27702_14_gram45_run0_eq

private def box27702_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram45_run0 0 0 3 11 (-125425181317109) false).map Grid.toRows)
private def box27702_14_gram45_left : Option (Grid 12) := box27702_14_gram45_leftRows.map Grid.ofRows
private theorem box27702_14_gram45_left_eq : splitChild? row27702Orientation.signs box27702_14_gram45_run0 0 0 3 11 (-125425181317109) false = box27702_14_gram45_left := by decide +kernel

private def box27702_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram45_run0 0 0 3 11 (-125425181317109) true).map Grid.toRows)
private def box27702_14_gram45_right : Option (Grid 12) := box27702_14_gram45_rightRows.map Grid.ofRows
private theorem box27702_14_gram45_right_eq : splitChild? row27702Orientation.signs box27702_14_gram45_run0 0 0 3 11 (-125425181317109) true = box27702_14_gram45_right := by decide +kernel

private def box27702_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram45_left.bind (run row27702Orientation.signs 21 0xb42042a7b263a263a653b2612160325063b9a4b8a3b852b661b565b361b384936083ba5343b150b1b031))).map Grid.toRows)
private def box27702_14_gram46_run0 : Option (Grid 12) := box27702_14_gram46_run0Rows.map Grid.ofRows
private theorem box27702_14_gram46_run0_eq : (box27702_14_gram45_left.bind (run row27702Orientation.signs 21 0xb42042a7b263a263a653b2612160325063b9a4b8a3b852b661b565b361b384936083ba5343b150b1b031)) = box27702_14_gram46_run0 := by decide +kernel

private theorem box27702_14_gram46_run : box27702_14_gram45_left.bind (run row27702Orientation.signs 21 0xb42042a7b263a263a653b2612160325063b9a4b8a3b852b661b565b361b384936083ba5343b150b1b031) = box27702_14_gram46_run0 :=
  box27702_14_gram46_run0_eq

def box27702_14_gram46 : Tree 12 := .close 21 0xb42042a7b263a263a653b2612160325063b9a4b8a3b852b661b565b361b384936083ba5343b150b1b031
private theorem box27702_14_gram46_checked : box27702_14_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram46_run (by decide +kernel)

private def box27702_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram45_right.bind (run row27702Orientation.signs 17 0xb42042a7a2b1b26121b0b490b260a4b8a1b561b565b361b384936083ba5353b1b031))).map Grid.toRows)
private def box27702_14_gram47_run0 : Option (Grid 12) := box27702_14_gram47_run0Rows.map Grid.ofRows
private theorem box27702_14_gram47_run0_eq : (box27702_14_gram45_right.bind (run row27702Orientation.signs 17 0xb42042a7a2b1b26121b0b490b260a4b8a1b561b565b361b384936083ba5353b1b031)) = box27702_14_gram47_run0 := by decide +kernel

private theorem box27702_14_gram47_run : box27702_14_gram45_right.bind (run row27702Orientation.signs 17 0xb42042a7a2b1b26121b0b490b260a4b8a1b561b565b361b384936083ba5353b1b031) = box27702_14_gram47_run0 :=
  box27702_14_gram47_run0_eq

def box27702_14_gram47 : Tree 12 := .close 17 0xb42042a7a2b1b26121b0b490b260a4b8a1b561b565b361b384936083ba5353b1b031
private theorem box27702_14_gram47_checked : box27702_14_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram47_run (by decide +kernel)

def box27702_14_gram45 : Tree 12 := .split 16 0x52b0534154b1b4905490321080b3908380b150b1b031b0626083809191b343b1 3 11 (-125425181317109) box27702_14_gram46 box27702_14_gram47
private theorem box27702_14_gram45_checked : box27702_14_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram45_run box27702_14_gram45_left_eq box27702_14_gram45_right_eq box27702_14_gram46_checked box27702_14_gram47_checked

def box27702_14_gram43 : Tree 12 := .split 5 0x61b386b963b9a3b898b3 1 11 (58122420331214) box27702_14_gram44 box27702_14_gram45
private theorem box27702_14_gram43_checked : box27702_14_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram43_run box27702_14_gram43_left_eq box27702_14_gram43_right_eq box27702_14_gram44_checked box27702_14_gram45_checked

private def box27702_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram42_right.bind (run row27702Orientation.signs 31 0xb26332613210526321b03210856365b1b26152b021b061b38193b263b261321061b9a4b891b361b38593849321b086b963b991b898b381b343b150b1b031))).map Grid.toRows)
private def box27702_14_gram48_run0 : Option (Grid 12) := box27702_14_gram48_run0Rows.map Grid.ofRows
private theorem box27702_14_gram48_run0_eq : (box27702_14_gram42_right.bind (run row27702Orientation.signs 31 0xb26332613210526321b03210856365b1b26152b021b061b38193b263b261321061b9a4b891b361b38593849321b086b963b991b898b381b343b150b1b031)) = box27702_14_gram48_run0 := by decide +kernel

private theorem box27702_14_gram48_run : box27702_14_gram42_right.bind (run row27702Orientation.signs 31 0xb26332613210526321b03210856365b1b26152b021b061b38193b263b261321061b9a4b891b361b38593849321b086b963b991b898b381b343b150b1b031) = box27702_14_gram48_run0 :=
  box27702_14_gram48_run0_eq

private def box27702_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram48_run0 0 0 1 11 (58122420331214) false).map Grid.toRows)
private def box27702_14_gram48_left : Option (Grid 12) := box27702_14_gram48_leftRows.map Grid.ofRows
private theorem box27702_14_gram48_left_eq : splitChild? row27702Orientation.signs box27702_14_gram48_run0 0 0 1 11 (58122420331214) false = box27702_14_gram48_left := by decide +kernel

private def box27702_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram48_run0 0 0 1 11 (58122420331214) true).map Grid.toRows)
private def box27702_14_gram48_right : Option (Grid 12) := box27702_14_gram48_rightRows.map Grid.ofRows
private theorem box27702_14_gram48_right_eq : splitChild? row27702Orientation.signs box27702_14_gram48_run0 0 0 1 11 (58122420331214) true = box27702_14_gram48_right := by decide +kernel

private def box27702_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram48_left.bind (run row27702Orientation.signs 25 0xa274a253a47253b1a2b152b142b1b261326121b0a4b853b842a7a2b5a1b5ba85a4b361b3849385b184b143b152b1b261b031))).map Grid.toRows)
private def box27702_14_gram49_run0 : Option (Grid 12) := box27702_14_gram49_run0Rows.map Grid.ofRows
private theorem box27702_14_gram49_run0_eq : (box27702_14_gram48_left.bind (run row27702Orientation.signs 25 0xa274a253a47253b1a2b152b142b1b261326121b0a4b853b842a7a2b5a1b5ba85a4b361b3849385b184b143b152b1b261b031)) = box27702_14_gram49_run0 := by decide +kernel

private theorem box27702_14_gram49_run : box27702_14_gram48_left.bind (run row27702Orientation.signs 25 0xa274a253a47253b1a2b152b142b1b261326121b0a4b853b842a7a2b5a1b5ba85a4b361b3849385b184b143b152b1b261b031) = box27702_14_gram49_run0 :=
  box27702_14_gram49_run0_eq

def box27702_14_gram49 : Tree 12 := .close 25 0xa274a253a47253b1a2b152b142b1b261326121b0a4b853b842a7a2b5a1b5ba85a4b361b3849385b184b143b152b1b261b031
private theorem box27702_14_gram49_checked : box27702_14_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram49_run (by decide +kernel)

private def box27702_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram48_right.bind (run row27702Orientation.signs 29 0x32a5a274a253a47253b1a2b152b142b1b261326121b0b4903210a4b853b842a7a1b5ba8561b384939083a25385b184b143b152b180b1b03121b0))).map Grid.toRows)
private def box27702_14_gram50_run0 : Option (Grid 12) := box27702_14_gram50_run0Rows.map Grid.ofRows
private theorem box27702_14_gram50_run0_eq : (box27702_14_gram48_right.bind (run row27702Orientation.signs 29 0x32a5a274a253a47253b1a2b152b142b1b261326121b0b4903210a4b853b842a7a1b5ba8561b384939083a25385b184b143b152b180b1b03121b0)) = box27702_14_gram50_run0 := by decide +kernel

private theorem box27702_14_gram50_run : box27702_14_gram48_right.bind (run row27702Orientation.signs 29 0x32a5a274a253a47253b1a2b152b142b1b261326121b0b4903210a4b853b842a7a1b5ba8561b384939083a25385b184b143b152b180b1b03121b0) = box27702_14_gram50_run0 :=
  box27702_14_gram50_run0_eq

def box27702_14_gram50 : Tree 12 := .close 29 0x32a5a274a253a47253b1a2b152b142b1b261326121b0b4903210a4b853b842a7a1b5ba8561b384939083a25385b184b143b152b180b1b03121b0
private theorem box27702_14_gram50_checked : box27702_14_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram50_run (by decide +kernel)

def box27702_14_gram48 : Tree 12 := .split 31 0xb26332613210526321b03210856365b1b26152b021b061b38193b263b261321061b9a4b891b361b38593849321b086b963b991b898b381b343b150b1b031 1 11 (58122420331214) box27702_14_gram49 box27702_14_gram50
private theorem box27702_14_gram48_checked : box27702_14_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram48_run box27702_14_gram48_left_eq box27702_14_gram48_right_eq box27702_14_gram49_checked box27702_14_gram50_checked

def box27702_14_gram42 : Tree 12 := .split 1 0xb041 3 11 (-120489637762674) box27702_14_gram43 box27702_14_gram48
private theorem box27702_14_gram42_checked : box27702_14_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram42_run box27702_14_gram42_left_eq box27702_14_gram42_right_eq box27702_14_gram43_checked box27702_14_gram48_checked

def box27702_14_gram36 : Tree 12 := .split 6 0x63b9a3b8a6b598b365b3ba53 1 11 (48341067640379) box27702_14_gram37 box27702_14_gram42
private theorem box27702_14_gram36_checked : box27702_14_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram36_run box27702_14_gram36_left_eq box27702_14_gram36_right_eq box27702_14_gram37_checked box27702_14_gram42_checked

private def box27702_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram35_right.bind (run row27702Orientation.signs 6 0x61b3b03163b998b3b04343b1))).map Grid.toRows)
private def box27702_14_gram51_run0 : Option (Grid 12) := box27702_14_gram51_run0Rows.map Grid.ofRows
private theorem box27702_14_gram51_run0_eq : (box27702_14_gram35_right.bind (run row27702Orientation.signs 6 0x61b3b03163b998b3b04343b1)) = box27702_14_gram51_run0 := by decide +kernel

private theorem box27702_14_gram51_run : box27702_14_gram35_right.bind (run row27702Orientation.signs 6 0x61b3b03163b998b3b04343b1) = box27702_14_gram51_run0 :=
  box27702_14_gram51_run0_eq

private def box27702_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram51_run0 0 0 1 11 (48341067640379) false).map Grid.toRows)
private def box27702_14_gram51_left : Option (Grid 12) := box27702_14_gram51_leftRows.map Grid.ofRows
private theorem box27702_14_gram51_left_eq : splitChild? row27702Orientation.signs box27702_14_gram51_run0 0 0 1 11 (48341067640379) false = box27702_14_gram51_left := by decide +kernel

private def box27702_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram51_run0 0 0 1 11 (48341067640379) true).map Grid.toRows)
private def box27702_14_gram51_right : Option (Grid 12) := box27702_14_gram51_rightRows.map Grid.ofRows
private theorem box27702_14_gram51_right_eq : splitChild? row27702Orientation.signs box27702_14_gram51_run0 0 0 1 11 (48341067640379) true = box27702_14_gram51_right := by decide +kernel

private def box27702_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram51_left.bind (run row27702Orientation.signs 29 0x321021b6613232b1b261b23121303210613232b12130321032b992b6b263326121b0321061b3b26121b0b210619464b391b3914343b1b03121b0))).map Grid.toRows)
private def box27702_14_gram52_run0 : Option (Grid 12) := box27702_14_gram52_run0Rows.map Grid.ofRows
private theorem box27702_14_gram52_run0_eq : (box27702_14_gram51_left.bind (run row27702Orientation.signs 29 0x321021b6613232b1b261b23121303210613232b12130321032b992b6b263326121b0321061b3b26121b0b210619464b391b3914343b1b03121b0)) = box27702_14_gram52_run0 := by decide +kernel

private theorem box27702_14_gram52_run : box27702_14_gram51_left.bind (run row27702Orientation.signs 29 0x321021b6613232b1b261b23121303210613232b12130321032b992b6b263326121b0321061b3b26121b0b210619464b391b3914343b1b03121b0) = box27702_14_gram52_run0 :=
  box27702_14_gram52_run0_eq

def box27702_14_gram52 : Tree 12 := .close 29 0x321021b6613232b1b261b23121303210613232b12130321032b992b6b263326121b0321061b3b26121b0b210619464b391b3914343b1b03121b0
private theorem box27702_14_gram52_checked : box27702_14_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram52_run (by decide +kernel)

private def box27702_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram51_right.bind (run row27702Orientation.signs 5 0x321021b091b881b3b031))).map Grid.toRows)
private def box27702_14_gram53_run0 : Option (Grid 12) := box27702_14_gram53_run0Rows.map Grid.ofRows
private theorem box27702_14_gram53_run0_eq : (box27702_14_gram51_right.bind (run row27702Orientation.signs 5 0x321021b091b881b3b031)) = box27702_14_gram53_run0 := by decide +kernel

private theorem box27702_14_gram53_run : box27702_14_gram51_right.bind (run row27702Orientation.signs 5 0x321021b091b881b3b031) = box27702_14_gram53_run0 :=
  box27702_14_gram53_run0_eq

private def box27702_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram53_run0 0 0 3 11 (-100747463544934) false).map Grid.toRows)
private def box27702_14_gram53_left : Option (Grid 12) := box27702_14_gram53_leftRows.map Grid.ofRows
private theorem box27702_14_gram53_left_eq : splitChild? row27702Orientation.signs box27702_14_gram53_run0 0 0 3 11 (-100747463544934) false = box27702_14_gram53_left := by decide +kernel

private def box27702_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram53_run0 0 0 3 11 (-100747463544934) true).map Grid.toRows)
private def box27702_14_gram53_right : Option (Grid 12) := box27702_14_gram53_rightRows.map Grid.ofRows
private theorem box27702_14_gram53_right_eq : splitChild? row27702Orientation.signs box27702_14_gram53_run0 0 0 3 11 (-100747463544934) true = box27702_14_gram53_right := by decide +kernel

private def box27702_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram53_left.bind (run row27702Orientation.signs 32 0x32a5a295a274a493a972a472974252b1b26192414231432121303210a9b842a792b3ba53a253613253b152b1b2613261532121303210a4b8ba85613252b1b261326121303210613285b13261213032108563526365b1326152b021b086b365b361b384938193b26384b1b26163b961b9a3b898b391b361b3ba5343b150b1b031))).map Grid.toRows)
private def box27702_14_gram54_run0 : Option (Grid 12) := box27702_14_gram54_run0Rows.map Grid.ofRows
private theorem box27702_14_gram54_run0_eq : (box27702_14_gram53_left.bind (run row27702Orientation.signs 32 0x32a5a295a274a493a972a472974252b1b26192414231432121303210a9b842a792b3ba53a253613253b152b1b2613261532121303210a4b8ba85613252b1b261326121303210613285b13261213032108563526365b1326152b021b086b365b361b384938193b26384b1b26163b961b9a3b898b391b361b3ba5343b150b1b031)) = box27702_14_gram54_run0 := by decide +kernel

private def box27702_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram54_run0.bind (run row27702Orientation.signs 32 0x32a5a295a274a493a972a472974252b1b26192414231432121303210a9b842a792b3ba53a253613253b152b1b2613261532121303210a4b8ba85613252b1b261))).map Grid.toRows)
private def box27702_14_gram54_run32 : Option (Grid 12) := box27702_14_gram54_run32Rows.map Grid.ofRows
private theorem box27702_14_gram54_run32_eq : (box27702_14_gram54_run0.bind (run row27702Orientation.signs 32 0x32a5a295a274a493a972a472974252b1b26192414231432121303210a9b842a792b3ba53a253613253b152b1b2613261532121303210a4b8ba85613252b1b261)) = box27702_14_gram54_run32 := by decide +kernel

private theorem box27702_14_gram54_run : box27702_14_gram53_left.bind (run row27702Orientation.signs 64 0x32a5a295a274a493a972a472974252b1b26192414231432121303210a9b842a792b3ba53a253613253b152b1b2613261532121303210a4b8ba85613252b1b261326121303210613285b13261213032108563526365b1326152b021b086b365b361b384938193b26384b1b26163b961b9a3b898b391b361b3ba5343b150b1b031) = box27702_14_gram54_run32 :=
  run_from_eq row27702Orientation.signs 32 32 0x32a5a295a274a493a972a472974252b1b26192414231432121303210a9b842a792b3ba53a253613253b152b1b2613261532121303210a4b8ba85613252b1b261326121303210613285b13261213032108563526365b1326152b021b086b365b361b384938193b26384b1b26163b961b9a3b898b391b361b3ba5343b150b1b031 box27702_14_gram54_run0_eq (box27702_14_gram54_run32_eq)

def box27702_14_gram54 : Tree 12 := .close 64 0x32a5a295a274a493a972a472974252b1b26192414231432121303210a9b842a792b3ba53a253613253b152b1b2613261532121303210a4b8ba85613252b1b261326121303210613285b13261213032108563526365b1326152b021b086b365b361b384938193b26384b1b26163b961b9a3b898b391b361b3ba5343b150b1b031
private theorem box27702_14_gram54_checked : box27702_14_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram54_run (by decide +kernel)

private def box27702_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram53_right.bind (run row27702Orientation.signs 32 0x42a7a295a27495b35263a972a472974252b15361b231923142314321a49021303210a9b842a7a295a095ba8592835263613285b142b1b26182613261a49021303210a9b8a095ba85856381632163613285b13261502121b0321086b365b361b381938563b2638263526352619031403121b0521063b943b9a9b8a0b5619598b395b365b391b361b3ba5353b143b150b1b031))).map Grid.toRows)
private def box27702_14_gram55_run0 : Option (Grid 12) := box27702_14_gram55_run0Rows.map Grid.ofRows
private theorem box27702_14_gram55_run0_eq : (box27702_14_gram53_right.bind (run row27702Orientation.signs 32 0x42a7a295a27495b35263a972a472974252b15361b231923142314321a49021303210a9b842a7a295a095ba8592835263613285b142b1b26182613261a49021303210a9b8a095ba85856381632163613285b13261502121b0321086b365b361b381938563b2638263526352619031403121b0521063b943b9a9b8a0b5619598b395b365b391b361b3ba5353b143b150b1b031)) = box27702_14_gram55_run0 := by decide +kernel

private def box27702_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram55_run0.bind (run row27702Orientation.signs 32 0x42a7a295a27495b35263a972a472974252b15361b231923142314321a49021303210a9b842a7a295a095ba8592835263613285b142b1b26182613261a49021303210a9b8a095ba85856381632163613285b1))).map Grid.toRows)
private def box27702_14_gram55_run32 : Option (Grid 12) := box27702_14_gram55_run32Rows.map Grid.ofRows
private theorem box27702_14_gram55_run32_eq : (box27702_14_gram55_run0.bind (run row27702Orientation.signs 32 0x42a7a295a27495b35263a972a472974252b15361b231923142314321a49021303210a9b842a7a295a095ba8592835263613285b142b1b26182613261a49021303210a9b8a095ba85856381632163613285b1)) = box27702_14_gram55_run32 := by decide +kernel

private def box27702_14_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram55_run32.bind (run row27702Orientation.signs 9 0x42a7a295a27495b35263a972a472974252b1))).map Grid.toRows)
private def box27702_14_gram55_run64 : Option (Grid 12) := box27702_14_gram55_run64Rows.map Grid.ofRows
private theorem box27702_14_gram55_run64_eq : (box27702_14_gram55_run32.bind (run row27702Orientation.signs 9 0x42a7a295a27495b35263a972a472974252b1)) = box27702_14_gram55_run64 := by decide +kernel

private theorem box27702_14_gram55_run : box27702_14_gram53_right.bind (run row27702Orientation.signs 73 0x42a7a295a27495b35263a972a472974252b15361b231923142314321a49021303210a9b842a7a295a095ba8592835263613285b142b1b26182613261a49021303210a9b8a095ba85856381632163613285b13261502121b0321086b365b361b381938563b2638263526352619031403121b0521063b943b9a9b8a0b5619598b395b365b391b361b3ba5353b143b150b1b031) = box27702_14_gram55_run64 :=
  run_from_eq row27702Orientation.signs 32 41 0x42a7a295a27495b35263a972a472974252b15361b231923142314321a49021303210a9b842a7a295a095ba8592835263613285b142b1b26182613261a49021303210a9b8a095ba85856381632163613285b13261502121b0321086b365b361b381938563b2638263526352619031403121b0521063b943b9a9b8a0b5619598b395b365b391b361b3ba5353b143b150b1b031 box27702_14_gram55_run0_eq (run_from_eq row27702Orientation.signs 32 9 0x42a7a295a27495b35263a972a472974252b15361b231923142314321a49021303210a9b842a7a295a095ba8592835263613285b142b1b26182613261a49021303210a9b8a095ba85856381632163613285b1 box27702_14_gram55_run32_eq (box27702_14_gram55_run64_eq))

def box27702_14_gram55 : Tree 12 := .close 73 0x42a7a295a27495b35263a972a472974252b15361b231923142314321a49021303210a9b842a7a295a095ba8592835263613285b142b1b26182613261a49021303210a9b8a095ba85856381632163613285b13261502121b0321086b365b361b381938563b2638263526352619031403121b0521063b943b9a9b8a0b5619598b395b365b391b361b3ba5353b143b150b1b031
private theorem box27702_14_gram55_checked : box27702_14_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram55_run (by decide +kernel)

def box27702_14_gram53 : Tree 12 := .split 5 0x321021b091b881b3b031 3 11 (-100747463544934) box27702_14_gram54 box27702_14_gram55
private theorem box27702_14_gram53_checked : box27702_14_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram53_run box27702_14_gram53_left_eq box27702_14_gram53_right_eq box27702_14_gram54_checked box27702_14_gram55_checked

def box27702_14_gram51 : Tree 12 := .split 6 0x61b3b03163b998b3b04343b1 1 11 (48341067640379) box27702_14_gram52 box27702_14_gram53
private theorem box27702_14_gram51_checked : box27702_14_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram51_run box27702_14_gram51_left_eq box27702_14_gram51_right_eq box27702_14_gram52_checked box27702_14_gram53_checked

def box27702_14_gram35 : Tree 12 := .split 0 0x0 3 11 (-110618550653804) box27702_14_gram36 box27702_14_gram51
theorem box27702_14_gram35_checked : box27702_14_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram35_run box27702_14_gram35_left_eq box27702_14_gram35_right_eq box27702_14_gram36_checked box27702_14_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
