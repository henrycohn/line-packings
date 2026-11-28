module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.Bounds

/-! # Gram checks for row 30493 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram14_right.bind (run row30493Orientation.signs 1 0x8720))).map Grid.toRows)
private def box30493_13_gram36_run0 : Option (Grid 12) := box30493_13_gram36_run0Rows.map Grid.ofRows
private theorem box30493_13_gram36_run0_eq : (box30493_13_gram14_right.bind (run row30493Orientation.signs 1 0x8720)) = box30493_13_gram36_run0 := by decide +kernel

private theorem box30493_13_gram36_run : box30493_13_gram14_right.bind (run row30493Orientation.signs 1 0x8720) = box30493_13_gram36_run0 :=
  box30493_13_gram36_run0_eq

private def box30493_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram36_run0 0 0 2 3 (74245949029089) false).map Grid.toRows)
private def box30493_13_gram36_left : Option (Grid 12) := box30493_13_gram36_leftRows.map Grid.ofRows
private theorem box30493_13_gram36_left_eq : splitChild? row30493Orientation.signs box30493_13_gram36_run0 0 0 2 3 (74245949029089) false = box30493_13_gram36_left := by decide +kernel

private def box30493_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram36_run0 0 0 2 3 (74245949029089) true).map Grid.toRows)
private def box30493_13_gram36_right : Option (Grid 12) := box30493_13_gram36_rightRows.map Grid.ofRows
private theorem box30493_13_gram36_right_eq : splitChild? row30493Orientation.signs box30493_13_gram36_run0 0 0 2 3 (74245949029089) true = box30493_13_gram36_right := by decide +kernel

private def box30493_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram36_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_13_gram37_run0 : Option (Grid 12) := box30493_13_gram37_run0Rows.map Grid.ofRows
private theorem box30493_13_gram37_run0_eq : (box30493_13_gram36_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_13_gram37_run0 := by decide +kernel

private theorem box30493_13_gram37_run : box30493_13_gram36_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_13_gram37_run0 :=
  box30493_13_gram37_run0_eq

private def box30493_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram37_run0 0 0 3 5 (-101326355181460) false).map Grid.toRows)
private def box30493_13_gram37_left : Option (Grid 12) := box30493_13_gram37_leftRows.map Grid.ofRows
private theorem box30493_13_gram37_left_eq : splitChild? row30493Orientation.signs box30493_13_gram37_run0 0 0 3 5 (-101326355181460) false = box30493_13_gram37_left := by decide +kernel

private def box30493_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram37_run0 0 0 3 5 (-101326355181460) true).map Grid.toRows)
private def box30493_13_gram37_right : Option (Grid 12) := box30493_13_gram37_rightRows.map Grid.ofRows
private theorem box30493_13_gram37_right_eq : splitChild? row30493Orientation.signs box30493_13_gram37_run0 0 0 3 5 (-101326355181460) true = box30493_13_gram37_right := by decide +kernel

private def box30493_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram37_left.bind (run row30493Orientation.signs 23 0x7160a283a0837650a3b8b276b375753250323270b860b560b0757683807387538653635260527532703250323270))).map Grid.toRows)
private def box30493_13_gram38_run0 : Option (Grid 12) := box30493_13_gram38_run0Rows.map Grid.ofRows
private theorem box30493_13_gram38_run0_eq : (box30493_13_gram37_left.bind (run row30493Orientation.signs 23 0x7160a283a0837650a3b8b276b375753250323270b860b560b0757683807387538653635260527532703250323270)) = box30493_13_gram38_run0 := by decide +kernel

private theorem box30493_13_gram38_run : box30493_13_gram37_left.bind (run row30493Orientation.signs 23 0x7160a283a0837650a3b8b276b375753250323270b860b560b0757683807387538653635260527532703250323270) = box30493_13_gram38_run0 :=
  box30493_13_gram38_run0_eq

private def box30493_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram38_run0 0 0 2 3 (70825880861287) false).map Grid.toRows)
private def box30493_13_gram38_left : Option (Grid 12) := box30493_13_gram38_leftRows.map Grid.ofRows
private theorem box30493_13_gram38_left_eq : splitChild? row30493Orientation.signs box30493_13_gram38_run0 0 0 2 3 (70825880861287) false = box30493_13_gram38_left := by decide +kernel

private def box30493_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram38_run0 0 0 2 3 (70825880861287) true).map Grid.toRows)
private def box30493_13_gram38_right : Option (Grid 12) := box30493_13_gram38_rightRows.map Grid.ofRows
private theorem box30493_13_gram38_right_eq : splitChild? row30493Orientation.signs box30493_13_gram38_run0 0 0 2 3 (70825880861287) true = box30493_13_gram38_right := by decide +kernel

private def box30493_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram38_left.bind (run row30493Orientation.signs 1 0x7320))).map Grid.toRows)
private def box30493_13_gram39_run0 : Option (Grid 12) := box30493_13_gram39_run0Rows.map Grid.ofRows
private theorem box30493_13_gram39_run0_eq : (box30493_13_gram38_left.bind (run row30493Orientation.signs 1 0x7320)) = box30493_13_gram39_run0 := by decide +kernel

private theorem box30493_13_gram39_run : box30493_13_gram38_left.bind (run row30493Orientation.signs 1 0x7320) = box30493_13_gram39_run0 :=
  box30493_13_gram39_run0_eq

def box30493_13_gram39 : Tree 12 := .close 1 0x7320
private theorem box30493_13_gram39_checked : box30493_13_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram39_run (by decide +kernel)

private def box30493_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram38_right.bind (run row30493Orientation.signs 32 0x81bab175a194a1b38173a982a231a280b860b56071203120a3b8a0b89286b3759175b075a2b3a1b39853a382b860b560b160816071608650615021507120b276b37561753175b075a2b397837683807395638753865382532153635260529832753270325032))).map Grid.toRows)
private def box30493_13_gram40_run0 : Option (Grid 12) := box30493_13_gram40_run0Rows.map Grid.ofRows
private theorem box30493_13_gram40_run0_eq : (box30493_13_gram38_right.bind (run row30493Orientation.signs 32 0x81bab175a194a1b38173a982a231a280b860b56071203120a3b8a0b89286b3759175b075a2b3a1b39853a382b860b560b160816071608650615021507120b276b37561753175b075a2b397837683807395638753865382532153635260529832753270325032)) = box30493_13_gram40_run0 := by decide +kernel

private def box30493_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram40_run0.bind (run row30493Orientation.signs 19 0x81bab175a194a1b38173a982a231a280b860b56071203120a3b8a0b89286b3759175b075a2b3))).map Grid.toRows)
private def box30493_13_gram40_run32 : Option (Grid 12) := box30493_13_gram40_run32Rows.map Grid.ofRows
private theorem box30493_13_gram40_run32_eq : (box30493_13_gram40_run0.bind (run row30493Orientation.signs 19 0x81bab175a194a1b38173a982a231a280b860b56071203120a3b8a0b89286b3759175b075a2b3)) = box30493_13_gram40_run32 := by decide +kernel

private theorem box30493_13_gram40_run : box30493_13_gram38_right.bind (run row30493Orientation.signs 51 0x81bab175a194a1b38173a982a231a280b860b56071203120a3b8a0b89286b3759175b075a2b3a1b39853a382b860b560b160816071608650615021507120b276b37561753175b075a2b397837683807395638753865382532153635260529832753270325032) = box30493_13_gram40_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0x81bab175a194a1b38173a982a231a280b860b56071203120a3b8a0b89286b3759175b075a2b3a1b39853a382b860b560b160816071608650615021507120b276b37561753175b075a2b397837683807395638753865382532153635260529832753270325032 box30493_13_gram40_run0_eq (box30493_13_gram40_run32_eq)

def box30493_13_gram40 : Tree 12 := .close 51 0x81bab175a194a1b38173a982a231a280b860b56071203120a3b8a0b89286b3759175b075a2b3a1b39853a382b860b560b160816071608650615021507120b276b37561753175b075a2b397837683807395638753865382532153635260529832753270325032
private theorem box30493_13_gram40_checked : box30493_13_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram40_run (by decide +kernel)

def box30493_13_gram38 : Tree 12 := .split 23 0x7160a283a0837650a3b8b276b375753250323270b860b560b0757683807387538653635260527532703250323270 2 3 (70825880861287) box30493_13_gram39 box30493_13_gram40
private theorem box30493_13_gram38_checked : box30493_13_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram38_run box30493_13_gram38_left_eq box30493_13_gram38_right_eq box30493_13_gram39_checked box30493_13_gram40_checked

private def box30493_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram37_right.bind (run row30493Orientation.signs 32 0xa2b3a3827160a2b3a3826175a2b3a382b276b375a2b37683a2838253635275323270716076502150a3b8703250323270b860b375b07576838073b26387538653635260527532703250323270))).map Grid.toRows)
private def box30493_13_gram41_run0 : Option (Grid 12) := box30493_13_gram41_run0Rows.map Grid.ofRows
private theorem box30493_13_gram41_run0_eq : (box30493_13_gram37_right.bind (run row30493Orientation.signs 32 0xa2b3a3827160a2b3a3826175a2b3a382b276b375a2b37683a2838253635275323270716076502150a3b8703250323270b860b375b07576838073b26387538653635260527532703250323270)) = box30493_13_gram41_run0 := by decide +kernel

private def box30493_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram41_run0.bind (run row30493Orientation.signs 6 0xa2b3a3827160a2b3a3826175))).map Grid.toRows)
private def box30493_13_gram41_run32 : Option (Grid 12) := box30493_13_gram41_run32Rows.map Grid.ofRows
private theorem box30493_13_gram41_run32_eq : (box30493_13_gram41_run0.bind (run row30493Orientation.signs 6 0xa2b3a3827160a2b3a3826175)) = box30493_13_gram41_run32 := by decide +kernel

private theorem box30493_13_gram41_run : box30493_13_gram37_right.bind (run row30493Orientation.signs 38 0xa2b3a3827160a2b3a3826175a2b3a382b276b375a2b37683a2838253635275323270716076502150a3b8703250323270b860b375b07576838073b26387538653635260527532703250323270) = box30493_13_gram41_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0xa2b3a3827160a2b3a3826175a2b3a382b276b375a2b37683a2838253635275323270716076502150a3b8703250323270b860b375b07576838073b26387538653635260527532703250323270 box30493_13_gram41_run0_eq (box30493_13_gram41_run32_eq)

private def box30493_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram41_run32 0 0 2 3 (70825880861287) false).map Grid.toRows)
private def box30493_13_gram41_left : Option (Grid 12) := box30493_13_gram41_leftRows.map Grid.ofRows
private theorem box30493_13_gram41_left_eq : splitChild? row30493Orientation.signs box30493_13_gram41_run32 0 0 2 3 (70825880861287) false = box30493_13_gram41_left := by decide +kernel

private def box30493_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram41_run32 0 0 2 3 (70825880861287) true).map Grid.toRows)
private def box30493_13_gram41_right : Option (Grid 12) := box30493_13_gram41_rightRows.map Grid.ofRows
private theorem box30493_13_gram41_right_eq : splitChild? row30493Orientation.signs box30493_13_gram41_run32 0 0 2 3 (70825880861287) true = box30493_13_gram41_right := by decide +kernel

private def box30493_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram41_left.bind (run row30493Orientation.signs 1 0x7320))).map Grid.toRows)
private def box30493_13_gram42_run0 : Option (Grid 12) := box30493_13_gram42_run0Rows.map Grid.ofRows
private theorem box30493_13_gram42_run0_eq : (box30493_13_gram41_left.bind (run row30493Orientation.signs 1 0x7320)) = box30493_13_gram42_run0 := by decide +kernel

private theorem box30493_13_gram42_run : box30493_13_gram41_left.bind (run row30493Orientation.signs 1 0x7320) = box30493_13_gram42_run0 :=
  box30493_13_gram42_run0_eq

def box30493_13_gram42 : Tree 12 := .close 1 0x7320
private theorem box30493_13_gram42_checked : box30493_13_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram42_run (by decide +kernel)

private def box30493_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram41_right.bind (run row30493Orientation.signs 32 0x81bab175a194a1b38173a982a382b860b560b160816071203120928691756175b075a2b398539753a382b5607160765021507120b276b3756175b075a2b39783768380739563875386538253a3826352605298329532753270325032))).map Grid.toRows)
private def box30493_13_gram43_run0 : Option (Grid 12) := box30493_13_gram43_run0Rows.map Grid.ofRows
private theorem box30493_13_gram43_run0_eq : (box30493_13_gram41_right.bind (run row30493Orientation.signs 32 0x81bab175a194a1b38173a982a382b860b560b160816071203120928691756175b075a2b398539753a382b5607160765021507120b276b3756175b075a2b39783768380739563875386538253a3826352605298329532753270325032)) = box30493_13_gram43_run0 := by decide +kernel

private def box30493_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram43_run0.bind (run row30493Orientation.signs 14 0x81bab175a194a1b38173a982a382b860b560b1608160712031209286))).map Grid.toRows)
private def box30493_13_gram43_run32 : Option (Grid 12) := box30493_13_gram43_run32Rows.map Grid.ofRows
private theorem box30493_13_gram43_run32_eq : (box30493_13_gram43_run0.bind (run row30493Orientation.signs 14 0x81bab175a194a1b38173a982a382b860b560b1608160712031209286)) = box30493_13_gram43_run32 := by decide +kernel

private theorem box30493_13_gram43_run : box30493_13_gram41_right.bind (run row30493Orientation.signs 46 0x81bab175a194a1b38173a982a382b860b560b160816071203120928691756175b075a2b398539753a382b5607160765021507120b276b3756175b075a2b39783768380739563875386538253a3826352605298329532753270325032) = box30493_13_gram43_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x81bab175a194a1b38173a982a382b860b560b160816071203120928691756175b075a2b398539753a382b5607160765021507120b276b3756175b075a2b39783768380739563875386538253a3826352605298329532753270325032 box30493_13_gram43_run0_eq (box30493_13_gram43_run32_eq)

def box30493_13_gram43 : Tree 12 := .close 46 0x81bab175a194a1b38173a982a382b860b560b160816071203120928691756175b075a2b398539753a382b5607160765021507120b276b3756175b075a2b39783768380739563875386538253a3826352605298329532753270325032
private theorem box30493_13_gram43_checked : box30493_13_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram43_run (by decide +kernel)

def box30493_13_gram41 : Tree 12 := .split 38 0xa2b3a3827160a2b3a3826175a2b3a382b276b375a2b37683a2838253635275323270716076502150a3b8703250323270b860b375b07576838073b26387538653635260527532703250323270 2 3 (70825880861287) box30493_13_gram42 box30493_13_gram43
private theorem box30493_13_gram41_checked : box30493_13_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram41_run box30493_13_gram41_left_eq box30493_13_gram41_right_eq box30493_13_gram42_checked box30493_13_gram43_checked

def box30493_13_gram37 : Tree 12 := .split 1 0x7032 3 5 (-101326355181460) box30493_13_gram38 box30493_13_gram41
private theorem box30493_13_gram37_checked : box30493_13_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram37_run box30493_13_gram37_left_eq box30493_13_gram37_right_eq box30493_13_gram38_checked box30493_13_gram41_checked

private theorem box30493_13_gram44_run : box30493_13_gram36_right.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram36_right :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram36_right

private def box30493_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram36_right 0 0 3 5 (-101326355181460) false).map Grid.toRows)
private def box30493_13_gram44_left : Option (Grid 12) := box30493_13_gram44_leftRows.map Grid.ofRows
private theorem box30493_13_gram44_left_eq : splitChild? row30493Orientation.signs box30493_13_gram36_right 0 0 3 5 (-101326355181460) false = box30493_13_gram44_left := by decide +kernel

private def box30493_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram36_right 0 0 3 5 (-101326355181460) true).map Grid.toRows)
private def box30493_13_gram44_right : Option (Grid 12) := box30493_13_gram44_rightRows.map Grid.ofRows
private theorem box30493_13_gram44_right_eq : splitChild? row30493Orientation.signs box30493_13_gram36_right 0 0 3 5 (-101326355181460) true = box30493_13_gram44_right := by decide +kernel

private theorem box30493_13_gram45_run : box30493_13_gram44_left.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram44_left :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram44_left

private def box30493_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram44_left 0 0 2 3 (78902314721765) false).map Grid.toRows)
private def box30493_13_gram45_left : Option (Grid 12) := box30493_13_gram45_leftRows.map Grid.ofRows
private theorem box30493_13_gram45_left_eq : splitChild? row30493Orientation.signs box30493_13_gram44_left 0 0 2 3 (78902314721765) false = box30493_13_gram45_left := by decide +kernel

private def box30493_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram44_left 0 0 2 3 (78902314721765) true).map Grid.toRows)
private def box30493_13_gram45_right : Option (Grid 12) := box30493_13_gram45_rightRows.map Grid.ofRows
private theorem box30493_13_gram45_right_eq : splitChild? row30493Orientation.signs box30493_13_gram44_left 0 0 2 3 (78902314721765) true = box30493_13_gram45_right := by decide +kernel

private def box30493_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram45_left.bind (run row30493Orientation.signs 15 0xa083a3b8b375b075b860b560b07580738753865363526052753270325032))).map Grid.toRows)
private def box30493_13_gram46_run0 : Option (Grid 12) := box30493_13_gram46_run0Rows.map Grid.ofRows
private theorem box30493_13_gram46_run0_eq : (box30493_13_gram45_left.bind (run row30493Orientation.signs 15 0xa083a3b8b375b075b860b560b07580738753865363526052753270325032)) = box30493_13_gram46_run0 := by decide +kernel

private theorem box30493_13_gram46_run : box30493_13_gram45_left.bind (run row30493Orientation.signs 15 0xa083a3b8b375b075b860b560b07580738753865363526052753270325032) = box30493_13_gram46_run0 :=
  box30493_13_gram46_run0_eq

private def box30493_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram46_run0 0 0 3 5 (-104158819146042) false).map Grid.toRows)
private def box30493_13_gram46_left : Option (Grid 12) := box30493_13_gram46_leftRows.map Grid.ofRows
private theorem box30493_13_gram46_left_eq : splitChild? row30493Orientation.signs box30493_13_gram46_run0 0 0 3 5 (-104158819146042) false = box30493_13_gram46_left := by decide +kernel

private def box30493_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram46_run0 0 0 3 5 (-104158819146042) true).map Grid.toRows)
private def box30493_13_gram46_right : Option (Grid 12) := box30493_13_gram46_rightRows.map Grid.ofRows
private theorem box30493_13_gram46_right_eq : splitChild? row30493Orientation.signs box30493_13_gram46_run0 0 0 3 5 (-104158819146042) true = box30493_13_gram46_right := by decide +kernel

private def box30493_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram46_left.bind (run row30493Orientation.signs 32 0x81baa194a1b3a982a280b860b160a3b8a0b892869185b075a2b3817398539832b860b5608160615071203120a3b8b276b375b175b0757683807395638753865382537153215363526052953275325032b560))).map Grid.toRows)
private def box30493_13_gram47_run0 : Option (Grid 12) := box30493_13_gram47_run0Rows.map Grid.ofRows
private theorem box30493_13_gram47_run0_eq : (box30493_13_gram46_left.bind (run row30493Orientation.signs 32 0x81baa194a1b3a982a280b860b160a3b8a0b892869185b075a2b3817398539832b860b5608160615071203120a3b8b276b375b175b0757683807395638753865382537153215363526052953275325032b560)) = box30493_13_gram47_run0 := by decide +kernel

private def box30493_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram47_run0.bind (run row30493Orientation.signs 9 0x81baa194a1b3a982a280b860b160a3b8a0b8))).map Grid.toRows)
private def box30493_13_gram47_run32 : Option (Grid 12) := box30493_13_gram47_run32Rows.map Grid.ofRows
private theorem box30493_13_gram47_run32_eq : (box30493_13_gram47_run0.bind (run row30493Orientation.signs 9 0x81baa194a1b3a982a280b860b160a3b8a0b8)) = box30493_13_gram47_run32 := by decide +kernel

private theorem box30493_13_gram47_run : box30493_13_gram46_left.bind (run row30493Orientation.signs 41 0x81baa194a1b3a982a280b860b160a3b8a0b892869185b075a2b3817398539832b860b5608160615071203120a3b8b276b375b175b0757683807395638753865382537153215363526052953275325032b560) = box30493_13_gram47_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x81baa194a1b3a982a280b860b160a3b8a0b892869185b075a2b3817398539832b860b5608160615071203120a3b8b276b375b175b0757683807395638753865382537153215363526052953275325032b560 box30493_13_gram47_run0_eq (box30493_13_gram47_run32_eq)

def box30493_13_gram47 : Tree 12 := .close 41 0x81baa194a1b3a982a280b860b160a3b8a0b892869185b075a2b3817398539832b860b5608160615071203120a3b8b276b375b175b0757683807395638753865382537153215363526052953275325032b560
private theorem box30493_13_gram47_checked : box30493_13_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram47_run (by decide +kernel)

private def box30493_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram46_right.bind (run row30493Orientation.signs 32 0x81bab175a194a1b38173a982a280b860b560b16071203120a3b8a0b892869185b375b0759853b860b5608160615021509563a2638653825363526052953275325032))).map Grid.toRows)
private def box30493_13_gram48_run0 : Option (Grid 12) := box30493_13_gram48_run0Rows.map Grid.ofRows
private theorem box30493_13_gram48_run0_eq : (box30493_13_gram46_right.bind (run row30493Orientation.signs 32 0x81bab175a194a1b38173a982a280b860b560b16071203120a3b8a0b892869185b375b0759853b860b5608160615021509563a2638653825363526052953275325032)) = box30493_13_gram48_run0 := by decide +kernel

private def box30493_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram48_run0.bind (run row30493Orientation.signs 1 0x81ba))).map Grid.toRows)
private def box30493_13_gram48_run32 : Option (Grid 12) := box30493_13_gram48_run32Rows.map Grid.ofRows
private theorem box30493_13_gram48_run32_eq : (box30493_13_gram48_run0.bind (run row30493Orientation.signs 1 0x81ba)) = box30493_13_gram48_run32 := by decide +kernel

private theorem box30493_13_gram48_run : box30493_13_gram46_right.bind (run row30493Orientation.signs 33 0x81bab175a194a1b38173a982a280b860b560b16071203120a3b8a0b892869185b375b0759853b860b5608160615021509563a2638653825363526052953275325032) = box30493_13_gram48_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x81bab175a194a1b38173a982a280b860b560b16071203120a3b8a0b892869185b375b0759853b860b5608160615021509563a2638653825363526052953275325032 box30493_13_gram48_run0_eq (box30493_13_gram48_run32_eq)

def box30493_13_gram48 : Tree 12 := .close 33 0x81bab175a194a1b38173a982a280b860b560b16071203120a3b8a0b892869185b375b0759853b860b5608160615021509563a2638653825363526052953275325032
private theorem box30493_13_gram48_checked : box30493_13_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram48_run (by decide +kernel)

def box30493_13_gram46 : Tree 12 := .split 15 0xa083a3b8b375b075b860b560b07580738753865363526052753270325032 3 5 (-104158819146042) box30493_13_gram47 box30493_13_gram48
private theorem box30493_13_gram46_checked : box30493_13_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram46_run box30493_13_gram46_left_eq box30493_13_gram46_right_eq box30493_13_gram47_checked box30493_13_gram48_checked

private def box30493_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram45_right.bind (run row30493Orientation.signs 32 0xa0b84085b0755481a041b5604085a1b384baa3b8b375b075b160b45054814031b860b56084bab450b075a0834392547142314031b860b560a3b874989286b375b175b075817398537453849243924231b860b56081606150712031205497b07592658073956387538653825321536352605298329532753270325032))).map Grid.toRows)
private def box30493_13_gram49_run0 : Option (Grid 12) := box30493_13_gram49_run0Rows.map Grid.ofRows
private theorem box30493_13_gram49_run0_eq : (box30493_13_gram45_right.bind (run row30493Orientation.signs 32 0xa0b84085b0755481a041b5604085a1b384baa3b8b375b075b160b45054814031b860b56084bab450b075a0834392547142314031b860b560a3b874989286b375b175b075817398537453849243924231b860b56081606150712031205497b07592658073956387538653825321536352605298329532753270325032)) = box30493_13_gram49_run0 := by decide +kernel

private def box30493_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram49_run0.bind (run row30493Orientation.signs 30 0xa0b84085b0755481a041b5604085a1b384baa3b8b375b075b160b45054814031b860b56084bab450b075a0834392547142314031b860b560a3b87498))).map Grid.toRows)
private def box30493_13_gram49_run32 : Option (Grid 12) := box30493_13_gram49_run32Rows.map Grid.ofRows
private theorem box30493_13_gram49_run32_eq : (box30493_13_gram49_run0.bind (run row30493Orientation.signs 30 0xa0b84085b0755481a041b5604085a1b384baa3b8b375b075b160b45054814031b860b56084bab450b075a0834392547142314031b860b560a3b87498)) = box30493_13_gram49_run32 := by decide +kernel

private theorem box30493_13_gram49_run : box30493_13_gram45_right.bind (run row30493Orientation.signs 62 0xa0b84085b0755481a041b5604085a1b384baa3b8b375b075b160b45054814031b860b56084bab450b075a0834392547142314031b860b560a3b874989286b375b175b075817398537453849243924231b860b56081606150712031205497b07592658073956387538653825321536352605298329532753270325032) = box30493_13_gram49_run32 :=
  run_from_eq row30493Orientation.signs 32 30 0xa0b84085b0755481a041b5604085a1b384baa3b8b375b075b160b45054814031b860b56084bab450b075a0834392547142314031b860b560a3b874989286b375b175b075817398537453849243924231b860b56081606150712031205497b07592658073956387538653825321536352605298329532753270325032 box30493_13_gram49_run0_eq (box30493_13_gram49_run32_eq)

private def box30493_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram49_run32 0 0 3 5 (-104158819146042) false).map Grid.toRows)
private def box30493_13_gram49_left : Option (Grid 12) := box30493_13_gram49_leftRows.map Grid.ofRows
private theorem box30493_13_gram49_left_eq : splitChild? row30493Orientation.signs box30493_13_gram49_run32 0 0 3 5 (-104158819146042) false = box30493_13_gram49_left := by decide +kernel

private def box30493_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram49_run32 0 0 3 5 (-104158819146042) true).map Grid.toRows)
private def box30493_13_gram49_right : Option (Grid 12) := box30493_13_gram49_rightRows.map Grid.ofRows
private theorem box30493_13_gram49_right_eq : splitChild? row30493Orientation.signs box30493_13_gram49_run32 0 0 3 5 (-104158819146042) true = box30493_13_gram49_right := by decide +kernel

private def box30493_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram49_left.bind (run row30493Orientation.signs 32 0x81baa194a9829132a280b860b16081602130b0a8a28661853185b075a041a6b081baa086a1b3b1a3a382a041a6b0b8a0a280b860b560b160a2869286a086b375b075a1b39853a382a041a6b0a280b560b160a160816061503120a086b375b175b075a2b3817380739563b263875386538253715321536352605275325032a041a6b0))).map Grid.toRows)
private def box30493_13_gram50_run0 : Option (Grid 12) := box30493_13_gram50_run0Rows.map Grid.ofRows
private theorem box30493_13_gram50_run0_eq : (box30493_13_gram49_left.bind (run row30493Orientation.signs 32 0x81baa194a9829132a280b860b16081602130b0a8a28661853185b075a041a6b081baa086a1b3b1a3a382a041a6b0b8a0a280b860b560b160a2869286a086b375b075a1b39853a382a041a6b0a280b560b160a160816061503120a086b375b175b075a2b3817380739563b263875386538253715321536352605275325032a041a6b0)) = box30493_13_gram50_run0 := by decide +kernel

private def box30493_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram50_run0.bind (run row30493Orientation.signs 32 0x81baa194a9829132a280b860b16081602130b0a8a28661853185b075a041a6b081baa086a1b3b1a3a382a041a6b0b8a0a280b860b560b160a2869286a086b375b075))).map Grid.toRows)
private def box30493_13_gram50_run32 : Option (Grid 12) := box30493_13_gram50_run32Rows.map Grid.ofRows
private theorem box30493_13_gram50_run32_eq : (box30493_13_gram50_run0.bind (run row30493Orientation.signs 32 0x81baa194a9829132a280b860b16081602130b0a8a28661853185b075a041a6b081baa086a1b3b1a3a382a041a6b0b8a0a280b860b560b160a2869286a086b375b075)) = box30493_13_gram50_run32 := by decide +kernel

private def box30493_13_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram50_run32.bind (run row30493Orientation.signs 1 0x81ba))).map Grid.toRows)
private def box30493_13_gram50_run64 : Option (Grid 12) := box30493_13_gram50_run64Rows.map Grid.ofRows
private theorem box30493_13_gram50_run64_eq : (box30493_13_gram50_run32.bind (run row30493Orientation.signs 1 0x81ba)) = box30493_13_gram50_run64 := by decide +kernel

private theorem box30493_13_gram50_run : box30493_13_gram49_left.bind (run row30493Orientation.signs 65 0x81baa194a9829132a280b860b16081602130b0a8a28661853185b075a041a6b081baa086a1b3b1a3a382a041a6b0b8a0a280b860b560b160a2869286a086b375b075a1b39853a382a041a6b0a280b560b160a160816061503120a086b375b175b075a2b3817380739563b263875386538253715321536352605275325032a041a6b0) = box30493_13_gram50_run64 :=
  run_from_eq row30493Orientation.signs 32 33 0x81baa194a9829132a280b860b16081602130b0a8a28661853185b075a041a6b081baa086a1b3b1a3a382a041a6b0b8a0a280b860b560b160a2869286a086b375b075a1b39853a382a041a6b0a280b560b160a160816061503120a086b375b175b075a2b3817380739563b263875386538253715321536352605275325032a041a6b0 box30493_13_gram50_run0_eq (run_from_eq row30493Orientation.signs 32 1 0x81baa194a9829132a280b860b16081602130b0a8a28661853185b075a041a6b081baa086a1b3b1a3a382a041a6b0b8a0a280b860b560b160a2869286a086b375b075 box30493_13_gram50_run32_eq (box30493_13_gram50_run64_eq))

def box30493_13_gram50 : Tree 12 := .close 65 0x81baa194a9829132a280b860b16081602130b0a8a28661853185b075a041a6b081baa086a1b3b1a3a382a041a6b0b8a0a280b860b560b160a2869286a086b375b075a1b39853a382a041a6b0a280b560b160a160816061503120a086b375b175b075a2b3817380739563b263875386538253715321536352605275325032a041a6b0
private theorem box30493_13_gram50_checked : box30493_13_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram50_run (by decide +kernel)

private def box30493_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram49_right.bind (run row30493Orientation.signs 29 0x81baa194a1b3a982a382a280a286928691859853a6b0a680a280b860b1608160a086b0758173807395638753865382536352605275325032a6b0))).map Grid.toRows)
private def box30493_13_gram51_run0 : Option (Grid 12) := box30493_13_gram51_run0Rows.map Grid.ofRows
private theorem box30493_13_gram51_run0_eq : (box30493_13_gram49_right.bind (run row30493Orientation.signs 29 0x81baa194a1b3a982a382a280a286928691859853a6b0a680a280b860b1608160a086b0758173807395638753865382536352605275325032a6b0)) = box30493_13_gram51_run0 := by decide +kernel

private theorem box30493_13_gram51_run : box30493_13_gram49_right.bind (run row30493Orientation.signs 29 0x81baa194a1b3a982a382a280a286928691859853a6b0a680a280b860b1608160a086b0758173807395638753865382536352605275325032a6b0) = box30493_13_gram51_run0 :=
  box30493_13_gram51_run0_eq

def box30493_13_gram51 : Tree 12 := .close 29 0x81baa194a1b3a982a382a280a286928691859853a6b0a680a280b860b1608160a086b0758173807395638753865382536352605275325032a6b0
private theorem box30493_13_gram51_checked : box30493_13_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram51_run (by decide +kernel)

def box30493_13_gram49 : Tree 12 := .split 62 0xa0b84085b0755481a041b5604085a1b384baa3b8b375b075b160b45054814031b860b56084bab450b075a0834392547142314031b860b560a3b874989286b375b175b075817398537453849243924231b860b56081606150712031205497b07592658073956387538653825321536352605298329532753270325032 3 5 (-104158819146042) box30493_13_gram50 box30493_13_gram51
private theorem box30493_13_gram49_checked : box30493_13_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram49_run box30493_13_gram49_left_eq box30493_13_gram49_right_eq box30493_13_gram50_checked box30493_13_gram51_checked

def box30493_13_gram45 : Tree 12 := .split 0 0x0 2 3 (78902314721765) box30493_13_gram46 box30493_13_gram49
private theorem box30493_13_gram45_checked : box30493_13_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram45_run box30493_13_gram45_left_eq box30493_13_gram45_right_eq box30493_13_gram46_checked box30493_13_gram49_checked

private theorem box30493_13_gram52_run : box30493_13_gram44_right.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram44_right :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram44_right

private def box30493_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram44_right 0 0 2 3 (78902314721765) false).map Grid.toRows)
private def box30493_13_gram52_left : Option (Grid 12) := box30493_13_gram52_leftRows.map Grid.ofRows
private theorem box30493_13_gram52_left_eq : splitChild? row30493Orientation.signs box30493_13_gram44_right 0 0 2 3 (78902314721765) false = box30493_13_gram52_left := by decide +kernel

private def box30493_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram44_right 0 0 2 3 (78902314721765) true).map Grid.toRows)
private def box30493_13_gram52_right : Option (Grid 12) := box30493_13_gram52_rightRows.map Grid.ofRows
private theorem box30493_13_gram52_right_eq : splitChild? row30493Orientation.signs box30493_13_gram44_right 0 0 2 3 (78902314721765) true = box30493_13_gram52_right := by decide +kernel

private def box30493_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram52_left.bind (run row30493Orientation.signs 32 0x84bab4a842989286745384924392438240829842b431423184bab4a8429874b5b175b1a44293849243924382b4314231b860b56084bab4a8b375b175b075b1a4a1b3849243924382b4314231b56084ba43924382b4314231b86084baa3b8b375b175b0754392b4314231b560439242314392423143924231b175b07543924391b5604210b37591756175b0754031b860b560712031209286985398322150b07597837683807395639853875386538253635260529532753270325032))).map Grid.toRows)
private def box30493_13_gram53_run0 : Option (Grid 12) := box30493_13_gram53_run0Rows.map Grid.ofRows
private theorem box30493_13_gram53_run0_eq : (box30493_13_gram52_left.bind (run row30493Orientation.signs 32 0x84bab4a842989286745384924392438240829842b431423184bab4a8429874b5b175b1a44293849243924382b4314231b860b56084bab4a8b375b175b075b1a4a1b3849243924382b4314231b56084ba43924382b4314231b86084baa3b8b375b175b0754392b4314231b560439242314392423143924231b175b07543924391b5604210b37591756175b0754031b860b560712031209286985398322150b07597837683807395639853875386538253635260529532753270325032)) = box30493_13_gram53_run0 := by decide +kernel

private def box30493_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram53_run0.bind (run row30493Orientation.signs 32 0x84bab4a842989286745384924392438240829842b431423184bab4a8429874b5b175b1a44293849243924382b4314231b860b56084bab4a8b375b175b075b1a4a1b3849243924382b4314231b56084ba43924382b4314231b86084baa3b8b375b175b0754392b4314231b560439242314392423143924231b175b075))).map Grid.toRows)
private def box30493_13_gram53_run32 : Option (Grid 12) := box30493_13_gram53_run32Rows.map Grid.ofRows
private theorem box30493_13_gram53_run32_eq : (box30493_13_gram53_run0.bind (run row30493Orientation.signs 32 0x84bab4a842989286745384924392438240829842b431423184bab4a8429874b5b175b1a44293849243924382b4314231b860b56084bab4a8b375b175b075b1a4a1b3849243924382b4314231b56084ba43924382b4314231b86084baa3b8b375b175b0754392b4314231b560439242314392423143924231b175b075)) = box30493_13_gram53_run32 := by decide +kernel

private def box30493_13_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram53_run32.bind (run row30493Orientation.signs 30 0x84bab4a842989286745384924392438240829842b431423184bab4a8429874b5b175b1a44293849243924382b4314231b860b56084bab4a8b375b175))).map Grid.toRows)
private def box30493_13_gram53_run64 : Option (Grid 12) := box30493_13_gram53_run64Rows.map Grid.ofRows
private theorem box30493_13_gram53_run64_eq : (box30493_13_gram53_run32.bind (run row30493Orientation.signs 30 0x84bab4a842989286745384924392438240829842b431423184bab4a8429874b5b175b1a44293849243924382b4314231b860b56084bab4a8b375b175)) = box30493_13_gram53_run64 := by decide +kernel

private theorem box30493_13_gram53_run : box30493_13_gram52_left.bind (run row30493Orientation.signs 94 0x84bab4a842989286745384924392438240829842b431423184bab4a8429874b5b175b1a44293849243924382b4314231b860b56084bab4a8b375b175b075b1a4a1b3849243924382b4314231b56084ba43924382b4314231b86084baa3b8b375b175b0754392b4314231b560439242314392423143924231b175b07543924391b5604210b37591756175b0754031b860b560712031209286985398322150b07597837683807395639853875386538253635260529532753270325032) = box30493_13_gram53_run64 :=
  run_from_eq row30493Orientation.signs 32 62 0x84bab4a842989286745384924392438240829842b431423184bab4a8429874b5b175b1a44293849243924382b4314231b860b56084bab4a8b375b175b075b1a4a1b3849243924382b4314231b56084ba43924382b4314231b86084baa3b8b375b175b0754392b4314231b560439242314392423143924231b175b07543924391b5604210b37591756175b0754031b860b560712031209286985398322150b07597837683807395639853875386538253635260529532753270325032 box30493_13_gram53_run0_eq (run_from_eq row30493Orientation.signs 32 30 0x84bab4a842989286745384924392438240829842b431423184bab4a8429874b5b175b1a44293849243924382b4314231b860b56084bab4a8b375b175b075b1a4a1b3849243924382b4314231b56084ba43924382b4314231b86084baa3b8b375b175b0754392b4314231b560439242314392423143924231b175b075 box30493_13_gram53_run32_eq (box30493_13_gram53_run64_eq))

private def box30493_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram53_run64 0 0 3 5 (-98493891216878) false).map Grid.toRows)
private def box30493_13_gram53_left : Option (Grid 12) := box30493_13_gram53_leftRows.map Grid.ofRows
private theorem box30493_13_gram53_left_eq : splitChild? row30493Orientation.signs box30493_13_gram53_run64 0 0 3 5 (-98493891216878) false = box30493_13_gram53_left := by decide +kernel

private def box30493_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram53_run64 0 0 3 5 (-98493891216878) true).map Grid.toRows)
private def box30493_13_gram53_right : Option (Grid 12) := box30493_13_gram53_rightRows.map Grid.ofRows
private theorem box30493_13_gram53_right_eq : splitChild? row30493Orientation.signs box30493_13_gram53_run64 0 0 3 5 (-98493891216878) true = box30493_13_gram53_right := by decide +kernel

private def box30493_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram53_left.bind (run row30493Orientation.signs 11 0x31643154649354939563439243826352547142316410))).map Grid.toRows)
private def box30493_13_gram54_run0 : Option (Grid 12) := box30493_13_gram54_run0Rows.map Grid.ofRows
private theorem box30493_13_gram54_run0_eq : (box30493_13_gram53_left.bind (run row30493Orientation.signs 11 0x31643154649354939563439243826352547142316410)) = box30493_13_gram54_run0 := by decide +kernel

private theorem box30493_13_gram54_run : box30493_13_gram53_left.bind (run row30493Orientation.signs 11 0x31643154649354939563439243826352547142316410) = box30493_13_gram54_run0 :=
  box30493_13_gram54_run0_eq

def box30493_13_gram54 : Tree 12 := .close 11 0x31643154649354939563439243826352547142316410
private theorem box30493_13_gram54_checked : box30493_13_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram54_run (by decide +kernel)

private def box30493_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram53_right.bind (run row30493Orientation.signs 5 0x31646493438263526410))).map Grid.toRows)
private def box30493_13_gram55_run0 : Option (Grid 12) := box30493_13_gram55_run0Rows.map Grid.ofRows
private theorem box30493_13_gram55_run0_eq : (box30493_13_gram53_right.bind (run row30493Orientation.signs 5 0x31646493438263526410)) = box30493_13_gram55_run0 := by decide +kernel

private theorem box30493_13_gram55_run : box30493_13_gram53_right.bind (run row30493Orientation.signs 5 0x31646493438263526410) = box30493_13_gram55_run0 :=
  box30493_13_gram55_run0_eq

def box30493_13_gram55 : Tree 12 := .close 5 0x31646493438263526410
private theorem box30493_13_gram55_checked : box30493_13_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram55_run (by decide +kernel)

def box30493_13_gram53 : Tree 12 := .split 94 0x84bab4a842989286745384924392438240829842b431423184bab4a8429874b5b175b1a44293849243924382b4314231b860b56084bab4a8b375b175b075b1a4a1b3849243924382b4314231b56084ba43924382b4314231b86084baa3b8b375b175b0754392b4314231b560439242314392423143924231b175b07543924391b5604210b37591756175b0754031b860b560712031209286985398322150b07597837683807395639853875386538253635260529532753270325032 3 5 (-98493891216878) box30493_13_gram54 box30493_13_gram55
private theorem box30493_13_gram53_checked : box30493_13_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram53_run box30493_13_gram53_left_eq box30493_13_gram53_right_eq box30493_13_gram54_checked box30493_13_gram55_checked

private def box30493_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram52_right.bind (run row30493Orientation.signs 16 0xa0837120a3b8b860b375b0758073875386532153635260529832753270325032))).map Grid.toRows)
private def box30493_13_gram56_run0 : Option (Grid 12) := box30493_13_gram56_run0Rows.map Grid.ofRows
private theorem box30493_13_gram56_run0_eq : (box30493_13_gram52_right.bind (run row30493Orientation.signs 16 0xa0837120a3b8b860b375b0758073875386532153635260529832753270325032)) = box30493_13_gram56_run0 := by decide +kernel

private theorem box30493_13_gram56_run : box30493_13_gram52_right.bind (run row30493Orientation.signs 16 0xa0837120a3b8b860b375b0758073875386532153635260529832753270325032) = box30493_13_gram56_run0 :=
  box30493_13_gram56_run0_eq

private def box30493_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram56_run0 0 0 3 5 (-98493891216878) false).map Grid.toRows)
private def box30493_13_gram56_left : Option (Grid 12) := box30493_13_gram56_leftRows.map Grid.ofRows
private theorem box30493_13_gram56_left_eq : splitChild? row30493Orientation.signs box30493_13_gram56_run0 0 0 3 5 (-98493891216878) false = box30493_13_gram56_left := by decide +kernel

private def box30493_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram56_run0 0 0 3 5 (-98493891216878) true).map Grid.toRows)
private def box30493_13_gram56_right : Option (Grid 12) := box30493_13_gram56_rightRows.map Grid.ofRows
private theorem box30493_13_gram56_right_eq : splitChild? row30493Orientation.signs box30493_13_gram56_run0 0 0 3 5 (-98493891216878) true = box30493_13_gram56_right := by decide +kernel

private def box30493_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram56_left.bind (run row30493Orientation.signs 32 0x81bab1a8b175a194a1b3a982a231a28071203120a3b8a0b89286a1859185b375b075a5b3a2b381739853b860b560b1608160615021503120b07580739563b26387538653825363526052953275325032b560))).map Grid.toRows)
private def box30493_13_gram57_run0 : Option (Grid 12) := box30493_13_gram57_run0Rows.map Grid.ofRows
private theorem box30493_13_gram57_run0_eq : (box30493_13_gram56_left.bind (run row30493Orientation.signs 32 0x81bab1a8b175a194a1b3a982a231a28071203120a3b8a0b89286a1859185b375b075a5b3a2b381739853b860b560b1608160615021503120b07580739563b26387538653825363526052953275325032b560)) = box30493_13_gram57_run0 := by decide +kernel

private def box30493_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram57_run0.bind (run row30493Orientation.signs 9 0x81bab1a8b175a194a1b3a982a231a2807120))).map Grid.toRows)
private def box30493_13_gram57_run32 : Option (Grid 12) := box30493_13_gram57_run32Rows.map Grid.ofRows
private theorem box30493_13_gram57_run32_eq : (box30493_13_gram57_run0.bind (run row30493Orientation.signs 9 0x81bab1a8b175a194a1b3a982a231a2807120)) = box30493_13_gram57_run32 := by decide +kernel

private theorem box30493_13_gram57_run : box30493_13_gram56_left.bind (run row30493Orientation.signs 41 0x81bab1a8b175a194a1b3a982a231a28071203120a3b8a0b89286a1859185b375b075a5b3a2b381739853b860b560b1608160615021503120b07580739563b26387538653825363526052953275325032b560) = box30493_13_gram57_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x81bab1a8b175a194a1b3a982a231a28071203120a3b8a0b89286a1859185b375b075a5b3a2b381739853b860b560b1608160615021503120b07580739563b26387538653825363526052953275325032b560 box30493_13_gram57_run0_eq (box30493_13_gram57_run32_eq)

def box30493_13_gram57 : Tree 12 := .close 41 0x81bab1a8b175a194a1b3a982a231a28071203120a3b8a0b89286a1859185b375b075a5b3a2b381739853b860b560b1608160615021503120b07580739563b26387538653825363526052953275325032b560
private theorem box30493_13_gram57_checked : box30493_13_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram57_run (by decide +kernel)

private def box30493_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram56_right.bind (run row30493Orientation.signs 32 0x81bab1a8b175a194a1b38173a982a28071203120a3b8a0b89286a2b39853b860b5602150b276b375b1759175b07597837683807395638753865382536352605275325032b560))).map Grid.toRows)
private def box30493_13_gram58_run0 : Option (Grid 12) := box30493_13_gram58_run0Rows.map Grid.ofRows
private theorem box30493_13_gram58_run0_eq : (box30493_13_gram56_right.bind (run row30493Orientation.signs 32 0x81bab1a8b175a194a1b38173a982a28071203120a3b8a0b89286a2b39853b860b5602150b276b375b1759175b07597837683807395638753865382536352605275325032b560)) = box30493_13_gram58_run0 := by decide +kernel

private def box30493_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram58_run0.bind (run row30493Orientation.signs 3 0x81bab1a8b175))).map Grid.toRows)
private def box30493_13_gram58_run32 : Option (Grid 12) := box30493_13_gram58_run32Rows.map Grid.ofRows
private theorem box30493_13_gram58_run32_eq : (box30493_13_gram58_run0.bind (run row30493Orientation.signs 3 0x81bab1a8b175)) = box30493_13_gram58_run32 := by decide +kernel

private theorem box30493_13_gram58_run : box30493_13_gram56_right.bind (run row30493Orientation.signs 35 0x81bab1a8b175a194a1b38173a982a28071203120a3b8a0b89286a2b39853b860b5602150b276b375b1759175b07597837683807395638753865382536352605275325032b560) = box30493_13_gram58_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x81bab1a8b175a194a1b38173a982a28071203120a3b8a0b89286a2b39853b860b5602150b276b375b1759175b07597837683807395638753865382536352605275325032b560 box30493_13_gram58_run0_eq (box30493_13_gram58_run32_eq)

def box30493_13_gram58 : Tree 12 := .close 35 0x81bab1a8b175a194a1b38173a982a28071203120a3b8a0b89286a2b39853b860b5602150b276b375b1759175b07597837683807395638753865382536352605275325032b560
private theorem box30493_13_gram58_checked : box30493_13_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram58_run (by decide +kernel)

def box30493_13_gram56 : Tree 12 := .split 16 0xa0837120a3b8b860b375b0758073875386532153635260529832753270325032 3 5 (-98493891216878) box30493_13_gram57 box30493_13_gram58
private theorem box30493_13_gram56_checked : box30493_13_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram56_run box30493_13_gram56_left_eq box30493_13_gram56_right_eq box30493_13_gram57_checked box30493_13_gram58_checked

def box30493_13_gram52 : Tree 12 := .split 0 0x0 2 3 (78902314721765) box30493_13_gram53 box30493_13_gram56
private theorem box30493_13_gram52_checked : box30493_13_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram52_run box30493_13_gram52_left_eq box30493_13_gram52_right_eq box30493_13_gram53_checked box30493_13_gram56_checked

def box30493_13_gram44 : Tree 12 := .split 0 0x0 3 5 (-101326355181460) box30493_13_gram45 box30493_13_gram52
private theorem box30493_13_gram44_checked : box30493_13_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram44_run box30493_13_gram44_left_eq box30493_13_gram44_right_eq box30493_13_gram45_checked box30493_13_gram52_checked

def box30493_13_gram36 : Tree 12 := .split 1 0x8720 2 3 (74245949029089) box30493_13_gram37 box30493_13_gram44
theorem box30493_13_gram36_checked : box30493_13_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram36_run box30493_13_gram36_left_eq box30493_13_gram36_right_eq box30493_13_gram37_checked box30493_13_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
