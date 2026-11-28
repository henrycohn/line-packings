module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

/-! # Gram checks for row 30493 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_11_gram97_run : box30493_11_gram96_left.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram96_left :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram96_left

private def box30493_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram96_left 0 0 2 3 (92910059407307) false).map Grid.toRows)
private def box30493_11_gram97_left : Option (Grid 12) := box30493_11_gram97_leftRows.map Grid.ofRows
private theorem box30493_11_gram97_left_eq : splitChild? row30493Orientation.signs box30493_11_gram96_left 0 0 2 3 (92910059407307) false = box30493_11_gram97_left := by decide +kernel

private def box30493_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram96_left 0 0 2 3 (92910059407307) true).map Grid.toRows)
private def box30493_11_gram97_right : Option (Grid 12) := box30493_11_gram97_rightRows.map Grid.ofRows
private theorem box30493_11_gram97_right_eq : splitChild? row30493Orientation.signs box30493_11_gram96_left 0 0 2 3 (92910059407307) true = box30493_11_gram97_right := by decide +kernel

private def box30493_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram97_left.bind (run row30493Orientation.signs 2 0x87929832))).map Grid.toRows)
private def box30493_11_gram98_run0 : Option (Grid 12) := box30493_11_gram98_run0Rows.map Grid.ofRows
private theorem box30493_11_gram98_run0_eq : (box30493_11_gram97_left.bind (run row30493Orientation.signs 2 0x87929832)) = box30493_11_gram98_run0 := by decide +kernel

private theorem box30493_11_gram98_run : box30493_11_gram97_left.bind (run row30493Orientation.signs 2 0x87929832) = box30493_11_gram98_run0 :=
  box30493_11_gram98_run0_eq

private def box30493_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram98_run0 0 0 3 5 (-88307738523308) false).map Grid.toRows)
private def box30493_11_gram98_left : Option (Grid 12) := box30493_11_gram98_leftRows.map Grid.ofRows
private theorem box30493_11_gram98_left_eq : splitChild? row30493Orientation.signs box30493_11_gram98_run0 0 0 3 5 (-88307738523308) false = box30493_11_gram98_left := by decide +kernel

private def box30493_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram98_run0 0 0 3 5 (-88307738523308) true).map Grid.toRows)
private def box30493_11_gram98_right : Option (Grid 12) := box30493_11_gram98_rightRows.map Grid.ofRows
private theorem box30493_11_gram98_right_eq : splitChild? row30493Orientation.signs box30493_11_gram98_run0 0 0 3 5 (-88307738523308) true = box30493_11_gram98_right := by decide +kernel

private def box30493_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram98_left.bind (run row30493Orientation.signs 3 0x985395636352))).map Grid.toRows)
private def box30493_11_gram99_run0 : Option (Grid 12) := box30493_11_gram99_run0Rows.map Grid.ofRows
private theorem box30493_11_gram99_run0_eq : (box30493_11_gram98_left.bind (run row30493Orientation.signs 3 0x985395636352)) = box30493_11_gram99_run0 := by decide +kernel

private theorem box30493_11_gram99_run : box30493_11_gram98_left.bind (run row30493Orientation.signs 3 0x985395636352) = box30493_11_gram99_run0 :=
  box30493_11_gram99_run0_eq

private def box30493_11_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram99_run0 0 0 2 3 (88094767335720) false).map Grid.toRows)
private def box30493_11_gram99_left : Option (Grid 12) := box30493_11_gram99_leftRows.map Grid.ofRows
private theorem box30493_11_gram99_left_eq : splitChild? row30493Orientation.signs box30493_11_gram99_run0 0 0 2 3 (88094767335720) false = box30493_11_gram99_left := by decide +kernel

private def box30493_11_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram99_run0 0 0 2 3 (88094767335720) true).map Grid.toRows)
private def box30493_11_gram99_right : Option (Grid 12) := box30493_11_gram99_rightRows.map Grid.ofRows
private theorem box30493_11_gram99_right_eq : splitChild? row30493Orientation.signs box30493_11_gram99_run0 0 0 2 3 (88094767335720) true = box30493_11_gram99_right := by decide +kernel

private def box30493_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram99_left.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982b431a280b860a3b8a0b8b375b1754392a06191756175b075a6b3a2b3a1b3a0b3a08381734391b280b860b560b160712031204210a3b89286b3759175b07598534031a680b860b560215071203120b07597837683a083807395638753865382532153635260529532753270325032))).map Grid.toRows)
private def box30493_11_gram100_run0 : Option (Grid 12) := box30493_11_gram100_run0Rows.map Grid.ofRows
private theorem box30493_11_gram100_run0_eq : (box30493_11_gram99_left.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982b431a280b860a3b8a0b8b375b1754392a06191756175b075a6b3a2b3a1b3a0b3a08381734391b280b860b560b160712031204210a3b89286b3759175b07598534031a680b860b560215071203120b07597837683a083807395638753865382532153635260529532753270325032)) = box30493_11_gram100_run0 := by decide +kernel

private def box30493_11_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram100_run0.bind (run row30493Orientation.signs 28 0x81bab1a4a194a1b3a982b431a280b860a3b8a0b8b375b1754392a06191756175b075a6b3a2b3a1b3a0b3a08381734391b280b860b560b160))).map Grid.toRows)
private def box30493_11_gram100_run32 : Option (Grid 12) := box30493_11_gram100_run32Rows.map Grid.ofRows
private theorem box30493_11_gram100_run32_eq : (box30493_11_gram100_run0.bind (run row30493Orientation.signs 28 0x81bab1a4a194a1b3a982b431a280b860a3b8a0b8b375b1754392a06191756175b075a6b3a2b3a1b3a0b3a08381734391b280b860b560b160)) = box30493_11_gram100_run32 := by decide +kernel

private theorem box30493_11_gram100_run : box30493_11_gram99_left.bind (run row30493Orientation.signs 60 0x81bab1a4a194a1b3a982b431a280b860a3b8a0b8b375b1754392a06191756175b075a6b3a2b3a1b3a0b3a08381734391b280b860b560b160712031204210a3b89286b3759175b07598534031a680b860b560215071203120b07597837683a083807395638753865382532153635260529532753270325032) = box30493_11_gram100_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0x81bab1a4a194a1b3a982b431a280b860a3b8a0b8b375b1754392a06191756175b075a6b3a2b3a1b3a0b3a08381734391b280b860b560b160712031204210a3b89286b3759175b07598534031a680b860b560215071203120b07597837683a083807395638753865382532153635260529532753270325032 box30493_11_gram100_run0_eq (box30493_11_gram100_run32_eq)

def box30493_11_gram100 : Tree 12 := .close 60 0x81bab1a4a194a1b3a982b431a280b860a3b8a0b8b375b1754392a06191756175b075a6b3a2b3a1b3a0b3a08381734391b280b860b560b160712031204210a3b89286b3759175b07598534031a680b860b560215071203120b07597837683a083807395638753865382532153635260529532753270325032
private theorem box30493_11_gram100_checked : box30493_11_gram100.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram99_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram100_run (by decide +kernel)

private def box30493_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram99_right.bind (run row30493Orientation.signs 32 0x861081baa185b175b1a4a5b3a382a231b860b560b450a3b8a185b375b075a5b3817354714031b860b56071203120a3b87498b375b0759853745343924231b860b5602150312054979286b075978380739563a2638753865382532153635260529832753270325032))).map Grid.toRows)
private def box30493_11_gram101_run0 : Option (Grid 12) := box30493_11_gram101_run0Rows.map Grid.ofRows
private theorem box30493_11_gram101_run0_eq : (box30493_11_gram99_right.bind (run row30493Orientation.signs 32 0x861081baa185b175b1a4a5b3a382a231b860b560b450a3b8a185b375b075a5b3817354714031b860b56071203120a3b87498b375b0759853745343924231b860b5602150312054979286b075978380739563a2638753865382532153635260529832753270325032)) = box30493_11_gram101_run0 := by decide +kernel

private def box30493_11_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram101_run0.bind (run row30493Orientation.signs 20 0x861081baa185b175b1a4a5b3a382a231b860b560b450a3b8a185b375b075a5b3817354714031b860))).map Grid.toRows)
private def box30493_11_gram101_run32 : Option (Grid 12) := box30493_11_gram101_run32Rows.map Grid.ofRows
private theorem box30493_11_gram101_run32_eq : (box30493_11_gram101_run0.bind (run row30493Orientation.signs 20 0x861081baa185b175b1a4a5b3a382a231b860b560b450a3b8a185b375b075a5b3817354714031b860)) = box30493_11_gram101_run32 := by decide +kernel

private theorem box30493_11_gram101_run : box30493_11_gram99_right.bind (run row30493Orientation.signs 52 0x861081baa185b175b1a4a5b3a382a231b860b560b450a3b8a185b375b075a5b3817354714031b860b56071203120a3b87498b375b0759853745343924231b860b5602150312054979286b075978380739563a2638753865382532153635260529832753270325032) = box30493_11_gram101_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0x861081baa185b175b1a4a5b3a382a231b860b560b450a3b8a185b375b075a5b3817354714031b860b56071203120a3b87498b375b0759853745343924231b860b5602150312054979286b075978380739563a2638753865382532153635260529832753270325032 box30493_11_gram101_run0_eq (box30493_11_gram101_run32_eq)

def box30493_11_gram101 : Tree 12 := .close 52 0x861081baa185b175b1a4a5b3a382a231b860b560b450a3b8a185b375b075a5b3817354714031b860b56071203120a3b87498b375b0759853745343924231b860b5602150312054979286b075978380739563a2638753865382532153635260529832753270325032
private theorem box30493_11_gram101_checked : box30493_11_gram101.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram99_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram101_run (by decide +kernel)

def box30493_11_gram99 : Tree 12 := .split 3 0x985395636352 2 3 (88094767335720) box30493_11_gram100 box30493_11_gram101
private theorem box30493_11_gram99_checked : box30493_11_gram99.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram98_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram99_run box30493_11_gram99_left_eq box30493_11_gram99_right_eq box30493_11_gram100_checked box30493_11_gram101_checked

private theorem box30493_11_gram102_run : box30493_11_gram98_right.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram98_right :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram98_right

private def box30493_11_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram98_right 0 0 2 3 (88094767335720) false).map Grid.toRows)
private def box30493_11_gram102_left : Option (Grid 12) := box30493_11_gram102_leftRows.map Grid.ofRows
private theorem box30493_11_gram102_left_eq : splitChild? row30493Orientation.signs box30493_11_gram98_right 0 0 2 3 (88094767335720) false = box30493_11_gram102_left := by decide +kernel

private def box30493_11_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram98_right 0 0 2 3 (88094767335720) true).map Grid.toRows)
private def box30493_11_gram102_right : Option (Grid 12) := box30493_11_gram102_rightRows.map Grid.ofRows
private theorem box30493_11_gram102_right_eq : splitChild? row30493Orientation.signs box30493_11_gram98_right 0 0 2 3 (88094767335720) true = box30493_11_gram102_right := by decide +kernel

private def box30493_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram102_left.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982b431a280a0b8a061b17591756175a6b3a1b3a0838173a063439243914231a680b860712031204210a3b89286b375b1759175b0759783a08398534031b860b560215071203120b07580739563a2638753865376538253215363526052753270325032))).map Grid.toRows)
private def box30493_11_gram103_run0 : Option (Grid 12) := box30493_11_gram103_run0Rows.map Grid.ofRows
private theorem box30493_11_gram103_run0_eq : (box30493_11_gram102_left.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982b431a280a0b8a061b17591756175a6b3a1b3a0838173a063439243914231a680b860712031204210a3b89286b375b1759175b0759783a08398534031b860b560215071203120b07580739563a2638753865376538253215363526052753270325032)) = box30493_11_gram103_run0 := by decide +kernel

private def box30493_11_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram103_run0.bind (run row30493Orientation.signs 22 0x81bab1a4a194a1b3a982b431a280a0b8a061b17591756175a6b3a1b3a0838173a063439243914231a680b860))).map Grid.toRows)
private def box30493_11_gram103_run32 : Option (Grid 12) := box30493_11_gram103_run32Rows.map Grid.ofRows
private theorem box30493_11_gram103_run32_eq : (box30493_11_gram103_run0.bind (run row30493Orientation.signs 22 0x81bab1a4a194a1b3a982b431a280a0b8a061b17591756175a6b3a1b3a0838173a063439243914231a680b860)) = box30493_11_gram103_run32 := by decide +kernel

private theorem box30493_11_gram103_run : box30493_11_gram102_left.bind (run row30493Orientation.signs 54 0x81bab1a4a194a1b3a982b431a280a0b8a061b17591756175a6b3a1b3a0838173a063439243914231a680b860712031204210a3b89286b375b1759175b0759783a08398534031b860b560215071203120b07580739563a2638753865376538253215363526052753270325032) = box30493_11_gram103_run32 :=
  run_from_eq row30493Orientation.signs 32 22 0x81bab1a4a194a1b3a982b431a280a0b8a061b17591756175a6b3a1b3a0838173a063439243914231a680b860712031204210a3b89286b375b1759175b0759783a08398534031b860b560215071203120b07580739563a2638753865376538253215363526052753270325032 box30493_11_gram103_run0_eq (box30493_11_gram103_run32_eq)

def box30493_11_gram103 : Tree 12 := .close 54 0x81bab1a4a194a1b3a982b431a280a0b8a061b17591756175a6b3a1b3a0838173a063439243914231a680b860712031204210a3b89286b375b1759175b0759783a08398534031b860b560215071203120b07580739563a2638753865376538253215363526052753270325032
private theorem box30493_11_gram103_checked : box30493_11_gram103.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram102_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram103_run (by decide +kernel)

private def box30493_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram102_right.bind (run row30493Orientation.signs 32 0x518081bab175b1a4a1b3b431b8a0b860b560a3b8b175b075b1a44392a061a041b4314231b860b560b1756175b075a6b3a1b3817343924391712031204210a3b89286b375b1759175985342314031a680b860b560215071203120b075978376838073956387538653825321536352605298329532753270325032))).map Grid.toRows)
private def box30493_11_gram104_run0 : Option (Grid 12) := box30493_11_gram104_run0Rows.map Grid.ofRows
private theorem box30493_11_gram104_run0_eq : (box30493_11_gram102_right.bind (run row30493Orientation.signs 32 0x518081bab175b1a4a1b3b431b8a0b860b560a3b8b175b075b1a44392a061a041b4314231b860b560b1756175b075a6b3a1b3817343924391712031204210a3b89286b375b1759175985342314031a680b860b560215071203120b075978376838073956387538653825321536352605298329532753270325032)) = box30493_11_gram104_run0 := by decide +kernel

private def box30493_11_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram104_run0.bind (run row30493Orientation.signs 29 0x518081bab175b1a4a1b3b431b8a0b860b560a3b8b175b075b1a44392a061a041b4314231b860b560b1756175b075a6b3a1b38173439243917120))).map Grid.toRows)
private def box30493_11_gram104_run32 : Option (Grid 12) := box30493_11_gram104_run32Rows.map Grid.ofRows
private theorem box30493_11_gram104_run32_eq : (box30493_11_gram104_run0.bind (run row30493Orientation.signs 29 0x518081bab175b1a4a1b3b431b8a0b860b560a3b8b175b075b1a44392a061a041b4314231b860b560b1756175b075a6b3a1b38173439243917120)) = box30493_11_gram104_run32 := by decide +kernel

private theorem box30493_11_gram104_run : box30493_11_gram102_right.bind (run row30493Orientation.signs 61 0x518081bab175b1a4a1b3b431b8a0b860b560a3b8b175b075b1a44392a061a041b4314231b860b560b1756175b075a6b3a1b3817343924391712031204210a3b89286b375b1759175985342314031a680b860b560215071203120b075978376838073956387538653825321536352605298329532753270325032) = box30493_11_gram104_run32 :=
  run_from_eq row30493Orientation.signs 32 29 0x518081bab175b1a4a1b3b431b8a0b860b560a3b8b175b075b1a44392a061a041b4314231b860b560b1756175b075a6b3a1b3817343924391712031204210a3b89286b375b1759175985342314031a680b860b560215071203120b075978376838073956387538653825321536352605298329532753270325032 box30493_11_gram104_run0_eq (box30493_11_gram104_run32_eq)

def box30493_11_gram104 : Tree 12 := .close 61 0x518081bab175b1a4a1b3b431b8a0b860b560a3b8b175b075b1a44392a061a041b4314231b860b560b1756175b075a6b3a1b3817343924391712031204210a3b89286b375b1759175985342314031a680b860b560215071203120b075978376838073956387538653825321536352605298329532753270325032
private theorem box30493_11_gram104_checked : box30493_11_gram104.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram102_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram104_run (by decide +kernel)

def box30493_11_gram102 : Tree 12 := .split 0 0x0 2 3 (88094767335720) box30493_11_gram103 box30493_11_gram104
private theorem box30493_11_gram102_checked : box30493_11_gram102.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram98_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram102_run box30493_11_gram102_left_eq box30493_11_gram102_right_eq box30493_11_gram103_checked box30493_11_gram104_checked

def box30493_11_gram98 : Tree 12 := .split 2 0x87929832 3 5 (-88307738523308) box30493_11_gram99 box30493_11_gram102
private theorem box30493_11_gram98_checked : box30493_11_gram98.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram97_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram98_run box30493_11_gram98_left_eq box30493_11_gram98_right_eq box30493_11_gram99_checked box30493_11_gram102_checked

private def box30493_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram97_right.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
private def box30493_11_gram105_run0 : Option (Grid 12) := box30493_11_gram105_run0Rows.map Grid.ofRows
private theorem box30493_11_gram105_run0_eq : (box30493_11_gram97_right.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_11_gram105_run0 := by decide +kernel

private theorem box30493_11_gram105_run : box30493_11_gram97_right.bind (run row30493Orientation.signs 2 0x87207032) = box30493_11_gram105_run0 :=
  box30493_11_gram105_run0_eq

private def box30493_11_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram105_run0 0 0 3 5 (-88307738523308) false).map Grid.toRows)
private def box30493_11_gram105_left : Option (Grid 12) := box30493_11_gram105_leftRows.map Grid.ofRows
private theorem box30493_11_gram105_left_eq : splitChild? row30493Orientation.signs box30493_11_gram105_run0 0 0 3 5 (-88307738523308) false = box30493_11_gram105_left := by decide +kernel

private def box30493_11_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram105_run0 0 0 3 5 (-88307738523308) true).map Grid.toRows)
private def box30493_11_gram105_right : Option (Grid 12) := box30493_11_gram105_rightRows.map Grid.ofRows
private theorem box30493_11_gram105_right_eq : splitChild? row30493Orientation.signs box30493_11_gram105_run0 0 0 3 5 (-88307738523308) true = box30493_11_gram105_right := by decide +kernel

private def box30493_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram105_left.bind (run row30493Orientation.signs 2 0x98539532))).map Grid.toRows)
private def box30493_11_gram106_run0 : Option (Grid 12) := box30493_11_gram106_run0Rows.map Grid.ofRows
private theorem box30493_11_gram106_run0_eq : (box30493_11_gram105_left.bind (run row30493Orientation.signs 2 0x98539532)) = box30493_11_gram106_run0 := by decide +kernel

private theorem box30493_11_gram106_run : box30493_11_gram105_left.bind (run row30493Orientation.signs 2 0x98539532) = box30493_11_gram106_run0 :=
  box30493_11_gram106_run0_eq

private def box30493_11_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram106_run0 0 0 2 3 (97725351478893) false).map Grid.toRows)
private def box30493_11_gram106_left : Option (Grid 12) := box30493_11_gram106_leftRows.map Grid.ofRows
private theorem box30493_11_gram106_left_eq : splitChild? row30493Orientation.signs box30493_11_gram106_run0 0 0 2 3 (97725351478893) false = box30493_11_gram106_left := by decide +kernel

private def box30493_11_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram106_run0 0 0 2 3 (97725351478893) true).map Grid.toRows)
private def box30493_11_gram106_right : Option (Grid 12) := box30493_11_gram106_rightRows.map Grid.ofRows
private theorem box30493_11_gram106_right_eq : splitChild? row30493Orientation.signs box30493_11_gram106_run0 0 0 2 3 (97725351478893) true = box30493_11_gram106_right := by decide +kernel

private def box30493_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram106_left.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3a1b3b560b450a3b8b375b175b075817354714031b860b560712031207498b075b56021505497b0759783807398638753865374538253215363526052753270325032))).map Grid.toRows)
private def box30493_11_gram107_run0 : Option (Grid 12) := box30493_11_gram107_run0Rows.map Grid.ofRows
private theorem box30493_11_gram107_run0_eq : (box30493_11_gram106_left.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3a1b3b560b450a3b8b375b175b075817354714031b860b560712031207498b075b56021505497b0759783807398638753865374538253215363526052753270325032)) = box30493_11_gram107_run0 := by decide +kernel

private def box30493_11_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram107_run0.bind (run row30493Orientation.signs 6 0x821081baa185b1a4a5b3a1b3))).map Grid.toRows)
private def box30493_11_gram107_run32 : Option (Grid 12) := box30493_11_gram107_run32Rows.map Grid.ofRows
private theorem box30493_11_gram107_run32_eq : (box30493_11_gram107_run0.bind (run row30493Orientation.signs 6 0x821081baa185b1a4a5b3a1b3)) = box30493_11_gram107_run32 := by decide +kernel

private theorem box30493_11_gram107_run : box30493_11_gram106_left.bind (run row30493Orientation.signs 38 0x821081baa185b1a4a5b3a1b3b560b450a3b8b375b175b075817354714031b860b560712031207498b075b56021505497b0759783807398638753865374538253215363526052753270325032) = box30493_11_gram107_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x821081baa185b1a4a5b3a1b3b560b450a3b8b375b175b075817354714031b860b560712031207498b075b56021505497b0759783807398638753865374538253215363526052753270325032 box30493_11_gram107_run0_eq (box30493_11_gram107_run32_eq)

def box30493_11_gram107 : Tree 12 := .close 38 0x821081baa185b1a4a5b3a1b3b560b450a3b8b375b175b075817354714031b860b560712031207498b075b56021505497b0759783807398638753865374538253215363526052753270325032
private theorem box30493_11_gram107_checked : box30493_11_gram107.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram106_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram107_run (by decide +kernel)

private def box30493_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram106_right.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3a1b3b860b560b1608160b450a3b8549774b5b375b0758173b8536153607276324031b860b56086507650b450712031205497b375b075749397838073875321536352605298329532753270325032))).map Grid.toRows)
private def box30493_11_gram108_run0 : Option (Grid 12) := box30493_11_gram108_run0Rows.map Grid.ofRows
private theorem box30493_11_gram108_run0_eq : (box30493_11_gram106_right.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a5b3a1b3b860b560b1608160b450a3b8549774b5b375b0758173b8536153607276324031b860b56086507650b450712031205497b375b075749397838073875321536352605298329532753270325032)) = box30493_11_gram108_run0 := by decide +kernel

private def box30493_11_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram108_run0.bind (run row30493Orientation.signs 12 0x821081baa185b1a4a5b3a1b3b860b560b1608160b450a3b8))).map Grid.toRows)
private def box30493_11_gram108_run32 : Option (Grid 12) := box30493_11_gram108_run32Rows.map Grid.ofRows
private theorem box30493_11_gram108_run32_eq : (box30493_11_gram108_run0.bind (run row30493Orientation.signs 12 0x821081baa185b1a4a5b3a1b3b860b560b1608160b450a3b8)) = box30493_11_gram108_run32 := by decide +kernel

private theorem box30493_11_gram108_run : box30493_11_gram106_right.bind (run row30493Orientation.signs 44 0x821081baa185b1a4a5b3a1b3b860b560b1608160b450a3b8549774b5b375b0758173b8536153607276324031b860b56086507650b450712031205497b375b075749397838073875321536352605298329532753270325032) = box30493_11_gram108_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x821081baa185b1a4a5b3a1b3b860b560b1608160b450a3b8549774b5b375b0758173b8536153607276324031b860b56086507650b450712031205497b375b075749397838073875321536352605298329532753270325032 box30493_11_gram108_run0_eq (box30493_11_gram108_run32_eq)

def box30493_11_gram108 : Tree 12 := .close 44 0x821081baa185b1a4a5b3a1b3b860b560b1608160b450a3b8549774b5b375b0758173b8536153607276324031b860b56086507650b450712031205497b375b075749397838073875321536352605298329532753270325032
private theorem box30493_11_gram108_checked : box30493_11_gram108.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram106_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram108_run (by decide +kernel)

def box30493_11_gram106 : Tree 12 := .split 2 0x98539532 2 3 (97725351478893) box30493_11_gram107 box30493_11_gram108
private theorem box30493_11_gram106_checked : box30493_11_gram106.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram105_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram106_run box30493_11_gram106_left_eq box30493_11_gram106_right_eq box30493_11_gram107_checked box30493_11_gram108_checked

private def box30493_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram105_right.bind (run row30493Orientation.signs 5 0x21534031312082532153))).map Grid.toRows)
private def box30493_11_gram109_run0 : Option (Grid 12) := box30493_11_gram109_run0Rows.map Grid.ofRows
private theorem box30493_11_gram109_run0_eq : (box30493_11_gram105_right.bind (run row30493Orientation.signs 5 0x21534031312082532153)) = box30493_11_gram109_run0 := by decide +kernel

private theorem box30493_11_gram109_run : box30493_11_gram105_right.bind (run row30493Orientation.signs 5 0x21534031312082532153) = box30493_11_gram109_run0 :=
  box30493_11_gram109_run0_eq

private def box30493_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram109_run0 0 0 2 3 (97725351478893) false).map Grid.toRows)
private def box30493_11_gram109_left : Option (Grid 12) := box30493_11_gram109_leftRows.map Grid.ofRows
private theorem box30493_11_gram109_left_eq : splitChild? row30493Orientation.signs box30493_11_gram109_run0 0 0 2 3 (97725351478893) false = box30493_11_gram109_left := by decide +kernel

private def box30493_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram109_run0 0 0 2 3 (97725351478893) true).map Grid.toRows)
private def box30493_11_gram109_right : Option (Grid 12) := box30493_11_gram109_rightRows.map Grid.ofRows
private theorem box30493_11_gram109_right_eq : splitChild? row30493Orientation.signs box30493_11_gram109_run0 0 0 2 3 (97725351478893) true = box30493_11_gram109_right := by decide +kernel

private def box30493_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram109_left.bind (run row30493Orientation.signs 32 0x821081bab175b1a48173b431b860b5607120a185b175b075a5b3815321534392b5608160712031204210a3b89286b375b0759853438242314031b860b560215031204210b07580739563875386538253215363526052753270325032))).map Grid.toRows)
private def box30493_11_gram110_run0 : Option (Grid 12) := box30493_11_gram110_run0Rows.map Grid.ofRows
private theorem box30493_11_gram110_run0_eq : (box30493_11_gram109_left.bind (run row30493Orientation.signs 32 0x821081bab175b1a48173b431b860b5607120a185b175b075a5b3815321534392b5608160712031204210a3b89286b375b0759853438242314031b860b560215031204210b07580739563875386538253215363526052753270325032)) = box30493_11_gram110_run0 := by decide +kernel

private def box30493_11_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram110_run0.bind (run row30493Orientation.signs 14 0x821081bab175b1a48173b431b860b5607120a185b175b075a5b38153))).map Grid.toRows)
private def box30493_11_gram110_run32 : Option (Grid 12) := box30493_11_gram110_run32Rows.map Grid.ofRows
private theorem box30493_11_gram110_run32_eq : (box30493_11_gram110_run0.bind (run row30493Orientation.signs 14 0x821081bab175b1a48173b431b860b5607120a185b175b075a5b38153)) = box30493_11_gram110_run32 := by decide +kernel

private theorem box30493_11_gram110_run : box30493_11_gram109_left.bind (run row30493Orientation.signs 46 0x821081bab175b1a48173b431b860b5607120a185b175b075a5b3815321534392b5608160712031204210a3b89286b375b0759853438242314031b860b560215031204210b07580739563875386538253215363526052753270325032) = box30493_11_gram110_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x821081bab175b1a48173b431b860b5607120a185b175b075a5b3815321534392b5608160712031204210a3b89286b375b0759853438242314031b860b560215031204210b07580739563875386538253215363526052753270325032 box30493_11_gram110_run0_eq (box30493_11_gram110_run32_eq)

def box30493_11_gram110 : Tree 12 := .close 46 0x821081bab175b1a48173b431b860b5607120a185b175b075a5b3815321534392b5608160712031204210a3b89286b375b0759853438242314031b860b560215031204210b07580739563875386538253215363526052753270325032
private theorem box30493_11_gram110_checked : box30493_11_gram110.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram109_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram110_run (by decide +kernel)

private def box30493_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram109_right.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b381738153b860b560b160b45071203120a3b8b375b07554714031b860b56021508120712031205497b0757493978380738753865374532153438263526052983275327032503231204210))).map Grid.toRows)
private def box30493_11_gram111_run0 : Option (Grid 12) := box30493_11_gram111_run0Rows.map Grid.ofRows
private theorem box30493_11_gram111_run0_eq : (box30493_11_gram109_right.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b381738153b860b560b160b45071203120a3b8b375b07554714031b860b56021508120712031205497b0757493978380738753865374532153438263526052983275327032503231204210)) = box30493_11_gram111_run0 := by decide +kernel

private def box30493_11_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram111_run0.bind (run row30493Orientation.signs 11 0x81baa185b175b1a4a5b3a1b381738153b860b560b160))).map Grid.toRows)
private def box30493_11_gram111_run32 : Option (Grid 12) := box30493_11_gram111_run32Rows.map Grid.ofRows
private theorem box30493_11_gram111_run32_eq : (box30493_11_gram111_run0.bind (run row30493Orientation.signs 11 0x81baa185b175b1a4a5b3a1b381738153b860b560b160)) = box30493_11_gram111_run32 := by decide +kernel

private theorem box30493_11_gram111_run : box30493_11_gram109_right.bind (run row30493Orientation.signs 43 0x81baa185b175b1a4a5b3a1b381738153b860b560b160b45071203120a3b8b375b07554714031b860b56021508120712031205497b0757493978380738753865374532153438263526052983275327032503231204210) = box30493_11_gram111_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0x81baa185b175b1a4a5b3a1b381738153b860b560b160b45071203120a3b8b375b07554714031b860b56021508120712031205497b0757493978380738753865374532153438263526052983275327032503231204210 box30493_11_gram111_run0_eq (box30493_11_gram111_run32_eq)

def box30493_11_gram111 : Tree 12 := .close 43 0x81baa185b175b1a4a5b3a1b381738153b860b560b160b45071203120a3b8b375b07554714031b860b56021508120712031205497b0757493978380738753865374532153438263526052983275327032503231204210
private theorem box30493_11_gram111_checked : box30493_11_gram111.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram109_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram111_run (by decide +kernel)

def box30493_11_gram109 : Tree 12 := .split 5 0x21534031312082532153 2 3 (97725351478893) box30493_11_gram110 box30493_11_gram111
private theorem box30493_11_gram109_checked : box30493_11_gram109.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram105_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram109_run box30493_11_gram109_left_eq box30493_11_gram109_right_eq box30493_11_gram110_checked box30493_11_gram111_checked

def box30493_11_gram105 : Tree 12 := .split 2 0x87207032 3 5 (-88307738523308) box30493_11_gram106 box30493_11_gram109
private theorem box30493_11_gram105_checked : box30493_11_gram105.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram97_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram105_run box30493_11_gram105_left_eq box30493_11_gram105_right_eq box30493_11_gram106_checked box30493_11_gram109_checked

def box30493_11_gram97 : Tree 12 := .split 0 0x0 2 3 (92910059407307) box30493_11_gram98 box30493_11_gram105
theorem box30493_11_gram97_checked : box30493_11_gram97.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram96_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram97_run box30493_11_gram97_left_eq box30493_11_gram97_right_eq box30493_11_gram98_checked box30493_11_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
