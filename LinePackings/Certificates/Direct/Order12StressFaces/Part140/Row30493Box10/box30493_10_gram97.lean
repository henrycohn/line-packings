module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

/-! # Gram checks for row 30493 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram96_left.bind (run row30493Orientation.signs 1 0x9532))).map Grid.toRows)
private def box30493_10_gram97_run0 : Option (Grid 12) := box30493_10_gram97_run0Rows.map Grid.ofRows
private theorem box30493_10_gram97_run0_eq : (box30493_10_gram96_left.bind (run row30493Orientation.signs 1 0x9532)) = box30493_10_gram97_run0 := by decide +kernel

private theorem box30493_10_gram97_run : box30493_10_gram96_left.bind (run row30493Orientation.signs 1 0x9532) = box30493_10_gram97_run0 :=
  box30493_10_gram97_run0_eq

private def box30493_10_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram97_run0 0 0 2 3 (92925723793107) false).map Grid.toRows)
private def box30493_10_gram97_left : Option (Grid 12) := box30493_10_gram97_leftRows.map Grid.ofRows
private theorem box30493_10_gram97_left_eq : splitChild? row30493Orientation.signs box30493_10_gram97_run0 0 0 2 3 (92925723793107) false = box30493_10_gram97_left := by decide +kernel

private def box30493_10_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram97_run0 0 0 2 3 (92925723793107) true).map Grid.toRows)
private def box30493_10_gram97_right : Option (Grid 12) := box30493_10_gram97_rightRows.map Grid.ofRows
private theorem box30493_10_gram97_right_eq : splitChild? row30493Orientation.signs box30493_10_gram97_run0 0 0 2 3 (92925723793107) true = box30493_10_gram97_right := by decide +kernel

private def box30493_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram97_left.bind (run row30493Orientation.signs 2 0x98327032))).map Grid.toRows)
private def box30493_10_gram98_run0 : Option (Grid 12) := box30493_10_gram98_run0Rows.map Grid.ofRows
private theorem box30493_10_gram98_run0_eq : (box30493_10_gram97_left.bind (run row30493Orientation.signs 2 0x98327032)) = box30493_10_gram98_run0 := by decide +kernel

private theorem box30493_10_gram98_run : box30493_10_gram97_left.bind (run row30493Orientation.signs 2 0x98327032) = box30493_10_gram98_run0 :=
  box30493_10_gram98_run0_eq

private def box30493_10_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram98_run0 0 0 3 5 (-87465267356618) false).map Grid.toRows)
private def box30493_10_gram98_left : Option (Grid 12) := box30493_10_gram98_leftRows.map Grid.ofRows
private theorem box30493_10_gram98_left_eq : splitChild? row30493Orientation.signs box30493_10_gram98_run0 0 0 3 5 (-87465267356618) false = box30493_10_gram98_left := by decide +kernel

private def box30493_10_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram98_run0 0 0 3 5 (-87465267356618) true).map Grid.toRows)
private def box30493_10_gram98_right : Option (Grid 12) := box30493_10_gram98_rightRows.map Grid.ofRows
private theorem box30493_10_gram98_right_eq : splitChild? row30493Orientation.signs box30493_10_gram98_run0 0 0 3 5 (-87465267356618) true = box30493_10_gram98_right := by decide +kernel

private theorem box30493_10_gram99_run : box30493_10_gram98_left.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram98_left :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram98_left

private def box30493_10_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram98_left 0 0 2 3 (88031437726760) false).map Grid.toRows)
private def box30493_10_gram99_left : Option (Grid 12) := box30493_10_gram99_leftRows.map Grid.ofRows
private theorem box30493_10_gram99_left_eq : splitChild? row30493Orientation.signs box30493_10_gram98_left 0 0 2 3 (88031437726760) false = box30493_10_gram99_left := by decide +kernel

private def box30493_10_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram98_left 0 0 2 3 (88031437726760) true).map Grid.toRows)
private def box30493_10_gram99_right : Option (Grid 12) := box30493_10_gram99_rightRows.map Grid.ofRows
private theorem box30493_10_gram99_right_eq : splitChild? row30493Orientation.signs box30493_10_gram98_left 0 0 2 3 (88031437726760) true = box30493_10_gram99_right := by decide +kernel

private def box30493_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram99_left.bind (run row30493Orientation.signs 32 0x81bab175b194a194b953a982a231a280a0b8a1b3a083817371203120a3b89286b975b375b1759175b0759853b860b560b160615021507120b0759783807398639563a2638753865382532153635260529532753270325032))).map Grid.toRows)
private def box30493_10_gram100_run0 : Option (Grid 12) := box30493_10_gram100_run0Rows.map Grid.ofRows
private theorem box30493_10_gram100_run0_eq : (box30493_10_gram99_left.bind (run row30493Orientation.signs 32 0x81bab175b194a194b953a982a231a280a0b8a1b3a083817371203120a3b89286b975b375b1759175b0759853b860b560b160615021507120b0759783807398639563a2638753865382532153635260529532753270325032)) = box30493_10_gram100_run0 := by decide +kernel

private def box30493_10_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram100_run0.bind (run row30493Orientation.signs 12 0x81bab175b194a194b953a982a231a280a0b8a1b3a0838173))).map Grid.toRows)
private def box30493_10_gram100_run32 : Option (Grid 12) := box30493_10_gram100_run32Rows.map Grid.ofRows
private theorem box30493_10_gram100_run32_eq : (box30493_10_gram100_run0.bind (run row30493Orientation.signs 12 0x81bab175b194a194b953a982a231a280a0b8a1b3a0838173)) = box30493_10_gram100_run32 := by decide +kernel

private theorem box30493_10_gram100_run : box30493_10_gram99_left.bind (run row30493Orientation.signs 44 0x81bab175b194a194b953a982a231a280a0b8a1b3a083817371203120a3b89286b975b375b1759175b0759853b860b560b160615021507120b0759783807398639563a2638753865382532153635260529532753270325032) = box30493_10_gram100_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x81bab175b194a194b953a982a231a280a0b8a1b3a083817371203120a3b89286b975b375b1759175b0759853b860b560b160615021507120b0759783807398639563a2638753865382532153635260529532753270325032 box30493_10_gram100_run0_eq (box30493_10_gram100_run32_eq)

def box30493_10_gram100 : Tree 12 := .close 44 0x81bab175b194a194b953a982a231a280a0b8a1b3a083817371203120a3b89286b975b375b1759175b0759853b860b560b160615021507120b0759783807398639563a2638753865382532153635260529532753270325032
private theorem box30493_10_gram100_checked : box30493_10_gram100.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram99_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram100_run (by decide +kernel)

private def box30493_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram99_right.bind (run row30493Orientation.signs 24 0x821081baa185b175a5b38173b56071203120a3b8b375b075b860b5602150b07580738753865363526052753270325032))).map Grid.toRows)
private def box30493_10_gram101_run0 : Option (Grid 12) := box30493_10_gram101_run0Rows.map Grid.ofRows
private theorem box30493_10_gram101_run0_eq : (box30493_10_gram99_right.bind (run row30493Orientation.signs 24 0x821081baa185b175a5b38173b56071203120a3b8b375b075b860b5602150b07580738753865363526052753270325032)) = box30493_10_gram101_run0 := by decide +kernel

private theorem box30493_10_gram101_run : box30493_10_gram99_right.bind (run row30493Orientation.signs 24 0x821081baa185b175a5b38173b56071203120a3b8b375b075b860b5602150b07580738753865363526052753270325032) = box30493_10_gram101_run0 :=
  box30493_10_gram101_run0_eq

def box30493_10_gram101 : Tree 12 := .close 24 0x821081baa185b175a5b38173b56071203120a3b8b375b075b860b5602150b07580738753865363526052753270325032
private theorem box30493_10_gram101_checked : box30493_10_gram101.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram99_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram101_run (by decide +kernel)

def box30493_10_gram99 : Tree 12 := .split 0 0x0 2 3 (88031437726760) box30493_10_gram100 box30493_10_gram101
private theorem box30493_10_gram99_checked : box30493_10_gram99.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram98_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram99_run box30493_10_gram99_left_eq box30493_10_gram99_right_eq box30493_10_gram100_checked box30493_10_gram101_checked

private def box30493_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram98_right.bind (run row30493Orientation.signs 20 0x71203120a3b8a2b7a7b3b853b253b8602150b375b075807398638753865371536352605275325032))).map Grid.toRows)
private def box30493_10_gram102_run0 : Option (Grid 12) := box30493_10_gram102_run0Rows.map Grid.ofRows
private theorem box30493_10_gram102_run0_eq : (box30493_10_gram98_right.bind (run row30493Orientation.signs 20 0x71203120a3b8a2b7a7b3b853b253b8602150b375b075807398638753865371536352605275325032)) = box30493_10_gram102_run0 := by decide +kernel

private theorem box30493_10_gram102_run : box30493_10_gram98_right.bind (run row30493Orientation.signs 20 0x71203120a3b8a2b7a7b3b853b253b8602150b375b075807398638753865371536352605275325032) = box30493_10_gram102_run0 :=
  box30493_10_gram102_run0_eq

private def box30493_10_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram102_run0 0 0 2 3 (88031437726760) false).map Grid.toRows)
private def box30493_10_gram102_left : Option (Grid 12) := box30493_10_gram102_leftRows.map Grid.ofRows
private theorem box30493_10_gram102_left_eq : splitChild? row30493Orientation.signs box30493_10_gram102_run0 0 0 2 3 (88031437726760) false = box30493_10_gram102_left := by decide +kernel

private def box30493_10_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram102_run0 0 0 2 3 (88031437726760) true).map Grid.toRows)
private def box30493_10_gram102_right : Option (Grid 12) := box30493_10_gram102_rightRows.map Grid.ofRows
private theorem box30493_10_gram102_right_eq : splitChild? row30493Orientation.signs box30493_10_gram102_run0 0 0 2 3 (88031437726760) true = box30493_10_gram102_right := by decide +kernel

private def box30493_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram102_left.bind (run row30493Orientation.signs 32 0x51b771b5b1a4a194a982b431a280b560b1759175b075b1a4a2b3a1b3a0b34392a061a041b43142314031b560712031204210a3b89286a076b1756175b194a7b3a6b3a1b39783b95398534391a680b860215071203120a3b8b896b975b375b1759175b07597837683a083807398639563b263875386538253215363526052753270325032))).map Grid.toRows)
private def box30493_10_gram103_run0 : Option (Grid 12) := box30493_10_gram103_run0Rows.map Grid.ofRows
private theorem box30493_10_gram103_run0_eq : (box30493_10_gram102_left.bind (run row30493Orientation.signs 32 0x51b771b5b1a4a194a982b431a280b560b1759175b075b1a4a2b3a1b3a0b34392a061a041b43142314031b560712031204210a3b89286a076b1756175b194a7b3a6b3a1b39783b95398534391a680b860215071203120a3b8b896b975b375b1759175b07597837683a083807398639563b263875386538253215363526052753270325032)) = box30493_10_gram103_run0 := by decide +kernel

private def box30493_10_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram103_run0.bind (run row30493Orientation.signs 32 0x51b771b5b1a4a194a982b431a280b560b1759175b075b1a4a2b3a1b3a0b34392a061a041b43142314031b560712031204210a3b89286a076b1756175b194a7b3a6b3a1b3))).map Grid.toRows)
private def box30493_10_gram103_run32 : Option (Grid 12) := box30493_10_gram103_run32Rows.map Grid.ofRows
private theorem box30493_10_gram103_run32_eq : (box30493_10_gram103_run0.bind (run row30493Orientation.signs 32 0x51b771b5b1a4a194a982b431a280b560b1759175b075b1a4a2b3a1b3a0b34392a061a041b43142314031b560712031204210a3b89286a076b1756175b194a7b3a6b3a1b3)) = box30493_10_gram103_run32 := by decide +kernel

private def box30493_10_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram103_run32.bind (run row30493Orientation.signs 2 0x51b771b5))).map Grid.toRows)
private def box30493_10_gram103_run64 : Option (Grid 12) := box30493_10_gram103_run64Rows.map Grid.ofRows
private theorem box30493_10_gram103_run64_eq : (box30493_10_gram103_run32.bind (run row30493Orientation.signs 2 0x51b771b5)) = box30493_10_gram103_run64 := by decide +kernel

private theorem box30493_10_gram103_run : box30493_10_gram102_left.bind (run row30493Orientation.signs 66 0x51b771b5b1a4a194a982b431a280b560b1759175b075b1a4a2b3a1b3a0b34392a061a041b43142314031b560712031204210a3b89286a076b1756175b194a7b3a6b3a1b39783b95398534391a680b860215071203120a3b8b896b975b375b1759175b07597837683a083807398639563b263875386538253215363526052753270325032) = box30493_10_gram103_run64 :=
  run_from_eq row30493Orientation.signs 32 34 0x51b771b5b1a4a194a982b431a280b560b1759175b075b1a4a2b3a1b3a0b34392a061a041b43142314031b560712031204210a3b89286a076b1756175b194a7b3a6b3a1b39783b95398534391a680b860215071203120a3b8b896b975b375b1759175b07597837683a083807398639563b263875386538253215363526052753270325032 box30493_10_gram103_run0_eq (run_from_eq row30493Orientation.signs 32 2 0x51b771b5b1a4a194a982b431a280b560b1759175b075b1a4a2b3a1b3a0b34392a061a041b43142314031b560712031204210a3b89286a076b1756175b194a7b3a6b3a1b3 box30493_10_gram103_run32_eq (box30493_10_gram103_run64_eq))

def box30493_10_gram103 : Tree 12 := .close 66 0x51b771b5b1a4a194a982b431a280b560b1759175b075b1a4a2b3a1b3a0b34392a061a041b43142314031b560712031204210a3b89286a076b1756175b194a7b3a6b3a1b39783b95398534391a680b860215071203120a3b8b896b975b375b1759175b07597837683a083807398639563b263875386538253215363526052753270325032
private theorem box30493_10_gram103_checked : box30493_10_gram103.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram102_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram103_run (by decide +kernel)

private def box30493_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram102_right.bind (run row30493Orientation.signs 32 0x861081baa185b175b1a4a5b3a1b3b431b860b560816081207120a3b8b375b1756175b075b1944391b860b560215071203120b9759175b0759783768380739563875386538253215363526052983295327532703250323120))).map Grid.toRows)
private def box30493_10_gram104_run0 : Option (Grid 12) := box30493_10_gram104_run0Rows.map Grid.ofRows
private theorem box30493_10_gram104_run0_eq : (box30493_10_gram102_right.bind (run row30493Orientation.signs 32 0x861081baa185b175b1a4a5b3a1b3b431b860b560816081207120a3b8b375b1756175b075b1944391b860b560215071203120b9759175b0759783768380739563875386538253215363526052983295327532703250323120)) = box30493_10_gram104_run0 := by decide +kernel

private def box30493_10_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram104_run0.bind (run row30493Orientation.signs 12 0x861081baa185b175b1a4a5b3a1b3b431b860b56081608120))).map Grid.toRows)
private def box30493_10_gram104_run32 : Option (Grid 12) := box30493_10_gram104_run32Rows.map Grid.ofRows
private theorem box30493_10_gram104_run32_eq : (box30493_10_gram104_run0.bind (run row30493Orientation.signs 12 0x861081baa185b175b1a4a5b3a1b3b431b860b56081608120)) = box30493_10_gram104_run32 := by decide +kernel

private theorem box30493_10_gram104_run : box30493_10_gram102_right.bind (run row30493Orientation.signs 44 0x861081baa185b175b1a4a5b3a1b3b431b860b560816081207120a3b8b375b1756175b075b1944391b860b560215071203120b9759175b0759783768380739563875386538253215363526052983295327532703250323120) = box30493_10_gram104_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x861081baa185b175b1a4a5b3a1b3b431b860b560816081207120a3b8b375b1756175b075b1944391b860b560215071203120b9759175b0759783768380739563875386538253215363526052983295327532703250323120 box30493_10_gram104_run0_eq (box30493_10_gram104_run32_eq)

def box30493_10_gram104 : Tree 12 := .close 44 0x861081baa185b175b1a4a5b3a1b3b431b860b560816081207120a3b8b375b1756175b075b1944391b860b560215071203120b9759175b0759783768380739563875386538253215363526052983295327532703250323120
private theorem box30493_10_gram104_checked : box30493_10_gram104.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram102_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram104_run (by decide +kernel)

def box30493_10_gram102 : Tree 12 := .split 20 0x71203120a3b8a2b7a7b3b853b253b8602150b375b075807398638753865371536352605275325032 2 3 (88031437726760) box30493_10_gram103 box30493_10_gram104
private theorem box30493_10_gram102_checked : box30493_10_gram102.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram98_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram102_run box30493_10_gram102_left_eq box30493_10_gram102_right_eq box30493_10_gram103_checked box30493_10_gram104_checked

def box30493_10_gram98 : Tree 12 := .split 2 0x98327032 3 5 (-87465267356618) box30493_10_gram99 box30493_10_gram102
private theorem box30493_10_gram98_checked : box30493_10_gram98.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram97_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram98_run box30493_10_gram98_left_eq box30493_10_gram98_right_eq box30493_10_gram99_checked box30493_10_gram102_checked

private theorem box30493_10_gram105_run : box30493_10_gram97_right.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram97_right :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram97_right

private def box30493_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram97_right 0 0 3 5 (-87465267356618) false).map Grid.toRows)
private def box30493_10_gram105_left : Option (Grid 12) := box30493_10_gram105_leftRows.map Grid.ofRows
private theorem box30493_10_gram105_left_eq : splitChild? row30493Orientation.signs box30493_10_gram97_right 0 0 3 5 (-87465267356618) false = box30493_10_gram105_left := by decide +kernel

private def box30493_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram97_right 0 0 3 5 (-87465267356618) true).map Grid.toRows)
private def box30493_10_gram105_right : Option (Grid 12) := box30493_10_gram105_rightRows.map Grid.ofRows
private theorem box30493_10_gram105_right_eq : splitChild? row30493Orientation.signs box30493_10_gram97_right 0 0 3 5 (-87465267356618) true = box30493_10_gram105_right := by decide +kernel

private def box30493_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram105_left.bind (run row30493Orientation.signs 3 0x985321539532))).map Grid.toRows)
private def box30493_10_gram106_run0 : Option (Grid 12) := box30493_10_gram106_run0Rows.map Grid.ofRows
private theorem box30493_10_gram106_run0_eq : (box30493_10_gram105_left.bind (run row30493Orientation.signs 3 0x985321539532)) = box30493_10_gram106_run0 := by decide +kernel

private theorem box30493_10_gram106_run : box30493_10_gram105_left.bind (run row30493Orientation.signs 3 0x985321539532) = box30493_10_gram106_run0 :=
  box30493_10_gram106_run0_eq

private def box30493_10_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram106_run0 0 0 2 3 (97820009859454) false).map Grid.toRows)
private def box30493_10_gram106_left : Option (Grid 12) := box30493_10_gram106_leftRows.map Grid.ofRows
private theorem box30493_10_gram106_left_eq : splitChild? row30493Orientation.signs box30493_10_gram106_run0 0 0 2 3 (97820009859454) false = box30493_10_gram106_left := by decide +kernel

private def box30493_10_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram106_run0 0 0 2 3 (97820009859454) true).map Grid.toRows)
private def box30493_10_gram106_right : Option (Grid 12) := box30493_10_gram106_rightRows.map Grid.ofRows
private theorem box30493_10_gram106_right_eq : splitChild? row30493Orientation.signs box30493_10_gram106_run0 0 0 2 3 (97820009859454) true = box30493_10_gram106_right := by decide +kernel

private def box30493_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram106_left.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b381738153b560b1608160b45071203120a3b8b375b0754031b860b560215031205497b07574939783807398638753865363526052753270325032))).map Grid.toRows)
private def box30493_10_gram107_run0 : Option (Grid 12) := box30493_10_gram107_run0Rows.map Grid.ofRows
private theorem box30493_10_gram107_run0_eq : (box30493_10_gram106_left.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b381738153b560b1608160b45071203120a3b8b375b0754031b860b560215031205497b07574939783807398638753865363526052753270325032)) = box30493_10_gram107_run0 := by decide +kernel

private def box30493_10_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram107_run0.bind (run row30493Orientation.signs 3 0x81baa185b175))).map Grid.toRows)
private def box30493_10_gram107_run32 : Option (Grid 12) := box30493_10_gram107_run32Rows.map Grid.ofRows
private theorem box30493_10_gram107_run32_eq : (box30493_10_gram107_run0.bind (run row30493Orientation.signs 3 0x81baa185b175)) = box30493_10_gram107_run32 := by decide +kernel

private theorem box30493_10_gram107_run : box30493_10_gram106_left.bind (run row30493Orientation.signs 35 0x81baa185b175b1a4a5b3a1b381738153b560b1608160b45071203120a3b8b375b0754031b860b560215031205497b07574939783807398638753865363526052753270325032) = box30493_10_gram107_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x81baa185b175b1a4a5b3a1b381738153b560b1608160b45071203120a3b8b375b0754031b860b560215031205497b07574939783807398638753865363526052753270325032 box30493_10_gram107_run0_eq (box30493_10_gram107_run32_eq)

def box30493_10_gram107 : Tree 12 := .close 35 0x81baa185b175b1a4a5b3a1b381738153b560b1608160b45071203120a3b8b375b0754031b860b560215031205497b07574939783807398638753865363526052753270325032
private theorem box30493_10_gram107_checked : box30493_10_gram107.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram106_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram107_run (by decide +kernel)

private def box30493_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram106_right.bind (run row30493Orientation.signs 32 0x81baa185b1a4a5b3a1b38173b853b480b860b560b1608160712084baa3b8b375b075b8532153b860b5608650b4505497b375b075749397838073875360529832953275327032503240313120))).map Grid.toRows)
private def box30493_10_gram108_run0 : Option (Grid 12) := box30493_10_gram108_run0Rows.map Grid.ofRows
private theorem box30493_10_gram108_run0_eq : (box30493_10_gram106_right.bind (run row30493Orientation.signs 32 0x81baa185b1a4a5b3a1b38173b853b480b860b560b1608160712084baa3b8b375b075b8532153b860b5608650b4505497b375b075749397838073875360529832953275327032503240313120)) = box30493_10_gram108_run0 := by decide +kernel

private def box30493_10_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram108_run0.bind (run row30493Orientation.signs 6 0x81baa185b1a4a5b3a1b38173))).map Grid.toRows)
private def box30493_10_gram108_run32 : Option (Grid 12) := box30493_10_gram108_run32Rows.map Grid.ofRows
private theorem box30493_10_gram108_run32_eq : (box30493_10_gram108_run0.bind (run row30493Orientation.signs 6 0x81baa185b1a4a5b3a1b38173)) = box30493_10_gram108_run32 := by decide +kernel

private theorem box30493_10_gram108_run : box30493_10_gram106_right.bind (run row30493Orientation.signs 38 0x81baa185b1a4a5b3a1b38173b853b480b860b560b1608160712084baa3b8b375b075b8532153b860b5608650b4505497b375b075749397838073875360529832953275327032503240313120) = box30493_10_gram108_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x81baa185b1a4a5b3a1b38173b853b480b860b560b1608160712084baa3b8b375b075b8532153b860b5608650b4505497b375b075749397838073875360529832953275327032503240313120 box30493_10_gram108_run0_eq (box30493_10_gram108_run32_eq)

def box30493_10_gram108 : Tree 12 := .close 38 0x81baa185b1a4a5b3a1b38173b853b480b860b560b1608160712084baa3b8b375b075b8532153b860b5608650b4505497b375b075749397838073875360529832953275327032503240313120
private theorem box30493_10_gram108_checked : box30493_10_gram108.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram106_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram108_run (by decide +kernel)

def box30493_10_gram106 : Tree 12 := .split 3 0x985321539532 2 3 (97820009859454) box30493_10_gram107 box30493_10_gram108
private theorem box30493_10_gram106_checked : box30493_10_gram106.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram105_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram106_run box30493_10_gram106_left_eq box30493_10_gram106_right_eq box30493_10_gram107_checked box30493_10_gram108_checked

private def box30493_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram105_right.bind (run row30493Orientation.signs 5 0x31202153403131202153))).map Grid.toRows)
private def box30493_10_gram109_run0 : Option (Grid 12) := box30493_10_gram109_run0Rows.map Grid.ofRows
private theorem box30493_10_gram109_run0_eq : (box30493_10_gram105_right.bind (run row30493Orientation.signs 5 0x31202153403131202153)) = box30493_10_gram109_run0 := by decide +kernel

private theorem box30493_10_gram109_run : box30493_10_gram105_right.bind (run row30493Orientation.signs 5 0x31202153403131202153) = box30493_10_gram109_run0 :=
  box30493_10_gram109_run0_eq

private def box30493_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram109_run0 0 0 2 3 (97820009859454) false).map Grid.toRows)
private def box30493_10_gram109_left : Option (Grid 12) := box30493_10_gram109_leftRows.map Grid.ofRows
private theorem box30493_10_gram109_left_eq : splitChild? row30493Orientation.signs box30493_10_gram109_run0 0 0 2 3 (97820009859454) false = box30493_10_gram109_left := by decide +kernel

private def box30493_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram109_run0 0 0 2 3 (97820009859454) true).map Grid.toRows)
private def box30493_10_gram109_right : Option (Grid 12) := box30493_10_gram109_rightRows.map Grid.ofRows
private theorem box30493_10_gram109_right_eq : splitChild? row30493Orientation.signs box30493_10_gram109_run0 0 0 2 3 (97820009859454) true = box30493_10_gram109_right := by decide +kernel

private def box30493_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram109_left.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b3b480b5608160712084baa3b8b496b0758173b9532153b860b560b16071206410b375b0758073956387538653615363526052753270325032))).map Grid.toRows)
private def box30493_10_gram110_run0 : Option (Grid 12) := box30493_10_gram110_run0Rows.map Grid.ofRows
private theorem box30493_10_gram110_run0_eq : (box30493_10_gram109_left.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b3b480b5608160712084baa3b8b496b0758173b9532153b860b560b16071206410b375b0758073956387538653615363526052753270325032)) = box30493_10_gram110_run0 := by decide +kernel

private def box30493_10_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram110_run0.bind (run row30493Orientation.signs 2 0x81baa185))).map Grid.toRows)
private def box30493_10_gram110_run32 : Option (Grid 12) := box30493_10_gram110_run32Rows.map Grid.ofRows
private theorem box30493_10_gram110_run32_eq : (box30493_10_gram110_run0.bind (run row30493Orientation.signs 2 0x81baa185)) = box30493_10_gram110_run32 := by decide +kernel

private theorem box30493_10_gram110_run : box30493_10_gram109_left.bind (run row30493Orientation.signs 34 0x81baa185b175b1a4a5b3a1b3b480b5608160712084baa3b8b496b0758173b9532153b860b560b16071206410b375b0758073956387538653615363526052753270325032) = box30493_10_gram110_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x81baa185b175b1a4a5b3a1b3b480b5608160712084baa3b8b496b0758173b9532153b860b560b16071206410b375b0758073956387538653615363526052753270325032 box30493_10_gram110_run0_eq (box30493_10_gram110_run32_eq)

def box30493_10_gram110 : Tree 12 := .close 34 0x81baa185b175b1a4a5b3a1b3b480b5608160712084baa3b8b496b0758173b9532153b860b560b16071206410b375b0758073956387538653615363526052753270325032
private theorem box30493_10_gram110_checked : box30493_10_gram110.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram109_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram110_run (by decide +kernel)

private def box30493_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram109_right.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b381738153b480b560b1607120312084baa3b8b496b8606410b975b375b075978381738073956387538653615321536352605298329532753270325032403171203120))).map Grid.toRows)
private def box30493_10_gram111_run0 : Option (Grid 12) := box30493_10_gram111_run0Rows.map Grid.ofRows
private theorem box30493_10_gram111_run0_eq : (box30493_10_gram109_right.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b381738153b480b560b1607120312084baa3b8b496b8606410b975b375b075978381738073956387538653615321536352605298329532753270325032403171203120)) = box30493_10_gram111_run0 := by decide +kernel

private def box30493_10_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram111_run0.bind (run row30493Orientation.signs 7 0x81baa185b175b1a4a5b3a1b38173))).map Grid.toRows)
private def box30493_10_gram111_run32 : Option (Grid 12) := box30493_10_gram111_run32Rows.map Grid.ofRows
private theorem box30493_10_gram111_run32_eq : (box30493_10_gram111_run0.bind (run row30493Orientation.signs 7 0x81baa185b175b1a4a5b3a1b38173)) = box30493_10_gram111_run32 := by decide +kernel

private theorem box30493_10_gram111_run : box30493_10_gram109_right.bind (run row30493Orientation.signs 39 0x81baa185b175b1a4a5b3a1b381738153b480b560b1607120312084baa3b8b496b8606410b975b375b075978381738073956387538653615321536352605298329532753270325032403171203120) = box30493_10_gram111_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x81baa185b175b1a4a5b3a1b381738153b480b560b1607120312084baa3b8b496b8606410b975b375b075978381738073956387538653615321536352605298329532753270325032403171203120 box30493_10_gram111_run0_eq (box30493_10_gram111_run32_eq)

def box30493_10_gram111 : Tree 12 := .close 39 0x81baa185b175b1a4a5b3a1b381738153b480b560b1607120312084baa3b8b496b8606410b975b375b075978381738073956387538653615321536352605298329532753270325032403171203120
private theorem box30493_10_gram111_checked : box30493_10_gram111.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram109_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram111_run (by decide +kernel)

def box30493_10_gram109 : Tree 12 := .split 5 0x31202153403131202153 2 3 (97820009859454) box30493_10_gram110 box30493_10_gram111
private theorem box30493_10_gram109_checked : box30493_10_gram109.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram105_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram109_run box30493_10_gram109_left_eq box30493_10_gram109_right_eq box30493_10_gram110_checked box30493_10_gram111_checked

def box30493_10_gram105 : Tree 12 := .split 0 0x0 3 5 (-87465267356618) box30493_10_gram106 box30493_10_gram109
private theorem box30493_10_gram105_checked : box30493_10_gram105.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram97_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram105_run box30493_10_gram105_left_eq box30493_10_gram105_right_eq box30493_10_gram106_checked box30493_10_gram109_checked

def box30493_10_gram97 : Tree 12 := .split 1 0x9532 2 3 (92925723793107) box30493_10_gram98 box30493_10_gram105
theorem box30493_10_gram97_checked : box30493_10_gram97.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram96_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram97_run box30493_10_gram97_left_eq box30493_10_gram97_right_eq box30493_10_gram98_checked box30493_10_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
