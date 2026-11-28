module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.Bounds

/-! # Gram checks for row 30493 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_9_gram89_run : box30493_9_gram88_left.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram88_left :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram88_left

private def box30493_9_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram88_left 0 0 2 3 (92938953548322) false).map Grid.toRows)
private def box30493_9_gram89_left : Option (Grid 12) := box30493_9_gram89_leftRows.map Grid.ofRows
private theorem box30493_9_gram89_left_eq : splitChild? row30493Orientation.signs box30493_9_gram88_left 0 0 2 3 (92938953548322) false = box30493_9_gram89_left := by decide +kernel

private def box30493_9_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram88_left 0 0 2 3 (92938953548322) true).map Grid.toRows)
private def box30493_9_gram89_right : Option (Grid 12) := box30493_9_gram89_rightRows.map Grid.ofRows
private theorem box30493_9_gram89_right_eq : splitChild? row30493Orientation.signs box30493_9_gram88_left 0 0 2 3 (92938953548322) true = box30493_9_gram89_right := by decide +kernel

private def box30493_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram89_left.bind (run row30493Orientation.signs 1 0x9832))).map Grid.toRows)
private def box30493_9_gram90_run0 : Option (Grid 12) := box30493_9_gram90_run0Rows.map Grid.ofRows
private theorem box30493_9_gram90_run0_eq : (box30493_9_gram89_left.bind (run row30493Orientation.signs 1 0x9832)) = box30493_9_gram90_run0 := by decide +kernel

private theorem box30493_9_gram90_run : box30493_9_gram89_left.bind (run row30493Orientation.signs 1 0x9832) = box30493_9_gram90_run0 :=
  box30493_9_gram90_run0_eq

private def box30493_9_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram90_run0 0 0 3 5 (-86624069012077) false).map Grid.toRows)
private def box30493_9_gram90_left : Option (Grid 12) := box30493_9_gram90_leftRows.map Grid.ofRows
private theorem box30493_9_gram90_left_eq : splitChild? row30493Orientation.signs box30493_9_gram90_run0 0 0 3 5 (-86624069012077) false = box30493_9_gram90_left := by decide +kernel

private def box30493_9_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram90_run0 0 0 3 5 (-86624069012077) true).map Grid.toRows)
private def box30493_9_gram90_right : Option (Grid 12) := box30493_9_gram90_rightRows.map Grid.ofRows
private theorem box30493_9_gram90_right_eq : splitChild? row30493Orientation.signs box30493_9_gram90_run0 0 0 3 5 (-86624069012077) true = box30493_9_gram90_right := by decide +kernel

private def box30493_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram90_left.bind (run row30493Orientation.signs 3 0x215331202153))).map Grid.toRows)
private def box30493_9_gram91_run0 : Option (Grid 12) := box30493_9_gram91_run0Rows.map Grid.ofRows
private theorem box30493_9_gram91_run0_eq : (box30493_9_gram90_left.bind (run row30493Orientation.signs 3 0x215331202153)) = box30493_9_gram91_run0 := by decide +kernel

private theorem box30493_9_gram91_run : box30493_9_gram90_left.bind (run row30493Orientation.signs 3 0x215331202153) = box30493_9_gram91_run0 :=
  box30493_9_gram91_run0_eq

private def box30493_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram91_run0 0 0 2 3 (87965985927864) false).map Grid.toRows)
private def box30493_9_gram91_left : Option (Grid 12) := box30493_9_gram91_leftRows.map Grid.ofRows
private theorem box30493_9_gram91_left_eq : splitChild? row30493Orientation.signs box30493_9_gram91_run0 0 0 2 3 (87965985927864) false = box30493_9_gram91_left := by decide +kernel

private def box30493_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram91_run0 0 0 2 3 (87965985927864) true).map Grid.toRows)
private def box30493_9_gram91_right : Option (Grid 12) := box30493_9_gram91_rightRows.map Grid.ofRows
private theorem box30493_9_gram91_right_eq : splitChild? row30493Orientation.signs box30493_9_gram91_run0 0 0 2 3 (87965985927864) true = box30493_9_gram91_right := by decide +kernel

private def box30493_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram91_left.bind (run row30493Orientation.signs 32 0x81baa185b175b194a5b3b953b560816081207120a3b8b3759175b075b860b560615021507120b0759783807398639563875386538253635260529532753270325032))).map Grid.toRows)
private def box30493_9_gram92_run0 : Option (Grid 12) := box30493_9_gram92_run0Rows.map Grid.ofRows
private theorem box30493_9_gram92_run0_eq : (box30493_9_gram91_left.bind (run row30493Orientation.signs 32 0x81baa185b175b194a5b3b953b560816081207120a3b8b3759175b075b860b560615021507120b0759783807398639563875386538253635260529532753270325032)) = box30493_9_gram92_run0 := by decide +kernel

private def box30493_9_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram92_run0.bind (run row30493Orientation.signs 1 0x81ba))).map Grid.toRows)
private def box30493_9_gram92_run32 : Option (Grid 12) := box30493_9_gram92_run32Rows.map Grid.ofRows
private theorem box30493_9_gram92_run32_eq : (box30493_9_gram92_run0.bind (run row30493Orientation.signs 1 0x81ba)) = box30493_9_gram92_run32 := by decide +kernel

private theorem box30493_9_gram92_run : box30493_9_gram91_left.bind (run row30493Orientation.signs 33 0x81baa185b175b194a5b3b953b560816081207120a3b8b3759175b075b860b560615021507120b0759783807398639563875386538253635260529532753270325032) = box30493_9_gram92_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x81baa185b175b194a5b3b953b560816081207120a3b8b3759175b075b860b560615021507120b0759783807398639563875386538253635260529532753270325032 box30493_9_gram92_run0_eq (box30493_9_gram92_run32_eq)

def box30493_9_gram92 : Tree 12 := .close 33 0x81baa185b175b194a5b3b953b560816081207120a3b8b3759175b075b860b560615021507120b0759783807398639563875386538253635260529532753270325032
private theorem box30493_9_gram92_checked : box30493_9_gram92.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram91_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram92_run (by decide +kernel)

private def box30493_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram91_right.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b38173b480b5607120312084baa3b8b496b975b375b07597839853b860b560b160816021506410b075807395638753865363526052983275327032503240313120))).map Grid.toRows)
private def box30493_9_gram93_run0 : Option (Grid 12) := box30493_9_gram93_run0Rows.map Grid.ofRows
private theorem box30493_9_gram93_run0_eq : (box30493_9_gram91_right.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b38173b480b5607120312084baa3b8b496b975b375b07597839853b860b560b160816021506410b075807395638753865363526052983275327032503240313120)) = box30493_9_gram93_run0 := by decide +kernel

private def box30493_9_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram93_run0.bind (run row30493Orientation.signs 6 0x81baa185b175b1a4a5b3a1b3))).map Grid.toRows)
private def box30493_9_gram93_run32 : Option (Grid 12) := box30493_9_gram93_run32Rows.map Grid.ofRows
private theorem box30493_9_gram93_run32_eq : (box30493_9_gram93_run0.bind (run row30493Orientation.signs 6 0x81baa185b175b1a4a5b3a1b3)) = box30493_9_gram93_run32 := by decide +kernel

private theorem box30493_9_gram93_run : box30493_9_gram91_right.bind (run row30493Orientation.signs 38 0x81baa185b175b1a4a5b3a1b38173b480b5607120312084baa3b8b496b975b375b07597839853b860b560b160816021506410b075807395638753865363526052983275327032503240313120) = box30493_9_gram93_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x81baa185b175b1a4a5b3a1b38173b480b5607120312084baa3b8b496b975b375b07597839853b860b560b160816021506410b075807395638753865363526052983275327032503240313120 box30493_9_gram93_run0_eq (box30493_9_gram93_run32_eq)

def box30493_9_gram93 : Tree 12 := .close 38 0x81baa185b175b1a4a5b3a1b38173b480b5607120312084baa3b8b496b975b375b07597839853b860b560b160816021506410b075807395638753865363526052983275327032503240313120
private theorem box30493_9_gram93_checked : box30493_9_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram91_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram93_run (by decide +kernel)

def box30493_9_gram91 : Tree 12 := .split 3 0x215331202153 2 3 (87965985927864) box30493_9_gram92 box30493_9_gram93
private theorem box30493_9_gram91_checked : box30493_9_gram91.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram90_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram91_run box30493_9_gram91_left_eq box30493_9_gram91_right_eq box30493_9_gram92_checked box30493_9_gram93_checked

private def box30493_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram90_right.bind (run row30493Orientation.signs 14 0xa7b3a1b371203120a3b8b175b85321507120b3757153215375325032))).map Grid.toRows)
private def box30493_9_gram94_run0 : Option (Grid 12) := box30493_9_gram94_run0Rows.map Grid.ofRows
private theorem box30493_9_gram94_run0_eq : (box30493_9_gram90_right.bind (run row30493Orientation.signs 14 0xa7b3a1b371203120a3b8b175b85321507120b3757153215375325032)) = box30493_9_gram94_run0 := by decide +kernel

private theorem box30493_9_gram94_run : box30493_9_gram90_right.bind (run row30493Orientation.signs 14 0xa7b3a1b371203120a3b8b175b85321507120b3757153215375325032) = box30493_9_gram94_run0 :=
  box30493_9_gram94_run0_eq

private def box30493_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram94_run0 0 0 2 3 (87965985927864) false).map Grid.toRows)
private def box30493_9_gram94_left : Option (Grid 12) := box30493_9_gram94_leftRows.map Grid.ofRows
private theorem box30493_9_gram94_left_eq : splitChild? row30493Orientation.signs box30493_9_gram94_run0 0 0 2 3 (87965985927864) false = box30493_9_gram94_left := by decide +kernel

private def box30493_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram94_run0 0 0 2 3 (87965985927864) true).map Grid.toRows)
private def box30493_9_gram94_right : Option (Grid 12) := box30493_9_gram94_rightRows.map Grid.ofRows
private theorem box30493_9_gram94_right_eq : splitChild? row30493Orientation.signs box30493_9_gram94_run0 0 0 2 3 (87965985927864) true = box30493_9_gram94_right := by decide +kernel

private def box30493_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram94_left.bind (run row30493Orientation.signs 32 0xb1a4a194a982b431a231a280a1603120a3b8a0b89286a076b17591756175b194a7b3a6b398534391a0414031a680b86021507120a3b8b896b975b3759175b07597837683a083807398639563a2638753865376538253215363526052753270325032))).map Grid.toRows)
private def box30493_9_gram95_run0 : Option (Grid 12) := box30493_9_gram95_run0Rows.map Grid.ofRows
private theorem box30493_9_gram95_run0_eq : (box30493_9_gram94_left.bind (run row30493Orientation.signs 32 0xb1a4a194a982b431a231a280a1603120a3b8a0b89286a076b17591756175b194a7b3a6b398534391a0414031a680b86021507120a3b8b896b975b3759175b07597837683a083807398639563a2638753865376538253215363526052753270325032)) = box30493_9_gram95_run0 := by decide +kernel

private def box30493_9_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram95_run0.bind (run row30493Orientation.signs 17 0xb1a4a194a982b431a231a280a1603120a3b8a0b89286a076b17591756175b194a7b3))).map Grid.toRows)
private def box30493_9_gram95_run32 : Option (Grid 12) := box30493_9_gram95_run32Rows.map Grid.ofRows
private theorem box30493_9_gram95_run32_eq : (box30493_9_gram95_run0.bind (run row30493Orientation.signs 17 0xb1a4a194a982b431a231a280a1603120a3b8a0b89286a076b17591756175b194a7b3)) = box30493_9_gram95_run32 := by decide +kernel

private theorem box30493_9_gram95_run : box30493_9_gram94_left.bind (run row30493Orientation.signs 49 0xb1a4a194a982b431a231a280a1603120a3b8a0b89286a076b17591756175b194a7b3a6b398534391a0414031a680b86021507120a3b8b896b975b3759175b07597837683a083807398639563a2638753865376538253215363526052753270325032) = box30493_9_gram95_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0xb1a4a194a982b431a231a280a1603120a3b8a0b89286a076b17591756175b194a7b3a6b398534391a0414031a680b86021507120a3b8b896b975b3759175b07597837683a083807398639563a2638753865376538253215363526052753270325032 box30493_9_gram95_run0_eq (box30493_9_gram95_run32_eq)

def box30493_9_gram95 : Tree 12 := .close 49 0xb1a4a194a982b431a231a280a1603120a3b8a0b89286a076b17591756175b194a7b3a6b398534391a0414031a680b86021507120a3b8b896b975b3759175b07597837683a083807398639563a2638753865376538253215363526052753270325032
private theorem box30493_9_gram95_checked : box30493_9_gram95.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram94_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram95_run (by decide +kernel)

private def box30493_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram94_right.bind (run row30493Orientation.signs 32 0xb175b1a4a194a1b3a982b431a231a280b560a16071203120a3b8a0b89286a076b1759175b075b194a6b3a2b39783b95398534391a0414031a680b860b560215071203120b3759175b07597837683a08380739563b263875386537653825321536352605298329532753270325032))).map Grid.toRows)
private def box30493_9_gram96_run0 : Option (Grid 12) := box30493_9_gram96_run0Rows.map Grid.ofRows
private theorem box30493_9_gram96_run0_eq : (box30493_9_gram94_right.bind (run row30493Orientation.signs 32 0xb175b1a4a194a1b3a982b431a231a280b560a16071203120a3b8a0b89286a076b1759175b075b194a6b3a2b39783b95398534391a0414031a680b860b560215071203120b3759175b07597837683a08380739563b263875386537653825321536352605298329532753270325032)) = box30493_9_gram96_run0 := by decide +kernel

private def box30493_9_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram96_run0.bind (run row30493Orientation.signs 23 0xb175b1a4a194a1b3a982b431a231a280b560a16071203120a3b8a0b89286a076b1759175b075b194a6b3a2b39783))).map Grid.toRows)
private def box30493_9_gram96_run32 : Option (Grid 12) := box30493_9_gram96_run32Rows.map Grid.ofRows
private theorem box30493_9_gram96_run32_eq : (box30493_9_gram96_run0.bind (run row30493Orientation.signs 23 0xb175b1a4a194a1b3a982b431a231a280b560a16071203120a3b8a0b89286a076b1759175b075b194a6b3a2b39783)) = box30493_9_gram96_run32 := by decide +kernel

private theorem box30493_9_gram96_run : box30493_9_gram94_right.bind (run row30493Orientation.signs 55 0xb175b1a4a194a1b3a982b431a231a280b560a16071203120a3b8a0b89286a076b1759175b075b194a6b3a2b39783b95398534391a0414031a680b860b560215071203120b3759175b07597837683a08380739563b263875386537653825321536352605298329532753270325032) = box30493_9_gram96_run32 :=
  run_from_eq row30493Orientation.signs 32 23 0xb175b1a4a194a1b3a982b431a231a280b560a16071203120a3b8a0b89286a076b1759175b075b194a6b3a2b39783b95398534391a0414031a680b860b560215071203120b3759175b07597837683a08380739563b263875386537653825321536352605298329532753270325032 box30493_9_gram96_run0_eq (box30493_9_gram96_run32_eq)

def box30493_9_gram96 : Tree 12 := .close 55 0xb175b1a4a194a1b3a982b431a231a280b560a16071203120a3b8a0b89286a076b1759175b075b194a6b3a2b39783b95398534391a0414031a680b860b560215071203120b3759175b07597837683a08380739563b263875386537653825321536352605298329532753270325032
private theorem box30493_9_gram96_checked : box30493_9_gram96.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram94_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram96_run (by decide +kernel)

def box30493_9_gram94 : Tree 12 := .split 14 0xa7b3a1b371203120a3b8b175b85321507120b3757153215375325032 2 3 (87965985927864) box30493_9_gram95 box30493_9_gram96
private theorem box30493_9_gram94_checked : box30493_9_gram94.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram90_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram94_run box30493_9_gram94_left_eq box30493_9_gram94_right_eq box30493_9_gram95_checked box30493_9_gram96_checked

def box30493_9_gram90 : Tree 12 := .split 1 0x9832 3 5 (-86624069012077) box30493_9_gram91 box30493_9_gram94
private theorem box30493_9_gram90_checked : box30493_9_gram90.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram89_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram90_run box30493_9_gram90_left_eq box30493_9_gram90_right_eq box30493_9_gram91_checked box30493_9_gram94_checked

private def box30493_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram89_right.bind (run row30493Orientation.signs 2 0x98327032))).map Grid.toRows)
private def box30493_9_gram97_run0 : Option (Grid 12) := box30493_9_gram97_run0Rows.map Grid.ofRows
private theorem box30493_9_gram97_run0_eq : (box30493_9_gram89_right.bind (run row30493Orientation.signs 2 0x98327032)) = box30493_9_gram97_run0 := by decide +kernel

private theorem box30493_9_gram97_run : box30493_9_gram89_right.bind (run row30493Orientation.signs 2 0x98327032) = box30493_9_gram97_run0 :=
  box30493_9_gram97_run0_eq

private def box30493_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram97_run0 0 0 3 5 (-86624069012077) false).map Grid.toRows)
private def box30493_9_gram97_left : Option (Grid 12) := box30493_9_gram97_leftRows.map Grid.ofRows
private theorem box30493_9_gram97_left_eq : splitChild? row30493Orientation.signs box30493_9_gram97_run0 0 0 3 5 (-86624069012077) false = box30493_9_gram97_left := by decide +kernel

private def box30493_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram97_run0 0 0 3 5 (-86624069012077) true).map Grid.toRows)
private def box30493_9_gram97_right : Option (Grid 12) := box30493_9_gram97_rightRows.map Grid.ofRows
private theorem box30493_9_gram97_right_eq : splitChild? row30493Orientation.signs box30493_9_gram97_run0 0 0 3 5 (-86624069012077) true = box30493_9_gram97_right := by decide +kernel

private theorem box30493_9_gram98_run : box30493_9_gram97_left.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram97_left :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram97_left

private def box30493_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram97_left 0 0 2 3 (97911921168780) false).map Grid.toRows)
private def box30493_9_gram98_left : Option (Grid 12) := box30493_9_gram98_leftRows.map Grid.ofRows
private theorem box30493_9_gram98_left_eq : splitChild? row30493Orientation.signs box30493_9_gram97_left 0 0 2 3 (97911921168780) false = box30493_9_gram98_left := by decide +kernel

private def box30493_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram97_left 0 0 2 3 (97911921168780) true).map Grid.toRows)
private def box30493_9_gram98_right : Option (Grid 12) := box30493_9_gram98_rightRows.map Grid.ofRows
private theorem box30493_9_gram98_right_eq : splitChild? row30493Orientation.signs box30493_9_gram97_left 0 0 2 3 (97911921168780) true = box30493_9_gram98_right := by decide +kernel

private def box30493_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram98_left.bind (run row30493Orientation.signs 24 0x81baa185b175a5b38173b560816071203120a3b8b375b075b860b5602150b07580738753865363526052753270325032))).map Grid.toRows)
private def box30493_9_gram99_run0 : Option (Grid 12) := box30493_9_gram99_run0Rows.map Grid.ofRows
private theorem box30493_9_gram99_run0_eq : (box30493_9_gram98_left.bind (run row30493Orientation.signs 24 0x81baa185b175a5b38173b560816071203120a3b8b375b075b860b5602150b07580738753865363526052753270325032)) = box30493_9_gram99_run0 := by decide +kernel

private theorem box30493_9_gram99_run : box30493_9_gram98_left.bind (run row30493Orientation.signs 24 0x81baa185b175a5b38173b560816071203120a3b8b375b075b860b5602150b07580738753865363526052753270325032) = box30493_9_gram99_run0 :=
  box30493_9_gram99_run0_eq

def box30493_9_gram99 : Tree 12 := .close 24 0x81baa185b175a5b38173b560816071203120a3b8b375b075b860b5602150b07580738753865363526052753270325032
private theorem box30493_9_gram99_checked : box30493_9_gram99.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram98_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram99_run (by decide +kernel)

private def box30493_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram98_right.bind (run row30493Orientation.signs 32 0x81baa185b175a5b38173b860b560b160816071203120a3b8b375b075b8536153215360727632b860b5603120b375b0757683807387538653215363526052753270325032))).map Grid.toRows)
private def box30493_9_gram100_run0 : Option (Grid 12) := box30493_9_gram100_run0Rows.map Grid.ofRows
private theorem box30493_9_gram100_run0_eq : (box30493_9_gram98_right.bind (run row30493Orientation.signs 32 0x81baa185b175a5b38173b860b560b160816071203120a3b8b375b075b8536153215360727632b860b5603120b375b0757683807387538653215363526052753270325032)) = box30493_9_gram100_run0 := by decide +kernel

private def box30493_9_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram100_run0.bind (run row30493Orientation.signs 2 0x81baa185))).map Grid.toRows)
private def box30493_9_gram100_run32 : Option (Grid 12) := box30493_9_gram100_run32Rows.map Grid.ofRows
private theorem box30493_9_gram100_run32_eq : (box30493_9_gram100_run0.bind (run row30493Orientation.signs 2 0x81baa185)) = box30493_9_gram100_run32 := by decide +kernel

private theorem box30493_9_gram100_run : box30493_9_gram98_right.bind (run row30493Orientation.signs 34 0x81baa185b175a5b38173b860b560b160816071203120a3b8b375b075b8536153215360727632b860b5603120b375b0757683807387538653215363526052753270325032) = box30493_9_gram100_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x81baa185b175a5b38173b860b560b160816071203120a3b8b375b075b8536153215360727632b860b5603120b375b0757683807387538653215363526052753270325032 box30493_9_gram100_run0_eq (box30493_9_gram100_run32_eq)

def box30493_9_gram100 : Tree 12 := .close 34 0x81baa185b175a5b38173b860b560b160816071203120a3b8b375b075b8536153215360727632b860b5603120b375b0757683807387538653215363526052753270325032
private theorem box30493_9_gram100_checked : box30493_9_gram100.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram98_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram100_run (by decide +kernel)

def box30493_9_gram98 : Tree 12 := .split 0 0x0 2 3 (97911921168780) box30493_9_gram99 box30493_9_gram100
private theorem box30493_9_gram98_checked : box30493_9_gram98.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram97_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram98_run box30493_9_gram98_left_eq box30493_9_gram98_right_eq box30493_9_gram99_checked box30493_9_gram100_checked

private def box30493_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram97_right.bind (run row30493Orientation.signs 32 0xa0614031a6b0a061a6b0a061a6b06153a061a6b0a061a6b0312061532153a061a6b0312061532153a061a0413120a6b3a1b3615321534031a6b03120b1752153a0414031a68071203120a1b3a083a3b8b853b15321533120b375b0758073875321536352605275325032))).map Grid.toRows)
private def box30493_9_gram101_run0 : Option (Grid 12) := box30493_9_gram101_run0Rows.map Grid.ofRows
private theorem box30493_9_gram101_run0_eq : (box30493_9_gram97_right.bind (run row30493Orientation.signs 32 0xa0614031a6b0a061a6b0a061a6b06153a061a6b0a061a6b0312061532153a061a6b0312061532153a061a0413120a6b3a1b3615321534031a6b03120b1752153a0414031a68071203120a1b3a083a3b8b853b15321533120b375b0758073875321536352605275325032)) = box30493_9_gram101_run0 := by decide +kernel

private def box30493_9_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram101_run0.bind (run row30493Orientation.signs 21 0xa0614031a6b0a061a6b0a061a6b06153a061a6b0a061a6b0312061532153a061a6b0312061532153a061))).map Grid.toRows)
private def box30493_9_gram101_run32 : Option (Grid 12) := box30493_9_gram101_run32Rows.map Grid.ofRows
private theorem box30493_9_gram101_run32_eq : (box30493_9_gram101_run0.bind (run row30493Orientation.signs 21 0xa0614031a6b0a061a6b0a061a6b06153a061a6b0a061a6b0312061532153a061a6b0312061532153a061)) = box30493_9_gram101_run32 := by decide +kernel

private theorem box30493_9_gram101_run : box30493_9_gram97_right.bind (run row30493Orientation.signs 53 0xa0614031a6b0a061a6b0a061a6b06153a061a6b0a061a6b0312061532153a061a6b0312061532153a061a0413120a6b3a1b3615321534031a6b03120b1752153a0414031a68071203120a1b3a083a3b8b853b15321533120b375b0758073875321536352605275325032) = box30493_9_gram101_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0xa0614031a6b0a061a6b0a061a6b06153a061a6b0a061a6b0312061532153a061a6b0312061532153a061a0413120a6b3a1b3615321534031a6b03120b1752153a0414031a68071203120a1b3a083a3b8b853b15321533120b375b0758073875321536352605275325032 box30493_9_gram101_run0_eq (box30493_9_gram101_run32_eq)

private def box30493_9_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram101_run32 0 0 2 3 (97911921168780) false).map Grid.toRows)
private def box30493_9_gram101_left : Option (Grid 12) := box30493_9_gram101_leftRows.map Grid.ofRows
private theorem box30493_9_gram101_left_eq : splitChild? row30493Orientation.signs box30493_9_gram101_run32 0 0 2 3 (97911921168780) false = box30493_9_gram101_left := by decide +kernel

private def box30493_9_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram101_run32 0 0 2 3 (97911921168780) true).map Grid.toRows)
private def box30493_9_gram101_right : Option (Grid 12) := box30493_9_gram101_rightRows.map Grid.ofRows
private theorem box30493_9_gram101_right_eq : splitChild? row30493Orientation.signs box30493_9_gram101_run32 0 0 2 3 (97911921168780) true = box30493_9_gram101_right := by decide +kernel

private def box30493_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram101_left.bind (run row30493Orientation.signs 32 0x821081baa1b8a185b175b1a4a5b3b8a0b860b560816081207120a3b8b496b975b375b07597838073986395638753865382536153215363526052753270325032a061a6b0b8a06410))).map Grid.toRows)
private def box30493_9_gram102_run0 : Option (Grid 12) := box30493_9_gram102_run0Rows.map Grid.ofRows
private theorem box30493_9_gram102_run0_eq : (box30493_9_gram101_left.bind (run row30493Orientation.signs 32 0x821081baa1b8a185b175b1a4a5b3b8a0b860b560816081207120a3b8b496b975b375b07597838073986395638753865382536153215363526052753270325032a061a6b0b8a06410)) = box30493_9_gram102_run0 := by decide +kernel

private def box30493_9_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram102_run0.bind (run row30493Orientation.signs 4 0x821081baa1b8a185))).map Grid.toRows)
private def box30493_9_gram102_run32 : Option (Grid 12) := box30493_9_gram102_run32Rows.map Grid.ofRows
private theorem box30493_9_gram102_run32_eq : (box30493_9_gram102_run0.bind (run row30493Orientation.signs 4 0x821081baa1b8a185)) = box30493_9_gram102_run32 := by decide +kernel

private theorem box30493_9_gram102_run : box30493_9_gram101_left.bind (run row30493Orientation.signs 36 0x821081baa1b8a185b175b1a4a5b3b8a0b860b560816081207120a3b8b496b975b375b07597838073986395638753865382536153215363526052753270325032a061a6b0b8a06410) = box30493_9_gram102_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x821081baa1b8a185b175b1a4a5b3b8a0b860b560816081207120a3b8b496b975b375b07597838073986395638753865382536153215363526052753270325032a061a6b0b8a06410 box30493_9_gram102_run0_eq (box30493_9_gram102_run32_eq)

def box30493_9_gram102 : Tree 12 := .close 36 0x821081baa1b8a185b175b1a4a5b3b8a0b860b560816081207120a3b8b496b975b375b07597838073986395638753865382536153215363526052753270325032a061a6b0b8a06410
private theorem box30493_9_gram102_checked : box30493_9_gram102.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram101_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram102_run (by decide +kernel)

private def box30493_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram101_right.bind (run row30493Orientation.signs 25 0x81baa1b8b1a8a185b175a5b38153b8a0b860b560816071203120b375b07580738653215363526052753270325032a061a6b0))).map Grid.toRows)
private def box30493_9_gram103_run0 : Option (Grid 12) := box30493_9_gram103_run0Rows.map Grid.ofRows
private theorem box30493_9_gram103_run0_eq : (box30493_9_gram101_right.bind (run row30493Orientation.signs 25 0x81baa1b8b1a8a185b175a5b38153b8a0b860b560816071203120b375b07580738653215363526052753270325032a061a6b0)) = box30493_9_gram103_run0 := by decide +kernel

private theorem box30493_9_gram103_run : box30493_9_gram101_right.bind (run row30493Orientation.signs 25 0x81baa1b8b1a8a185b175a5b38153b8a0b860b560816071203120b375b07580738653215363526052753270325032a061a6b0) = box30493_9_gram103_run0 :=
  box30493_9_gram103_run0_eq

def box30493_9_gram103 : Tree 12 := .close 25 0x81baa1b8b1a8a185b175a5b38153b8a0b860b560816071203120b375b07580738653215363526052753270325032a061a6b0
private theorem box30493_9_gram103_checked : box30493_9_gram103.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram101_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram103_run (by decide +kernel)

def box30493_9_gram101 : Tree 12 := .split 53 0xa0614031a6b0a061a6b0a061a6b06153a061a6b0a061a6b0312061532153a061a6b0312061532153a061a0413120a6b3a1b3615321534031a6b03120b1752153a0414031a68071203120a1b3a083a3b8b853b15321533120b375b0758073875321536352605275325032 2 3 (97911921168780) box30493_9_gram102 box30493_9_gram103
private theorem box30493_9_gram101_checked : box30493_9_gram101.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram97_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram101_run box30493_9_gram101_left_eq box30493_9_gram101_right_eq box30493_9_gram102_checked box30493_9_gram103_checked

def box30493_9_gram97 : Tree 12 := .split 2 0x98327032 3 5 (-86624069012077) box30493_9_gram98 box30493_9_gram101
private theorem box30493_9_gram97_checked : box30493_9_gram97.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram89_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram97_run box30493_9_gram97_left_eq box30493_9_gram97_right_eq box30493_9_gram98_checked box30493_9_gram101_checked

def box30493_9_gram89 : Tree 12 := .split 0 0x0 2 3 (92938953548322) box30493_9_gram90 box30493_9_gram97
theorem box30493_9_gram89_checked : box30493_9_gram89.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram88_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram89_run box30493_9_gram89_left_eq box30493_9_gram89_right_eq box30493_9_gram90_checked box30493_9_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
