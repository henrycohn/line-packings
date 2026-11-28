module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_14_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram451_right.bind (run row21995Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box21995_14_gram483_run0 : Option (Grid 12) := box21995_14_gram483_run0Rows.map Grid.ofRows
private theorem box21995_14_gram483_run0_eq : (box21995_14_gram451_right.bind (run row21995Orientation.signs 2 0x73855310)) = box21995_14_gram483_run0 := by decide +kernel

private theorem box21995_14_gram483_run : box21995_14_gram451_right.bind (run row21995Orientation.signs 2 0x73855310) = box21995_14_gram483_run0 :=
  box21995_14_gram483_run0_eq

private def box21995_14_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram483_run0 0 0 1 11 (120686569490052) false).map Grid.toRows)
private def box21995_14_gram483_left : Option (Grid 12) := box21995_14_gram483_leftRows.map Grid.ofRows
private theorem box21995_14_gram483_left_eq : splitChild? row21995Orientation.signs box21995_14_gram483_run0 0 0 1 11 (120686569490052) false = box21995_14_gram483_left := by decide +kernel

private def box21995_14_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram483_run0 0 0 1 11 (120686569490052) true).map Grid.toRows)
private def box21995_14_gram483_right : Option (Grid 12) := box21995_14_gram483_rightRows.map Grid.ofRows
private theorem box21995_14_gram483_right_eq : splitChild? row21995Orientation.signs box21995_14_gram483_run0 0 0 1 11 (120686569490052) true = box21995_14_gram483_right := by decide +kernel

private theorem box21995_14_gram484_run : box21995_14_gram483_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram483_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram483_left

private def box21995_14_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram483_left 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box21995_14_gram484_left : Option (Grid 12) := box21995_14_gram484_leftRows.map Grid.ofRows
private theorem box21995_14_gram484_left_eq : splitChild? row21995Orientation.signs box21995_14_gram483_left 0 0 0 5 (203958529519055) false = box21995_14_gram484_left := by decide +kernel

private def box21995_14_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram483_left 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box21995_14_gram484_right : Option (Grid 12) := box21995_14_gram484_rightRows.map Grid.ofRows
private theorem box21995_14_gram484_right_eq : splitChild? row21995Orientation.signs box21995_14_gram483_left 0 0 0 5 (203958529519055) true = box21995_14_gram484_right := by decide +kernel

private def box21995_14_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram484_left.bind (run row21995Orientation.signs 7 0x908398b380b38053b35121505310))).map Grid.toRows)
private def box21995_14_gram485_run0 : Option (Grid 12) := box21995_14_gram485_run0Rows.map Grid.ofRows
private theorem box21995_14_gram485_run0_eq : (box21995_14_gram484_left.bind (run row21995Orientation.signs 7 0x908398b380b38053b35121505310)) = box21995_14_gram485_run0 := by decide +kernel

private theorem box21995_14_gram485_run : box21995_14_gram484_left.bind (run row21995Orientation.signs 7 0x908398b380b38053b35121505310) = box21995_14_gram485_run0 :=
  box21995_14_gram485_run0_eq

private def box21995_14_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram485_run0 0 0 1 11 (117983386924424) false).map Grid.toRows)
private def box21995_14_gram485_left : Option (Grid 12) := box21995_14_gram485_leftRows.map Grid.ofRows
private theorem box21995_14_gram485_left_eq : splitChild? row21995Orientation.signs box21995_14_gram485_run0 0 0 1 11 (117983386924424) false = box21995_14_gram485_left := by decide +kernel

private def box21995_14_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram485_run0 0 0 1 11 (117983386924424) true).map Grid.toRows)
private def box21995_14_gram485_right : Option (Grid 12) := box21995_14_gram485_rightRows.map Grid.ofRows
private theorem box21995_14_gram485_right_eq : splitChild? row21995Orientation.signs box21995_14_gram485_run0 0 0 1 11 (117983386924424) true = box21995_14_gram485_right := by decide +kernel

private def box21995_14_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram485_left.bind (run row21995Orientation.signs 14 0x40b1b690b46060b240b1b690b46060b2b69060b2b69080b3b251b051))).map Grid.toRows)
private def box21995_14_gram486_run0 : Option (Grid 12) := box21995_14_gram486_run0Rows.map Grid.ofRows
private theorem box21995_14_gram486_run0_eq : (box21995_14_gram485_left.bind (run row21995Orientation.signs 14 0x40b1b690b46060b240b1b690b46060b2b69060b2b69080b3b251b051)) = box21995_14_gram486_run0 := by decide +kernel

private theorem box21995_14_gram486_run : box21995_14_gram485_left.bind (run row21995Orientation.signs 14 0x40b1b690b46060b240b1b690b46060b2b69060b2b69080b3b251b051) = box21995_14_gram486_run0 :=
  box21995_14_gram486_run0_eq

private def box21995_14_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram486_run0 0 0 0 5 (201273083407329) false).map Grid.toRows)
private def box21995_14_gram486_left : Option (Grid 12) := box21995_14_gram486_leftRows.map Grid.ofRows
private theorem box21995_14_gram486_left_eq : splitChild? row21995Orientation.signs box21995_14_gram486_run0 0 0 0 5 (201273083407329) false = box21995_14_gram486_left := by decide +kernel

private def box21995_14_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram486_run0 0 0 0 5 (201273083407329) true).map Grid.toRows)
private def box21995_14_gram486_right : Option (Grid 12) := box21995_14_gram486_rightRows.map Grid.ofRows
private theorem box21995_14_gram486_right_eq : splitChild? row21995Orientation.signs box21995_14_gram486_run0 0 0 0 5 (201273083407329) true = box21995_14_gram486_right := by decide +kernel

private def box21995_14_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram486_left.bind (run row21995Orientation.signs 32 0xa7b1b7a1b751a1b071baa187a194a094a164a064b732a6b091b09460b72071203210a087738585b380b3908381538053a8b261b2a0b260b2705275327132703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram487_run0 : Option (Grid 12) := box21995_14_gram487_run0Rows.map Grid.ofRows
private theorem box21995_14_gram487_run0_eq : (box21995_14_gram486_left.bind (run row21995Orientation.signs 32 0xa7b1b7a1b751a1b071baa187a194a094a164a064b732a6b091b09460b72071203210a087738585b380b3908381538053a8b261b2a0b260b2705275327132703240b1b351b251b051b460325021505310)) = box21995_14_gram487_run0 := by decide +kernel

private def box21995_14_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram487_run0.bind (run row21995Orientation.signs 8 0xa7b1b7a1b751a1b071baa187a194a094))).map Grid.toRows)
private def box21995_14_gram487_run32 : Option (Grid 12) := box21995_14_gram487_run32Rows.map Grid.ofRows
private theorem box21995_14_gram487_run32_eq : (box21995_14_gram487_run0.bind (run row21995Orientation.signs 8 0xa7b1b7a1b751a1b071baa187a194a094)) = box21995_14_gram487_run32 := by decide +kernel

private theorem box21995_14_gram487_run : box21995_14_gram486_left.bind (run row21995Orientation.signs 40 0xa7b1b7a1b751a1b071baa187a194a094a164a064b732a6b091b09460b72071203210a087738585b380b3908381538053a8b261b2a0b260b2705275327132703240b1b351b251b051b460325021505310) = box21995_14_gram487_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xa7b1b7a1b751a1b071baa187a194a094a164a064b732a6b091b09460b72071203210a087738585b380b3908381538053a8b261b2a0b260b2705275327132703240b1b351b251b051b460325021505310 box21995_14_gram487_run0_eq (box21995_14_gram487_run32_eq)

def box21995_14_gram487 : Tree 12 := .close 40 0xa7b1b7a1b751a1b071baa187a194a094a164a064b732a6b091b09460b72071203210a087738585b380b3908381538053a8b261b2a0b260b2705275327132703240b1b351b251b051b460325021505310
private theorem box21995_14_gram487_checked : box21995_14_gram487.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram486_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram487_run (by decide +kernel)

private def box21995_14_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram486_right.bind (run row21995Orientation.signs 32 0x97a19741946074ba71ba97b8a187a194a16460b2b732713240b1a6b091b061b0b690b490b4609460b7207120b3103210a087738585b3908381538053a8b260b270527532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram488_run0 : Option (Grid 12) := box21995_14_gram488_run0Rows.map Grid.ofRows
private theorem box21995_14_gram488_run0_eq : (box21995_14_gram486_right.bind (run row21995Orientation.signs 32 0x97a19741946074ba71ba97b8a187a194a16460b2b732713240b1a6b091b061b0b690b490b4609460b7207120b3103210a087738585b3908381538053a8b260b270527532703240b1b351b251b051b460325021505310)) = box21995_14_gram488_run0 := by decide +kernel

private def box21995_14_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram488_run0.bind (run row21995Orientation.signs 11 0x97a19741946074ba71ba97b8a187a194a16460b2b732))).map Grid.toRows)
private def box21995_14_gram488_run32 : Option (Grid 12) := box21995_14_gram488_run32Rows.map Grid.ofRows
private theorem box21995_14_gram488_run32_eq : (box21995_14_gram488_run0.bind (run row21995Orientation.signs 11 0x97a19741946074ba71ba97b8a187a194a16460b2b732)) = box21995_14_gram488_run32 := by decide +kernel

private theorem box21995_14_gram488_run : box21995_14_gram486_right.bind (run row21995Orientation.signs 43 0x97a19741946074ba71ba97b8a187a194a16460b2b732713240b1a6b091b061b0b690b490b4609460b7207120b3103210a087738585b3908381538053a8b260b270527532703240b1b351b251b051b460325021505310) = box21995_14_gram488_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0x97a19741946074ba71ba97b8a187a194a16460b2b732713240b1a6b091b061b0b690b490b4609460b7207120b3103210a087738585b3908381538053a8b260b270527532703240b1b351b251b051b460325021505310 box21995_14_gram488_run0_eq (box21995_14_gram488_run32_eq)

def box21995_14_gram488 : Tree 12 := .close 43 0x97a19741946074ba71ba97b8a187a194a16460b2b732713240b1a6b091b061b0b690b490b4609460b7207120b3103210a087738585b3908381538053a8b260b270527532703240b1b351b251b051b460325021505310
private theorem box21995_14_gram488_checked : box21995_14_gram488.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram486_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram488_run (by decide +kernel)

def box21995_14_gram486 : Tree 12 := .split 14 0x40b1b690b46060b240b1b690b46060b2b69060b2b69080b3b251b051 0 5 (201273083407329) box21995_14_gram487 box21995_14_gram488
private theorem box21995_14_gram486_checked : box21995_14_gram486.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram485_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram486_run box21995_14_gram486_left_eq box21995_14_gram486_right_eq box21995_14_gram487_checked box21995_14_gram488_checked

private def box21995_14_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram485_right.bind (run row21995Orientation.signs 9 0x60b240b1b460b69080b360b2b690b251b051))).map Grid.toRows)
private def box21995_14_gram489_run0 : Option (Grid 12) := box21995_14_gram489_run0Rows.map Grid.ofRows
private theorem box21995_14_gram489_run0_eq : (box21995_14_gram485_right.bind (run row21995Orientation.signs 9 0x60b240b1b460b69080b360b2b690b251b051)) = box21995_14_gram489_run0 := by decide +kernel

private theorem box21995_14_gram489_run : box21995_14_gram485_right.bind (run row21995Orientation.signs 9 0x60b240b1b460b69080b360b2b690b251b051) = box21995_14_gram489_run0 :=
  box21995_14_gram489_run0_eq

private def box21995_14_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram489_run0 0 0 0 5 (201273083407329) false).map Grid.toRows)
private def box21995_14_gram489_left : Option (Grid 12) := box21995_14_gram489_leftRows.map Grid.ofRows
private theorem box21995_14_gram489_left_eq : splitChild? row21995Orientation.signs box21995_14_gram489_run0 0 0 0 5 (201273083407329) false = box21995_14_gram489_left := by decide +kernel

private def box21995_14_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram489_run0 0 0 0 5 (201273083407329) true).map Grid.toRows)
private def box21995_14_gram489_right : Option (Grid 12) := box21995_14_gram489_rightRows.map Grid.ofRows
private theorem box21995_14_gram489_right_eq : splitChild? row21995Orientation.signs box21995_14_gram489_run0 0 0 0 5 (201273083407329) true = box21995_14_gram489_right := by decide +kernel

private def box21995_14_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram489_left.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a197a194a16460b2b73240919781a6b091b061b0b690b4909460b7207120b310321097b8a087738598b385b390838053a8b260b27052b7327532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram490_run0 : Option (Grid 12) := box21995_14_gram490_run0Rows.map Grid.ofRows
private theorem box21995_14_gram490_run0_eq : (box21995_14_gram489_left.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a197a194a16460b2b73240919781a6b091b061b0b690b4909460b7207120b310321097b8a087738598b385b390838053a8b260b27052b7327532703240b1b351b251b051b460325021505310)) = box21995_14_gram490_run0 := by decide +kernel

private def box21995_14_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram490_run0.bind (run row21995Orientation.signs 12 0xa9719741946074ba71ba97b8a197a194a16460b2b7324091))).map Grid.toRows)
private def box21995_14_gram490_run32 : Option (Grid 12) := box21995_14_gram490_run32Rows.map Grid.ofRows
private theorem box21995_14_gram490_run32_eq : (box21995_14_gram490_run0.bind (run row21995Orientation.signs 12 0xa9719741946074ba71ba97b8a197a194a16460b2b7324091)) = box21995_14_gram490_run32 := by decide +kernel

private theorem box21995_14_gram490_run : box21995_14_gram489_left.bind (run row21995Orientation.signs 44 0xa9719741946074ba71ba97b8a197a194a16460b2b73240919781a6b091b061b0b690b4909460b7207120b310321097b8a087738598b385b390838053a8b260b27052b7327532703240b1b351b251b051b460325021505310) = box21995_14_gram490_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xa9719741946074ba71ba97b8a197a194a16460b2b73240919781a6b091b061b0b690b4909460b7207120b310321097b8a087738598b385b390838053a8b260b27052b7327532703240b1b351b251b051b460325021505310 box21995_14_gram490_run0_eq (box21995_14_gram490_run32_eq)

def box21995_14_gram490 : Tree 12 := .close 44 0xa9719741946074ba71ba97b8a197a194a16460b2b73240919781a6b091b061b0b690b4909460b7207120b310321097b8a087738598b385b390838053a8b260b27052b7327532703240b1b351b251b051b460325021505310
private theorem box21995_14_gram490_checked : box21995_14_gram490.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram489_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram490_run (by decide +kernel)

private def box21995_14_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram489_right.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a187a194a164b732713240b1a6b091b061b0b690b490b4609460b7207120b3103210a087738585b390838053a8b2a0b260b27532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram491_run0 : Option (Grid 12) := box21995_14_gram491_run0Rows.map Grid.ofRows
private theorem box21995_14_gram491_run0_eq : (box21995_14_gram489_right.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a187a194a164b732713240b1a6b091b061b0b690b490b4609460b7207120b3103210a087738585b390838053a8b2a0b260b27532703240b1b351b251b051b460325021505310)) = box21995_14_gram491_run0 := by decide +kernel

private def box21995_14_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram491_run0.bind (run row21995Orientation.signs 9 0xa9719741946074ba71ba97b8a187a194a164))).map Grid.toRows)
private def box21995_14_gram491_run32 : Option (Grid 12) := box21995_14_gram491_run32Rows.map Grid.ofRows
private theorem box21995_14_gram491_run32_eq : (box21995_14_gram491_run0.bind (run row21995Orientation.signs 9 0xa9719741946074ba71ba97b8a187a194a164)) = box21995_14_gram491_run32 := by decide +kernel

private theorem box21995_14_gram491_run : box21995_14_gram489_right.bind (run row21995Orientation.signs 41 0xa9719741946074ba71ba97b8a187a194a164b732713240b1a6b091b061b0b690b490b4609460b7207120b3103210a087738585b390838053a8b2a0b260b27532703240b1b351b251b051b460325021505310) = box21995_14_gram491_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xa9719741946074ba71ba97b8a187a194a164b732713240b1a6b091b061b0b690b490b4609460b7207120b3103210a087738585b390838053a8b2a0b260b27532703240b1b351b251b051b460325021505310 box21995_14_gram491_run0_eq (box21995_14_gram491_run32_eq)

def box21995_14_gram491 : Tree 12 := .close 41 0xa9719741946074ba71ba97b8a187a194a164b732713240b1a6b091b061b0b690b490b4609460b7207120b3103210a087738585b390838053a8b2a0b260b27532703240b1b351b251b051b460325021505310
private theorem box21995_14_gram491_checked : box21995_14_gram491.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram489_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram491_run (by decide +kernel)

def box21995_14_gram489 : Tree 12 := .split 9 0x60b240b1b460b69080b360b2b690b251b051 0 5 (201273083407329) box21995_14_gram490 box21995_14_gram491
private theorem box21995_14_gram489_checked : box21995_14_gram489.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram485_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram489_run box21995_14_gram489_left_eq box21995_14_gram489_right_eq box21995_14_gram490_checked box21995_14_gram491_checked

def box21995_14_gram485 : Tree 12 := .split 7 0x908398b380b38053b35121505310 1 11 (117983386924424) box21995_14_gram486 box21995_14_gram489
private theorem box21995_14_gram485_checked : box21995_14_gram485.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram484_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram485_run box21995_14_gram485_left_eq box21995_14_gram485_right_eq box21995_14_gram486_checked box21995_14_gram489_checked

private def box21995_14_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram484_right.bind (run row21995Orientation.signs 16 0xb69060b2b6909083712098b380b3b25380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram492_run0 : Option (Grid 12) := box21995_14_gram492_run0Rows.map Grid.ofRows
private theorem box21995_14_gram492_run0_eq : (box21995_14_gram484_right.bind (run row21995Orientation.signs 16 0xb69060b2b6909083712098b380b3b25380537032b351b251b051325021505310)) = box21995_14_gram492_run0 := by decide +kernel

private theorem box21995_14_gram492_run : box21995_14_gram484_right.bind (run row21995Orientation.signs 16 0xb69060b2b6909083712098b380b3b25380537032b351b251b051325021505310) = box21995_14_gram492_run0 :=
  box21995_14_gram492_run0_eq

private def box21995_14_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram492_run0 0 0 1 11 (117983386924424) false).map Grid.toRows)
private def box21995_14_gram492_left : Option (Grid 12) := box21995_14_gram492_leftRows.map Grid.ofRows
private theorem box21995_14_gram492_left_eq : splitChild? row21995Orientation.signs box21995_14_gram492_run0 0 0 1 11 (117983386924424) false = box21995_14_gram492_left := by decide +kernel

private def box21995_14_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram492_run0 0 0 1 11 (117983386924424) true).map Grid.toRows)
private def box21995_14_gram492_right : Option (Grid 12) := box21995_14_gram492_rightRows.map Grid.ofRows
private theorem box21995_14_gram492_right_eq : splitChild? row21995Orientation.signs box21995_14_gram492_run0 0 0 1 11 (117983386924424) true = box21995_14_gram492_right := by decide +kernel

private def box21995_14_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram492_left.bind (run row21995Orientation.signs 32 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b170919781a271a3b071baa3b8a1b8a194a094a893a27340b1a9b0a3b0a2b0a190b4609460a3b8a09460b240b1a091b4a0b4609460a1b440b1b4a0b690b46060b240b1b781b690b4608153a0b260b240b191b0b690b460b720a0b9738585b3b253a8b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_14_gram493_run0 : Option (Grid 12) := box21995_14_gram493_run0Rows.map Grid.ofRows
private theorem box21995_14_gram493_run0_eq : (box21995_14_gram492_left.bind (run row21995Orientation.signs 32 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b170919781a271a3b071baa3b8a1b8a194a094a893a27340b1a9b0a3b0a2b0a190b4609460a3b8a09460b240b1a091b4a0b4609460a1b440b1b4a0b690b46060b240b1b781b690b4608153a0b260b240b191b0b690b460b720a0b9738585b3b253a8b260b240b1b351b251b051b460)) = box21995_14_gram493_run0 := by decide +kernel

private def box21995_14_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram493_run0.bind (run row21995Orientation.signs 32 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b170919781a271a3b071baa3b8a1b8a194a094a893a27340b1a9b0a3b0a2b0a190b4609460a3b8a09460b240b1a091))).map Grid.toRows)
private def box21995_14_gram493_run32 : Option (Grid 12) := box21995_14_gram493_run32Rows.map Grid.ofRows
private theorem box21995_14_gram493_run32_eq : (box21995_14_gram493_run0.bind (run row21995Orientation.signs 32 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b170919781a271a3b071baa3b8a1b8a194a094a893a27340b1a9b0a3b0a2b0a190b4609460a3b8a09460b240b1a091)) = box21995_14_gram493_run32 := by decide +kernel

private def box21995_14_gram493_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram493_run32.bind (run row21995Orientation.signs 1 0x20a7))).map Grid.toRows)
private def box21995_14_gram493_run64 : Option (Grid 12) := box21995_14_gram493_run64Rows.map Grid.ofRows
private theorem box21995_14_gram493_run64_eq : (box21995_14_gram493_run32.bind (run row21995Orientation.signs 1 0x20a7)) = box21995_14_gram493_run64 := by decide +kernel

private theorem box21995_14_gram493_run : box21995_14_gram492_left.bind (run row21995Orientation.signs 65 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b170919781a271a3b071baa3b8a1b8a194a094a893a27340b1a9b0a3b0a2b0a190b4609460a3b8a09460b240b1a091b4a0b4609460a1b440b1b4a0b690b46060b240b1b781b690b4608153a0b260b240b191b0b690b460b720a0b9738585b3b253a8b260b240b1b351b251b051b460) = box21995_14_gram493_run64 :=
  run_from_eq row21995Orientation.signs 32 33 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b170919781a271a3b071baa3b8a1b8a194a094a893a27340b1a9b0a3b0a2b0a190b4609460a3b8a09460b240b1a091b4a0b4609460a1b440b1b4a0b690b46060b240b1b781b690b4608153a0b260b240b191b0b690b460b720a0b9738585b3b253a8b260b240b1b351b251b051b460 box21995_14_gram493_run0_eq (run_from_eq row21995Orientation.signs 32 1 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b170919781a271a3b071baa3b8a1b8a194a094a893a27340b1a9b0a3b0a2b0a190b4609460a3b8a09460b240b1a091 box21995_14_gram493_run32_eq (box21995_14_gram493_run64_eq))

def box21995_14_gram493 : Tree 12 := .close 65 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b170919781a271a3b071baa3b8a1b8a194a094a893a27340b1a9b0a3b0a2b0a190b4609460a3b8a09460b240b1a091b4a0b4609460a1b440b1b4a0b690b46060b240b1b781b690b4608153a0b260b240b191b0b690b460b720a0b9738585b3b253a8b260b240b1b351b251b051b460
private theorem box21995_14_gram493_checked : box21995_14_gram493.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram492_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram493_run (by decide +kernel)

private def box21995_14_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram492_right.bind (run row21995Orientation.signs 32 0xa087a87570a2a072a5327532a5b1a2b1a0b1a27171baa8b970a9a3b8a194a2b1a9b0a8b0a1b09460a094a0b140b1a091b4609460a16460b240b161b0b690a690b460b75360b2a091b690b720a1b9a0b997b8738598b385b380b3b253a0b260b240b1b781b351b251b05191b0b460))).map Grid.toRows)
private def box21995_14_gram494_run0 : Option (Grid 12) := box21995_14_gram494_run0Rows.map Grid.ofRows
private theorem box21995_14_gram494_run0_eq : (box21995_14_gram492_right.bind (run row21995Orientation.signs 32 0xa087a87570a2a072a5327532a5b1a2b1a0b1a27171baa8b970a9a3b8a194a2b1a9b0a8b0a1b09460a094a0b140b1a091b4609460a16460b240b161b0b690a690b460b75360b2a091b690b720a1b9a0b997b8738598b385b380b3b253a0b260b240b1b781b351b251b05191b0b460)) = box21995_14_gram494_run0 := by decide +kernel

private def box21995_14_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram494_run0.bind (run row21995Orientation.signs 23 0xa087a87570a2a072a5327532a5b1a2b1a0b1a27171baa8b970a9a3b8a194a2b1a9b0a8b0a1b09460a094a0b140b1))).map Grid.toRows)
private def box21995_14_gram494_run32 : Option (Grid 12) := box21995_14_gram494_run32Rows.map Grid.ofRows
private theorem box21995_14_gram494_run32_eq : (box21995_14_gram494_run0.bind (run row21995Orientation.signs 23 0xa087a87570a2a072a5327532a5b1a2b1a0b1a27171baa8b970a9a3b8a194a2b1a9b0a8b0a1b09460a094a0b140b1)) = box21995_14_gram494_run32 := by decide +kernel

private theorem box21995_14_gram494_run : box21995_14_gram492_right.bind (run row21995Orientation.signs 55 0xa087a87570a2a072a5327532a5b1a2b1a0b1a27171baa8b970a9a3b8a194a2b1a9b0a8b0a1b09460a094a0b140b1a091b4609460a16460b240b161b0b690a690b460b75360b2a091b690b720a1b9a0b997b8738598b385b380b3b253a0b260b240b1b781b351b251b05191b0b460) = box21995_14_gram494_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0xa087a87570a2a072a5327532a5b1a2b1a0b1a27171baa8b970a9a3b8a194a2b1a9b0a8b0a1b09460a094a0b140b1a091b4609460a16460b240b161b0b690a690b460b75360b2a091b690b720a1b9a0b997b8738598b385b380b3b253a0b260b240b1b781b351b251b05191b0b460 box21995_14_gram494_run0_eq (box21995_14_gram494_run32_eq)

def box21995_14_gram494 : Tree 12 := .close 55 0xa087a87570a2a072a5327532a5b1a2b1a0b1a27171baa8b970a9a3b8a194a2b1a9b0a8b0a1b09460a094a0b140b1a091b4609460a16460b240b161b0b690a690b460b75360b2a091b690b720a1b9a0b997b8738598b385b380b3b253a0b260b240b1b781b351b251b05191b0b460
private theorem box21995_14_gram494_checked : box21995_14_gram494.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram492_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram494_run (by decide +kernel)

def box21995_14_gram492 : Tree 12 := .split 16 0xb69060b2b6909083712098b380b3b25380537032b351b251b051325021505310 1 11 (117983386924424) box21995_14_gram493 box21995_14_gram494
private theorem box21995_14_gram492_checked : box21995_14_gram492.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram484_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram492_run box21995_14_gram492_left_eq box21995_14_gram492_right_eq box21995_14_gram493_checked box21995_14_gram494_checked

def box21995_14_gram484 : Tree 12 := .split 0 0x0 0 5 (203958529519055) box21995_14_gram485 box21995_14_gram492
private theorem box21995_14_gram484_checked : box21995_14_gram484.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram483_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram484_run box21995_14_gram484_left_eq box21995_14_gram484_right_eq box21995_14_gram485_checked box21995_14_gram492_checked

private def box21995_14_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram483_right.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_14_gram495_run0 : Option (Grid 12) := box21995_14_gram495_run0Rows.map Grid.ofRows
private theorem box21995_14_gram495_run0_eq : (box21995_14_gram483_right.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_14_gram495_run0 := by decide +kernel

private theorem box21995_14_gram495_run : box21995_14_gram483_right.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_14_gram495_run0 :=
  box21995_14_gram495_run0_eq

private def box21995_14_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram495_run0 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box21995_14_gram495_left : Option (Grid 12) := box21995_14_gram495_leftRows.map Grid.ofRows
private theorem box21995_14_gram495_left_eq : splitChild? row21995Orientation.signs box21995_14_gram495_run0 0 0 0 5 (203958529519055) false = box21995_14_gram495_left := by decide +kernel

private def box21995_14_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram495_run0 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box21995_14_gram495_right : Option (Grid 12) := box21995_14_gram495_rightRows.map Grid.ofRows
private theorem box21995_14_gram495_right_eq : splitChild? row21995Orientation.signs box21995_14_gram495_run0 0 0 0 5 (203958529519055) true = box21995_14_gram495_right := by decide +kernel

private def box21995_14_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram495_left.bind (run row21995Orientation.signs 16 0x84b6b460b72086b960b2b69060b27032b69090838053b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram496_run0 : Option (Grid 12) := box21995_14_gram496_run0Rows.map Grid.ofRows
private theorem box21995_14_gram496_run0_eq : (box21995_14_gram495_left.bind (run row21995Orientation.signs 16 0x84b6b460b72086b960b2b69060b27032b69090838053b251b051325021505310)) = box21995_14_gram496_run0 := by decide +kernel

private theorem box21995_14_gram496_run : box21995_14_gram495_left.bind (run row21995Orientation.signs 16 0x84b6b460b72086b960b2b69060b27032b69090838053b251b051325021505310) = box21995_14_gram496_run0 :=
  box21995_14_gram496_run0_eq

private def box21995_14_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram496_run0 0 0 1 11 (123389752055680) false).map Grid.toRows)
private def box21995_14_gram496_left : Option (Grid 12) := box21995_14_gram496_leftRows.map Grid.ofRows
private theorem box21995_14_gram496_left_eq : splitChild? row21995Orientation.signs box21995_14_gram496_run0 0 0 1 11 (123389752055680) false = box21995_14_gram496_left := by decide +kernel

private def box21995_14_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram496_run0 0 0 1 11 (123389752055680) true).map Grid.toRows)
private def box21995_14_gram496_right : Option (Grid 12) := box21995_14_gram496_rightRows.map Grid.ofRows
private theorem box21995_14_gram496_right_eq : splitChild? row21995Orientation.signs box21995_14_gram496_run0 0 0 1 11 (123389752055680) true = box21995_14_gram496_right := by decide +kernel

private def box21995_14_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram496_left.bind (run row21995Orientation.signs 4 0x60b240b1b690b051))).map Grid.toRows)
private def box21995_14_gram497_run0 : Option (Grid 12) := box21995_14_gram497_run0Rows.map Grid.ofRows
private theorem box21995_14_gram497_run0_eq : (box21995_14_gram496_left.bind (run row21995Orientation.signs 4 0x60b240b1b690b051)) = box21995_14_gram497_run0 := by decide +kernel

private theorem box21995_14_gram497_run : box21995_14_gram496_left.bind (run row21995Orientation.signs 4 0x60b240b1b690b051) = box21995_14_gram497_run0 :=
  box21995_14_gram497_run0_eq

private def box21995_14_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram497_run0 0 0 0 5 (201273083407329) false).map Grid.toRows)
private def box21995_14_gram497_left : Option (Grid 12) := box21995_14_gram497_leftRows.map Grid.ofRows
private theorem box21995_14_gram497_left_eq : splitChild? row21995Orientation.signs box21995_14_gram497_run0 0 0 0 5 (201273083407329) false = box21995_14_gram497_left := by decide +kernel

private def box21995_14_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram497_run0 0 0 0 5 (201273083407329) true).map Grid.toRows)
private def box21995_14_gram497_right : Option (Grid 12) := box21995_14_gram497_rightRows.map Grid.ofRows
private theorem box21995_14_gram497_right_eq : splitChild? row21995Orientation.signs box21995_14_gram497_run0 0 0 0 5 (201273083407329) true = box21995_14_gram497_right := by decide +kernel

private def box21995_14_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram497_left.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a194a16461b260b2b732409191b0b690a690b4909460b7207120a087738585b390838053a8b2a0b260b240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram498_run0 : Option (Grid 12) := box21995_14_gram498_run0Rows.map Grid.ofRows
private theorem box21995_14_gram498_run0_eq : (box21995_14_gram497_left.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a194a16461b260b2b732409191b0b690a690b4909460b7207120a087738585b390838053a8b2a0b260b240b1b351b251b051b460325021505310)) = box21995_14_gram498_run0 := by decide +kernel

private def box21995_14_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram498_run0.bind (run row21995Orientation.signs 3 0xa97197419460))).map Grid.toRows)
private def box21995_14_gram498_run32 : Option (Grid 12) := box21995_14_gram498_run32Rows.map Grid.ofRows
private theorem box21995_14_gram498_run32_eq : (box21995_14_gram498_run0.bind (run row21995Orientation.signs 3 0xa97197419460)) = box21995_14_gram498_run32 := by decide +kernel

private theorem box21995_14_gram498_run : box21995_14_gram497_left.bind (run row21995Orientation.signs 35 0xa9719741946074ba71ba97b8a194a16461b260b2b732409191b0b690a690b4909460b7207120a087738585b390838053a8b2a0b260b240b1b351b251b051b460325021505310) = box21995_14_gram498_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xa9719741946074ba71ba97b8a194a16461b260b2b732409191b0b690a690b4909460b7207120a087738585b390838053a8b2a0b260b240b1b351b251b051b460325021505310 box21995_14_gram498_run0_eq (box21995_14_gram498_run32_eq)

def box21995_14_gram498 : Tree 12 := .close 35 0xa9719741946074ba71ba97b8a194a16461b260b2b732409191b0b690a690b4909460b7207120a087738585b390838053a8b2a0b260b240b1b351b251b051b460325021505310
private theorem box21995_14_gram498_checked : box21995_14_gram498.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram497_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram498_run (by decide +kernel)

private def box21995_14_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram497_right.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a194a16461b260b2b7324091a6b091b0b690b4909460b72071203210a087738585b390838053a8b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram499_run0 : Option (Grid 12) := box21995_14_gram499_run0Rows.map Grid.ofRows
private theorem box21995_14_gram499_run0_eq : (box21995_14_gram497_right.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a194a16461b260b2b7324091a6b091b0b690b4909460b72071203210a087738585b390838053a8b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram499_run0 := by decide +kernel

private def box21995_14_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram499_run0.bind (run row21995Orientation.signs 5 0xa9719741946074ba71ba))).map Grid.toRows)
private def box21995_14_gram499_run32 : Option (Grid 12) := box21995_14_gram499_run32Rows.map Grid.ofRows
private theorem box21995_14_gram499_run32_eq : (box21995_14_gram499_run0.bind (run row21995Orientation.signs 5 0xa9719741946074ba71ba)) = box21995_14_gram499_run32 := by decide +kernel

private theorem box21995_14_gram499_run : box21995_14_gram497_right.bind (run row21995Orientation.signs 37 0xa9719741946074ba71ba97b8a194a16461b260b2b7324091a6b091b0b690b4909460b72071203210a087738585b390838053a8b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram499_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0xa9719741946074ba71ba97b8a194a16461b260b2b7324091a6b091b0b690b4909460b72071203210a087738585b390838053a8b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram499_run0_eq (box21995_14_gram499_run32_eq)

def box21995_14_gram499 : Tree 12 := .close 37 0xa9719741946074ba71ba97b8a194a16461b260b2b7324091a6b091b0b690b4909460b72071203210a087738585b390838053a8b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram499_checked : box21995_14_gram499.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram497_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram499_run (by decide +kernel)

def box21995_14_gram497 : Tree 12 := .split 4 0x60b240b1b690b051 0 5 (201273083407329) box21995_14_gram498 box21995_14_gram499
private theorem box21995_14_gram497_checked : box21995_14_gram497.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram496_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram497_run box21995_14_gram497_left_eq box21995_14_gram497_right_eq box21995_14_gram498_checked box21995_14_gram499_checked

private def box21995_14_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram496_right.bind (run row21995Orientation.signs 32 0x40b1b690b46040b1b46060b240b1b690b46060b240b1b690b46060b240b1b690b460a3b9a1b9738585b3b25360b291b0b690b310a0b997b860b240b1b251b051))).map Grid.toRows)
private def box21995_14_gram500_run0 : Option (Grid 12) := box21995_14_gram500_run0Rows.map Grid.ofRows
private theorem box21995_14_gram500_run0_eq : (box21995_14_gram496_right.bind (run row21995Orientation.signs 32 0x40b1b690b46040b1b46060b240b1b690b46060b240b1b690b46060b240b1b690b460a3b9a1b9738585b3b25360b291b0b690b310a0b997b860b240b1b251b051)) = box21995_14_gram500_run0 := by decide +kernel

private theorem box21995_14_gram500_run : box21995_14_gram496_right.bind (run row21995Orientation.signs 32 0x40b1b690b46040b1b46060b240b1b690b46060b240b1b690b46060b240b1b690b460a3b9a1b9738585b3b25360b291b0b690b310a0b997b860b240b1b251b051) = box21995_14_gram500_run0 :=
  box21995_14_gram500_run0_eq

private def box21995_14_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram500_run0 0 0 0 5 (201273083407329) false).map Grid.toRows)
private def box21995_14_gram500_left : Option (Grid 12) := box21995_14_gram500_leftRows.map Grid.ofRows
private theorem box21995_14_gram500_left_eq : splitChild? row21995Orientation.signs box21995_14_gram500_run0 0 0 0 5 (201273083407329) false = box21995_14_gram500_left := by decide +kernel

private def box21995_14_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram500_run0 0 0 0 5 (201273083407329) true).map Grid.toRows)
private def box21995_14_gram500_right : Option (Grid 12) := box21995_14_gram500_rightRows.map Grid.ofRows
private theorem box21995_14_gram500_right_eq : splitChild? row21995Orientation.signs box21995_14_gram500_run0 0 0 0 5 (201273083407329) true = box21995_14_gram500_right := by decide +kernel

private def box21995_14_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram500_left.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b091b0b690b490b46094607120321084ba74ba738598b385b3a2b382b39083825381538053a8b2a0b260b2b7327532713240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram501_run0 : Option (Grid 12) := box21995_14_gram501_run0Rows.map Grid.ofRows
private theorem box21995_14_gram501_run0_eq : (box21995_14_gram500_left.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b091b0b690b490b46094607120321084ba74ba738598b385b3a2b382b39083825381538053a8b2a0b260b2b7327532713240b1b351b251b051b460325021505310)) = box21995_14_gram501_run0 := by decide +kernel

private def box21995_14_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram501_run0.bind (run row21995Orientation.signs 15 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b0))).map Grid.toRows)
private def box21995_14_gram501_run32 : Option (Grid 12) := box21995_14_gram501_run32Rows.map Grid.ofRows
private theorem box21995_14_gram501_run32_eq : (box21995_14_gram501_run0.bind (run row21995Orientation.signs 15 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b0)) = box21995_14_gram501_run32 := by decide +kernel

private theorem box21995_14_gram501_run : box21995_14_gram500_left.bind (run row21995Orientation.signs 47 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b091b0b690b490b46094607120321084ba74ba738598b385b3a2b382b39083825381538053a8b2a0b260b2b7327532713240b1b351b251b051b460325021505310) = box21995_14_gram501_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b091b0b690b490b46094607120321084ba74ba738598b385b3a2b382b39083825381538053a8b2a0b260b2b7327532713240b1b351b251b051b460325021505310 box21995_14_gram501_run0_eq (box21995_14_gram501_run32_eq)

def box21995_14_gram501 : Tree 12 := .close 47 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b091b0b690b490b46094607120321084ba74ba738598b385b3a2b382b39083825381538053a8b2a0b260b2b7327532713240b1b351b251b051b460325021505310
private theorem box21995_14_gram501_checked : box21995_14_gram501.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram500_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram501_run (by decide +kernel)

private def box21995_14_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram500_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b091b0b690b490b46094607120b310321084ba74baa097738598b385b3a2b382b39083825381538053a8b260b27052b7327532713240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram502_run0 : Option (Grid 12) := box21995_14_gram502_run0Rows.map Grid.ofRows
private theorem box21995_14_gram502_run0_eq : (box21995_14_gram500_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b091b0b690b490b46094607120b310321084ba74baa097738598b385b3a2b382b39083825381538053a8b260b27052b7327532713240b1b351b251b051b460325021505310)) = box21995_14_gram502_run0 := by decide +kernel

private def box21995_14_gram502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram502_run0.bind (run row21995Orientation.signs 17 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b091b0b690))).map Grid.toRows)
private def box21995_14_gram502_run32 : Option (Grid 12) := box21995_14_gram502_run32Rows.map Grid.ofRows
private theorem box21995_14_gram502_run32_eq : (box21995_14_gram502_run0.bind (run row21995Orientation.signs 17 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b091b0b690)) = box21995_14_gram502_run32 := by decide +kernel

private theorem box21995_14_gram502_run : box21995_14_gram500_right.bind (run row21995Orientation.signs 49 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b091b0b690b490b46094607120b310321084ba74baa097738598b385b3a2b382b39083825381538053a8b260b27052b7327532713240b1b351b251b051b460325021505310) = box21995_14_gram502_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b091b0b690b490b46094607120b310321084ba74baa097738598b385b3a2b382b39083825381538053a8b260b27052b7327532713240b1b351b251b051b460325021505310 box21995_14_gram502_run0_eq (box21995_14_gram502_run32_eq)

def box21995_14_gram502 : Tree 12 := .close 49 0xb1a7a187b7a471a4a194a164815361b2a842b73242b1849174919781a6b091b0b690b490b46094607120b310321084ba74baa097738598b385b3a2b382b39083825381538053a8b260b27052b7327532713240b1b351b251b051b460325021505310
private theorem box21995_14_gram502_checked : box21995_14_gram502.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram500_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram502_run (by decide +kernel)

def box21995_14_gram500 : Tree 12 := .split 32 0x40b1b690b46040b1b46060b240b1b690b46060b240b1b690b46060b240b1b690b460a3b9a1b9738585b3b25360b291b0b690b310a0b997b860b240b1b251b051 0 5 (201273083407329) box21995_14_gram501 box21995_14_gram502
private theorem box21995_14_gram500_checked : box21995_14_gram500.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram496_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram500_run box21995_14_gram500_left_eq box21995_14_gram500_right_eq box21995_14_gram501_checked box21995_14_gram502_checked

def box21995_14_gram496 : Tree 12 := .split 16 0x84b6b460b72086b960b2b69060b27032b69090838053b251b051325021505310 1 11 (123389752055680) box21995_14_gram497 box21995_14_gram500
private theorem box21995_14_gram496_checked : box21995_14_gram496.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram495_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram496_run box21995_14_gram496_left_eq box21995_14_gram496_right_eq box21995_14_gram497_checked box21995_14_gram500_checked

private def box21995_14_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram495_right.bind (run row21995Orientation.signs 32 0xa370a310731071ba70a9a3b873b8a09797a5a8757532a5b1a0b1b7a197a1b7819781b751732171bab7a8a587a187a1947532a871b7517321946071baa8b9a18771a4a194a89374914091a9b0a3b0a1909460b72074ba70a9a09460b27132a09140919781b690b46094607385a16460b2753271324091b690a6909460a09140919460a16460b2409161b0b690a6909460a1b960b2a0914091b78191b0b69094609510a1b9a0b9738590838153a0b260b2753291b0b69071203210a3b997b8738598b385b380b39083b25380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram503_run0 : Option (Grid 12) := box21995_14_gram503_run0Rows.map Grid.ofRows
private theorem box21995_14_gram503_run0_eq : (box21995_14_gram495_right.bind (run row21995Orientation.signs 32 0xa370a310731071ba70a9a3b873b8a09797a5a8757532a5b1a0b1b7a197a1b7819781b751732171bab7a8a587a187a1947532a871b7517321946071baa8b9a18771a4a194a89374914091a9b0a3b0a1909460b72074ba70a9a09460b27132a09140919781b690b46094607385a16460b2753271324091b690a6909460a09140919460a16460b2409161b0b690a6909460a1b960b2a0914091b78191b0b69094609510a1b9a0b9738590838153a0b260b2753291b0b69071203210a3b997b8738598b385b380b39083b25380537032b351b251b051325021505310)) = box21995_14_gram503_run0 := by decide +kernel

private def box21995_14_gram503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram503_run0.bind (run row21995Orientation.signs 32 0xa370a310731071ba70a9a3b873b8a09797a5a8757532a5b1a0b1b7a197a1b7819781b751732171bab7a8a587a187a1947532a871b7517321946071baa8b9a18771a4a194a89374914091a9b0a3b0a1909460b72074ba70a9a09460b27132a09140919781b690b46094607385a16460b2753271324091b690a6909460a09140919460a16460b2409161b0b690a6909460a1b960b2a0914091b781))).map Grid.toRows)
private def box21995_14_gram503_run32 : Option (Grid 12) := box21995_14_gram503_run32Rows.map Grid.ofRows
private theorem box21995_14_gram503_run32_eq : (box21995_14_gram503_run0.bind (run row21995Orientation.signs 32 0xa370a310731071ba70a9a3b873b8a09797a5a8757532a5b1a0b1b7a197a1b7819781b751732171bab7a8a587a187a1947532a871b7517321946071baa8b9a18771a4a194a89374914091a9b0a3b0a1909460b72074ba70a9a09460b27132a09140919781b690b46094607385a16460b2753271324091b690a6909460a09140919460a16460b2409161b0b690a6909460a1b960b2a0914091b781)) = box21995_14_gram503_run32 := by decide +kernel

private def box21995_14_gram503_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram503_run32.bind (run row21995Orientation.signs 32 0xa370a310731071ba70a9a3b873b8a09797a5a8757532a5b1a0b1b7a197a1b7819781b751732171bab7a8a587a187a1947532a871b7517321946071baa8b9a18771a4a194a89374914091a9b0a3b0a1909460b72074ba70a9a094))).map Grid.toRows)
private def box21995_14_gram503_run64 : Option (Grid 12) := box21995_14_gram503_run64Rows.map Grid.ofRows
private theorem box21995_14_gram503_run64_eq : (box21995_14_gram503_run32.bind (run row21995Orientation.signs 32 0xa370a310731071ba70a9a3b873b8a09797a5a8757532a5b1a0b1b7a197a1b7819781b751732171bab7a8a587a187a1947532a871b7517321946071baa8b9a18771a4a194a89374914091a9b0a3b0a1909460b72074ba70a9a094)) = box21995_14_gram503_run64 := by decide +kernel

private def box21995_14_gram503_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram503_run64.bind (run row21995Orientation.signs 13 0xa370a310731071ba70a9a3b873b8a09797a5a8757532a5b1a0b1))).map Grid.toRows)
private def box21995_14_gram503_run96 : Option (Grid 12) := box21995_14_gram503_run96Rows.map Grid.ofRows
private theorem box21995_14_gram503_run96_eq : (box21995_14_gram503_run64.bind (run row21995Orientation.signs 13 0xa370a310731071ba70a9a3b873b8a09797a5a8757532a5b1a0b1)) = box21995_14_gram503_run96 := by decide +kernel

private theorem box21995_14_gram503_run : box21995_14_gram495_right.bind (run row21995Orientation.signs 109 0xa370a310731071ba70a9a3b873b8a09797a5a8757532a5b1a0b1b7a197a1b7819781b751732171bab7a8a587a187a1947532a871b7517321946071baa8b9a18771a4a194a89374914091a9b0a3b0a1909460b72074ba70a9a09460b27132a09140919781b690b46094607385a16460b2753271324091b690a6909460a09140919460a16460b2409161b0b690a6909460a1b960b2a0914091b78191b0b69094609510a1b9a0b9738590838153a0b260b2753291b0b69071203210a3b997b8738598b385b380b39083b25380537032b351b251b051325021505310) = box21995_14_gram503_run96 :=
  run_from_eq row21995Orientation.signs 32 77 0xa370a310731071ba70a9a3b873b8a09797a5a8757532a5b1a0b1b7a197a1b7819781b751732171bab7a8a587a187a1947532a871b7517321946071baa8b9a18771a4a194a89374914091a9b0a3b0a1909460b72074ba70a9a09460b27132a09140919781b690b46094607385a16460b2753271324091b690a6909460a09140919460a16460b2409161b0b690a6909460a1b960b2a0914091b78191b0b69094609510a1b9a0b9738590838153a0b260b2753291b0b69071203210a3b997b8738598b385b380b39083b25380537032b351b251b051325021505310 box21995_14_gram503_run0_eq (run_from_eq row21995Orientation.signs 32 45 0xa370a310731071ba70a9a3b873b8a09797a5a8757532a5b1a0b1b7a197a1b7819781b751732171bab7a8a587a187a1947532a871b7517321946071baa8b9a18771a4a194a89374914091a9b0a3b0a1909460b72074ba70a9a09460b27132a09140919781b690b46094607385a16460b2753271324091b690a6909460a09140919460a16460b2409161b0b690a6909460a1b960b2a0914091b781 box21995_14_gram503_run32_eq (run_from_eq row21995Orientation.signs 32 13 0xa370a310731071ba70a9a3b873b8a09797a5a8757532a5b1a0b1b7a197a1b7819781b751732171bab7a8a587a187a1947532a871b7517321946071baa8b9a18771a4a194a89374914091a9b0a3b0a1909460b72074ba70a9a094 box21995_14_gram503_run64_eq (box21995_14_gram503_run96_eq)))

def box21995_14_gram503 : Tree 12 := .close 109 0xa370a310731071ba70a9a3b873b8a09797a5a8757532a5b1a0b1b7a197a1b7819781b751732171bab7a8a587a187a1947532a871b7517321946071baa8b9a18771a4a194a89374914091a9b0a3b0a1909460b72074ba70a9a09460b27132a09140919781b690b46094607385a16460b2753271324091b690a6909460a09140919460a16460b2409161b0b690a6909460a1b960b2a0914091b78191b0b69094609510a1b9a0b9738590838153a0b260b2753291b0b69071203210a3b997b8738598b385b380b39083b25380537032b351b251b051325021505310
private theorem box21995_14_gram503_checked : box21995_14_gram503.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram495_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram503_run (by decide +kernel)

def box21995_14_gram495 : Tree 12 := .split 2 0x98b3b351 0 5 (203958529519055) box21995_14_gram496 box21995_14_gram503
private theorem box21995_14_gram495_checked : box21995_14_gram495.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram483_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram495_run box21995_14_gram495_left_eq box21995_14_gram495_right_eq box21995_14_gram496_checked box21995_14_gram503_checked

def box21995_14_gram483 : Tree 12 := .split 2 0x73855310 1 11 (120686569490052) box21995_14_gram484 box21995_14_gram495
theorem box21995_14_gram483_checked : box21995_14_gram483.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram451_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram483_run box21995_14_gram483_left_eq box21995_14_gram483_right_eq box21995_14_gram484_checked box21995_14_gram495_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
