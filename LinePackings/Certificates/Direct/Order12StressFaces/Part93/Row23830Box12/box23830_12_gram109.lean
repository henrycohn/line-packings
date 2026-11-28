module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.Bounds

/-! # Gram checks for row 23830 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram83_right.bind (run row23830Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box23830_12_gram109_run0 : Option (Grid 12) := box23830_12_gram109_run0Rows.map Grid.ofRows
private theorem box23830_12_gram109_run0_eq : (box23830_12_gram83_right.bind (run row23830Orientation.signs 1 0xa1b4)) = box23830_12_gram109_run0 := by decide +kernel

private theorem box23830_12_gram109_run : box23830_12_gram83_right.bind (run row23830Orientation.signs 1 0xa1b4) = box23830_12_gram109_run0 :=
  box23830_12_gram109_run0_eq

private def box23830_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram109_run0 0 0 0 5 (187108982191953) false).map Grid.toRows)
private def box23830_12_gram109_left : Option (Grid 12) := box23830_12_gram109_leftRows.map Grid.ofRows
private theorem box23830_12_gram109_left_eq : splitChild? row23830Orientation.signs box23830_12_gram109_run0 0 0 0 5 (187108982191953) false = box23830_12_gram109_left := by decide +kernel

private def box23830_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram109_run0 0 0 0 5 (187108982191953) true).map Grid.toRows)
private def box23830_12_gram109_right : Option (Grid 12) := box23830_12_gram109_rightRows.map Grid.ofRows
private theorem box23830_12_gram109_right_eq : splitChild? row23830Orientation.signs box23830_12_gram109_run0 0 0 0 5 (187108982191953) true = box23830_12_gram109_right := by decide +kernel

private def box23830_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram109_left.bind (run row23830Orientation.signs 5 0x73857032805132505310))).map Grid.toRows)
private def box23830_12_gram110_run0 : Option (Grid 12) := box23830_12_gram110_run0Rows.map Grid.ofRows
private theorem box23830_12_gram110_run0_eq : (box23830_12_gram109_left.bind (run row23830Orientation.signs 5 0x73857032805132505310)) = box23830_12_gram110_run0 := by decide +kernel

private theorem box23830_12_gram110_run : box23830_12_gram109_left.bind (run row23830Orientation.signs 5 0x73857032805132505310) = box23830_12_gram110_run0 :=
  box23830_12_gram110_run0_eq

private def box23830_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram110_run0 0 0 1 11 (146393043230449) false).map Grid.toRows)
private def box23830_12_gram110_left : Option (Grid 12) := box23830_12_gram110_leftRows.map Grid.ofRows
private theorem box23830_12_gram110_left_eq : splitChild? row23830Orientation.signs box23830_12_gram110_run0 0 0 1 11 (146393043230449) false = box23830_12_gram110_left := by decide +kernel

private def box23830_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram110_run0 0 0 1 11 (146393043230449) true).map Grid.toRows)
private def box23830_12_gram110_right : Option (Grid 12) := box23830_12_gram110_rightRows.map Grid.ofRows
private theorem box23830_12_gram110_right_eq : splitChild? row23830Orientation.signs box23830_12_gram110_run0 0 0 1 11 (146393043230449) true = box23830_12_gram110_right := by decide +kernel

private def box23830_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram110_left.bind (run row23830Orientation.signs 13 0xb091a04194b091b0b690a394a19443514251405154b190b1b051))).map Grid.toRows)
private def box23830_12_gram111_run0 : Option (Grid 12) := box23830_12_gram111_run0Rows.map Grid.ofRows
private theorem box23830_12_gram111_run0_eq : (box23830_12_gram110_left.bind (run row23830Orientation.signs 13 0xb091a04194b091b0b690a394a19443514251405154b190b1b051)) = box23830_12_gram111_run0 := by decide +kernel

private theorem box23830_12_gram111_run : box23830_12_gram110_left.bind (run row23830Orientation.signs 13 0xb091a04194b091b0b690a394a19443514251405154b190b1b051) = box23830_12_gram111_run0 :=
  box23830_12_gram111_run0_eq

private def box23830_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram111_run0 0 0 0 5 (176368198323610) false).map Grid.toRows)
private def box23830_12_gram111_left : Option (Grid 12) := box23830_12_gram111_leftRows.map Grid.ofRows
private theorem box23830_12_gram111_left_eq : splitChild? row23830Orientation.signs box23830_12_gram111_run0 0 0 0 5 (176368198323610) false = box23830_12_gram111_left := by decide +kernel

private def box23830_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram111_run0 0 0 0 5 (176368198323610) true).map Grid.toRows)
private def box23830_12_gram111_right : Option (Grid 12) := box23830_12_gram111_rightRows.map Grid.ofRows
private theorem box23830_12_gram111_right_eq : splitChild? row23830Orientation.signs box23830_12_gram111_run0 0 0 0 5 (176368198323610) true = box23830_12_gram111_right := by decide +kernel

private def box23830_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram111_left.bind (run row23830Orientation.signs 32 0x428774a676a4769184919781425164b061b0b69064906190843082308130213074207120321081b991b598b380937153705360b290b1b3514351b251b05140514250215095405310))).map Grid.toRows)
private def box23830_12_gram112_run0 : Option (Grid 12) := box23830_12_gram112_run0Rows.map Grid.ofRows
private theorem box23830_12_gram112_run0_eq : (box23830_12_gram111_left.bind (run row23830Orientation.signs 32 0x428774a676a4769184919781425164b061b0b69064906190843082308130213074207120321081b991b598b380937153705360b290b1b3514351b251b05140514250215095405310)) = box23830_12_gram112_run0 := by decide +kernel

private def box23830_12_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram112_run0.bind (run row23830Orientation.signs 4 0x428774a676a47691))).map Grid.toRows)
private def box23830_12_gram112_run32 : Option (Grid 12) := box23830_12_gram112_run32Rows.map Grid.ofRows
private theorem box23830_12_gram112_run32_eq : (box23830_12_gram112_run0.bind (run row23830Orientation.signs 4 0x428774a676a47691)) = box23830_12_gram112_run32 := by decide +kernel

private theorem box23830_12_gram112_run : box23830_12_gram111_left.bind (run row23830Orientation.signs 36 0x428774a676a4769184919781425164b061b0b69064906190843082308130213074207120321081b991b598b380937153705360b290b1b3514351b251b05140514250215095405310) = box23830_12_gram112_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0x428774a676a4769184919781425164b061b0b69064906190843082308130213074207120321081b991b598b380937153705360b290b1b3514351b251b05140514250215095405310 box23830_12_gram112_run0_eq (box23830_12_gram112_run32_eq)

def box23830_12_gram112 : Tree 12 := .close 36 0x428774a676a4769184919781425164b061b0b69064906190843082308130213074207120321081b991b598b380937153705360b290b1b3514351b251b05140514250215095405310
private theorem box23830_12_gram112_checked : box23830_12_gram112.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram111_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram112_run (by decide +kernel)

private def box23830_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram111_right.bind (run row23830Orientation.signs 32 0xa064a07264b0a2b064a0b690ba4060a4a094a07264b0b690a960a24360b2a372a0727032a091a96194b042b061b0b69043906190321091b57385b253a24360b2a372b3514351b251b051405142503250215095405310))).map Grid.toRows)
private def box23830_12_gram113_run0 : Option (Grid 12) := box23830_12_gram113_run0Rows.map Grid.ofRows
private theorem box23830_12_gram113_run0_eq : (box23830_12_gram111_right.bind (run row23830Orientation.signs 32 0xa064a07264b0a2b064a0b690ba4060a4a094a07264b0b690a960a24360b2a372a0727032a091a96194b042b061b0b69043906190321091b57385b253a24360b2a372b3514351b251b051405142503250215095405310)) = box23830_12_gram113_run0 := by decide +kernel

private def box23830_12_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram113_run0.bind (run row23830Orientation.signs 11 0xa064a07264b0a2b064a0b690ba4060a4a094a07264b0))).map Grid.toRows)
private def box23830_12_gram113_run32 : Option (Grid 12) := box23830_12_gram113_run32Rows.map Grid.ofRows
private theorem box23830_12_gram113_run32_eq : (box23830_12_gram113_run0.bind (run row23830Orientation.signs 11 0xa064a07264b0a2b064a0b690ba4060a4a094a07264b0)) = box23830_12_gram113_run32 := by decide +kernel

private theorem box23830_12_gram113_run : box23830_12_gram111_right.bind (run row23830Orientation.signs 43 0xa064a07264b0a2b064a0b690ba4060a4a094a07264b0b690a960a24360b2a372a0727032a091a96194b042b061b0b69043906190321091b57385b253a24360b2a372b3514351b251b051405142503250215095405310) = box23830_12_gram113_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0xa064a07264b0a2b064a0b690ba4060a4a094a07264b0b690a960a24360b2a372a0727032a091a96194b042b061b0b69043906190321091b57385b253a24360b2a372b3514351b251b051405142503250215095405310 box23830_12_gram113_run0_eq (box23830_12_gram113_run32_eq)

def box23830_12_gram113 : Tree 12 := .close 43 0xa064a07264b0a2b064a0b690ba4060a4a094a07264b0b690a960a24360b2a372a0727032a091a96194b042b061b0b69043906190321091b57385b253a24360b2a372b3514351b251b051405142503250215095405310
private theorem box23830_12_gram113_checked : box23830_12_gram113.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram111_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram113_run (by decide +kernel)

def box23830_12_gram111 : Tree 12 := .split 13 0xb091a04194b091b0b690a394a19443514251405154b190b1b051 0 5 (176368198323610) box23830_12_gram112 box23830_12_gram113
private theorem box23830_12_gram111_checked : box23830_12_gram111.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram110_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram111_run box23830_12_gram111_left_eq box23830_12_gram111_right_eq box23830_12_gram112_checked box23830_12_gram113_checked

private def box23830_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram110_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_12_gram114_run0 : Option (Grid 12) := box23830_12_gram114_run0Rows.map Grid.ofRows
private theorem box23830_12_gram114_run0_eq : (box23830_12_gram110_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_12_gram114_run0 := by decide +kernel

private theorem box23830_12_gram114_run : box23830_12_gram110_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_12_gram114_run0 :=
  box23830_12_gram114_run0_eq

def box23830_12_gram114 : Tree 12 := .close 1 0x98b1
private theorem box23830_12_gram114_checked : box23830_12_gram114.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram110_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram114_run (by decide +kernel)

def box23830_12_gram110 : Tree 12 := .split 5 0x73857032805132505310 1 11 (146393043230449) box23830_12_gram111 box23830_12_gram114
private theorem box23830_12_gram110_checked : box23830_12_gram110.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram109_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram110_run box23830_12_gram110_left_eq box23830_12_gram110_right_eq box23830_12_gram111_checked box23830_12_gram114_checked

private theorem box23830_12_gram115_run : box23830_12_gram109_right.bind (run row23830Orientation.signs 0 0x0) = box23830_12_gram109_right :=
  run_from_zero row23830Orientation.signs 0 box23830_12_gram109_right

private def box23830_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram109_right 0 0 1 11 (146393043230449) false).map Grid.toRows)
private def box23830_12_gram115_left : Option (Grid 12) := box23830_12_gram115_leftRows.map Grid.ofRows
private theorem box23830_12_gram115_left_eq : splitChild? row23830Orientation.signs box23830_12_gram109_right 0 0 1 11 (146393043230449) false = box23830_12_gram115_left := by decide +kernel

private def box23830_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram109_right 0 0 1 11 (146393043230449) true).map Grid.toRows)
private def box23830_12_gram115_right : Option (Grid 12) := box23830_12_gram115_rightRows.map Grid.ofRows
private theorem box23830_12_gram115_right_eq : splitChild? row23830Orientation.signs box23830_12_gram109_right 0 0 1 11 (146393043230449) true = box23830_12_gram115_right := by decide +kernel

private def box23830_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram115_left.bind (run row23830Orientation.signs 3 0xa394435154b1))).map Grid.toRows)
private def box23830_12_gram116_run0 : Option (Grid 12) := box23830_12_gram116_run0Rows.map Grid.ofRows
private theorem box23830_12_gram116_run0_eq : (box23830_12_gram115_left.bind (run row23830Orientation.signs 3 0xa394435154b1)) = box23830_12_gram116_run0 := by decide +kernel

private theorem box23830_12_gram116_run : box23830_12_gram115_left.bind (run row23830Orientation.signs 3 0xa394435154b1) = box23830_12_gram116_run0 :=
  box23830_12_gram116_run0_eq

private def box23830_12_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram116_run0 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box23830_12_gram116_left : Option (Grid 12) := box23830_12_gram116_leftRows.map Grid.ofRows
private theorem box23830_12_gram116_left_eq : splitChild? row23830Orientation.signs box23830_12_gram116_run0 0 0 0 5 (197849766060296) false = box23830_12_gram116_left := by decide +kernel

private def box23830_12_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram116_run0 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box23830_12_gram116_right : Option (Grid 12) := box23830_12_gram116_rightRows.map Grid.ofRows
private theorem box23830_12_gram116_right_eq : splitChild? row23830Orientation.signs box23830_12_gram116_run0 0 0 0 5 (197849766060296) true = box23830_12_gram116_right := by decide +kernel

private def box23830_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram116_left.bind (run row23830Orientation.signs 21 0xb253a243a372ba94a243a372703294b0425032107385908342538053b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_12_gram117_run0 : Option (Grid 12) := box23830_12_gram117_run0Rows.map Grid.ofRows
private theorem box23830_12_gram117_run0_eq : (box23830_12_gram116_left.bind (run row23830Orientation.signs 21 0xb253a243a372ba94a243a372703294b0425032107385908342538053b3514351b0514051325021505310)) = box23830_12_gram117_run0 := by decide +kernel

private theorem box23830_12_gram117_run : box23830_12_gram116_left.bind (run row23830Orientation.signs 21 0xb253a243a372ba94a243a372703294b0425032107385908342538053b3514351b0514051325021505310) = box23830_12_gram117_run0 :=
  box23830_12_gram117_run0_eq

private def box23830_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram117_run0 0 0 1 11 (140947366787449) false).map Grid.toRows)
private def box23830_12_gram117_left : Option (Grid 12) := box23830_12_gram117_leftRows.map Grid.ofRows
private theorem box23830_12_gram117_left_eq : splitChild? row23830Orientation.signs box23830_12_gram117_run0 0 0 1 11 (140947366787449) false = box23830_12_gram117_left := by decide +kernel

private def box23830_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram117_run0 0 0 1 11 (140947366787449) true).map Grid.toRows)
private def box23830_12_gram117_right : Option (Grid 12) := box23830_12_gram117_rightRows.map Grid.ofRows
private theorem box23830_12_gram117_right_eq : splitChild? row23830Orientation.signs box23830_12_gram117_run0 0 0 1 11 (140947366787449) true = box23830_12_gram117_right := by decide +kernel

private def box23830_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram117_left.bind (run row23830Orientation.signs 20 0x94a664b0b690a94060b2a072a2b1405194b0b690ba40a194b25360b2a07254b190b1b351b051b690))).map Grid.toRows)
private def box23830_12_gram118_run0 : Option (Grid 12) := box23830_12_gram118_run0Rows.map Grid.ofRows
private theorem box23830_12_gram118_run0_eq : (box23830_12_gram117_left.bind (run row23830Orientation.signs 20 0x94a664b0b690a94060b2a072a2b1405194b0b690ba40a194b25360b2a07254b190b1b351b051b690)) = box23830_12_gram118_run0 := by decide +kernel

private theorem box23830_12_gram118_run : box23830_12_gram117_left.bind (run row23830Orientation.signs 20 0x94a664b0b690a94060b2a072a2b1405194b0b690ba40a194b25360b2a07254b190b1b351b051b690) = box23830_12_gram118_run0 :=
  box23830_12_gram118_run0_eq

def box23830_12_gram118 : Tree 12 := .close 20 0x94a664b0b690a94060b2a072a2b1405194b0b690ba40a194b25360b2a07254b190b1b351b051b690
private theorem box23830_12_gram118_checked : box23830_12_gram118.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram117_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram118_run (by decide +kernel)

private def box23830_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram117_right.bind (run row23830Orientation.signs 31 0x60a460b2a072a2b164b0b690ba40b25360b2a072a2b1a091a961405161b0b6906190ba40b398a1b4a194b25360b2a07298b154b190b1b351b05191b0b690))).map Grid.toRows)
private def box23830_12_gram119_run0 : Option (Grid 12) := box23830_12_gram119_run0Rows.map Grid.ofRows
private theorem box23830_12_gram119_run0_eq : (box23830_12_gram117_right.bind (run row23830Orientation.signs 31 0x60a460b2a072a2b164b0b690ba40b25360b2a072a2b1a091a961405161b0b6906190ba40b398a1b4a194b25360b2a07298b154b190b1b351b05191b0b690)) = box23830_12_gram119_run0 := by decide +kernel

private theorem box23830_12_gram119_run : box23830_12_gram117_right.bind (run row23830Orientation.signs 31 0x60a460b2a072a2b164b0b690ba40b25360b2a072a2b1a091a961405161b0b6906190ba40b398a1b4a194b25360b2a07298b154b190b1b351b05191b0b690) = box23830_12_gram119_run0 :=
  box23830_12_gram119_run0_eq

def box23830_12_gram119 : Tree 12 := .close 31 0x60a460b2a072a2b164b0b690ba40b25360b2a072a2b1a091a961405161b0b6906190ba40b398a1b4a194b25360b2a07298b154b190b1b351b05191b0b690
private theorem box23830_12_gram119_checked : box23830_12_gram119.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram117_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram119_run (by decide +kernel)

def box23830_12_gram117 : Tree 12 := .split 21 0xb253a243a372ba94a243a372703294b0425032107385908342538053b3514351b0514051325021505310 1 11 (140947366787449) box23830_12_gram118 box23830_12_gram119
private theorem box23830_12_gram117_checked : box23830_12_gram117.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram116_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram117_run box23830_12_gram117_left_eq box23830_12_gram117_right_eq box23830_12_gram118_checked box23830_12_gram119_checked

private def box23830_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram116_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a072649094a6a2966490a94094a6a07264b0b690a940a24360b2a372a072703294b0b69042a692839083a24360b2a37264b0b690321080b942a698b39083b253825342532153a24360b2a37264b0b6906490321080b9b39898b39083b25342532153a24360b2a372b690321080b9b398738598b39083b2534253215380539043b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_12_gram120_run0 : Option (Grid 12) := box23830_12_gram120_run0Rows.map Grid.ofRows
private theorem box23830_12_gram120_run0_eq : (box23830_12_gram116_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a072649094a6a2966490a94094a6a07264b0b690a940a24360b2a372a072703294b0b69042a692839083a24360b2a37264b0b690321080b942a698b39083b253825342532153a24360b2a37264b0b6906490321080b9b39898b39083b25342532153a24360b2a372b690321080b9b398738598b39083b2534253215380539043b3514351b0514051325021505310)) = box23830_12_gram120_run0 := by decide +kernel

private def box23830_12_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram120_run0.bind (run row23830Orientation.signs 32 0x60a4a094a964a072649094a6a2966490a94094a6a07264b0b690a940a24360b2a372a072703294b0b69042a692839083a24360b2a37264b0b690321080b942a698b39083b253825342532153a24360b2a37264b0))).map Grid.toRows)
private def box23830_12_gram120_run32 : Option (Grid 12) := box23830_12_gram120_run32Rows.map Grid.ofRows
private theorem box23830_12_gram120_run32_eq : (box23830_12_gram120_run0.bind (run row23830Orientation.signs 32 0x60a4a094a964a072649094a6a2966490a94094a6a07264b0b690a940a24360b2a372a072703294b0b69042a692839083a24360b2a37264b0b690321080b942a698b39083b253825342532153a24360b2a37264b0)) = box23830_12_gram120_run32 := by decide +kernel

private def box23830_12_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram120_run32.bind (run row23830Orientation.signs 10 0x60a4a094a964a072649094a6a2966490a94094a6))).map Grid.toRows)
private def box23830_12_gram120_run64 : Option (Grid 12) := box23830_12_gram120_run64Rows.map Grid.ofRows
private theorem box23830_12_gram120_run64_eq : (box23830_12_gram120_run32.bind (run row23830Orientation.signs 10 0x60a4a094a964a072649094a6a2966490a94094a6)) = box23830_12_gram120_run64 := by decide +kernel

private theorem box23830_12_gram120_run : box23830_12_gram116_right.bind (run row23830Orientation.signs 74 0x60a4a094a964a072649094a6a2966490a94094a6a07264b0b690a940a24360b2a372a072703294b0b69042a692839083a24360b2a37264b0b690321080b942a698b39083b253825342532153a24360b2a37264b0b6906490321080b9b39898b39083b25342532153a24360b2a372b690321080b9b398738598b39083b2534253215380539043b3514351b0514051325021505310) = box23830_12_gram120_run64 :=
  run_from_eq row23830Orientation.signs 32 42 0x60a4a094a964a072649094a6a2966490a94094a6a07264b0b690a940a24360b2a372a072703294b0b69042a692839083a24360b2a37264b0b690321080b942a698b39083b253825342532153a24360b2a37264b0b6906490321080b9b39898b39083b25342532153a24360b2a372b690321080b9b398738598b39083b2534253215380539043b3514351b0514051325021505310 box23830_12_gram120_run0_eq (run_from_eq row23830Orientation.signs 32 10 0x60a4a094a964a072649094a6a2966490a94094a6a07264b0b690a940a24360b2a372a072703294b0b69042a692839083a24360b2a37264b0b690321080b942a698b39083b253825342532153a24360b2a37264b0 box23830_12_gram120_run32_eq (box23830_12_gram120_run64_eq))

def box23830_12_gram120 : Tree 12 := .close 74 0x60a4a094a964a072649094a6a2966490a94094a6a07264b0b690a940a24360b2a372a072703294b0b69042a692839083a24360b2a37264b0b690321080b942a698b39083b253825342532153a24360b2a37264b0b6906490321080b9b39898b39083b25342532153a24360b2a372b690321080b9b398738598b39083b2534253215380539043b3514351b0514051325021505310
private theorem box23830_12_gram120_checked : box23830_12_gram120.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram116_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram120_run (by decide +kernel)

def box23830_12_gram116 : Tree 12 := .split 3 0xa394435154b1 0 5 (197849766060296) box23830_12_gram117 box23830_12_gram120
private theorem box23830_12_gram116_checked : box23830_12_gram116.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram115_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram116_run box23830_12_gram116_left_eq box23830_12_gram116_right_eq box23830_12_gram117_checked box23830_12_gram120_checked

private def box23830_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram115_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_12_gram121_run0 : Option (Grid 12) := box23830_12_gram121_run0Rows.map Grid.ofRows
private theorem box23830_12_gram121_run0_eq : (box23830_12_gram115_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_12_gram121_run0 := by decide +kernel

private theorem box23830_12_gram121_run : box23830_12_gram115_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_12_gram121_run0 :=
  box23830_12_gram121_run0_eq

def box23830_12_gram121 : Tree 12 := .close 1 0x98b1
private theorem box23830_12_gram121_checked : box23830_12_gram121.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram115_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram121_run (by decide +kernel)

def box23830_12_gram115 : Tree 12 := .split 0 0x0 1 11 (146393043230449) box23830_12_gram116 box23830_12_gram121
private theorem box23830_12_gram115_checked : box23830_12_gram115.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram109_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram115_run box23830_12_gram115_left_eq box23830_12_gram115_right_eq box23830_12_gram116_checked box23830_12_gram121_checked

def box23830_12_gram109 : Tree 12 := .split 1 0xa1b4 0 5 (187108982191953) box23830_12_gram110 box23830_12_gram115
theorem box23830_12_gram109_checked : box23830_12_gram109.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram83_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram109_run box23830_12_gram109_left_eq box23830_12_gram109_right_eq box23830_12_gram110_checked box23830_12_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
