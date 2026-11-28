module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram536_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_28_gram537_run0 : Option (Grid 12) := box30328_28_gram537_run0Rows.map Grid.ofRows
private theorem box30328_28_gram537_run0_eq : (box30328_28_gram536_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_28_gram537_run0 := by decide +kernel

private theorem box30328_28_gram537_run : box30328_28_gram536_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_28_gram537_run0 :=
  box30328_28_gram537_run0_eq

private def box30328_28_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram537_run0 0 0 0 5 (175326014752101) false).map Grid.toRows)
private def box30328_28_gram537_left : Option (Grid 12) := box30328_28_gram537_leftRows.map Grid.ofRows
private theorem box30328_28_gram537_left_eq : splitChild? row30328Orientation.signs box30328_28_gram537_run0 0 0 0 5 (175326014752101) false = box30328_28_gram537_left := by decide +kernel

private def box30328_28_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram537_run0 0 0 0 5 (175326014752101) true).map Grid.toRows)
private def box30328_28_gram537_right : Option (Grid 12) := box30328_28_gram537_rightRows.map Grid.ofRows
private theorem box30328_28_gram537_right_eq : splitChild? row30328Orientation.signs box30328_28_gram537_run0 0 0 0 5 (175326014752101) true = box30328_28_gram537_right := by decide +kernel

private def box30328_28_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram537_left.bind (run row30328Orientation.signs 32 0xb05272b571a5b0a56372a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a120b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_28_gram538_run0 : Option (Grid 12) := box30328_28_gram538_run0Rows.map Grid.ofRows
private theorem box30328_28_gram538_run0_eq : (box30328_28_gram537_left.bind (run row30328Orientation.signs 32 0xb05272b571a5b0a56372a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a120b210a0b5b0a5b0522150)) = box30328_28_gram538_run0 := by decide +kernel

private def box30328_28_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram538_run0.bind (run row30328Orientation.signs 1 0xb052))).map Grid.toRows)
private def box30328_28_gram538_run32 : Option (Grid 12) := box30328_28_gram538_run32Rows.map Grid.ofRows
private theorem box30328_28_gram538_run32_eq : (box30328_28_gram538_run0.bind (run row30328Orientation.signs 1 0xb052)) = box30328_28_gram538_run32 := by decide +kernel

private theorem box30328_28_gram538_run : box30328_28_gram537_left.bind (run row30328Orientation.signs 33 0xb05272b571a5b0a56372a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a120b210a0b5b0a5b0522150) = box30328_28_gram538_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xb05272b571a5b0a56372a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a120b210a0b5b0a5b0522150 box30328_28_gram538_run0_eq (box30328_28_gram538_run32_eq)

private def box30328_28_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram538_run32 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram538_left : Option (Grid 12) := box30328_28_gram538_leftRows.map Grid.ofRows
private theorem box30328_28_gram538_left_eq : splitChild? row30328Orientation.signs box30328_28_gram538_run32 0 0 0 7 (85142843986937) false = box30328_28_gram538_left := by decide +kernel

private def box30328_28_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram538_run32 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram538_right : Option (Grid 12) := box30328_28_gram538_rightRows.map Grid.ofRows
private theorem box30328_28_gram538_right_eq : splitChild? row30328Orientation.signs box30328_28_gram538_run32 0 0 0 7 (85142843986937) true = box30328_28_gram538_right := by decide +kernel

private def box30328_28_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram538_left.bind (run row30328Orientation.signs 32 0x85635382853265326370763063b882b66073865382536572607265325310321063b886738273875372a0b3703170b3105310321063b8b1a5a1758673b071a05187b0a1b071b0b37063703170b3103172a0726072b052b271b07171b072a03270317071207210))).map Grid.toRows)
private def box30328_28_gram539_run0 : Option (Grid 12) := box30328_28_gram539_run0Rows.map Grid.ofRows
private theorem box30328_28_gram539_run0_eq : (box30328_28_gram538_left.bind (run row30328Orientation.signs 32 0x85635382853265326370763063b882b66073865382536572607265325310321063b886738273875372a0b3703170b3105310321063b8b1a5a1758673b071a05187b0a1b071b0b37063703170b3103172a0726072b052b271b07171b072a03270317071207210)) = box30328_28_gram539_run0 := by decide +kernel

private def box30328_28_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram539_run0.bind (run row30328Orientation.signs 19 0x85635382853265326370763063b882b66073865382536572607265325310321063b886738273))).map Grid.toRows)
private def box30328_28_gram539_run32 : Option (Grid 12) := box30328_28_gram539_run32Rows.map Grid.ofRows
private theorem box30328_28_gram539_run32_eq : (box30328_28_gram539_run0.bind (run row30328Orientation.signs 19 0x85635382853265326370763063b882b66073865382536572607265325310321063b886738273)) = box30328_28_gram539_run32 := by decide +kernel

private theorem box30328_28_gram539_run : box30328_28_gram538_left.bind (run row30328Orientation.signs 51 0x85635382853265326370763063b882b66073865382536572607265325310321063b886738273875372a0b3703170b3105310321063b8b1a5a1758673b071a05187b0a1b071b0b37063703170b3103172a0726072b052b271b07171b072a03270317071207210) = box30328_28_gram539_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x85635382853265326370763063b882b66073865382536572607265325310321063b886738273875372a0b3703170b3105310321063b8b1a5a1758673b071a05187b0a1b071b0b37063703170b3103172a0726072b052b271b07171b072a03270317071207210 box30328_28_gram539_run0_eq (box30328_28_gram539_run32_eq)

def box30328_28_gram539 : Tree 12 := .close 51 0x85635382853265326370763063b882b66073865382536572607265325310321063b886738273875372a0b3703170b3105310321063b8b1a5a1758673b071a05187b0a1b071b0b37063703170b3103172a0726072b052b271b07171b072a03270317071207210
private theorem box30328_28_gram539_checked : box30328_28_gram539.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram538_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram539_run (by decide +kernel)

private def box30328_28_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram538_right.bind (run row30328Orientation.signs 32 0x72a0a051a17271b06520b0a5b052b27171b072a0b052b271a05171b072a06370a0b5b0a5a1726072b052b271a05171b072a0a0b5b0a5a172b052b271a05171b0a172b052b27171b072a0))).map Grid.toRows)
private def box30328_28_gram540_run0 : Option (Grid 12) := box30328_28_gram540_run0Rows.map Grid.ofRows
private theorem box30328_28_gram540_run0_eq : (box30328_28_gram538_right.bind (run row30328Orientation.signs 32 0x72a0a051a17271b06520b0a5b052b27171b072a0b052b271a05171b072a06370a0b5b0a5a1726072b052b271a05171b072a0a0b5b0a5a172b052b271a05171b0a172b052b27171b072a0)) = box30328_28_gram540_run0 := by decide +kernel

private def box30328_28_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram540_run0.bind (run row30328Orientation.signs 5 0x72a0a051a17271b06520))).map Grid.toRows)
private def box30328_28_gram540_run32 : Option (Grid 12) := box30328_28_gram540_run32Rows.map Grid.ofRows
private theorem box30328_28_gram540_run32_eq : (box30328_28_gram540_run0.bind (run row30328Orientation.signs 5 0x72a0a051a17271b06520)) = box30328_28_gram540_run32 := by decide +kernel

private theorem box30328_28_gram540_run : box30328_28_gram538_right.bind (run row30328Orientation.signs 37 0x72a0a051a17271b06520b0a5b052b27171b072a0b052b271a05171b072a06370a0b5b0a5a1726072b052b271a05171b072a0a0b5b0a5a172b052b271a05171b0a172b052b27171b072a0) = box30328_28_gram540_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x72a0a051a17271b06520b0a5b052b27171b072a0b052b271a05171b072a06370a0b5b0a5a1726072b052b271a05171b072a0a0b5b0a5a172b052b271a05171b0a172b052b27171b072a0 box30328_28_gram540_run0_eq (box30328_28_gram540_run32_eq)

private def box30328_28_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram540_run32 0 0 5 7 (-158874691505272) false).map Grid.toRows)
private def box30328_28_gram540_left : Option (Grid 12) := box30328_28_gram540_leftRows.map Grid.ofRows
private theorem box30328_28_gram540_left_eq : splitChild? row30328Orientation.signs box30328_28_gram540_run32 0 0 5 7 (-158874691505272) false = box30328_28_gram540_left := by decide +kernel

private def box30328_28_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram540_run32 0 0 5 7 (-158874691505272) true).map Grid.toRows)
private def box30328_28_gram540_right : Option (Grid 12) := box30328_28_gram540_rightRows.map Grid.ofRows
private theorem box30328_28_gram540_right_eq : splitChild? row30328Orientation.signs box30328_28_gram540_run32 0 0 5 7 (-158874691505272) true = box30328_28_gram540_right := by decide +kernel

private def box30328_28_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram540_left.bind (run row30328Orientation.signs 32 0x76535382327072607630652063b882b660738653825365726072653263b853b7b3a58673875372a0b3706370b3105310321063b8a0b5b1a5b0a58673b3a2a3726072b052a051a1b0b2a082a072a063703270317063b8b3a782b6a2b5a37231726072b2a072a03270a8b7a2b572b5a0b571a5b0a5ba7586738073a85387535370))).map Grid.toRows)
private def box30328_28_gram541_run0 : Option (Grid 12) := box30328_28_gram541_run0Rows.map Grid.ofRows
private theorem box30328_28_gram541_run0_eq : (box30328_28_gram540_left.bind (run row30328Orientation.signs 32 0x76535382327072607630652063b882b660738653825365726072653263b853b7b3a58673875372a0b3706370b3105310321063b8a0b5b1a5b0a58673b3a2a3726072b052a051a1b0b2a082a072a063703270317063b8b3a782b6a2b5a37231726072b2a072a03270a8b7a2b572b5a0b571a5b0a5ba7586738073a85387535370)) = box30328_28_gram541_run0 := by decide +kernel

private def box30328_28_gram541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram541_run0.bind (run row30328Orientation.signs 32 0x76535382327072607630652063b882b660738653825365726072653263b853b7b3a58673875372a0b3706370b3105310321063b8a0b5b1a5b0a58673b3a2a372))).map Grid.toRows)
private def box30328_28_gram541_run32 : Option (Grid 12) := box30328_28_gram541_run32Rows.map Grid.ofRows
private theorem box30328_28_gram541_run32_eq : (box30328_28_gram541_run0.bind (run row30328Orientation.signs 32 0x76535382327072607630652063b882b660738653825365726072653263b853b7b3a58673875372a0b3706370b3105310321063b8a0b5b1a5b0a58673b3a2a372)) = box30328_28_gram541_run32 := by decide +kernel

private theorem box30328_28_gram541_run : box30328_28_gram540_left.bind (run row30328Orientation.signs 64 0x76535382327072607630652063b882b660738653825365726072653263b853b7b3a58673875372a0b3706370b3105310321063b8a0b5b1a5b0a58673b3a2a3726072b052a051a1b0b2a082a072a063703270317063b8b3a782b6a2b5a37231726072b2a072a03270a8b7a2b572b5a0b571a5b0a5ba7586738073a85387535370) = box30328_28_gram541_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x76535382327072607630652063b882b660738653825365726072653263b853b7b3a58673875372a0b3706370b3105310321063b8a0b5b1a5b0a58673b3a2a3726072b052a051a1b0b2a082a072a063703270317063b8b3a782b6a2b5a37231726072b2a072a03270a8b7a2b572b5a0b571a5b0a5ba7586738073a85387535370 box30328_28_gram541_run0_eq (box30328_28_gram541_run32_eq)

def box30328_28_gram541 : Tree 12 := .close 64 0x76535382327072607630652063b882b660738653825365726072653263b853b7b3a58673875372a0b3706370b3105310321063b8a0b5b1a5b0a58673b3a2a3726072b052a051a1b0b2a082a072a063703270317063b8b3a782b6a2b5a37231726072b2a072a03270a8b7a2b572b5a0b571a5b0a5ba7586738073a85387535370
private theorem box30328_28_gram541_checked : box30328_28_gram541.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram540_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram541_run (by decide +kernel)

private def box30328_28_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram540_right.bind (run row30328Orientation.signs 32 0x6583865353828532653263707630321063b882b6865382536572607282a072a03170b3105310321063b853b782b686738073a85363a2a372a072b071a05187b0a1b071b0b37063703170b3105310a2b5b1a5b275a1753172a0726072b052b271b071a05171b072a032707210a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175))).map Grid.toRows)
private def box30328_28_gram542_run0 : Option (Grid 12) := box30328_28_gram542_run0Rows.map Grid.ofRows
private theorem box30328_28_gram542_run0_eq : (box30328_28_gram540_right.bind (run row30328Orientation.signs 32 0x6583865353828532653263707630321063b882b6865382536572607282a072a03170b3105310321063b853b782b686738073a85363a2a372a072b071a05187b0a1b071b0b37063703170b3105310a2b5b1a5b275a1753172a0726072b052b271b071a05171b072a032707210a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175)) = box30328_28_gram542_run0 := by decide +kernel

private def box30328_28_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram542_run0.bind (run row30328Orientation.signs 32 0x6583865353828532653263707630321063b882b6865382536572607282a072a03170b3105310321063b853b782b686738073a85363a2a372a072b071a05187b0a1b0))).map Grid.toRows)
private def box30328_28_gram542_run32 : Option (Grid 12) := box30328_28_gram542_run32Rows.map Grid.ofRows
private theorem box30328_28_gram542_run32_eq : (box30328_28_gram542_run0.bind (run row30328Orientation.signs 32 0x6583865353828532653263707630321063b882b6865382536572607282a072a03170b3105310321063b853b782b686738073a85363a2a372a072b071a05187b0a1b0)) = box30328_28_gram542_run32 := by decide +kernel

private def box30328_28_gram542_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram542_run32.bind (run row30328Orientation.signs 1 0x6583))).map Grid.toRows)
private def box30328_28_gram542_run64 : Option (Grid 12) := box30328_28_gram542_run64Rows.map Grid.ofRows
private theorem box30328_28_gram542_run64_eq : (box30328_28_gram542_run32.bind (run row30328Orientation.signs 1 0x6583)) = box30328_28_gram542_run64 := by decide +kernel

private theorem box30328_28_gram542_run : box30328_28_gram540_right.bind (run row30328Orientation.signs 65 0x6583865353828532653263707630321063b882b6865382536572607282a072a03170b3105310321063b853b782b686738073a85363a2a372a072b071a05187b0a1b071b0b37063703170b3105310a2b5b1a5b275a1753172a0726072b052b271b071a05171b072a032707210a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175) = box30328_28_gram542_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x6583865353828532653263707630321063b882b6865382536572607282a072a03170b3105310321063b853b782b686738073a85363a2a372a072b071a05187b0a1b071b0b37063703170b3105310a2b5b1a5b275a1753172a0726072b052b271b071a05171b072a032707210a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175 box30328_28_gram542_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x6583865353828532653263707630321063b882b6865382536572607282a072a03170b3105310321063b853b782b686738073a85363a2a372a072b071a05187b0a1b0 box30328_28_gram542_run32_eq (box30328_28_gram542_run64_eq))

def box30328_28_gram542 : Tree 12 := .close 65 0x6583865353828532653263707630321063b882b6865382536572607282a072a03170b3105310321063b853b782b686738073a85363a2a372a072b071a05187b0a1b071b0b37063703170b3105310a2b5b1a5b275a1753172a0726072b052b271b071a05171b072a032707210a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175
private theorem box30328_28_gram542_checked : box30328_28_gram542.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram540_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram542_run (by decide +kernel)

def box30328_28_gram540 : Tree 12 := .split 37 0x72a0a051a17271b06520b0a5b052b27171b072a0b052b271a05171b072a06370a0b5b0a5a1726072b052b271a05171b072a0a0b5b0a5a172b052b271a05171b0a172b052b27171b072a0 5 7 (-158874691505272) box30328_28_gram541 box30328_28_gram542
private theorem box30328_28_gram540_checked : box30328_28_gram540.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram538_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram540_run box30328_28_gram540_left_eq box30328_28_gram540_right_eq box30328_28_gram541_checked box30328_28_gram542_checked

def box30328_28_gram538 : Tree 12 := .split 33 0xb05272b571a5b0a56372a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a120b210a0b5b0a5b0522150 0 7 (85142843986937) box30328_28_gram539 box30328_28_gram540
private theorem box30328_28_gram538_checked : box30328_28_gram538.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram537_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram538_run box30328_28_gram538_left_eq box30328_28_gram538_right_eq box30328_28_gram539_checked box30328_28_gram540_checked

private def box30328_28_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram537_right.bind (run row30328Orientation.signs 22 0x71a56372a1b0327072b5b052b2a072a0b0a5a051a1b0b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_28_gram543_run0 : Option (Grid 12) := box30328_28_gram543_run0Rows.map Grid.ofRows
private theorem box30328_28_gram543_run0_eq : (box30328_28_gram537_right.bind (run row30328Orientation.signs 22 0x71a56372a1b0327072b5b052b2a072a0b0a5a051a1b0b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b0522150)) = box30328_28_gram543_run0 := by decide +kernel

private theorem box30328_28_gram543_run : box30328_28_gram537_right.bind (run row30328Orientation.signs 22 0x71a56372a1b0327072b5b052b2a072a0b0a5a051a1b0b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b0522150) = box30328_28_gram543_run0 :=
  box30328_28_gram543_run0_eq

private def box30328_28_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram543_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram543_left : Option (Grid 12) := box30328_28_gram543_leftRows.map Grid.ofRows
private theorem box30328_28_gram543_left_eq : splitChild? row30328Orientation.signs box30328_28_gram543_run0 0 0 0 7 (85142843986937) false = box30328_28_gram543_left := by decide +kernel

private def box30328_28_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram543_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram543_right : Option (Grid 12) := box30328_28_gram543_rightRows.map Grid.ofRows
private theorem box30328_28_gram543_right_eq : splitChild? row30328Orientation.signs box30328_28_gram543_run0 0 0 0 7 (85142843986937) true = box30328_28_gram543_right := by decide +kernel

private def box30328_28_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram543_left.bind (run row30328Orientation.signs 21 0xb052b071a051a1b071b0b2a0a072b052b07171b0b2a072a0b052a051a1b0b2a0a072b071a05171207210))).map Grid.toRows)
private def box30328_28_gram544_run0 : Option (Grid 12) := box30328_28_gram544_run0Rows.map Grid.ofRows
private theorem box30328_28_gram544_run0_eq : (box30328_28_gram543_left.bind (run row30328Orientation.signs 21 0xb052b071a051a1b071b0b2a0a072b052b07171b0b2a072a0b052a051a1b0b2a0a072b071a05171207210)) = box30328_28_gram544_run0 := by decide +kernel

private theorem box30328_28_gram544_run : box30328_28_gram543_left.bind (run row30328Orientation.signs 21 0xb052b071a051a1b071b0b2a0a072b052b07171b0b2a072a0b052a051a1b0b2a0a072b071a05171207210) = box30328_28_gram544_run0 :=
  box30328_28_gram544_run0_eq

private def box30328_28_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram544_run0 0 0 5 7 (-158874691505272) false).map Grid.toRows)
private def box30328_28_gram544_left : Option (Grid 12) := box30328_28_gram544_leftRows.map Grid.ofRows
private theorem box30328_28_gram544_left_eq : splitChild? row30328Orientation.signs box30328_28_gram544_run0 0 0 5 7 (-158874691505272) false = box30328_28_gram544_left := by decide +kernel

private def box30328_28_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram544_run0 0 0 5 7 (-158874691505272) true).map Grid.toRows)
private def box30328_28_gram544_right : Option (Grid 12) := box30328_28_gram544_rightRows.map Grid.ofRows
private theorem box30328_28_gram544_right_eq : splitChild? row30328Orientation.signs box30328_28_gram544_run0 0 0 5 7 (-158874691505272) true = box30328_28_gram544_right := by decide +kernel

private def box30328_28_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram544_left.bind (run row30328Orientation.signs 32 0x85638653538265728532653282a072a063707630321063b8a8b782b6a2b5a0b5b3a586738073a85387536072b0528052a051a1b0b2a072a0b37063708730b310531063b882b686733170b31063b8b3a7a2b5a0b5b1a5b0a5a37231726072b0528052a051a1b071b0b2a072a0b3706370327082b6a2b5a0b5b1a5b0a5867382536072b052a051a1b0b2a082a072a0637032708230a8b7a2b572b5a0b5b1a571a5b0a5ba758073a85387536072b052a051a1b0b2a072a05370))).map Grid.toRows)
private def box30328_28_gram545_run0 : Option (Grid 12) := box30328_28_gram545_run0Rows.map Grid.ofRows
private theorem box30328_28_gram545_run0_eq : (box30328_28_gram544_left.bind (run row30328Orientation.signs 32 0x85638653538265728532653282a072a063707630321063b8a8b782b6a2b5a0b5b3a586738073a85387536072b0528052a051a1b0b2a072a0b37063708730b310531063b882b686733170b31063b8b3a7a2b5a0b5b1a5b0a5a37231726072b0528052a051a1b071b0b2a072a0b3706370327082b6a2b5a0b5b1a5b0a5867382536072b052a051a1b0b2a082a072a0637032708230a8b7a2b572b5a0b5b1a571a5b0a5ba758073a85387536072b052a051a1b0b2a072a05370)) = box30328_28_gram545_run0 := by decide +kernel

private def box30328_28_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram545_run0.bind (run row30328Orientation.signs 32 0x85638653538265728532653282a072a063707630321063b8a8b782b6a2b5a0b5b3a586738073a85387536072b0528052a051a1b0b2a072a0b37063708730b310531063b882b686733170b31063b8b3a7a2b5a0b5b1a5b0a5a37231726072b0528052a051a1b071b0b2a072a0b3706370327082b6a2b5a0b5))).map Grid.toRows)
private def box30328_28_gram545_run32 : Option (Grid 12) := box30328_28_gram545_run32Rows.map Grid.ofRows
private theorem box30328_28_gram545_run32_eq : (box30328_28_gram545_run0.bind (run row30328Orientation.signs 32 0x85638653538265728532653282a072a063707630321063b8a8b782b6a2b5a0b5b3a586738073a85387536072b0528052a051a1b0b2a072a0b37063708730b310531063b882b686733170b31063b8b3a7a2b5a0b5b1a5b0a5a37231726072b0528052a051a1b071b0b2a072a0b3706370327082b6a2b5a0b5)) = box30328_28_gram545_run32 := by decide +kernel

private def box30328_28_gram545_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram545_run32.bind (run row30328Orientation.signs 28 0x85638653538265728532653282a072a063707630321063b8a8b782b6a2b5a0b5b3a586738073a85387536072b0528052a051a1b0b2a072a0))).map Grid.toRows)
private def box30328_28_gram545_run64 : Option (Grid 12) := box30328_28_gram545_run64Rows.map Grid.ofRows
private theorem box30328_28_gram545_run64_eq : (box30328_28_gram545_run32.bind (run row30328Orientation.signs 28 0x85638653538265728532653282a072a063707630321063b8a8b782b6a2b5a0b5b3a586738073a85387536072b0528052a051a1b0b2a072a0)) = box30328_28_gram545_run64 := by decide +kernel

private theorem box30328_28_gram545_run : box30328_28_gram544_left.bind (run row30328Orientation.signs 92 0x85638653538265728532653282a072a063707630321063b8a8b782b6a2b5a0b5b3a586738073a85387536072b0528052a051a1b0b2a072a0b37063708730b310531063b882b686733170b31063b8b3a7a2b5a0b5b1a5b0a5a37231726072b0528052a051a1b071b0b2a072a0b3706370327082b6a2b5a0b5b1a5b0a5867382536072b052a051a1b0b2a082a072a0637032708230a8b7a2b572b5a0b5b1a571a5b0a5ba758073a85387536072b052a051a1b0b2a072a05370) = box30328_28_gram545_run64 :=
  run_from_eq row30328Orientation.signs 32 60 0x85638653538265728532653282a072a063707630321063b8a8b782b6a2b5a0b5b3a586738073a85387536072b0528052a051a1b0b2a072a0b37063708730b310531063b882b686733170b31063b8b3a7a2b5a0b5b1a5b0a5a37231726072b0528052a051a1b071b0b2a072a0b3706370327082b6a2b5a0b5b1a5b0a5867382536072b052a051a1b0b2a082a072a0637032708230a8b7a2b572b5a0b5b1a571a5b0a5ba758073a85387536072b052a051a1b0b2a072a05370 box30328_28_gram545_run0_eq (run_from_eq row30328Orientation.signs 32 28 0x85638653538265728532653282a072a063707630321063b8a8b782b6a2b5a0b5b3a586738073a85387536072b0528052a051a1b0b2a072a0b37063708730b310531063b882b686733170b31063b8b3a7a2b5a0b5b1a5b0a5a37231726072b0528052a051a1b071b0b2a072a0b3706370327082b6a2b5a0b5 box30328_28_gram545_run32_eq (box30328_28_gram545_run64_eq))

def box30328_28_gram545 : Tree 12 := .close 92 0x85638653538265728532653282a072a063707630321063b8a8b782b6a2b5a0b5b3a586738073a85387536072b0528052a051a1b0b2a072a0b37063708730b310531063b882b686733170b31063b8b3a7a2b5a0b5b1a5b0a5a37231726072b0528052a051a1b071b0b2a072a0b3706370327082b6a2b5a0b5b1a5b0a5867382536072b052a051a1b0b2a082a072a0637032708230a8b7a2b572b5a0b5b1a571a5b0a5ba758073a85387536072b052a051a1b0b2a072a05370
private theorem box30328_28_gram545_checked : box30328_28_gram545.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram544_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram545_run (by decide +kernel)

private def box30328_28_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram544_right.bind (run row30328Orientation.signs 32 0x6073607272a0763063b8a2b5b3a586738753a0726072a051a1b0b2a072a0b3706370b310531063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703170b31063b8a2b5b1a5b275a1758673b3a2a3723172a0726072b052b271b071a05171b072a063703270317071207210b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a17587536072b052a051a1b071b0b2a072a05370))).map Grid.toRows)
private def box30328_28_gram546_run0 : Option (Grid 12) := box30328_28_gram546_run0Rows.map Grid.ofRows
private theorem box30328_28_gram546_run0_eq : (box30328_28_gram544_right.bind (run row30328Orientation.signs 32 0x6073607272a0763063b8a2b5b3a586738753a0726072a051a1b0b2a072a0b3706370b310531063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703170b31063b8a2b5b1a5b275a1758673b3a2a3723172a0726072b052b271b071a05171b072a063703270317071207210b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a17587536072b052a051a1b071b0b2a072a05370)) = box30328_28_gram546_run0 := by decide +kernel

private def box30328_28_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram546_run0.bind (run row30328Orientation.signs 32 0x6073607272a0763063b8a2b5b3a586738753a0726072a051a1b0b2a072a0b3706370b310531063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703170b31063b8a2b5b1a5b275a1758673b3a2a3723172))).map Grid.toRows)
private def box30328_28_gram546_run32 : Option (Grid 12) := box30328_28_gram546_run32Rows.map Grid.ofRows
private theorem box30328_28_gram546_run32_eq : (box30328_28_gram546_run0.bind (run row30328Orientation.signs 32 0x6073607272a0763063b8a2b5b3a586738753a0726072a051a1b0b2a072a0b3706370b310531063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703170b31063b8a2b5b1a5b275a1758673b3a2a3723172)) = box30328_28_gram546_run32 := by decide +kernel

private def box30328_28_gram546_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram546_run32.bind (run row30328Orientation.signs 13 0x6073607272a0763063b8a2b5b3a586738753a0726072a051a1b0))).map Grid.toRows)
private def box30328_28_gram546_run64 : Option (Grid 12) := box30328_28_gram546_run64Rows.map Grid.ofRows
private theorem box30328_28_gram546_run64_eq : (box30328_28_gram546_run32.bind (run row30328Orientation.signs 13 0x6073607272a0763063b8a2b5b3a586738753a0726072a051a1b0)) = box30328_28_gram546_run64 := by decide +kernel

private theorem box30328_28_gram546_run : box30328_28_gram544_right.bind (run row30328Orientation.signs 77 0x6073607272a0763063b8a2b5b3a586738753a0726072a051a1b0b2a072a0b3706370b310531063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703170b31063b8a2b5b1a5b275a1758673b3a2a3723172a0726072b052b271b071a05171b072a063703270317071207210b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a17587536072b052a051a1b071b0b2a072a05370) = box30328_28_gram546_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x6073607272a0763063b8a2b5b3a586738753a0726072a051a1b0b2a072a0b3706370b310531063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703170b31063b8a2b5b1a5b275a1758673b3a2a3723172a0726072b052b271b071a05171b072a063703270317071207210b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a17587536072b052a051a1b071b0b2a072a05370 box30328_28_gram546_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x6073607272a0763063b8a2b5b3a586738753a0726072a051a1b0b2a072a0b3706370b310531063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703170b31063b8a2b5b1a5b275a1758673b3a2a3723172 box30328_28_gram546_run32_eq (box30328_28_gram546_run64_eq))

def box30328_28_gram546 : Tree 12 := .close 77 0x6073607272a0763063b8a2b5b3a586738753a0726072a051a1b0b2a072a0b3706370b310531063b8a2b5b1a58673a0726072b052b071a05187b0a1b071b0b2a072a063703170b31063b8a2b5b1a5b275a1758673b3a2a3723172a0726072b052b271b071a05171b072a063703270317071207210b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a17587536072b052a051a1b071b0b2a072a05370
private theorem box30328_28_gram546_checked : box30328_28_gram546.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram544_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram546_run (by decide +kernel)

def box30328_28_gram544 : Tree 12 := .split 21 0xb052b071a051a1b071b0b2a0a072b052b07171b0b2a072a0b052a051a1b0b2a0a072b071a05171207210 5 7 (-158874691505272) box30328_28_gram545 box30328_28_gram546
private theorem box30328_28_gram544_checked : box30328_28_gram544.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram543_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram544_run box30328_28_gram544_left_eq box30328_28_gram544_right_eq box30328_28_gram545_checked box30328_28_gram546_checked

private def box30328_28_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram543_right.bind (run row30328Orientation.signs 19 0xb2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a063706072a05172507150))).map Grid.toRows)
private def box30328_28_gram547_run0 : Option (Grid 12) := box30328_28_gram547_run0Rows.map Grid.ofRows
private theorem box30328_28_gram547_run0_eq : (box30328_28_gram543_right.bind (run row30328Orientation.signs 19 0xb2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a063706072a05172507150)) = box30328_28_gram547_run0 := by decide +kernel

private theorem box30328_28_gram547_run : box30328_28_gram543_right.bind (run row30328Orientation.signs 19 0xb2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a063706072a05172507150) = box30328_28_gram547_run0 :=
  box30328_28_gram547_run0_eq

private def box30328_28_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram547_run0 0 0 5 7 (-158874691505272) false).map Grid.toRows)
private def box30328_28_gram547_left : Option (Grid 12) := box30328_28_gram547_leftRows.map Grid.ofRows
private theorem box30328_28_gram547_left_eq : splitChild? row30328Orientation.signs box30328_28_gram547_run0 0 0 5 7 (-158874691505272) false = box30328_28_gram547_left := by decide +kernel

private def box30328_28_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram547_run0 0 0 5 7 (-158874691505272) true).map Grid.toRows)
private def box30328_28_gram547_right : Option (Grid 12) := box30328_28_gram547_rightRows.map Grid.ofRows
private theorem box30328_28_gram547_right_eq : splitChild? row30328Orientation.signs box30328_28_gram547_run0 0 0 5 7 (-158874691505272) true = box30328_28_gram547_right := by decide +kernel

private def box30328_28_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram547_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram548_run0 : Option (Grid 12) := box30328_28_gram548_run0Rows.map Grid.ofRows
private theorem box30328_28_gram548_run0_eq : (box30328_28_gram547_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram548_run0 := by decide +kernel

private theorem box30328_28_gram548_run : box30328_28_gram547_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram548_run0 :=
  box30328_28_gram548_run0_eq

def box30328_28_gram548 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram548_checked : box30328_28_gram548.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram547_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram548_run (by decide +kernel)

private def box30328_28_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram547_right.bind (run row30328Orientation.signs 32 0x7063605265326370763063b86587b387b3a586738753607272a0637087305310321063b8a2b5807360728052a05187b0a1b0b2a082a072a0867031708730b31082b6a2b5a0b5b1a5b0a586738073a853a37231726072b0528052a05187b0a1b071b0b2a072a06370327063b882b6a2b5a0b5b1a5b0a5867382536072b0528052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a06370b31063b8a2b5a0b5b1a5b0a586738253b3a2a37231726072b052a051a1b0b2a082a0327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370))).map Grid.toRows)
private def box30328_28_gram549_run0 : Option (Grid 12) := box30328_28_gram549_run0Rows.map Grid.ofRows
private theorem box30328_28_gram549_run0_eq : (box30328_28_gram547_right.bind (run row30328Orientation.signs 32 0x7063605265326370763063b86587b387b3a586738753607272a0637087305310321063b8a2b5807360728052a05187b0a1b0b2a082a072a0867031708730b31082b6a2b5a0b5b1a5b0a586738073a853a37231726072b0528052a05187b0a1b071b0b2a072a06370327063b882b6a2b5a0b5b1a5b0a5867382536072b0528052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a06370b31063b8a2b5a0b5b1a5b0a586738253b3a2a37231726072b052a051a1b0b2a082a0327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370)) = box30328_28_gram549_run0 := by decide +kernel

private def box30328_28_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram549_run0.bind (run row30328Orientation.signs 32 0x7063605265326370763063b86587b387b3a586738753607272a0637087305310321063b8a2b5807360728052a05187b0a1b0b2a082a072a0867031708730b31082b6a2b5a0b5b1a5b0a586738073a853a37231726072b0528052a05187b0a1b071b0b2a072a06370327063b882b6a2b5a0b5b1a5b0a5867382536072b0528052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a06370b31063b8))).map Grid.toRows)
private def box30328_28_gram549_run32 : Option (Grid 12) := box30328_28_gram549_run32Rows.map Grid.ofRows
private theorem box30328_28_gram549_run32_eq : (box30328_28_gram549_run0.bind (run row30328Orientation.signs 32 0x7063605265326370763063b86587b387b3a586738753607272a0637087305310321063b8a2b5807360728052a05187b0a1b0b2a082a072a0867031708730b31082b6a2b5a0b5b1a5b0a586738073a853a37231726072b0528052a05187b0a1b071b0b2a072a06370327063b882b6a2b5a0b5b1a5b0a5867382536072b0528052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a06370b31063b8)) = box30328_28_gram549_run32 := by decide +kernel

private def box30328_28_gram549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram549_run32.bind (run row30328Orientation.signs 32 0x7063605265326370763063b86587b387b3a586738753607272a0637087305310321063b8a2b5807360728052a05187b0a1b0b2a082a072a0867031708730b31082b6a2b5a0b5b1a5b0a586738073a853a37231726072b0528052a05187b0a1b071b0b2a072a06370327063b882b6a2b5))).map Grid.toRows)
private def box30328_28_gram549_run64 : Option (Grid 12) := box30328_28_gram549_run64Rows.map Grid.ofRows
private theorem box30328_28_gram549_run64_eq : (box30328_28_gram549_run32.bind (run row30328Orientation.signs 32 0x7063605265326370763063b86587b387b3a586738753607272a0637087305310321063b8a2b5807360728052a05187b0a1b0b2a082a072a0867031708730b31082b6a2b5a0b5b1a5b0a586738073a853a37231726072b0528052a05187b0a1b071b0b2a072a06370327063b882b6a2b5)) = box30328_28_gram549_run64 := by decide +kernel

private def box30328_28_gram549_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram549_run64.bind (run row30328Orientation.signs 24 0x7063605265326370763063b86587b387b3a586738753607272a0637087305310321063b8a2b5807360728052a05187b0))).map Grid.toRows)
private def box30328_28_gram549_run96 : Option (Grid 12) := box30328_28_gram549_run96Rows.map Grid.ofRows
private theorem box30328_28_gram549_run96_eq : (box30328_28_gram549_run64.bind (run row30328Orientation.signs 24 0x7063605265326370763063b86587b387b3a586738753607272a0637087305310321063b8a2b5807360728052a05187b0)) = box30328_28_gram549_run96 := by decide +kernel

private theorem box30328_28_gram549_run : box30328_28_gram547_right.bind (run row30328Orientation.signs 120 0x7063605265326370763063b86587b387b3a586738753607272a0637087305310321063b8a2b5807360728052a05187b0a1b0b2a082a072a0867031708730b31082b6a2b5a0b5b1a5b0a586738073a853a37231726072b0528052a05187b0a1b071b0b2a072a06370327063b882b6a2b5a0b5b1a5b0a5867382536072b0528052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a06370b31063b8a2b5a0b5b1a5b0a586738253b3a2a37231726072b052a051a1b0b2a082a0327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370) = box30328_28_gram549_run96 :=
  run_from_eq row30328Orientation.signs 32 88 0x7063605265326370763063b86587b387b3a586738753607272a0637087305310321063b8a2b5807360728052a05187b0a1b0b2a082a072a0867031708730b31082b6a2b5a0b5b1a5b0a586738073a853a37231726072b0528052a05187b0a1b071b0b2a072a06370327063b882b6a2b5a0b5b1a5b0a5867382536072b0528052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a06370b31063b8a2b5a0b5b1a5b0a586738253b3a2a37231726072b052a051a1b0b2a082a0327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370 box30328_28_gram549_run0_eq (run_from_eq row30328Orientation.signs 32 56 0x7063605265326370763063b86587b387b3a586738753607272a0637087305310321063b8a2b5807360728052a05187b0a1b0b2a082a072a0867031708730b31082b6a2b5a0b5b1a5b0a586738073a853a37231726072b0528052a05187b0a1b071b0b2a072a06370327063b882b6a2b5a0b5b1a5b0a5867382536072b0528052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a06370b31063b8 box30328_28_gram549_run32_eq (run_from_eq row30328Orientation.signs 32 24 0x7063605265326370763063b86587b387b3a586738753607272a0637087305310321063b8a2b5807360728052a05187b0a1b0b2a082a072a0867031708730b31082b6a2b5a0b5b1a5b0a586738073a853a37231726072b0528052a05187b0a1b071b0b2a072a06370327063b882b6a2b5 box30328_28_gram549_run64_eq (box30328_28_gram549_run96_eq)))

def box30328_28_gram549 : Tree 12 := .close 120 0x7063605265326370763063b86587b387b3a586738753607272a0637087305310321063b8a2b5807360728052a05187b0a1b0b2a082a072a0867031708730b31082b6a2b5a0b5b1a5b0a586738073a853a37231726072b0528052a05187b0a1b071b0b2a072a06370327063b882b6a2b5a0b5b1a5b0a5867382536072b0528052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a06370b31063b8a2b5a0b5b1a5b0a586738253b3a2a37231726072b052a051a1b0b2a082a0327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370
private theorem box30328_28_gram549_checked : box30328_28_gram549.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram547_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram549_run (by decide +kernel)

def box30328_28_gram547 : Tree 12 := .split 19 0xb2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a063706072a05172507150 5 7 (-158874691505272) box30328_28_gram548 box30328_28_gram549
private theorem box30328_28_gram547_checked : box30328_28_gram547.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram543_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram547_run box30328_28_gram547_left_eq box30328_28_gram547_right_eq box30328_28_gram548_checked box30328_28_gram549_checked

def box30328_28_gram543 : Tree 12 := .split 22 0x71a56372a1b0327072b5b052b2a072a0b0a5a051a1b0b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b0522150 0 7 (85142843986937) box30328_28_gram544 box30328_28_gram547
private theorem box30328_28_gram543_checked : box30328_28_gram543.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram537_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram543_run box30328_28_gram543_left_eq box30328_28_gram543_right_eq box30328_28_gram544_checked box30328_28_gram547_checked

def box30328_28_gram537 : Tree 12 := .split 2 0xb2a5ba75 0 5 (175326014752101) box30328_28_gram538 box30328_28_gram543
theorem box30328_28_gram537_checked : box30328_28_gram537.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram536_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram537_run box30328_28_gram537_left_eq box30328_28_gram537_right_eq box30328_28_gram538_checked box30328_28_gram543_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
