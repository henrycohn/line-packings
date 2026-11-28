module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_0_gram304_run : box17503_0_gram288_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram288_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram288_right

private def box17503_0_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram288_right 0 0 1 8 (43811726480438) false).map Grid.toRows)
private def box17503_0_gram304_left : Option (Grid 11) := box17503_0_gram304_leftRows.map Grid.ofRows
private theorem box17503_0_gram304_left_eq : splitChild? row17503Orientation.signs box17503_0_gram288_right 0 0 1 8 (43811726480438) false = box17503_0_gram304_left := by decide +kernel

private def box17503_0_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram288_right 0 0 1 8 (43811726480438) true).map Grid.toRows)
private def box17503_0_gram304_right : Option (Grid 11) := box17503_0_gram304_rightRows.map Grid.ofRows
private theorem box17503_0_gram304_right_eq : splitChild? row17503Orientation.signs box17503_0_gram288_right 0 0 1 8 (43811726480438) true = box17503_0_gram304_right := by decide +kernel

private def box17503_0_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram304_left.bind (run row17503Orientation.signs 4 0x4031438170818731))).map Grid.toRows)
private def box17503_0_gram305_run0 : Option (Grid 11) := box17503_0_gram305_run0Rows.map Grid.ofRows
private theorem box17503_0_gram305_run0_eq : (box17503_0_gram304_left.bind (run row17503Orientation.signs 4 0x4031438170818731)) = box17503_0_gram305_run0 := by decide +kernel

private theorem box17503_0_gram305_run : box17503_0_gram304_left.bind (run row17503Orientation.signs 4 0x4031438170818731) = box17503_0_gram305_run0 :=
  box17503_0_gram305_run0_eq

private def box17503_0_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram305_run0 0 0 1 10 (168634836135957) false).map Grid.toRows)
private def box17503_0_gram305_left : Option (Grid 11) := box17503_0_gram305_leftRows.map Grid.ofRows
private theorem box17503_0_gram305_left_eq : splitChild? row17503Orientation.signs box17503_0_gram305_run0 0 0 1 10 (168634836135957) false = box17503_0_gram305_left := by decide +kernel

private def box17503_0_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram305_run0 0 0 1 10 (168634836135957) true).map Grid.toRows)
private def box17503_0_gram305_right : Option (Grid 11) := box17503_0_gram305_rightRows.map Grid.ofRows
private theorem box17503_0_gram305_right_eq : splitChild? row17503Orientation.signs box17503_0_gram305_run0 0 0 1 10 (168634836135957) true = box17503_0_gram305_right := by decide +kernel

private def box17503_0_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram305_left.bind (run row17503Orientation.signs 8 0x90626052908192719041804184a081a0218050a8918460844081867180418431403184a081a04310a081a04140314310978140314310438184a1))).map Grid.toRows)
private def box17503_0_gram306_run0 : Option (Grid 11) := box17503_0_gram306_run0Rows.map Grid.ofRows
private theorem box17503_0_gram306_run0_eq : (box17503_0_gram305_left.bind (run row17503Orientation.signs 8 0x90626052908192719041804184a081a0218050a8918460844081867180418431403184a081a04310a081a04140314310978140314310438184a1)) = box17503_0_gram306_run0 := by decide +kernel

private def box17503_0_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram306_run0.bind (run row17503Orientation.signs 8 0x90626052908192719041804184a081a0218050a8918460844081867180418431403184a081a04310a081))).map Grid.toRows)
private def box17503_0_gram306_run8 : Option (Grid 11) := box17503_0_gram306_run8Rows.map Grid.ofRows
private theorem box17503_0_gram306_run8_eq : (box17503_0_gram306_run0.bind (run row17503Orientation.signs 8 0x90626052908192719041804184a081a0218050a8918460844081867180418431403184a081a04310a081)) = box17503_0_gram306_run8 := by decide +kernel

private def box17503_0_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram306_run8.bind (run row17503Orientation.signs 8 0x90626052908192719041804184a081a0218050a8918460844081))).map Grid.toRows)
private def box17503_0_gram306_run16 : Option (Grid 11) := box17503_0_gram306_run16Rows.map Grid.ofRows
private theorem box17503_0_gram306_run16_eq : (box17503_0_gram306_run8.bind (run row17503Orientation.signs 8 0x90626052908192719041804184a081a0218050a8918460844081)) = box17503_0_gram306_run16 := by decide +kernel

private def box17503_0_gram306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram306_run16.bind (run row17503Orientation.signs 5 0x90626052908192719041))).map Grid.toRows)
private def box17503_0_gram306_run24 : Option (Grid 11) := box17503_0_gram306_run24Rows.map Grid.ofRows
private theorem box17503_0_gram306_run24_eq : (box17503_0_gram306_run16.bind (run row17503Orientation.signs 5 0x90626052908192719041)) = box17503_0_gram306_run24 := by decide +kernel

private theorem box17503_0_gram306_run : box17503_0_gram305_left.bind (run row17503Orientation.signs 29 0x90626052908192719041804184a081a0218050a8918460844081867180418431403184a081a04310a081a04140314310978140314310438184a1) = box17503_0_gram306_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90626052908192719041804184a081a0218050a8918460844081867180418431403184a081a04310a081a04140314310978140314310438184a1 box17503_0_gram306_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90626052908192719041804184a081a0218050a8918460844081867180418431403184a081a04310a081 box17503_0_gram306_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90626052908192719041804184a081a0218050a8918460844081 box17503_0_gram306_run16_eq (box17503_0_gram306_run24_eq)))

def box17503_0_gram306 : Tree 11 := .close 29 0x90626052908192719041804184a081a0218050a8918460844081867180418431403184a081a04310a081a04140314310978140314310438184a1
private theorem box17503_0_gram306_checked : box17503_0_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram305_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram306_run (by decide +kernel)

private def box17503_0_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram305_right.bind (run row17503Orientation.signs 2 0xa071a041))).map Grid.toRows)
private def box17503_0_gram307_run0 : Option (Grid 11) := box17503_0_gram307_run0Rows.map Grid.ofRows
private theorem box17503_0_gram307_run0_eq : (box17503_0_gram305_right.bind (run row17503Orientation.signs 2 0xa071a041)) = box17503_0_gram307_run0 := by decide +kernel

private theorem box17503_0_gram307_run : box17503_0_gram305_right.bind (run row17503Orientation.signs 2 0xa071a041) = box17503_0_gram307_run0 :=
  box17503_0_gram307_run0_eq

private def box17503_0_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram307_run0 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram307_left : Option (Grid 11) := box17503_0_gram307_leftRows.map Grid.ofRows
private theorem box17503_0_gram307_left_eq : splitChild? row17503Orientation.signs box17503_0_gram307_run0 0 0 8 10 (-116609310415178) false = box17503_0_gram307_left := by decide +kernel

private def box17503_0_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram307_run0 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram307_right : Option (Grid 11) := box17503_0_gram307_rightRows.map Grid.ofRows
private theorem box17503_0_gram307_right_eq : splitChild? row17503Orientation.signs box17503_0_gram307_run0 0 0 8 10 (-116609310415178) true = box17503_0_gram307_right := by decide +kernel

private def box17503_0_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram307_left.bind (run row17503Orientation.signs 8 0x619440818431431040818431431091a440818431a980431053a84081a3418431431032104081904184312180431082a5a28591a4408184314310))).map Grid.toRows)
private def box17503_0_gram308_run0 : Option (Grid 11) := box17503_0_gram308_run0Rows.map Grid.ofRows
private theorem box17503_0_gram308_run0_eq : (box17503_0_gram307_left.bind (run row17503Orientation.signs 8 0x619440818431431040818431431091a440818431a980431053a84081a3418431431032104081904184312180431082a5a28591a4408184314310)) = box17503_0_gram308_run0 := by decide +kernel

private def box17503_0_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram308_run0.bind (run row17503Orientation.signs 8 0x619440818431431040818431431091a440818431a980431053a84081a341843143103210408190418431))).map Grid.toRows)
private def box17503_0_gram308_run8 : Option (Grid 11) := box17503_0_gram308_run8Rows.map Grid.ofRows
private theorem box17503_0_gram308_run8_eq : (box17503_0_gram308_run0.bind (run row17503Orientation.signs 8 0x619440818431431040818431431091a440818431a980431053a84081a341843143103210408190418431)) = box17503_0_gram308_run8 := by decide +kernel

private def box17503_0_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram308_run8.bind (run row17503Orientation.signs 8 0x619440818431431040818431431091a440818431a980431053a8))).map Grid.toRows)
private def box17503_0_gram308_run16 : Option (Grid 11) := box17503_0_gram308_run16Rows.map Grid.ofRows
private theorem box17503_0_gram308_run16_eq : (box17503_0_gram308_run8.bind (run row17503Orientation.signs 8 0x619440818431431040818431431091a440818431a980431053a8)) = box17503_0_gram308_run16 := by decide +kernel

private def box17503_0_gram308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram308_run16.bind (run row17503Orientation.signs 5 0x61944081843143104081))).map Grid.toRows)
private def box17503_0_gram308_run24 : Option (Grid 11) := box17503_0_gram308_run24Rows.map Grid.ofRows
private theorem box17503_0_gram308_run24_eq : (box17503_0_gram308_run16.bind (run row17503Orientation.signs 5 0x61944081843143104081)) = box17503_0_gram308_run24 := by decide +kernel

private theorem box17503_0_gram308_run : box17503_0_gram307_left.bind (run row17503Orientation.signs 29 0x619440818431431040818431431091a440818431a980431053a84081a3418431431032104081904184312180431082a5a28591a4408184314310) = box17503_0_gram308_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x619440818431431040818431431091a440818431a980431053a84081a3418431431032104081904184312180431082a5a28591a4408184314310 box17503_0_gram308_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x619440818431431040818431431091a440818431a980431053a84081a341843143103210408190418431 box17503_0_gram308_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x619440818431431040818431431091a440818431a980431053a8 box17503_0_gram308_run16_eq (box17503_0_gram308_run24_eq)))

private def box17503_0_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram308_run24 0 0 1 8 (18672414394453) false).map Grid.toRows)
private def box17503_0_gram308_left : Option (Grid 11) := box17503_0_gram308_leftRows.map Grid.ofRows
private theorem box17503_0_gram308_left_eq : splitChild? row17503Orientation.signs box17503_0_gram308_run24 0 0 1 8 (18672414394453) false = box17503_0_gram308_left := by decide +kernel

private def box17503_0_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram308_run24 0 0 1 8 (18672414394453) true).map Grid.toRows)
private def box17503_0_gram308_right : Option (Grid 11) := box17503_0_gram308_rightRows.map Grid.ofRows
private theorem box17503_0_gram308_right_eq : splitChild? row17503Orientation.signs box17503_0_gram308_run24 0 0 1 8 (18672414394453) true = box17503_0_gram308_right := by decide +kernel

private def box17503_0_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram308_left.bind (run row17503Orientation.signs 5 0x8041403184a04381a081))).map Grid.toRows)
private def box17503_0_gram309_run0 : Option (Grid 11) := box17503_0_gram309_run0Rows.map Grid.ofRows
private theorem box17503_0_gram309_run0_eq : (box17503_0_gram308_left.bind (run row17503Orientation.signs 5 0x8041403184a04381a081)) = box17503_0_gram309_run0 := by decide +kernel

private theorem box17503_0_gram309_run : box17503_0_gram308_left.bind (run row17503Orientation.signs 5 0x8041403184a04381a081) = box17503_0_gram309_run0 :=
  box17503_0_gram309_run0_eq

def box17503_0_gram309 : Tree 11 := .close 5 0x8041403184a04381a081
private theorem box17503_0_gram309_checked : box17503_0_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram308_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram309_run (by decide +kernel)

private def box17503_0_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram308_right.bind (run row17503Orientation.signs 8 0x80949062605292814081924184a082a042a0a280218050a8608482a3a25384a1a381a08140818671843180314310))).map Grid.toRows)
private def box17503_0_gram310_run0 : Option (Grid 11) := box17503_0_gram310_run0Rows.map Grid.ofRows
private theorem box17503_0_gram310_run0_eq : (box17503_0_gram308_right.bind (run row17503Orientation.signs 8 0x80949062605292814081924184a082a042a0a280218050a8608482a3a25384a1a381a08140818671843180314310)) = box17503_0_gram310_run0 := by decide +kernel

private def box17503_0_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram310_run0.bind (run row17503Orientation.signs 8 0x80949062605292814081924184a082a042a0a280218050a8608482a3a253))).map Grid.toRows)
private def box17503_0_gram310_run8 : Option (Grid 11) := box17503_0_gram310_run8Rows.map Grid.ofRows
private theorem box17503_0_gram310_run8_eq : (box17503_0_gram310_run0.bind (run row17503Orientation.signs 8 0x80949062605292814081924184a082a042a0a280218050a8608482a3a253)) = box17503_0_gram310_run8 := by decide +kernel

private def box17503_0_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram310_run8.bind (run row17503Orientation.signs 7 0x80949062605292814081924184a0))).map Grid.toRows)
private def box17503_0_gram310_run16 : Option (Grid 11) := box17503_0_gram310_run16Rows.map Grid.ofRows
private theorem box17503_0_gram310_run16_eq : (box17503_0_gram310_run8.bind (run row17503Orientation.signs 7 0x80949062605292814081924184a0)) = box17503_0_gram310_run16 := by decide +kernel

private theorem box17503_0_gram310_run : box17503_0_gram308_right.bind (run row17503Orientation.signs 23 0x80949062605292814081924184a082a042a0a280218050a8608482a3a25384a1a381a08140818671843180314310) = box17503_0_gram310_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x80949062605292814081924184a082a042a0a280218050a8608482a3a25384a1a381a08140818671843180314310 box17503_0_gram310_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x80949062605292814081924184a082a042a0a280218050a8608482a3a253 box17503_0_gram310_run8_eq (box17503_0_gram310_run16_eq))

def box17503_0_gram310 : Tree 11 := .close 23 0x80949062605292814081924184a082a042a0a280218050a8608482a3a25384a1a381a08140818671843180314310
private theorem box17503_0_gram310_checked : box17503_0_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram308_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram310_run (by decide +kernel)

def box17503_0_gram308 : Tree 11 := .split 29 0x619440818431431040818431431091a440818431a980431053a84081a3418431431032104081904184312180431082a5a28591a4408184314310 1 8 (18672414394453) box17503_0_gram309 box17503_0_gram310
private theorem box17503_0_gram308_checked : box17503_0_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram307_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram308_run box17503_0_gram308_left_eq box17503_0_gram308_right_eq box17503_0_gram309_checked box17503_0_gram310_checked

private def box17503_0_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram307_right.bind (run row17503Orientation.signs 8 0x409890766052978140818041843184a081a0a140431050a890a480a140a1a081))).map Grid.toRows)
private def box17503_0_gram311_run0 : Option (Grid 11) := box17503_0_gram311_run0Rows.map Grid.ofRows
private theorem box17503_0_gram311_run0_eq : (box17503_0_gram307_right.bind (run row17503Orientation.signs 8 0x409890766052978140818041843184a081a0a140431050a890a480a140a1a081)) = box17503_0_gram311_run0 := by decide +kernel

private def box17503_0_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram311_run0.bind (run row17503Orientation.signs 8 0x409890766052978140818041843184a0))).map Grid.toRows)
private def box17503_0_gram311_run8 : Option (Grid 11) := box17503_0_gram311_run8Rows.map Grid.ofRows
private theorem box17503_0_gram311_run8_eq : (box17503_0_gram311_run0.bind (run row17503Orientation.signs 8 0x409890766052978140818041843184a0)) = box17503_0_gram311_run8 := by decide +kernel

private theorem box17503_0_gram311_run : box17503_0_gram307_right.bind (run row17503Orientation.signs 16 0x409890766052978140818041843184a081a0a140431050a890a480a140a1a081) = box17503_0_gram311_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x409890766052978140818041843184a081a0a140431050a890a480a140a1a081 box17503_0_gram311_run0_eq (box17503_0_gram311_run8_eq)

def box17503_0_gram311 : Tree 11 := .close 16 0x409890766052978140818041843184a081a0a140431050a890a480a140a1a081
private theorem box17503_0_gram311_checked : box17503_0_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram307_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram311_run (by decide +kernel)

def box17503_0_gram307 : Tree 11 := .split 2 0xa071a041 8 10 (-116609310415178) box17503_0_gram308 box17503_0_gram311
private theorem box17503_0_gram307_checked : box17503_0_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram305_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram307_run box17503_0_gram307_left_eq box17503_0_gram307_right_eq box17503_0_gram308_checked box17503_0_gram311_checked

def box17503_0_gram305 : Tree 11 := .split 4 0x4031438170818731 1 10 (168634836135957) box17503_0_gram306 box17503_0_gram307
private theorem box17503_0_gram305_checked : box17503_0_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram304_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram305_run box17503_0_gram305_left_eq box17503_0_gram305_right_eq box17503_0_gram306_checked box17503_0_gram307_checked

private def box17503_0_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram304_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram312_run0 : Option (Grid 11) := box17503_0_gram312_run0Rows.map Grid.ofRows
private theorem box17503_0_gram312_run0_eq : (box17503_0_gram304_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram312_run0 := by decide +kernel

private theorem box17503_0_gram312_run : box17503_0_gram304_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram312_run0 :=
  box17503_0_gram312_run0_eq

private def box17503_0_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram312_run0 0 0 1 10 (168634836135957) false).map Grid.toRows)
private def box17503_0_gram312_left : Option (Grid 11) := box17503_0_gram312_leftRows.map Grid.ofRows
private theorem box17503_0_gram312_left_eq : splitChild? row17503Orientation.signs box17503_0_gram312_run0 0 0 1 10 (168634836135957) false = box17503_0_gram312_left := by decide +kernel

private def box17503_0_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram312_run0 0 0 1 10 (168634836135957) true).map Grid.toRows)
private def box17503_0_gram312_right : Option (Grid 11) := box17503_0_gram312_rightRows.map Grid.ofRows
private theorem box17503_0_gram312_right_eq : splitChild? row17503Orientation.signs box17503_0_gram312_run0 0 0 1 10 (168634836135957) true = box17503_0_gram312_right := by decide +kernel

private theorem box17503_0_gram313_run : box17503_0_gram312_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram312_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram312_left

private def box17503_0_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram312_left 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram313_left : Option (Grid 11) := box17503_0_gram313_leftRows.map Grid.ofRows
private theorem box17503_0_gram313_left_eq : splitChild? row17503Orientation.signs box17503_0_gram312_left 0 0 8 10 (-116609310415178) false = box17503_0_gram313_left := by decide +kernel

private def box17503_0_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram312_left 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram313_right : Option (Grid 11) := box17503_0_gram313_rightRows.map Grid.ofRows
private theorem box17503_0_gram313_right_eq : splitChild? row17503Orientation.signs box17503_0_gram312_left 0 0 8 10 (-116609310415178) true = box17503_0_gram313_right := by decide +kernel

private def box17503_0_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram313_left.bind (run row17503Orientation.signs 2 0x82a591a4))).map Grid.toRows)
private def box17503_0_gram314_run0 : Option (Grid 11) := box17503_0_gram314_run0Rows.map Grid.ofRows
private theorem box17503_0_gram314_run0_eq : (box17503_0_gram313_left.bind (run row17503Orientation.signs 2 0x82a591a4)) = box17503_0_gram314_run0 := by decide +kernel

private theorem box17503_0_gram314_run : box17503_0_gram313_left.bind (run row17503Orientation.signs 2 0x82a591a4) = box17503_0_gram314_run0 :=
  box17503_0_gram314_run0_eq

private def box17503_0_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram314_run0 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram314_left : Option (Grid 11) := box17503_0_gram314_leftRows.map Grid.ofRows
private theorem box17503_0_gram314_left_eq : splitChild? row17503Orientation.signs box17503_0_gram314_run0 0 0 1 8 (68951038566423) false = box17503_0_gram314_left := by decide +kernel

private def box17503_0_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram314_run0 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram314_right : Option (Grid 11) := box17503_0_gram314_rightRows.map Grid.ofRows
private theorem box17503_0_gram314_right_eq : splitChild? row17503Orientation.signs box17503_0_gram314_run0 0 0 1 8 (68951038566423) true = box17503_0_gram314_right := by decide +kernel

private def box17503_0_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram314_left.bind (run row17503Orientation.signs 8 0x82102198918492a1a28184a082a0a9802180a285a0819081a0418231321040819041218091a484a1a98140818031))).map Grid.toRows)
private def box17503_0_gram315_run0 : Option (Grid 11) := box17503_0_gram315_run0Rows.map Grid.ofRows
private theorem box17503_0_gram315_run0_eq : (box17503_0_gram314_left.bind (run row17503Orientation.signs 8 0x82102198918492a1a28184a082a0a9802180a285a0819081a0418231321040819041218091a484a1a98140818031)) = box17503_0_gram315_run0 := by decide +kernel

private def box17503_0_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram315_run0.bind (run row17503Orientation.signs 8 0x82102198918492a1a28184a082a0a9802180a285a0819081a04182313210))).map Grid.toRows)
private def box17503_0_gram315_run8 : Option (Grid 11) := box17503_0_gram315_run8Rows.map Grid.ofRows
private theorem box17503_0_gram315_run8_eq : (box17503_0_gram315_run0.bind (run row17503Orientation.signs 8 0x82102198918492a1a28184a082a0a9802180a285a0819081a04182313210)) = box17503_0_gram315_run8 := by decide +kernel

private def box17503_0_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram315_run8.bind (run row17503Orientation.signs 7 0x82102198918492a1a28184a082a0))).map Grid.toRows)
private def box17503_0_gram315_run16 : Option (Grid 11) := box17503_0_gram315_run16Rows.map Grid.ofRows
private theorem box17503_0_gram315_run16_eq : (box17503_0_gram315_run8.bind (run row17503Orientation.signs 7 0x82102198918492a1a28184a082a0)) = box17503_0_gram315_run16 := by decide +kernel

private theorem box17503_0_gram315_run : box17503_0_gram314_left.bind (run row17503Orientation.signs 23 0x82102198918492a1a28184a082a0a9802180a285a0819081a0418231321040819041218091a484a1a98140818031) = box17503_0_gram315_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x82102198918492a1a28184a082a0a9802180a285a0819081a0418231321040819041218091a484a1a98140818031 box17503_0_gram315_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x82102198918492a1a28184a082a0a9802180a285a0819081a04182313210 box17503_0_gram315_run8_eq (box17503_0_gram315_run16_eq))

def box17503_0_gram315 : Tree 11 := .close 23 0x82102198918492a1a28184a082a0a9802180a285a0819081a0418231321040819041218091a484a1a98140818031
private theorem box17503_0_gram315_checked : box17503_0_gram315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram314_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram315_run (by decide +kernel)

private def box17503_0_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram314_right.bind (run row17503Orientation.signs 8 0x9081a28591a4a08282313210a9802180908182312180a285904182314210321091a4a9814081218084a18031))).map Grid.toRows)
private def box17503_0_gram316_run0 : Option (Grid 11) := box17503_0_gram316_run0Rows.map Grid.ofRows
private theorem box17503_0_gram316_run0_eq : (box17503_0_gram314_right.bind (run row17503Orientation.signs 8 0x9081a28591a4a08282313210a9802180908182312180a285904182314210321091a4a9814081218084a18031)) = box17503_0_gram316_run0 := by decide +kernel

private def box17503_0_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram316_run0.bind (run row17503Orientation.signs 8 0x9081a28591a4a08282313210a9802180908182312180a28590418231))).map Grid.toRows)
private def box17503_0_gram316_run8 : Option (Grid 11) := box17503_0_gram316_run8Rows.map Grid.ofRows
private theorem box17503_0_gram316_run8_eq : (box17503_0_gram316_run0.bind (run row17503Orientation.signs 8 0x9081a28591a4a08282313210a9802180908182312180a28590418231)) = box17503_0_gram316_run8 := by decide +kernel

private def box17503_0_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram316_run8.bind (run row17503Orientation.signs 6 0x9081a28591a4a08282313210))).map Grid.toRows)
private def box17503_0_gram316_run16 : Option (Grid 11) := box17503_0_gram316_run16Rows.map Grid.ofRows
private theorem box17503_0_gram316_run16_eq : (box17503_0_gram316_run8.bind (run row17503Orientation.signs 6 0x9081a28591a4a08282313210)) = box17503_0_gram316_run16 := by decide +kernel

private theorem box17503_0_gram316_run : box17503_0_gram314_right.bind (run row17503Orientation.signs 22 0x9081a28591a4a08282313210a9802180908182312180a285904182314210321091a4a9814081218084a18031) = box17503_0_gram316_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9081a28591a4a08282313210a9802180908182312180a285904182314210321091a4a9814081218084a18031 box17503_0_gram316_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9081a28591a4a08282313210a9802180908182312180a28590418231 box17503_0_gram316_run8_eq (box17503_0_gram316_run16_eq))

private def box17503_0_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram316_run16 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram316_left : Option (Grid 11) := box17503_0_gram316_leftRows.map Grid.ofRows
private theorem box17503_0_gram316_left_eq : splitChild? row17503Orientation.signs box17503_0_gram316_run16 0 0 1 10 (155628454705762) false = box17503_0_gram316_left := by decide +kernel

private def box17503_0_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram316_run16 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram316_right : Option (Grid 11) := box17503_0_gram316_rightRows.map Grid.ofRows
private theorem box17503_0_gram316_right_eq : splitChild? row17503Orientation.signs box17503_0_gram316_run16 0 0 1 10 (155628454705762) true = box17503_0_gram316_right := by decide +kernel

private def box17503_0_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram316_left.bind (run row17503Orientation.signs 8 0xa9212180a92082102198a28591a292a182a1a081a041a980))).map Grid.toRows)
private def box17503_0_gram317_run0 : Option (Grid 11) := box17503_0_gram317_run0Rows.map Grid.ofRows
private theorem box17503_0_gram317_run0_eq : (box17503_0_gram316_left.bind (run row17503Orientation.signs 8 0xa9212180a92082102198a28591a292a182a1a081a041a980)) = box17503_0_gram317_run0 := by decide +kernel

private def box17503_0_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram317_run0.bind (run row17503Orientation.signs 4 0xa9212180a9208210))).map Grid.toRows)
private def box17503_0_gram317_run8 : Option (Grid 11) := box17503_0_gram317_run8Rows.map Grid.ofRows
private theorem box17503_0_gram317_run8_eq : (box17503_0_gram317_run0.bind (run row17503Orientation.signs 4 0xa9212180a9208210)) = box17503_0_gram317_run8 := by decide +kernel

private theorem box17503_0_gram317_run : box17503_0_gram316_left.bind (run row17503Orientation.signs 12 0xa9212180a92082102198a28591a292a182a1a081a041a980) = box17503_0_gram317_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa9212180a92082102198a28591a292a182a1a081a041a980 box17503_0_gram317_run0_eq (box17503_0_gram317_run8_eq)

def box17503_0_gram317 : Tree 11 := .close 12 0xa9212180a92082102198a28591a292a182a1a081a041a980
private theorem box17503_0_gram317_checked : box17503_0_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram316_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram317_run (by decide +kernel)

private def box17503_0_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram316_right.bind (run row17503Orientation.signs 8 0xa9219180a940a920a092905292a1a0819081a04150a8a28591a495a382a350439381438132814081a321a980218053a8a28582a354a284a142a1a381a041a321))).map Grid.toRows)
private def box17503_0_gram318_run0 : Option (Grid 11) := box17503_0_gram318_run0Rows.map Grid.ofRows
private theorem box17503_0_gram318_run0_eq : (box17503_0_gram316_right.bind (run row17503Orientation.signs 8 0xa9219180a940a920a092905292a1a0819081a04150a8a28591a495a382a350439381438132814081a321a980218053a8a28582a354a284a142a1a381a041a321)) = box17503_0_gram318_run0 := by decide +kernel

private def box17503_0_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram318_run0.bind (run row17503Orientation.signs 8 0xa9219180a940a920a092905292a1a0819081a04150a8a28591a495a382a350439381438132814081a321a980218053a8))).map Grid.toRows)
private def box17503_0_gram318_run8 : Option (Grid 11) := box17503_0_gram318_run8Rows.map Grid.ofRows
private theorem box17503_0_gram318_run8_eq : (box17503_0_gram318_run0.bind (run row17503Orientation.signs 8 0xa9219180a940a920a092905292a1a0819081a04150a8a28591a495a382a350439381438132814081a321a980218053a8)) = box17503_0_gram318_run8 := by decide +kernel

private def box17503_0_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram318_run8.bind (run row17503Orientation.signs 8 0xa9219180a940a920a092905292a1a0819081a04150a8a28591a495a382a35043))).map Grid.toRows)
private def box17503_0_gram318_run16 : Option (Grid 11) := box17503_0_gram318_run16Rows.map Grid.ofRows
private theorem box17503_0_gram318_run16_eq : (box17503_0_gram318_run8.bind (run row17503Orientation.signs 8 0xa9219180a940a920a092905292a1a0819081a04150a8a28591a495a382a35043)) = box17503_0_gram318_run16 := by decide +kernel

private def box17503_0_gram318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram318_run16.bind (run row17503Orientation.signs 8 0xa9219180a940a920a092905292a1a081))).map Grid.toRows)
private def box17503_0_gram318_run24 : Option (Grid 11) := box17503_0_gram318_run24Rows.map Grid.ofRows
private theorem box17503_0_gram318_run24_eq : (box17503_0_gram318_run16.bind (run row17503Orientation.signs 8 0xa9219180a940a920a092905292a1a081)) = box17503_0_gram318_run24 := by decide +kernel

private theorem box17503_0_gram318_run : box17503_0_gram316_right.bind (run row17503Orientation.signs 32 0xa9219180a940a920a092905292a1a0819081a04150a8a28591a495a382a350439381438132814081a321a980218053a8a28582a354a284a142a1a381a041a321) = box17503_0_gram318_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa9219180a940a920a092905292a1a0819081a04150a8a28591a495a382a350439381438132814081a321a980218053a8a28582a354a284a142a1a381a041a321 box17503_0_gram318_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa9219180a940a920a092905292a1a0819081a04150a8a28591a495a382a350439381438132814081a321a980218053a8 box17503_0_gram318_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa9219180a940a920a092905292a1a0819081a04150a8a28591a495a382a35043 box17503_0_gram318_run16_eq (box17503_0_gram318_run24_eq)))

def box17503_0_gram318 : Tree 11 := .close 32 0xa9219180a940a920a092905292a1a0819081a04150a8a28591a495a382a350439381438132814081a321a980218053a8a28582a354a284a142a1a381a041a321
private theorem box17503_0_gram318_checked : box17503_0_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram316_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram318_run (by decide +kernel)

def box17503_0_gram316 : Tree 11 := .split 22 0x9081a28591a4a08282313210a9802180908182312180a285904182314210321091a4a9814081218084a18031 1 10 (155628454705762) box17503_0_gram317 box17503_0_gram318
private theorem box17503_0_gram316_checked : box17503_0_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram314_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram316_run box17503_0_gram316_left_eq box17503_0_gram316_right_eq box17503_0_gram317_checked box17503_0_gram318_checked

def box17503_0_gram314 : Tree 11 := .split 2 0x82a591a4 1 8 (68951038566423) box17503_0_gram315 box17503_0_gram316
private theorem box17503_0_gram314_checked : box17503_0_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram313_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram314_run box17503_0_gram314_left_eq box17503_0_gram314_right_eq box17503_0_gram315_checked box17503_0_gram316_checked

private theorem box17503_0_gram319_run : box17503_0_gram313_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram313_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram313_right

private def box17503_0_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram313_right 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram319_left : Option (Grid 11) := box17503_0_gram319_leftRows.map Grid.ofRows
private theorem box17503_0_gram319_left_eq : splitChild? row17503Orientation.signs box17503_0_gram313_right 0 0 1 8 (68951038566423) false = box17503_0_gram319_left := by decide +kernel

private def box17503_0_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram313_right 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram319_right : Option (Grid 11) := box17503_0_gram319_rightRows.map Grid.ofRows
private theorem box17503_0_gram319_right_eq : splitChild? row17503Orientation.signs box17503_0_gram313_right 0 0 1 8 (68951038566423) true = box17503_0_gram319_right := by decide +kernel

private def box17503_0_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram319_left.bind (run row17503Orientation.signs 8 0xa92121a0a940a285918490626052408184a082a0a980a25050a890a440a1a0818031))).map Grid.toRows)
private def box17503_0_gram320_run0 : Option (Grid 11) := box17503_0_gram320_run0Rows.map Grid.ofRows
private theorem box17503_0_gram320_run0_eq : (box17503_0_gram319_left.bind (run row17503Orientation.signs 8 0xa92121a0a940a285918490626052408184a082a0a980a25050a890a440a1a0818031)) = box17503_0_gram320_run0 := by decide +kernel

private def box17503_0_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram320_run0.bind (run row17503Orientation.signs 8 0xa92121a0a940a285918490626052408184a0))).map Grid.toRows)
private def box17503_0_gram320_run8 : Option (Grid 11) := box17503_0_gram320_run8Rows.map Grid.ofRows
private theorem box17503_0_gram320_run8_eq : (box17503_0_gram320_run0.bind (run row17503Orientation.signs 8 0xa92121a0a940a285918490626052408184a0)) = box17503_0_gram320_run8 := by decide +kernel

private def box17503_0_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram320_run8.bind (run row17503Orientation.signs 1 0xa921))).map Grid.toRows)
private def box17503_0_gram320_run16 : Option (Grid 11) := box17503_0_gram320_run16Rows.map Grid.ofRows
private theorem box17503_0_gram320_run16_eq : (box17503_0_gram320_run8.bind (run row17503Orientation.signs 1 0xa921)) = box17503_0_gram320_run16 := by decide +kernel

private theorem box17503_0_gram320_run : box17503_0_gram319_left.bind (run row17503Orientation.signs 17 0xa92121a0a940a285918490626052408184a082a0a980a25050a890a440a1a0818031) = box17503_0_gram320_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa92121a0a940a285918490626052408184a082a0a980a25050a890a440a1a0818031 box17503_0_gram320_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa92121a0a940a285918490626052408184a0 box17503_0_gram320_run8_eq (box17503_0_gram320_run16_eq))

def box17503_0_gram320 : Tree 11 := .close 17 0xa92121a0a940a285918490626052408184a082a0a980a25050a890a440a1a0818031
private theorem box17503_0_gram320_checked : box17503_0_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram319_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram320_run (by decide +kernel)

private def box17503_0_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram319_right.bind (run row17503Orientation.signs 8 0x90814081a98091849081904184a0918490626052408184a050a8a08140818031))).map Grid.toRows)
private def box17503_0_gram321_run0 : Option (Grid 11) := box17503_0_gram321_run0Rows.map Grid.ofRows
private theorem box17503_0_gram321_run0_eq : (box17503_0_gram319_right.bind (run row17503Orientation.signs 8 0x90814081a98091849081904184a0918490626052408184a050a8a08140818031)) = box17503_0_gram321_run0 := by decide +kernel

private def box17503_0_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram321_run0.bind (run row17503Orientation.signs 8 0x90814081a98091849081904184a09184))).map Grid.toRows)
private def box17503_0_gram321_run8 : Option (Grid 11) := box17503_0_gram321_run8Rows.map Grid.ofRows
private theorem box17503_0_gram321_run8_eq : (box17503_0_gram321_run0.bind (run row17503Orientation.signs 8 0x90814081a98091849081904184a09184)) = box17503_0_gram321_run8 := by decide +kernel

private theorem box17503_0_gram321_run : box17503_0_gram319_right.bind (run row17503Orientation.signs 16 0x90814081a98091849081904184a0918490626052408184a050a8a08140818031) = box17503_0_gram321_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90814081a98091849081904184a0918490626052408184a050a8a08140818031 box17503_0_gram321_run0_eq (box17503_0_gram321_run8_eq)

private def box17503_0_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram321_run8 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram321_left : Option (Grid 11) := box17503_0_gram321_leftRows.map Grid.ofRows
private theorem box17503_0_gram321_left_eq : splitChild? row17503Orientation.signs box17503_0_gram321_run8 0 0 1 10 (155628454705762) false = box17503_0_gram321_left := by decide +kernel

private def box17503_0_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram321_run8 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram321_right : Option (Grid 11) := box17503_0_gram321_rightRows.map Grid.ofRows
private theorem box17503_0_gram321_right_eq : splitChild? row17503Orientation.signs box17503_0_gram321_run8 0 0 1 10 (155628454705762) true = box17503_0_gram321_right := by decide +kernel

private def box17503_0_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram321_left.bind (run row17503Orientation.signs 8 0xa21021a9a285918484a082a0a250a94050a8a081))).map Grid.toRows)
private def box17503_0_gram322_run0 : Option (Grid 11) := box17503_0_gram322_run0Rows.map Grid.ofRows
private theorem box17503_0_gram322_run0_eq : (box17503_0_gram321_left.bind (run row17503Orientation.signs 8 0xa21021a9a285918484a082a0a250a94050a8a081)) = box17503_0_gram322_run0 := by decide +kernel

private def box17503_0_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram322_run0.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_0_gram322_run8 : Option (Grid 11) := box17503_0_gram322_run8Rows.map Grid.ofRows
private theorem box17503_0_gram322_run8_eq : (box17503_0_gram322_run0.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_0_gram322_run8 := by decide +kernel

private theorem box17503_0_gram322_run : box17503_0_gram321_left.bind (run row17503Orientation.signs 10 0xa21021a9a285918484a082a0a250a94050a8a081) = box17503_0_gram322_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa21021a9a285918484a082a0a250a94050a8a081 box17503_0_gram322_run0_eq (box17503_0_gram322_run8_eq)

def box17503_0_gram322 : Tree 11 := .close 10 0xa21021a9a285918484a082a0a250a94050a8a081
private theorem box17503_0_gram322_checked : box17503_0_gram322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram321_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram322_run (by decide +kernel)

private def box17503_0_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram321_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021802130a920321021a94298a2859285918484a082a0a9809580a25050a8a041))).map Grid.toRows)
private def box17503_0_gram323_run0 : Option (Grid 11) := box17503_0_gram323_run0Rows.map Grid.ofRows
private theorem box17503_0_gram323_run0_eq : (box17503_0_gram321_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021802130a920321021a94298a2859285918484a082a0a9809580a25050a8a041)) = box17503_0_gram323_run0 := by decide +kernel

private def box17503_0_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram323_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021802130a920321021a94298a2859285))).map Grid.toRows)
private def box17503_0_gram323_run8 : Option (Grid 11) := box17503_0_gram323_run8Rows.map Grid.ofRows
private theorem box17503_0_gram323_run8_eq : (box17503_0_gram323_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021802130a920321021a94298a2859285)) = box17503_0_gram323_run8 := by decide +kernel

private def box17503_0_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram323_run8.bind (run row17503Orientation.signs 5 0xa94292a142a1a92142a0))).map Grid.toRows)
private def box17503_0_gram323_run16 : Option (Grid 11) := box17503_0_gram323_run16Rows.map Grid.ofRows
private theorem box17503_0_gram323_run16_eq : (box17503_0_gram323_run8.bind (run row17503Orientation.signs 5 0xa94292a142a1a92142a0)) = box17503_0_gram323_run16 := by decide +kernel

private theorem box17503_0_gram323_run : box17503_0_gram321_right.bind (run row17503Orientation.signs 21 0xa94292a142a1a92142a021802130a920321021a94298a2859285918484a082a0a9809580a25050a8a041) = box17503_0_gram323_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa94292a142a1a92142a021802130a920321021a94298a2859285918484a082a0a9809580a25050a8a041 box17503_0_gram323_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa94292a142a1a92142a021802130a920321021a94298a2859285 box17503_0_gram323_run8_eq (box17503_0_gram323_run16_eq))

def box17503_0_gram323 : Tree 11 := .close 21 0xa94292a142a1a92142a021802130a920321021a94298a2859285918484a082a0a9809580a25050a8a041
private theorem box17503_0_gram323_checked : box17503_0_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram321_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram323_run (by decide +kernel)

def box17503_0_gram321 : Tree 11 := .split 16 0x90814081a98091849081904184a0918490626052408184a050a8a08140818031 1 10 (155628454705762) box17503_0_gram322 box17503_0_gram323
private theorem box17503_0_gram321_checked : box17503_0_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram319_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram321_run box17503_0_gram321_left_eq box17503_0_gram321_right_eq box17503_0_gram322_checked box17503_0_gram323_checked

def box17503_0_gram319 : Tree 11 := .split 0 0x0 1 8 (68951038566423) box17503_0_gram320 box17503_0_gram321
private theorem box17503_0_gram319_checked : box17503_0_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram313_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram319_run box17503_0_gram319_left_eq box17503_0_gram319_right_eq box17503_0_gram320_checked box17503_0_gram321_checked

def box17503_0_gram313 : Tree 11 := .split 0 0x0 8 10 (-116609310415178) box17503_0_gram314 box17503_0_gram319
private theorem box17503_0_gram313_checked : box17503_0_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram312_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram313_run box17503_0_gram313_left_eq box17503_0_gram313_right_eq box17503_0_gram314_checked box17503_0_gram319_checked

private def box17503_0_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram312_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_0_gram324_run0 : Option (Grid 11) := box17503_0_gram324_run0Rows.map Grid.ofRows
private theorem box17503_0_gram324_run0_eq : (box17503_0_gram312_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_0_gram324_run0 := by decide +kernel

private theorem box17503_0_gram324_run : box17503_0_gram312_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_0_gram324_run0 :=
  box17503_0_gram324_run0_eq

private def box17503_0_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram324_run0 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram324_left : Option (Grid 11) := box17503_0_gram324_leftRows.map Grid.ofRows
private theorem box17503_0_gram324_left_eq : splitChild? row17503Orientation.signs box17503_0_gram324_run0 0 0 8 10 (-116609310415178) false = box17503_0_gram324_left := by decide +kernel

private def box17503_0_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram324_run0 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram324_right : Option (Grid 11) := box17503_0_gram324_rightRows.map Grid.ofRows
private theorem box17503_0_gram324_right_eq : splitChild? row17503Orientation.signs box17503_0_gram324_run0 0 0 8 10 (-116609310415178) true = box17503_0_gram324_right := by decide +kernel

private def box17503_0_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram324_left.bind (run row17503Orientation.signs 6 0x3210218084a582a5a28591a4))).map Grid.toRows)
private def box17503_0_gram325_run0 : Option (Grid 11) := box17503_0_gram325_run0Rows.map Grid.ofRows
private theorem box17503_0_gram325_run0_eq : (box17503_0_gram324_left.bind (run row17503Orientation.signs 6 0x3210218084a582a5a28591a4)) = box17503_0_gram325_run0 := by decide +kernel

private theorem box17503_0_gram325_run : box17503_0_gram324_left.bind (run row17503Orientation.signs 6 0x3210218084a582a5a28591a4) = box17503_0_gram325_run0 :=
  box17503_0_gram325_run0_eq

private def box17503_0_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram325_run0 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram325_left : Option (Grid 11) := box17503_0_gram325_leftRows.map Grid.ofRows
private theorem box17503_0_gram325_left_eq : splitChild? row17503Orientation.signs box17503_0_gram325_run0 0 0 1 8 (68951038566423) false = box17503_0_gram325_left := by decide +kernel

private def box17503_0_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram325_run0 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram325_right : Option (Grid 11) := box17503_0_gram325_rightRows.map Grid.ofRows
private theorem box17503_0_gram325_right_eq : splitChild? row17503Orientation.signs box17503_0_gram325_run0 0 0 1 8 (68951038566423) true = box17503_0_gram325_right := by decide +kernel

private def box17503_0_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram325_left.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431a321a980218043104210321053a882a3a253908140819041a3212180321053a891a484a1a981a3814081873180312180))).map Grid.toRows)
private def box17503_0_gram326_run0 : Option (Grid 11) := box17503_0_gram326_run0Rows.map Grid.ofRows
private theorem box17503_0_gram326_run0_eq : (box17503_0_gram325_left.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431a321a980218043104210321053a882a3a253908140819041a3212180321053a891a484a1a981a3814081873180312180)) = box17503_0_gram326_run0 := by decide +kernel

private def box17503_0_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram326_run0.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431a321a980218043104210321053a882a3a253908140819041a3212180321053a8))).map Grid.toRows)
private def box17503_0_gram326_run8 : Option (Grid 11) := box17503_0_gram326_run8Rows.map Grid.ofRows
private theorem box17503_0_gram326_run8_eq : (box17503_0_gram326_run0.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431a321a980218043104210321053a882a3a253908140819041a3212180321053a8)) = box17503_0_gram326_run8 := by decide +kernel

private def box17503_0_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram326_run8.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431a321a980218043104210321053a882a3))).map Grid.toRows)
private def box17503_0_gram326_run16 : Option (Grid 11) := box17503_0_gram326_run16Rows.map Grid.ofRows
private theorem box17503_0_gram326_run16_eq : (box17503_0_gram326_run8.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431a321a980218043104210321053a882a3)) = box17503_0_gram326_run16 := by decide +kernel

private def box17503_0_gram326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram326_run16.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431))).map Grid.toRows)
private def box17503_0_gram326_run24 : Option (Grid 11) := box17503_0_gram326_run24Rows.map Grid.ofRows
private theorem box17503_0_gram326_run24_eq : (box17503_0_gram326_run16.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431)) = box17503_0_gram326_run24 := by decide +kernel

private def box17503_0_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram326_run24.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a1978193819281))).map Grid.toRows)
private def box17503_0_gram326_run32 : Option (Grid 11) := box17503_0_gram326_run32Rows.map Grid.ofRows
private theorem box17503_0_gram326_run32_eq : (box17503_0_gram326_run24.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a1978193819281)) = box17503_0_gram326_run32 := by decide +kernel

private def box17503_0_gram326_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram326_run32.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296))).map Grid.toRows)
private def box17503_0_gram326_run40 : Option (Grid 11) := box17503_0_gram326_run40Rows.map Grid.ofRows
private theorem box17503_0_gram326_run40_eq : (box17503_0_gram326_run32.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296)) = box17503_0_gram326_run40 := by decide +kernel

private def box17503_0_gram326_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram326_run40.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a2917297629052))).map Grid.toRows)
private def box17503_0_gram326_run48 : Option (Grid 11) := box17503_0_gram326_run48Rows.map Grid.ofRows
private theorem box17503_0_gram326_run48_eq : (box17503_0_gram326_run40.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261a941918091a4619491a2917297629052)) = box17503_0_gram326_run48 := by decide +kernel

private def box17503_0_gram326_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram326_run48.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261))).map Grid.toRows)
private def box17503_0_gram326_run56 : Option (Grid 11) := box17503_0_gram326_run56Rows.map Grid.ofRows
private theorem box17503_0_gram326_run56_eq : (box17503_0_gram326_run48.bind (run row17503Orientation.signs 8 0x321032a92198a28591a4938182717261)) = box17503_0_gram326_run56 := by decide +kernel

private theorem box17503_0_gram326_run : box17503_0_gram325_left.bind (run row17503Orientation.signs 64 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431a321a980218043104210321053a882a3a253908140819041a3212180321053a891a484a1a981a3814081873180312180) = box17503_0_gram326_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431a321a980218043104210321053a882a3a253908140819041a3212180321053a891a484a1a981a3814081873180312180 box17503_0_gram326_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431a321a980218043104210321053a882a3a253908140819041a3212180321053a8 box17503_0_gram326_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431a321a980218043104210321053a882a3 box17503_0_gram326_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431 box17503_0_gram326_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a1978193819281 box17503_0_gram326_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296 box17503_0_gram326_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a92198a28591a4938182717261a941918091a4619491a2917297629052 box17503_0_gram326_run48_eq (box17503_0_gram326_run56_eq)))))))

def box17503_0_gram326 : Tree 11 := .close 64 0x321032a92198a28591a4938182717261a941918091a4619491a291729762905292817281a98021806420612050a87296a28595a382a350a242a197819381928190814081a28591a482a3a25392a18431a321a980218043104210321053a882a3a253908140819041a3212180321053a891a484a1a981a3814081873180312180
private theorem box17503_0_gram326_checked : box17503_0_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram325_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram326_run (by decide +kernel)

private def box17503_0_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram325_right.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941a32191802180321090529281908150a891a495a382a35083a253a9819381904153a891a492a1a9814081a3212180a28591a4a98182318031))).map Grid.toRows)
private def box17503_0_gram327_run0 : Option (Grid 11) := box17503_0_gram327_run0Rows.map Grid.ofRows
private theorem box17503_0_gram327_run0_eq : (box17503_0_gram325_right.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941a32191802180321090529281908150a891a495a382a35083a253a9819381904153a891a492a1a9814081a3212180a28591a4a98182318031)) = box17503_0_gram327_run0 := by decide +kernel

private def box17503_0_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram327_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941a32191802180321090529281908150a891a495a382a35083a253a9819381904153a891a492a1a981))).map Grid.toRows)
private def box17503_0_gram327_run8 : Option (Grid 11) := box17503_0_gram327_run8Rows.map Grid.ofRows
private theorem box17503_0_gram327_run8_eq : (box17503_0_gram327_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941a32191802180321090529281908150a891a495a382a35083a253a9819381904153a891a492a1a981)) = box17503_0_gram327_run8 := by decide +kernel

private def box17503_0_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram327_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941a32191802180321090529281908150a891a495a382a35083))).map Grid.toRows)
private def box17503_0_gram327_run16 : Option (Grid 11) := box17503_0_gram327_run16Rows.map Grid.ofRows
private theorem box17503_0_gram327_run16_eq : (box17503_0_gram327_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941a32191802180321090529281908150a891a495a382a35083)) = box17503_0_gram327_run16 := by decide +kernel

private def box17503_0_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram327_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941a321918021803210))).map Grid.toRows)
private def box17503_0_gram327_run24 : Option (Grid 11) := box17503_0_gram327_run24Rows.map Grid.ofRows
private theorem box17503_0_gram327_run24_eq : (box17503_0_gram327_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941a321918021803210)) = box17503_0_gram327_run24 := by decide +kernel

private def box17503_0_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram327_run24.bind (run row17503Orientation.signs 6 0x321032a921a9a985a28591a4))).map Grid.toRows)
private def box17503_0_gram327_run32 : Option (Grid 11) := box17503_0_gram327_run32Rows.map Grid.ofRows
private theorem box17503_0_gram327_run32_eq : (box17503_0_gram327_run24.bind (run row17503Orientation.signs 6 0x321032a921a9a985a28591a4)) = box17503_0_gram327_run32 := by decide +kernel

private theorem box17503_0_gram327_run : box17503_0_gram325_right.bind (run row17503Orientation.signs 38 0x321032a921a9a985a28591a495a382a39381a941a32191802180321090529281908150a891a495a382a35083a253a9819381904153a891a492a1a9814081a3212180a28591a4a98182318031) = box17503_0_gram327_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321032a921a9a985a28591a495a382a39381a941a32191802180321090529281908150a891a495a382a35083a253a9819381904153a891a492a1a9814081a3212180a28591a4a98182318031 box17503_0_gram327_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a921a9a985a28591a495a382a39381a941a32191802180321090529281908150a891a495a382a35083a253a9819381904153a891a492a1a981 box17503_0_gram327_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a921a9a985a28591a495a382a39381a941a32191802180321090529281908150a891a495a382a35083 box17503_0_gram327_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a9a985a28591a495a382a39381a941a321918021803210 box17503_0_gram327_run24_eq (box17503_0_gram327_run32_eq))))

def box17503_0_gram327 : Tree 11 := .close 38 0x321032a921a9a985a28591a495a382a39381a941a32191802180321090529281908150a891a495a382a35083a253a9819381904153a891a492a1a9814081a3212180a28591a4a98182318031
private theorem box17503_0_gram327_checked : box17503_0_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram325_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram327_run (by decide +kernel)

def box17503_0_gram325 : Tree 11 := .split 6 0x3210218084a582a5a28591a4 1 8 (68951038566423) box17503_0_gram326 box17503_0_gram327
private theorem box17503_0_gram325_checked : box17503_0_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram324_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram325_run box17503_0_gram325_left_eq box17503_0_gram325_right_eq box17503_0_gram326_checked box17503_0_gram327_checked

private theorem box17503_0_gram328_run : box17503_0_gram324_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram324_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram324_right

private def box17503_0_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram324_right 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram328_left : Option (Grid 11) := box17503_0_gram328_leftRows.map Grid.ofRows
private theorem box17503_0_gram328_left_eq : splitChild? row17503Orientation.signs box17503_0_gram324_right 0 0 1 8 (68951038566423) false = box17503_0_gram328_left := by decide +kernel

private def box17503_0_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram324_right 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram328_right : Option (Grid 11) := box17503_0_gram328_rightRows.map Grid.ofRows
private theorem box17503_0_gram328_right_eq : splitChild? row17503Orientation.signs box17503_0_gram324_right 0 0 1 8 (68951038566423) true = box17503_0_gram328_right := by decide +kernel

private def box17503_0_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram328_left.bind (run row17503Orientation.signs 8 0x806486926092928190819241403184a082a042a021804310a28590a49184906260524381408184a082a0a25050a840a1a0818031))).map Grid.toRows)
private def box17503_0_gram329_run0 : Option (Grid 11) := box17503_0_gram329_run0Rows.map Grid.ofRows
private theorem box17503_0_gram329_run0_eq : (box17503_0_gram328_left.bind (run row17503Orientation.signs 8 0x806486926092928190819241403184a082a042a021804310a28590a49184906260524381408184a082a0a25050a840a1a0818031)) = box17503_0_gram329_run0 := by decide +kernel

private def box17503_0_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram329_run0.bind (run row17503Orientation.signs 8 0x806486926092928190819241403184a082a042a021804310a28590a49184906260524381))).map Grid.toRows)
private def box17503_0_gram329_run8 : Option (Grid 11) := box17503_0_gram329_run8Rows.map Grid.ofRows
private theorem box17503_0_gram329_run8_eq : (box17503_0_gram329_run0.bind (run row17503Orientation.signs 8 0x806486926092928190819241403184a082a042a021804310a28590a49184906260524381)) = box17503_0_gram329_run8 := by decide +kernel

private def box17503_0_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram329_run8.bind (run row17503Orientation.signs 8 0x806486926092928190819241403184a082a042a0))).map Grid.toRows)
private def box17503_0_gram329_run16 : Option (Grid 11) := box17503_0_gram329_run16Rows.map Grid.ofRows
private theorem box17503_0_gram329_run16_eq : (box17503_0_gram329_run8.bind (run row17503Orientation.signs 8 0x806486926092928190819241403184a082a042a0)) = box17503_0_gram329_run16 := by decide +kernel

private def box17503_0_gram329_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram329_run16.bind (run row17503Orientation.signs 2 0x80648692))).map Grid.toRows)
private def box17503_0_gram329_run24 : Option (Grid 11) := box17503_0_gram329_run24Rows.map Grid.ofRows
private theorem box17503_0_gram329_run24_eq : (box17503_0_gram329_run16.bind (run row17503Orientation.signs 2 0x80648692)) = box17503_0_gram329_run24 := by decide +kernel

private theorem box17503_0_gram329_run : box17503_0_gram328_left.bind (run row17503Orientation.signs 26 0x806486926092928190819241403184a082a042a021804310a28590a49184906260524381408184a082a0a25050a840a1a0818031) = box17503_0_gram329_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x806486926092928190819241403184a082a042a021804310a28590a49184906260524381408184a082a0a25050a840a1a0818031 box17503_0_gram329_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x806486926092928190819241403184a082a042a021804310a28590a49184906260524381 box17503_0_gram329_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x806486926092928190819241403184a082a042a0 box17503_0_gram329_run16_eq (box17503_0_gram329_run24_eq)))

def box17503_0_gram329 : Tree 11 := .close 26 0x806486926092928190819241403184a082a042a021804310a28590a49184906260524381408184a082a0a25050a840a1a0818031
private theorem box17503_0_gram329_checked : box17503_0_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram328_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram329_run (by decide +kernel)

private def box17503_0_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram328_right.bind (run row17503Orientation.signs 2 0x91a48031))).map Grid.toRows)
private def box17503_0_gram330_run0 : Option (Grid 11) := box17503_0_gram330_run0Rows.map Grid.ofRows
private theorem box17503_0_gram330_run0_eq : (box17503_0_gram328_right.bind (run row17503Orientation.signs 2 0x91a48031)) = box17503_0_gram330_run0 := by decide +kernel

private theorem box17503_0_gram330_run : box17503_0_gram328_right.bind (run row17503Orientation.signs 2 0x91a48031) = box17503_0_gram330_run0 :=
  box17503_0_gram330_run0_eq

private def box17503_0_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram330_run0 0 0 1 10 (181641217566152) false).map Grid.toRows)
private def box17503_0_gram330_left : Option (Grid 11) := box17503_0_gram330_leftRows.map Grid.ofRows
private theorem box17503_0_gram330_left_eq : splitChild? row17503Orientation.signs box17503_0_gram330_run0 0 0 1 10 (181641217566152) false = box17503_0_gram330_left := by decide +kernel

private def box17503_0_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram330_run0 0 0 1 10 (181641217566152) true).map Grid.toRows)
private def box17503_0_gram330_right : Option (Grid 11) := box17503_0_gram330_rightRows.map Grid.ofRows
private theorem box17503_0_gram330_right_eq : splitChild? row17503Orientation.signs box17503_0_gram330_run0 0 0 1 10 (181641217566152) true = box17503_0_gram330_right := by decide +kernel

private def box17503_0_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram330_left.bind (run row17503Orientation.signs 8 0x809490a2905292812180a28592a182a021a0a9809580a2859081904184a082a0a25050a891a440a1a981a081))).map Grid.toRows)
private def box17503_0_gram331_run0 : Option (Grid 11) := box17503_0_gram331_run0Rows.map Grid.ofRows
private theorem box17503_0_gram331_run0_eq : (box17503_0_gram330_left.bind (run row17503Orientation.signs 8 0x809490a2905292812180a28592a182a021a0a9809580a2859081904184a082a0a25050a891a440a1a981a081)) = box17503_0_gram331_run0 := by decide +kernel

private def box17503_0_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram331_run0.bind (run row17503Orientation.signs 8 0x809490a2905292812180a28592a182a021a0a9809580a28590819041))).map Grid.toRows)
private def box17503_0_gram331_run8 : Option (Grid 11) := box17503_0_gram331_run8Rows.map Grid.ofRows
private theorem box17503_0_gram331_run8_eq : (box17503_0_gram331_run0.bind (run row17503Orientation.signs 8 0x809490a2905292812180a28592a182a021a0a9809580a28590819041)) = box17503_0_gram331_run8 := by decide +kernel

private def box17503_0_gram331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram331_run8.bind (run row17503Orientation.signs 6 0x809490a2905292812180a285))).map Grid.toRows)
private def box17503_0_gram331_run16 : Option (Grid 11) := box17503_0_gram331_run16Rows.map Grid.ofRows
private theorem box17503_0_gram331_run16_eq : (box17503_0_gram331_run8.bind (run row17503Orientation.signs 6 0x809490a2905292812180a285)) = box17503_0_gram331_run16 := by decide +kernel

private theorem box17503_0_gram331_run : box17503_0_gram330_left.bind (run row17503Orientation.signs 22 0x809490a2905292812180a28592a182a021a0a9809580a2859081904184a082a0a25050a891a440a1a981a081) = box17503_0_gram331_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292812180a28592a182a021a0a9809580a2859081904184a082a0a25050a891a440a1a981a081 box17503_0_gram331_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292812180a28592a182a021a0a9809580a28590819041 box17503_0_gram331_run8_eq (box17503_0_gram331_run16_eq))

def box17503_0_gram331 : Tree 11 := .close 22 0x809490a2905292812180a28592a182a021a0a9809580a2859081904184a082a0a25050a891a440a1a981a081
private theorem box17503_0_gram331_checked : box17503_0_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram330_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram331_run (by decide +kernel)

private def box17503_0_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram330_right.bind (run row17503Orientation.signs 8 0x91a4a98090819041431091a454a1a981408153a891a451a484a1a981a381a041a031))).map Grid.toRows)
private def box17503_0_gram332_run0 : Option (Grid 11) := box17503_0_gram332_run0Rows.map Grid.ofRows
private theorem box17503_0_gram332_run0_eq : (box17503_0_gram330_right.bind (run row17503Orientation.signs 8 0x91a4a98090819041431091a454a1a981408153a891a451a484a1a981a381a041a031)) = box17503_0_gram332_run0 := by decide +kernel

private def box17503_0_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram332_run0.bind (run row17503Orientation.signs 8 0x91a4a98090819041431091a454a1a9814081))).map Grid.toRows)
private def box17503_0_gram332_run8 : Option (Grid 11) := box17503_0_gram332_run8Rows.map Grid.ofRows
private theorem box17503_0_gram332_run8_eq : (box17503_0_gram332_run0.bind (run row17503Orientation.signs 8 0x91a4a98090819041431091a454a1a9814081)) = box17503_0_gram332_run8 := by decide +kernel

private def box17503_0_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram332_run8.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_0_gram332_run16 : Option (Grid 11) := box17503_0_gram332_run16Rows.map Grid.ofRows
private theorem box17503_0_gram332_run16_eq : (box17503_0_gram332_run8.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_0_gram332_run16 := by decide +kernel

private theorem box17503_0_gram332_run : box17503_0_gram330_right.bind (run row17503Orientation.signs 17 0x91a4a98090819041431091a454a1a981408153a891a451a484a1a981a381a041a031) = box17503_0_gram332_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x91a4a98090819041431091a454a1a981408153a891a451a484a1a981a381a041a031 box17503_0_gram332_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x91a4a98090819041431091a454a1a9814081 box17503_0_gram332_run8_eq (box17503_0_gram332_run16_eq))

private def box17503_0_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram332_run16 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram332_left : Option (Grid 11) := box17503_0_gram332_leftRows.map Grid.ofRows
private theorem box17503_0_gram332_left_eq : splitChild? row17503Orientation.signs box17503_0_gram332_run16 0 0 8 10 (-103602928984983) false = box17503_0_gram332_left := by decide +kernel

private def box17503_0_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram332_run16 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram332_right : Option (Grid 11) := box17503_0_gram332_rightRows.map Grid.ofRows
private theorem box17503_0_gram332_right_eq : splitChild? row17503Orientation.signs box17503_0_gram332_run16 0 0 8 10 (-103602928984983) true = box17503_0_gram332_right := by decide +kernel

private def box17503_0_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram332_left.bind (run row17503Orientation.signs 8 0x829192319180218082103210219891a482a393a290529281a321a980958021803210a28591a492a3a253906260529381908182a0a9802180a25053a850a882a591a4a381a0819081a980))).map Grid.toRows)
private def box17503_0_gram333_run0 : Option (Grid 11) := box17503_0_gram333_run0Rows.map Grid.ofRows
private theorem box17503_0_gram333_run0_eq : (box17503_0_gram332_left.bind (run row17503Orientation.signs 8 0x829192319180218082103210219891a482a393a290529281a321a980958021803210a28591a492a3a253906260529381908182a0a9802180a25053a850a882a591a4a381a0819081a980)) = box17503_0_gram333_run0 := by decide +kernel

private def box17503_0_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram333_run0.bind (run row17503Orientation.signs 8 0x829192319180218082103210219891a482a393a290529281a321a980958021803210a28591a492a3a253906260529381908182a0a9802180a250))).map Grid.toRows)
private def box17503_0_gram333_run8 : Option (Grid 11) := box17503_0_gram333_run8Rows.map Grid.ofRows
private theorem box17503_0_gram333_run8_eq : (box17503_0_gram333_run0.bind (run row17503Orientation.signs 8 0x829192319180218082103210219891a482a393a290529281a321a980958021803210a28591a492a3a253906260529381908182a0a9802180a250)) = box17503_0_gram333_run8 := by decide +kernel

private def box17503_0_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram333_run8.bind (run row17503Orientation.signs 8 0x829192319180218082103210219891a482a393a290529281a321a980958021803210a28591a492a3a253))).map Grid.toRows)
private def box17503_0_gram333_run16 : Option (Grid 11) := box17503_0_gram333_run16Rows.map Grid.ofRows
private theorem box17503_0_gram333_run16_eq : (box17503_0_gram333_run8.bind (run row17503Orientation.signs 8 0x829192319180218082103210219891a482a393a290529281a321a980958021803210a28591a492a3a253)) = box17503_0_gram333_run16 := by decide +kernel

private def box17503_0_gram333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram333_run16.bind (run row17503Orientation.signs 8 0x829192319180218082103210219891a482a393a290529281a321))).map Grid.toRows)
private def box17503_0_gram333_run24 : Option (Grid 11) := box17503_0_gram333_run24Rows.map Grid.ofRows
private theorem box17503_0_gram333_run24_eq : (box17503_0_gram333_run16.bind (run row17503Orientation.signs 8 0x829192319180218082103210219891a482a393a290529281a321)) = box17503_0_gram333_run24 := by decide +kernel

private def box17503_0_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram333_run24.bind (run row17503Orientation.signs 5 0x82919231918021808210))).map Grid.toRows)
private def box17503_0_gram333_run32 : Option (Grid 11) := box17503_0_gram333_run32Rows.map Grid.ofRows
private theorem box17503_0_gram333_run32_eq : (box17503_0_gram333_run24.bind (run row17503Orientation.signs 5 0x82919231918021808210)) = box17503_0_gram333_run32 := by decide +kernel

private theorem box17503_0_gram333_run : box17503_0_gram332_left.bind (run row17503Orientation.signs 37 0x829192319180218082103210219891a482a393a290529281a321a980958021803210a28591a492a3a253906260529381908182a0a9802180a25053a850a882a591a4a381a0819081a980) = box17503_0_gram333_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x829192319180218082103210219891a482a393a290529281a321a980958021803210a28591a492a3a253906260529381908182a0a9802180a25053a850a882a591a4a381a0819081a980 box17503_0_gram333_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x829192319180218082103210219891a482a393a290529281a321a980958021803210a28591a492a3a253906260529381908182a0a9802180a250 box17503_0_gram333_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x829192319180218082103210219891a482a393a290529281a321a980958021803210a28591a492a3a253 box17503_0_gram333_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x829192319180218082103210219891a482a393a290529281a321 box17503_0_gram333_run24_eq (box17503_0_gram333_run32_eq))))

def box17503_0_gram333 : Tree 11 := .close 37 0x829192319180218082103210219891a482a393a290529281a321a980958021803210a28591a492a3a253906260529381908182a0a9802180a25053a850a882a591a4a381a0819081a980
private theorem box17503_0_gram333_checked : box17503_0_gram333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram332_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram333_run (by decide +kernel)

private def box17503_0_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram332_right.bind (run row17503Orientation.signs 8 0x90a29052928190812180a920a985a285928591a4a94395439062605254a14381908184a082a0a2502150a310431053a851a850a851a454a340a1a3819381a081))).map Grid.toRows)
private def box17503_0_gram334_run0 : Option (Grid 11) := box17503_0_gram334_run0Rows.map Grid.ofRows
private theorem box17503_0_gram334_run0_eq : (box17503_0_gram332_right.bind (run row17503Orientation.signs 8 0x90a29052928190812180a920a985a285928591a4a94395439062605254a14381908184a082a0a2502150a310431053a851a850a851a454a340a1a3819381a081)) = box17503_0_gram334_run0 := by decide +kernel

private def box17503_0_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram334_run0.bind (run row17503Orientation.signs 8 0x90a29052928190812180a920a985a285928591a4a94395439062605254a14381908184a082a0a2502150a310431053a8))).map Grid.toRows)
private def box17503_0_gram334_run8 : Option (Grid 11) := box17503_0_gram334_run8Rows.map Grid.ofRows
private theorem box17503_0_gram334_run8_eq : (box17503_0_gram334_run0.bind (run row17503Orientation.signs 8 0x90a29052928190812180a920a985a285928591a4a94395439062605254a14381908184a082a0a2502150a310431053a8)) = box17503_0_gram334_run8 := by decide +kernel

private def box17503_0_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram334_run8.bind (run row17503Orientation.signs 8 0x90a29052928190812180a920a985a285928591a4a94395439062605254a14381))).map Grid.toRows)
private def box17503_0_gram334_run16 : Option (Grid 11) := box17503_0_gram334_run16Rows.map Grid.ofRows
private theorem box17503_0_gram334_run16_eq : (box17503_0_gram334_run8.bind (run row17503Orientation.signs 8 0x90a29052928190812180a920a985a285928591a4a94395439062605254a14381)) = box17503_0_gram334_run16 := by decide +kernel

private def box17503_0_gram334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram334_run16.bind (run row17503Orientation.signs 8 0x90a29052928190812180a920a985a285))).map Grid.toRows)
private def box17503_0_gram334_run24 : Option (Grid 11) := box17503_0_gram334_run24Rows.map Grid.ofRows
private theorem box17503_0_gram334_run24_eq : (box17503_0_gram334_run16.bind (run row17503Orientation.signs 8 0x90a29052928190812180a920a985a285)) = box17503_0_gram334_run24 := by decide +kernel

private theorem box17503_0_gram334_run : box17503_0_gram332_right.bind (run row17503Orientation.signs 32 0x90a29052928190812180a920a985a285928591a4a94395439062605254a14381908184a082a0a2502150a310431053a851a850a851a454a340a1a3819381a081) = box17503_0_gram334_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x90a29052928190812180a920a985a285928591a4a94395439062605254a14381908184a082a0a2502150a310431053a851a850a851a454a340a1a3819381a081 box17503_0_gram334_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x90a29052928190812180a920a985a285928591a4a94395439062605254a14381908184a082a0a2502150a310431053a8 box17503_0_gram334_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x90a29052928190812180a920a985a285928591a4a94395439062605254a14381 box17503_0_gram334_run16_eq (box17503_0_gram334_run24_eq)))

def box17503_0_gram334 : Tree 11 := .close 32 0x90a29052928190812180a920a985a285928591a4a94395439062605254a14381908184a082a0a2502150a310431053a851a850a851a454a340a1a3819381a081
private theorem box17503_0_gram334_checked : box17503_0_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram332_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram334_run (by decide +kernel)

def box17503_0_gram332 : Tree 11 := .split 17 0x91a4a98090819041431091a454a1a981408153a891a451a484a1a981a381a041a031 8 10 (-103602928984983) box17503_0_gram333 box17503_0_gram334
private theorem box17503_0_gram332_checked : box17503_0_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram330_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram332_run box17503_0_gram332_left_eq box17503_0_gram332_right_eq box17503_0_gram333_checked box17503_0_gram334_checked

def box17503_0_gram330 : Tree 11 := .split 2 0x91a48031 1 10 (181641217566152) box17503_0_gram331 box17503_0_gram332
private theorem box17503_0_gram330_checked : box17503_0_gram330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram328_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram330_run box17503_0_gram330_left_eq box17503_0_gram330_right_eq box17503_0_gram331_checked box17503_0_gram332_checked

def box17503_0_gram328 : Tree 11 := .split 0 0x0 1 8 (68951038566423) box17503_0_gram329 box17503_0_gram330
private theorem box17503_0_gram328_checked : box17503_0_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram324_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram328_run box17503_0_gram328_left_eq box17503_0_gram328_right_eq box17503_0_gram329_checked box17503_0_gram330_checked

def box17503_0_gram324 : Tree 11 := .split 1 0xa041 8 10 (-116609310415178) box17503_0_gram325 box17503_0_gram328
private theorem box17503_0_gram324_checked : box17503_0_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram312_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram324_run box17503_0_gram324_left_eq box17503_0_gram324_right_eq box17503_0_gram325_checked box17503_0_gram328_checked

def box17503_0_gram312 : Tree 11 := .split 1 0x8031 1 10 (168634836135957) box17503_0_gram313 box17503_0_gram324
private theorem box17503_0_gram312_checked : box17503_0_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram304_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram312_run box17503_0_gram312_left_eq box17503_0_gram312_right_eq box17503_0_gram313_checked box17503_0_gram324_checked

def box17503_0_gram304 : Tree 11 := .split 0 0x0 1 8 (43811726480438) box17503_0_gram305 box17503_0_gram312
theorem box17503_0_gram304_checked : box17503_0_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram288_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram304_run box17503_0_gram304_left_eq box17503_0_gram304_right_eq box17503_0_gram305_checked box17503_0_gram312_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
