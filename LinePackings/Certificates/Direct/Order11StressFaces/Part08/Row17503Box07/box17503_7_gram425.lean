module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram425_run : box17503_7_gram399_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram399_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram399_right

private def box17503_7_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram399_right 0 0 1 8 (50300022876450) false).map Grid.toRows)
private def box17503_7_gram425_left : Option (Grid 11) := box17503_7_gram425_leftRows.map Grid.ofRows
private theorem box17503_7_gram425_left_eq : splitChild? row17503Orientation.signs box17503_7_gram399_right 0 0 1 8 (50300022876450) false = box17503_7_gram425_left := by decide +kernel

private def box17503_7_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram399_right 0 0 1 8 (50300022876450) true).map Grid.toRows)
private def box17503_7_gram425_right : Option (Grid 11) := box17503_7_gram425_rightRows.map Grid.ofRows
private theorem box17503_7_gram425_right_eq : splitChild? row17503Orientation.signs box17503_7_gram399_right 0 0 1 8 (50300022876450) true = box17503_7_gram425_right := by decide +kernel

private def box17503_7_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram425_left.bind (run row17503Orientation.signs 2 0x70818731))).map Grid.toRows)
private def box17503_7_gram426_run0 : Option (Grid 11) := box17503_7_gram426_run0Rows.map Grid.ofRows
private theorem box17503_7_gram426_run0_eq : (box17503_7_gram425_left.bind (run row17503Orientation.signs 2 0x70818731)) = box17503_7_gram426_run0 := by decide +kernel

private theorem box17503_7_gram426_run : box17503_7_gram425_left.bind (run row17503Orientation.signs 2 0x70818731) = box17503_7_gram426_run0 :=
  box17503_7_gram426_run0_eq

private def box17503_7_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram426_run0 0 0 1 10 (121628468289456) false).map Grid.toRows)
private def box17503_7_gram426_left : Option (Grid 11) := box17503_7_gram426_leftRows.map Grid.ofRows
private theorem box17503_7_gram426_left_eq : splitChild? row17503Orientation.signs box17503_7_gram426_run0 0 0 1 10 (121628468289456) false = box17503_7_gram426_left := by decide +kernel

private def box17503_7_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram426_run0 0 0 1 10 (121628468289456) true).map Grid.toRows)
private def box17503_7_gram426_right : Option (Grid 11) := box17503_7_gram426_rightRows.map Grid.ofRows
private theorem box17503_7_gram426_right_eq : splitChild? row17503Orientation.signs box17503_7_gram426_run0 0 0 1 10 (121628468289456) true = box17503_7_gram426_right := by decide +kernel

private def box17503_7_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram426_left.bind (run row17503Orientation.signs 3 0xa18787a1a871))).map Grid.toRows)
private def box17503_7_gram427_run0 : Option (Grid 11) := box17503_7_gram427_run0Rows.map Grid.ofRows
private theorem box17503_7_gram427_run0_eq : (box17503_7_gram426_left.bind (run row17503Orientation.signs 3 0xa18787a1a871)) = box17503_7_gram427_run0 := by decide +kernel

private theorem box17503_7_gram427_run : box17503_7_gram426_left.bind (run row17503Orientation.signs 3 0xa18787a1a871) = box17503_7_gram427_run0 :=
  box17503_7_gram427_run0_eq

def box17503_7_gram427 : Tree 11 := .close 3 0xa18787a1a871
private theorem box17503_7_gram427_checked : box17503_7_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram426_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram427_run (by decide +kernel)

private def box17503_7_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram426_right.bind (run row17503Orientation.signs 8 0x809490629281927180419231403184a082a032a0213043103210a285938491846084978180418431403184a0213043108210321043814081867190418041843184a021a0a310431061a440a1a081a071a041))).map Grid.toRows)
private def box17503_7_gram428_run0 : Option (Grid 11) := box17503_7_gram428_run0Rows.map Grid.ofRows
private theorem box17503_7_gram428_run0_eq : (box17503_7_gram426_right.bind (run row17503Orientation.signs 8 0x809490629281927180419231403184a082a032a0213043103210a285938491846084978180418431403184a0213043108210321043814081867190418041843184a021a0a310431061a440a1a081a071a041)) = box17503_7_gram428_run0 := by decide +kernel

private def box17503_7_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram428_run0.bind (run row17503Orientation.signs 8 0x809490629281927180419231403184a082a032a0213043103210a285938491846084978180418431403184a0213043108210321043814081867190418041843184a0))).map Grid.toRows)
private def box17503_7_gram428_run8 : Option (Grid 11) := box17503_7_gram428_run8Rows.map Grid.ofRows
private theorem box17503_7_gram428_run8_eq : (box17503_7_gram428_run0.bind (run row17503Orientation.signs 8 0x809490629281927180419231403184a082a032a0213043103210a285938491846084978180418431403184a0213043108210321043814081867190418041843184a0)) = box17503_7_gram428_run8 := by decide +kernel

private def box17503_7_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram428_run8.bind (run row17503Orientation.signs 8 0x809490629281927180419231403184a082a032a0213043103210a285938491846084978180418431403184a0213043108210))).map Grid.toRows)
private def box17503_7_gram428_run16 : Option (Grid 11) := box17503_7_gram428_run16Rows.map Grid.ofRows
private theorem box17503_7_gram428_run16_eq : (box17503_7_gram428_run8.bind (run row17503Orientation.signs 8 0x809490629281927180419231403184a082a032a0213043103210a285938491846084978180418431403184a0213043108210)) = box17503_7_gram428_run16 := by decide +kernel

private def box17503_7_gram428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram428_run16.bind (run row17503Orientation.signs 8 0x809490629281927180419231403184a082a032a0213043103210a285938491846084))).map Grid.toRows)
private def box17503_7_gram428_run24 : Option (Grid 11) := box17503_7_gram428_run24Rows.map Grid.ofRows
private theorem box17503_7_gram428_run24_eq : (box17503_7_gram428_run16.bind (run row17503Orientation.signs 8 0x809490629281927180419231403184a082a032a0213043103210a285938491846084)) = box17503_7_gram428_run24 := by decide +kernel

private def box17503_7_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram428_run24.bind (run row17503Orientation.signs 8 0x809490629281927180419231403184a082a0))).map Grid.toRows)
private def box17503_7_gram428_run32 : Option (Grid 11) := box17503_7_gram428_run32Rows.map Grid.ofRows
private theorem box17503_7_gram428_run32_eq : (box17503_7_gram428_run24.bind (run row17503Orientation.signs 8 0x809490629281927180419231403184a082a0)) = box17503_7_gram428_run32 := by decide +kernel

private def box17503_7_gram428_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram428_run32.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_7_gram428_run40 : Option (Grid 11) := box17503_7_gram428_run40Rows.map Grid.ofRows
private theorem box17503_7_gram428_run40_eq : (box17503_7_gram428_run32.bind (run row17503Orientation.signs 1 0x8094)) = box17503_7_gram428_run40 := by decide +kernel

private theorem box17503_7_gram428_run : box17503_7_gram426_right.bind (run row17503Orientation.signs 41 0x809490629281927180419231403184a082a032a0213043103210a285938491846084978180418431403184a0213043108210321043814081867190418041843184a021a0a310431061a440a1a081a071a041) = box17503_7_gram428_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x809490629281927180419231403184a082a032a0213043103210a285938491846084978180418431403184a0213043108210321043814081867190418041843184a021a0a310431061a440a1a081a071a041 box17503_7_gram428_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x809490629281927180419231403184a082a032a0213043103210a285938491846084978180418431403184a0213043108210321043814081867190418041843184a0 box17503_7_gram428_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x809490629281927180419231403184a082a032a0213043103210a285938491846084978180418431403184a0213043108210 box17503_7_gram428_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x809490629281927180419231403184a082a032a0213043103210a285938491846084 box17503_7_gram428_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x809490629281927180419231403184a082a0 box17503_7_gram428_run32_eq (box17503_7_gram428_run40_eq)))))

def box17503_7_gram428 : Tree 11 := .close 41 0x809490629281927180419231403184a082a032a0213043103210a285938491846084978180418431403184a0213043108210321043814081867190418041843184a021a0a310431061a440a1a081a071a041
private theorem box17503_7_gram428_checked : box17503_7_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram426_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram428_run (by decide +kernel)

def box17503_7_gram426 : Tree 11 := .split 2 0x70818731 1 10 (121628468289456) box17503_7_gram427 box17503_7_gram428
private theorem box17503_7_gram426_checked : box17503_7_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram425_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram426_run box17503_7_gram426_left_eq box17503_7_gram426_right_eq box17503_7_gram427_checked box17503_7_gram428_checked

private def box17503_7_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram425_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram429_run0 : Option (Grid 11) := box17503_7_gram429_run0Rows.map Grid.ofRows
private theorem box17503_7_gram429_run0_eq : (box17503_7_gram425_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram429_run0 := by decide +kernel

private theorem box17503_7_gram429_run : box17503_7_gram425_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram429_run0 :=
  box17503_7_gram429_run0_eq

private def box17503_7_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram429_run0 0 0 1 10 (121628468289456) false).map Grid.toRows)
private def box17503_7_gram429_left : Option (Grid 11) := box17503_7_gram429_leftRows.map Grid.ofRows
private theorem box17503_7_gram429_left_eq : splitChild? row17503Orientation.signs box17503_7_gram429_run0 0 0 1 10 (121628468289456) false = box17503_7_gram429_left := by decide +kernel

private def box17503_7_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram429_run0 0 0 1 10 (121628468289456) true).map Grid.toRows)
private def box17503_7_gram429_right : Option (Grid 11) := box17503_7_gram429_rightRows.map Grid.ofRows
private theorem box17503_7_gram429_right_eq : splitChild? row17503Orientation.signs box17503_7_gram429_run0 0 0 1 10 (121628468289456) true = box17503_7_gram429_right := by decide +kernel

private def box17503_7_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram429_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_7_gram430_run0 : Option (Grid 11) := box17503_7_gram430_run0Rows.map Grid.ofRows
private theorem box17503_7_gram430_run0_eq : (box17503_7_gram429_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_7_gram430_run0 := by decide +kernel

private theorem box17503_7_gram430_run : box17503_7_gram429_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_7_gram430_run0 :=
  box17503_7_gram430_run0_eq

private def box17503_7_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram430_run0 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram430_left : Option (Grid 11) := box17503_7_gram430_leftRows.map Grid.ofRows
private theorem box17503_7_gram430_left_eq : splitChild? row17503Orientation.signs box17503_7_gram430_run0 0 0 8 10 (-121628468289458) false = box17503_7_gram430_left := by decide +kernel

private def box17503_7_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram430_run0 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram430_right : Option (Grid 11) := box17503_7_gram430_rightRows.map Grid.ofRows
private theorem box17503_7_gram430_right_eq : splitChild? row17503Orientation.signs box17503_7_gram430_run0 0 0 8 10 (-121628468289458) true = box17503_7_gram430_right := by decide +kernel

private def box17503_7_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram430_left.bind (run row17503Orientation.signs 6 0xa081a041408182a5a28584a1))).map Grid.toRows)
private def box17503_7_gram431_run0 : Option (Grid 11) := box17503_7_gram431_run0Rows.map Grid.ofRows
private theorem box17503_7_gram431_run0_eq : (box17503_7_gram430_left.bind (run row17503Orientation.signs 6 0xa081a041408182a5a28584a1)) = box17503_7_gram431_run0 := by decide +kernel

private theorem box17503_7_gram431_run : box17503_7_gram430_left.bind (run row17503Orientation.signs 6 0xa081a041408182a5a28584a1) = box17503_7_gram431_run0 :=
  box17503_7_gram431_run0_eq

private def box17503_7_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram431_run0 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram431_left : Option (Grid 11) := box17503_7_gram431_leftRows.map Grid.ofRows
private theorem box17503_7_gram431_left_eq : splitChild? row17503Orientation.signs box17503_7_gram431_run0 0 0 1 8 (74859461473427) false = box17503_7_gram431_left := by decide +kernel

private def box17503_7_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram431_run0 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram431_right : Option (Grid 11) := box17503_7_gram431_rightRows.map Grid.ofRows
private theorem box17503_7_gram431_right_eq : splitChild? row17503Orientation.signs box17503_7_gram431_run0 0 0 1 8 (74859461473427) true = box17503_7_gram431_right := by decide +kernel

private def box17503_7_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram431_left.bind (run row17503Orientation.signs 8 0x108380a2a082a28582a1a08180312180))).map Grid.toRows)
private def box17503_7_gram432_run0 : Option (Grid 11) := box17503_7_gram432_run0Rows.map Grid.ofRows
private theorem box17503_7_gram432_run0_eq : (box17503_7_gram431_left.bind (run row17503Orientation.signs 8 0x108380a2a082a28582a1a08180312180)) = box17503_7_gram432_run0 := by decide +kernel

private theorem box17503_7_gram432_run : box17503_7_gram431_left.bind (run row17503Orientation.signs 8 0x108380a2a082a28582a1a08180312180) = box17503_7_gram432_run0 :=
  box17503_7_gram432_run0_eq

def box17503_7_gram432 : Tree 11 := .close 8 0x108380a2a082a28582a1a08180312180
private theorem box17503_7_gram432_checked : box17503_7_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram431_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram432_run (by decide +kernel)

private def box17503_7_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram431_right.bind (run row17503Orientation.signs 8 0xa9219180a940a920219821a77296a2859762905272a1a281928182a095802180a28592a4918490848254904184a0a980428042109184408184a0218050a84081803184a0))).map Grid.toRows)
private def box17503_7_gram433_run0 : Option (Grid 11) := box17503_7_gram433_run0Rows.map Grid.ofRows
private theorem box17503_7_gram433_run0_eq : (box17503_7_gram431_right.bind (run row17503Orientation.signs 8 0xa9219180a940a920219821a77296a2859762905272a1a281928182a095802180a28592a4918490848254904184a0a980428042109184408184a0218050a84081803184a0)) = box17503_7_gram433_run0 := by decide +kernel

private def box17503_7_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram433_run0.bind (run row17503Orientation.signs 8 0xa9219180a940a920219821a77296a2859762905272a1a281928182a095802180a28592a4918490848254904184a0a98042804210))).map Grid.toRows)
private def box17503_7_gram433_run8 : Option (Grid 11) := box17503_7_gram433_run8Rows.map Grid.ofRows
private theorem box17503_7_gram433_run8_eq : (box17503_7_gram433_run0.bind (run row17503Orientation.signs 8 0xa9219180a940a920219821a77296a2859762905272a1a281928182a095802180a28592a4918490848254904184a0a98042804210)) = box17503_7_gram433_run8 := by decide +kernel

private def box17503_7_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram433_run8.bind (run row17503Orientation.signs 8 0xa9219180a940a920219821a77296a2859762905272a1a281928182a095802180a28592a4))).map Grid.toRows)
private def box17503_7_gram433_run16 : Option (Grid 11) := box17503_7_gram433_run16Rows.map Grid.ofRows
private theorem box17503_7_gram433_run16_eq : (box17503_7_gram433_run8.bind (run row17503Orientation.signs 8 0xa9219180a940a920219821a77296a2859762905272a1a281928182a095802180a28592a4)) = box17503_7_gram433_run16 := by decide +kernel

private def box17503_7_gram433_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram433_run16.bind (run row17503Orientation.signs 8 0xa9219180a940a920219821a77296a28597629052))).map Grid.toRows)
private def box17503_7_gram433_run24 : Option (Grid 11) := box17503_7_gram433_run24Rows.map Grid.ofRows
private theorem box17503_7_gram433_run24_eq : (box17503_7_gram433_run16.bind (run row17503Orientation.signs 8 0xa9219180a940a920219821a77296a28597629052)) = box17503_7_gram433_run24 := by decide +kernel

private def box17503_7_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram433_run24.bind (run row17503Orientation.signs 2 0xa9219180))).map Grid.toRows)
private def box17503_7_gram433_run32 : Option (Grid 11) := box17503_7_gram433_run32Rows.map Grid.ofRows
private theorem box17503_7_gram433_run32_eq : (box17503_7_gram433_run24.bind (run row17503Orientation.signs 2 0xa9219180)) = box17503_7_gram433_run32 := by decide +kernel

private theorem box17503_7_gram433_run : box17503_7_gram431_right.bind (run row17503Orientation.signs 34 0xa9219180a940a920219821a77296a2859762905272a1a281928182a095802180a28592a4918490848254904184a0a980428042109184408184a0218050a84081803184a0) = box17503_7_gram433_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa9219180a940a920219821a77296a2859762905272a1a281928182a095802180a28592a4918490848254904184a0a980428042109184408184a0218050a84081803184a0 box17503_7_gram433_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa9219180a940a920219821a77296a2859762905272a1a281928182a095802180a28592a4918490848254904184a0a98042804210 box17503_7_gram433_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa9219180a940a920219821a77296a2859762905272a1a281928182a095802180a28592a4 box17503_7_gram433_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa9219180a940a920219821a77296a28597629052 box17503_7_gram433_run24_eq (box17503_7_gram433_run32_eq))))

def box17503_7_gram433 : Tree 11 := .close 34 0xa9219180a940a920219821a77296a2859762905272a1a281928182a095802180a28592a4918490848254904184a0a980428042109184408184a0218050a84081803184a0
private theorem box17503_7_gram433_checked : box17503_7_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram431_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram433_run (by decide +kernel)

def box17503_7_gram431 : Tree 11 := .split 6 0xa081a041408182a5a28584a1 1 8 (74859461473427) box17503_7_gram432 box17503_7_gram433
private theorem box17503_7_gram431_checked : box17503_7_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram430_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram431_run box17503_7_gram431_left_eq box17503_7_gram431_right_eq box17503_7_gram432_checked box17503_7_gram433_checked

private def box17503_7_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram430_right.bind (run row17503Orientation.signs 4 0x9041408184a0a081))).map Grid.toRows)
private def box17503_7_gram434_run0 : Option (Grid 11) := box17503_7_gram434_run0Rows.map Grid.ofRows
private theorem box17503_7_gram434_run0_eq : (box17503_7_gram430_right.bind (run row17503Orientation.signs 4 0x9041408184a0a081)) = box17503_7_gram434_run0 := by decide +kernel

private theorem box17503_7_gram434_run : box17503_7_gram430_right.bind (run row17503Orientation.signs 4 0x9041408184a0a081) = box17503_7_gram434_run0 :=
  box17503_7_gram434_run0_eq

private def box17503_7_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram434_run0 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram434_left : Option (Grid 11) := box17503_7_gram434_leftRows.map Grid.ofRows
private theorem box17503_7_gram434_left_eq : splitChild? row17503Orientation.signs box17503_7_gram434_run0 0 0 1 8 (74859461473427) false = box17503_7_gram434_left := by decide +kernel

private def box17503_7_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram434_run0 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram434_right : Option (Grid 11) := box17503_7_gram434_rightRows.map Grid.ofRows
private theorem box17503_7_gram434_right_eq : splitChild? row17503Orientation.signs box17503_7_gram434_run0 0 0 1 8 (74859461473427) true = box17503_7_gram434_right := by decide +kernel

private def box17503_7_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram434_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_7_gram435_run0 : Option (Grid 11) := box17503_7_gram435_run0Rows.map Grid.ofRows
private theorem box17503_7_gram435_run0_eq : (box17503_7_gram434_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_7_gram435_run0 := by decide +kernel

private theorem box17503_7_gram435_run : box17503_7_gram434_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_7_gram435_run0 :=
  box17503_7_gram435_run0_eq

def box17503_7_gram435 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_7_gram435_checked : box17503_7_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram434_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram435_run (by decide +kernel)

private def box17503_7_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram434_right.bind (run row17503Orientation.signs 3 0x408184a08031))).map Grid.toRows)
private def box17503_7_gram436_run0 : Option (Grid 11) := box17503_7_gram436_run0Rows.map Grid.ofRows
private theorem box17503_7_gram436_run0_eq : (box17503_7_gram434_right.bind (run row17503Orientation.signs 3 0x408184a08031)) = box17503_7_gram436_run0 := by decide +kernel

private theorem box17503_7_gram436_run : box17503_7_gram434_right.bind (run row17503Orientation.signs 3 0x408184a08031) = box17503_7_gram436_run0 :=
  box17503_7_gram436_run0_eq

private def box17503_7_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram436_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram436_left : Option (Grid 11) := box17503_7_gram436_leftRows.map Grid.ofRows
private theorem box17503_7_gram436_left_eq : splitChild? row17503Orientation.signs box17503_7_gram436_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram436_left := by decide +kernel

private def box17503_7_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram436_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram436_right : Option (Grid 11) := box17503_7_gram436_rightRows.map Grid.ofRows
private theorem box17503_7_gram436_right_eq : splitChild? row17503Orientation.signs box17503_7_gram436_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram436_right := by decide +kernel

private def box17503_7_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram436_left.bind (run row17503Orientation.signs 8 0x90529281923182a09580218082703270a2502150723051a870a850a8a08791849084817350a287a1938184a082a5918487a3a381408184a0))).map Grid.toRows)
private def box17503_7_gram437_run0 : Option (Grid 11) := box17503_7_gram437_run0Rows.map Grid.ofRows
private theorem box17503_7_gram437_run0_eq : (box17503_7_gram436_left.bind (run row17503Orientation.signs 8 0x90529281923182a09580218082703270a2502150723051a870a850a8a08791849084817350a287a1938184a082a5918487a3a381408184a0)) = box17503_7_gram437_run0 := by decide +kernel

private def box17503_7_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram437_run0.bind (run row17503Orientation.signs 8 0x90529281923182a09580218082703270a2502150723051a870a850a8a08791849084817350a287a1))).map Grid.toRows)
private def box17503_7_gram437_run8 : Option (Grid 11) := box17503_7_gram437_run8Rows.map Grid.ofRows
private theorem box17503_7_gram437_run8_eq : (box17503_7_gram437_run0.bind (run row17503Orientation.signs 8 0x90529281923182a09580218082703270a2502150723051a870a850a8a08791849084817350a287a1)) = box17503_7_gram437_run8 := by decide +kernel

private def box17503_7_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram437_run8.bind (run row17503Orientation.signs 8 0x90529281923182a09580218082703270a2502150723051a8))).map Grid.toRows)
private def box17503_7_gram437_run16 : Option (Grid 11) := box17503_7_gram437_run16Rows.map Grid.ofRows
private theorem box17503_7_gram437_run16_eq : (box17503_7_gram437_run8.bind (run row17503Orientation.signs 8 0x90529281923182a09580218082703270a2502150723051a8)) = box17503_7_gram437_run16 := by decide +kernel

private def box17503_7_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram437_run16.bind (run row17503Orientation.signs 4 0x90529281923182a0))).map Grid.toRows)
private def box17503_7_gram437_run24 : Option (Grid 11) := box17503_7_gram437_run24Rows.map Grid.ofRows
private theorem box17503_7_gram437_run24_eq : (box17503_7_gram437_run16.bind (run row17503Orientation.signs 4 0x90529281923182a0)) = box17503_7_gram437_run24 := by decide +kernel

private theorem box17503_7_gram437_run : box17503_7_gram436_left.bind (run row17503Orientation.signs 28 0x90529281923182a09580218082703270a2502150723051a870a850a8a08791849084817350a287a1938184a082a5918487a3a381408184a0) = box17503_7_gram437_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90529281923182a09580218082703270a2502150723051a870a850a8a08791849084817350a287a1938184a082a5918487a3a381408184a0 box17503_7_gram437_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90529281923182a09580218082703270a2502150723051a870a850a8a08791849084817350a287a1 box17503_7_gram437_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90529281923182a09580218082703270a2502150723051a8 box17503_7_gram437_run16_eq (box17503_7_gram437_run24_eq)))

def box17503_7_gram437 : Tree 11 := .close 28 0x90529281923182a09580218082703270a2502150723051a870a850a8a08791849084817350a287a1938184a082a5918487a3a381408184a0
private theorem box17503_7_gram437_checked : box17503_7_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram436_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram437_run (by decide +kernel)

private def box17503_7_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram436_right.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572857183817350a297a187a175a182a1a9819781a251873121a075a871a851a870a8918487a3a381a08184a0))).map Grid.toRows)
private def box17503_7_gram438_run0 : Option (Grid 11) := box17503_7_gram438_run0Rows.map Grid.ofRows
private theorem box17503_7_gram438_run0_eq : (box17503_7_gram436_right.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572857183817350a297a187a175a182a1a9819781a251873121a075a871a851a870a8918487a3a381a08184a0)) = box17503_7_gram438_run0 := by decide +kernel

private def box17503_7_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram438_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572857183817350a297a187a175a182a1a9819781a251873121a075a8))).map Grid.toRows)
private def box17503_7_gram438_run8 : Option (Grid 11) := box17503_7_gram438_run8Rows.map Grid.ofRows
private theorem box17503_7_gram438_run8_eq : (box17503_7_gram438_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572857183817350a297a187a175a182a1a9819781a251873121a075a8)) = box17503_7_gram438_run8 := by decide +kernel

private def box17503_7_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram438_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572857183817350a297a187a1))).map Grid.toRows)
private def box17503_7_gram438_run16 : Option (Grid 11) := box17503_7_gram438_run16Rows.map Grid.ofRows
private theorem box17503_7_gram438_run16_eq : (box17503_7_gram438_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572857183817350a297a187a1)) = box17503_7_gram438_run16 := by decide +kernel

private def box17503_7_gram438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram438_run16.bind (run row17503Orientation.signs 5 0x521021a950a85187a087))).map Grid.toRows)
private def box17503_7_gram438_run24 : Option (Grid 11) := box17503_7_gram438_run24Rows.map Grid.ofRows
private theorem box17503_7_gram438_run24_eq : (box17503_7_gram438_run16.bind (run row17503Orientation.signs 5 0x521021a950a85187a087)) = box17503_7_gram438_run24 := by decide +kernel

private theorem box17503_7_gram438_run : box17503_7_gram436_right.bind (run row17503Orientation.signs 29 0x521021a950a85187a0879276a28572857183817350a297a187a175a182a1a9819781a251873121a075a871a851a870a8918487a3a381a08184a0) = box17503_7_gram438_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x521021a950a85187a0879276a28572857183817350a297a187a175a182a1a9819781a251873121a075a871a851a870a8918487a3a381a08184a0 box17503_7_gram438_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x521021a950a85187a0879276a28572857183817350a297a187a175a182a1a9819781a251873121a075a8 box17503_7_gram438_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x521021a950a85187a0879276a28572857183817350a297a187a1 box17503_7_gram438_run16_eq (box17503_7_gram438_run24_eq)))

def box17503_7_gram438 : Tree 11 := .close 29 0x521021a950a85187a0879276a28572857183817350a297a187a175a182a1a9819781a251873121a075a871a851a870a8918487a3a381a08184a0
private theorem box17503_7_gram438_checked : box17503_7_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram436_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram438_run (by decide +kernel)

def box17503_7_gram436 : Tree 11 := .split 3 0x408184a08031 8 10 (-108957103927982) box17503_7_gram437 box17503_7_gram438
private theorem box17503_7_gram436_checked : box17503_7_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram434_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram436_run box17503_7_gram436_left_eq box17503_7_gram436_right_eq box17503_7_gram437_checked box17503_7_gram438_checked

def box17503_7_gram434 : Tree 11 := .split 4 0x9041408184a0a081 1 8 (74859461473427) box17503_7_gram435 box17503_7_gram436
private theorem box17503_7_gram434_checked : box17503_7_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram430_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram434_run box17503_7_gram434_left_eq box17503_7_gram434_right_eq box17503_7_gram435_checked box17503_7_gram436_checked

def box17503_7_gram430 : Tree 11 := .split 3 0xa041408184a1 8 10 (-121628468289458) box17503_7_gram431 box17503_7_gram434
private theorem box17503_7_gram430_checked : box17503_7_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram429_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram430_run box17503_7_gram430_left_eq box17503_7_gram430_right_eq box17503_7_gram431_checked box17503_7_gram434_checked

private def box17503_7_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram429_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_7_gram439_run0 : Option (Grid 11) := box17503_7_gram439_run0Rows.map Grid.ofRows
private theorem box17503_7_gram439_run0_eq : (box17503_7_gram429_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_7_gram439_run0 := by decide +kernel

private theorem box17503_7_gram439_run : box17503_7_gram429_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_7_gram439_run0 :=
  box17503_7_gram439_run0_eq

private def box17503_7_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram439_run0 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram439_left : Option (Grid 11) := box17503_7_gram439_leftRows.map Grid.ofRows
private theorem box17503_7_gram439_left_eq : splitChild? row17503Orientation.signs box17503_7_gram439_run0 0 0 8 10 (-121628468289458) false = box17503_7_gram439_left := by decide +kernel

private def box17503_7_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram439_run0 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram439_right : Option (Grid 11) := box17503_7_gram439_rightRows.map Grid.ofRows
private theorem box17503_7_gram439_right_eq : splitChild? row17503Orientation.signs box17503_7_gram439_run0 0 0 8 10 (-121628468289458) true = box17503_7_gram439_right := by decide +kernel

private def box17503_7_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram439_left.bind (run row17503Orientation.signs 5 0xa041408182a5a28584a1))).map Grid.toRows)
private def box17503_7_gram440_run0 : Option (Grid 11) := box17503_7_gram440_run0Rows.map Grid.ofRows
private theorem box17503_7_gram440_run0_eq : (box17503_7_gram439_left.bind (run row17503Orientation.signs 5 0xa041408182a5a28584a1)) = box17503_7_gram440_run0 := by decide +kernel

private theorem box17503_7_gram440_run : box17503_7_gram439_left.bind (run row17503Orientation.signs 5 0xa041408182a5a28584a1) = box17503_7_gram440_run0 :=
  box17503_7_gram440_run0_eq

private def box17503_7_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram440_run0 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram440_left : Option (Grid 11) := box17503_7_gram440_leftRows.map Grid.ofRows
private theorem box17503_7_gram440_left_eq : splitChild? row17503Orientation.signs box17503_7_gram440_run0 0 0 1 8 (74859461473427) false = box17503_7_gram440_left := by decide +kernel

private def box17503_7_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram440_run0 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram440_right : Option (Grid 11) := box17503_7_gram440_rightRows.map Grid.ofRows
private theorem box17503_7_gram440_right_eq : splitChild? row17503Orientation.signs box17503_7_gram440_run0 0 0 1 8 (74859461473427) true = box17503_7_gram440_right := by decide +kernel

private def box17503_7_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram440_left.bind (run row17503Orientation.signs 8 0xa921a28091802180a940a2859184825490529281924184a0a980958042804210918490844081904184a0218050a850a2a08140818031))).map Grid.toRows)
private def box17503_7_gram441_run0 : Option (Grid 11) := box17503_7_gram441_run0Rows.map Grid.ofRows
private theorem box17503_7_gram441_run0_eq : (box17503_7_gram440_left.bind (run row17503Orientation.signs 8 0xa921a28091802180a940a2859184825490529281924184a0a980958042804210918490844081904184a0218050a850a2a08140818031)) = box17503_7_gram441_run0 := by decide +kernel

private def box17503_7_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram441_run0.bind (run row17503Orientation.signs 8 0xa921a28091802180a940a2859184825490529281924184a0a980958042804210918490844081))).map Grid.toRows)
private def box17503_7_gram441_run8 : Option (Grid 11) := box17503_7_gram441_run8Rows.map Grid.ofRows
private theorem box17503_7_gram441_run8_eq : (box17503_7_gram441_run0.bind (run row17503Orientation.signs 8 0xa921a28091802180a940a2859184825490529281924184a0a980958042804210918490844081)) = box17503_7_gram441_run8 := by decide +kernel

private def box17503_7_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram441_run8.bind (run row17503Orientation.signs 8 0xa921a28091802180a940a28591848254905292819241))).map Grid.toRows)
private def box17503_7_gram441_run16 : Option (Grid 11) := box17503_7_gram441_run16Rows.map Grid.ofRows
private theorem box17503_7_gram441_run16_eq : (box17503_7_gram441_run8.bind (run row17503Orientation.signs 8 0xa921a28091802180a940a28591848254905292819241)) = box17503_7_gram441_run16 := by decide +kernel

private def box17503_7_gram441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram441_run16.bind (run row17503Orientation.signs 3 0xa921a2809180))).map Grid.toRows)
private def box17503_7_gram441_run24 : Option (Grid 11) := box17503_7_gram441_run24Rows.map Grid.ofRows
private theorem box17503_7_gram441_run24_eq : (box17503_7_gram441_run16.bind (run row17503Orientation.signs 3 0xa921a2809180)) = box17503_7_gram441_run24 := by decide +kernel

private theorem box17503_7_gram441_run : box17503_7_gram440_left.bind (run row17503Orientation.signs 27 0xa921a28091802180a940a2859184825490529281924184a0a980958042804210918490844081904184a0218050a850a2a08140818031) = box17503_7_gram441_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa921a28091802180a940a2859184825490529281924184a0a980958042804210918490844081904184a0218050a850a2a08140818031 box17503_7_gram441_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa921a28091802180a940a2859184825490529281924184a0a980958042804210918490844081 box17503_7_gram441_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa921a28091802180a940a28591848254905292819241 box17503_7_gram441_run16_eq (box17503_7_gram441_run24_eq)))

def box17503_7_gram441 : Tree 11 := .close 27 0xa921a28091802180a940a2859184825490529281924184a0a980958042804210918490844081904184a0218050a850a2a08140818031
private theorem box17503_7_gram441_checked : box17503_7_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram440_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram441_run (by decide +kernel)

private def box17503_7_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram440_right.bind (run row17503Orientation.signs 8 0x809490a2a0829062a285608486929281408184a082a02180a28592a182a0a980a285904182313210a081a041218040818031))).map Grid.toRows)
private def box17503_7_gram442_run0 : Option (Grid 11) := box17503_7_gram442_run0Rows.map Grid.ofRows
private theorem box17503_7_gram442_run0_eq : (box17503_7_gram440_right.bind (run row17503Orientation.signs 8 0x809490a2a0829062a285608486929281408184a082a02180a28592a182a0a980a285904182313210a081a041218040818031)) = box17503_7_gram442_run0 := by decide +kernel

private def box17503_7_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram442_run0.bind (run row17503Orientation.signs 8 0x809490a2a0829062a285608486929281408184a082a02180a28592a182a0a980a285))).map Grid.toRows)
private def box17503_7_gram442_run8 : Option (Grid 11) := box17503_7_gram442_run8Rows.map Grid.ofRows
private theorem box17503_7_gram442_run8_eq : (box17503_7_gram442_run0.bind (run row17503Orientation.signs 8 0x809490a2a0829062a285608486929281408184a082a02180a28592a182a0a980a285)) = box17503_7_gram442_run8 := by decide +kernel

private def box17503_7_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram442_run8.bind (run row17503Orientation.signs 8 0x809490a2a0829062a2856084869292814081))).map Grid.toRows)
private def box17503_7_gram442_run16 : Option (Grid 11) := box17503_7_gram442_run16Rows.map Grid.ofRows
private theorem box17503_7_gram442_run16_eq : (box17503_7_gram442_run8.bind (run row17503Orientation.signs 8 0x809490a2a0829062a2856084869292814081)) = box17503_7_gram442_run16 := by decide +kernel

private def box17503_7_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram442_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_7_gram442_run24 : Option (Grid 11) := box17503_7_gram442_run24Rows.map Grid.ofRows
private theorem box17503_7_gram442_run24_eq : (box17503_7_gram442_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_7_gram442_run24 := by decide +kernel

private theorem box17503_7_gram442_run : box17503_7_gram440_right.bind (run row17503Orientation.signs 25 0x809490a2a0829062a285608486929281408184a082a02180a28592a182a0a980a285904182313210a081a041218040818031) = box17503_7_gram442_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a2a0829062a285608486929281408184a082a02180a28592a182a0a980a285904182313210a081a041218040818031 box17503_7_gram442_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2a0829062a285608486929281408184a082a02180a28592a182a0a980a285 box17503_7_gram442_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2a0829062a2856084869292814081 box17503_7_gram442_run16_eq (box17503_7_gram442_run24_eq)))

def box17503_7_gram442 : Tree 11 := .close 25 0x809490a2a0829062a285608486929281408184a082a02180a28592a182a0a980a285904182313210a081a041218040818031
private theorem box17503_7_gram442_checked : box17503_7_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram440_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram442_run (by decide +kernel)

def box17503_7_gram440 : Tree 11 := .split 5 0xa041408182a5a28584a1 1 8 (74859461473427) box17503_7_gram441 box17503_7_gram442
private theorem box17503_7_gram440_checked : box17503_7_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram439_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram440_run box17503_7_gram440_left_eq box17503_7_gram440_right_eq box17503_7_gram441_checked box17503_7_gram442_checked

private def box17503_7_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram439_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_7_gram443_run0 : Option (Grid 11) := box17503_7_gram443_run0Rows.map Grid.ofRows
private theorem box17503_7_gram443_run0_eq : (box17503_7_gram439_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_7_gram443_run0 := by decide +kernel

private theorem box17503_7_gram443_run : box17503_7_gram439_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_7_gram443_run0 :=
  box17503_7_gram443_run0_eq

private def box17503_7_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram443_run0 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram443_left : Option (Grid 11) := box17503_7_gram443_leftRows.map Grid.ofRows
private theorem box17503_7_gram443_left_eq : splitChild? row17503Orientation.signs box17503_7_gram443_run0 0 0 1 8 (74859461473427) false = box17503_7_gram443_left := by decide +kernel

private def box17503_7_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram443_run0 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram443_right : Option (Grid 11) := box17503_7_gram443_rightRows.map Grid.ofRows
private theorem box17503_7_gram443_right_eq : splitChild? row17503Orientation.signs box17503_7_gram443_run0 0 0 1 8 (74859461473427) true = box17503_7_gram443_right := by decide +kernel

private def box17503_7_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram443_left.bind (run row17503Orientation.signs 8 0x90529281923182a032a021a09580a340a28593849184908443814081904184a082a0a25050a850a240a1a0818031))).map Grid.toRows)
private def box17503_7_gram444_run0 : Option (Grid 11) := box17503_7_gram444_run0Rows.map Grid.ofRows
private theorem box17503_7_gram444_run0_eq : (box17503_7_gram443_left.bind (run row17503Orientation.signs 8 0x90529281923182a032a021a09580a340a28593849184908443814081904184a082a0a25050a850a240a1a0818031)) = box17503_7_gram444_run0 := by decide +kernel

private def box17503_7_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram444_run0.bind (run row17503Orientation.signs 8 0x90529281923182a032a021a09580a340a285938491849084438140819041))).map Grid.toRows)
private def box17503_7_gram444_run8 : Option (Grid 11) := box17503_7_gram444_run8Rows.map Grid.ofRows
private theorem box17503_7_gram444_run8_eq : (box17503_7_gram444_run0.bind (run row17503Orientation.signs 8 0x90529281923182a032a021a09580a340a285938491849084438140819041)) = box17503_7_gram444_run8 := by decide +kernel

private def box17503_7_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram444_run8.bind (run row17503Orientation.signs 7 0x90529281923182a032a021a09580))).map Grid.toRows)
private def box17503_7_gram444_run16 : Option (Grid 11) := box17503_7_gram444_run16Rows.map Grid.ofRows
private theorem box17503_7_gram444_run16_eq : (box17503_7_gram444_run8.bind (run row17503Orientation.signs 7 0x90529281923182a032a021a09580)) = box17503_7_gram444_run16 := by decide +kernel

private theorem box17503_7_gram444_run : box17503_7_gram443_left.bind (run row17503Orientation.signs 23 0x90529281923182a032a021a09580a340a28593849184908443814081904184a082a0a25050a850a240a1a0818031) = box17503_7_gram444_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90529281923182a032a021a09580a340a28593849184908443814081904184a082a0a25050a850a240a1a0818031 box17503_7_gram444_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90529281923182a032a021a09580a340a285938491849084438140819041 box17503_7_gram444_run8_eq (box17503_7_gram444_run16_eq))

def box17503_7_gram444 : Tree 11 := .close 23 0x90529281923182a032a021a09580a340a28593849184908443814081904184a082a0a25050a850a240a1a0818031
private theorem box17503_7_gram444_checked : box17503_7_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram443_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram444_run (by decide +kernel)

private def box17503_7_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram443_right.bind (run row17503Orientation.signs 5 0x904151a050a8a0818031))).map Grid.toRows)
private def box17503_7_gram445_run0 : Option (Grid 11) := box17503_7_gram445_run0Rows.map Grid.ofRows
private theorem box17503_7_gram445_run0_eq : (box17503_7_gram443_right.bind (run row17503Orientation.signs 5 0x904151a050a8a0818031)) = box17503_7_gram445_run0 := by decide +kernel

private theorem box17503_7_gram445_run : box17503_7_gram443_right.bind (run row17503Orientation.signs 5 0x904151a050a8a0818031) = box17503_7_gram445_run0 :=
  box17503_7_gram445_run0_eq

private def box17503_7_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram445_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram445_left : Option (Grid 11) := box17503_7_gram445_leftRows.map Grid.ofRows
private theorem box17503_7_gram445_left_eq : splitChild? row17503Orientation.signs box17503_7_gram445_run0 0 0 1 10 (134299832650932) false = box17503_7_gram445_left := by decide +kernel

private def box17503_7_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram445_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram445_right : Option (Grid 11) := box17503_7_gram445_rightRows.map Grid.ofRows
private theorem box17503_7_gram445_right_eq : splitChild? row17503Orientation.signs box17503_7_gram445_run0 0 0 1 10 (134299832650932) true = box17503_7_gram445_right := by decide +kernel

private def box17503_7_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram445_left.bind (run row17503Orientation.signs 8 0x50a2a251519891a4a981408195809184908484a0408184a051a887a3a381a081))).map Grid.toRows)
private def box17503_7_gram446_run0 : Option (Grid 11) := box17503_7_gram446_run0Rows.map Grid.ofRows
private theorem box17503_7_gram446_run0_eq : (box17503_7_gram445_left.bind (run row17503Orientation.signs 8 0x50a2a251519891a4a981408195809184908484a0408184a051a887a3a381a081)) = box17503_7_gram446_run0 := by decide +kernel

private def box17503_7_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram446_run0.bind (run row17503Orientation.signs 8 0x50a2a251519891a4a981408195809184))).map Grid.toRows)
private def box17503_7_gram446_run8 : Option (Grid 11) := box17503_7_gram446_run8Rows.map Grid.ofRows
private theorem box17503_7_gram446_run8_eq : (box17503_7_gram446_run0.bind (run row17503Orientation.signs 8 0x50a2a251519891a4a981408195809184)) = box17503_7_gram446_run8 := by decide +kernel

private theorem box17503_7_gram446_run : box17503_7_gram445_left.bind (run row17503Orientation.signs 16 0x50a2a251519891a4a981408195809184908484a0408184a051a887a3a381a081) = box17503_7_gram446_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x50a2a251519891a4a981408195809184908484a0408184a051a887a3a381a081 box17503_7_gram446_run0_eq (box17503_7_gram446_run8_eq)

private def box17503_7_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram446_run8 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram446_left : Option (Grid 11) := box17503_7_gram446_leftRows.map Grid.ofRows
private theorem box17503_7_gram446_left_eq : splitChild? row17503Orientation.signs box17503_7_gram446_run8 0 0 8 10 (-108957103927982) false = box17503_7_gram446_left := by decide +kernel

private def box17503_7_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram446_run8 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram446_right : Option (Grid 11) := box17503_7_gram446_rightRows.map Grid.ofRows
private theorem box17503_7_gram446_right_eq : splitChild? row17503Orientation.signs box17503_7_gram446_run8 0 0 8 10 (-108957103927982) true = box17503_7_gram446_right := by decide +kernel

private def box17503_7_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram446_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9a287218772969276a285918492a1a98197818271a2517251873184a0215075a851a850a8519882a59184718387a1408184a0))).map Grid.toRows)
private def box17503_7_gram447_run0 : Option (Grid 11) := box17503_7_gram447_run0Rows.map Grid.ofRows
private theorem box17503_7_gram447_run0_eq : (box17503_7_gram446_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9a287218772969276a285918492a1a98197818271a2517251873184a0215075a851a850a8519882a59184718387a1408184a0)) = box17503_7_gram447_run0 := by decide +kernel

private def box17503_7_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram447_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9a287218772969276a285918492a1a98197818271a2517251873184a0215075a851a8))).map Grid.toRows)
private def box17503_7_gram447_run8 : Option (Grid 11) := box17503_7_gram447_run8Rows.map Grid.ofRows
private theorem box17503_7_gram447_run8_eq : (box17503_7_gram447_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9a287218772969276a285918492a1a98197818271a2517251873184a0215075a851a8)) = box17503_7_gram447_run8 := by decide +kernel

private def box17503_7_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram447_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9a287218772969276a285918492a1a9819781))).map Grid.toRows)
private def box17503_7_gram447_run16 : Option (Grid 11) := box17503_7_gram447_run16Rows.map Grid.ofRows
private theorem box17503_7_gram447_run16_eq : (box17503_7_gram447_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9a287218772969276a285918492a1a9819781)) = box17503_7_gram447_run16 := by decide +kernel

private def box17503_7_gram447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram447_run16.bind (run row17503Orientation.signs 7 0x8021218021308210321021a9a287))).map Grid.toRows)
private def box17503_7_gram447_run24 : Option (Grid 11) := box17503_7_gram447_run24Rows.map Grid.ofRows
private theorem box17503_7_gram447_run24_eq : (box17503_7_gram447_run16.bind (run row17503Orientation.signs 7 0x8021218021308210321021a9a287)) = box17503_7_gram447_run24 := by decide +kernel

private theorem box17503_7_gram447_run : box17503_7_gram446_left.bind (run row17503Orientation.signs 31 0x8021218021308210321021a9a287218772969276a285918492a1a98197818271a2517251873184a0215075a851a850a8519882a59184718387a1408184a0) = box17503_7_gram447_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8021218021308210321021a9a287218772969276a285918492a1a98197818271a2517251873184a0215075a851a850a8519882a59184718387a1408184a0 box17503_7_gram447_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8021218021308210321021a9a287218772969276a285918492a1a98197818271a2517251873184a0215075a851a8 box17503_7_gram447_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8021218021308210321021a9a287218772969276a285918492a1a9819781 box17503_7_gram447_run16_eq (box17503_7_gram447_run24_eq)))

def box17503_7_gram447 : Tree 11 := .close 31 0x8021218021308210321021a9a287218772969276a285918492a1a98197818271a2517251873184a0215075a851a850a8519882a59184718387a1408184a0
private theorem box17503_7_gram447_checked : box17503_7_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram446_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram447_run (by decide +kernel)

private def box17503_7_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram446_right.bind (run row17503Orientation.signs 8 0x927692857285978182a0a25075a850a850a287a1a081))).map Grid.toRows)
private def box17503_7_gram448_run0 : Option (Grid 11) := box17503_7_gram448_run0Rows.map Grid.ofRows
private theorem box17503_7_gram448_run0_eq : (box17503_7_gram446_right.bind (run row17503Orientation.signs 8 0x927692857285978182a0a25075a850a850a287a1a081)) = box17503_7_gram448_run0 := by decide +kernel

private def box17503_7_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram448_run0.bind (run row17503Orientation.signs 3 0x927692857285))).map Grid.toRows)
private def box17503_7_gram448_run8 : Option (Grid 11) := box17503_7_gram448_run8Rows.map Grid.ofRows
private theorem box17503_7_gram448_run8_eq : (box17503_7_gram448_run0.bind (run row17503Orientation.signs 3 0x927692857285)) = box17503_7_gram448_run8 := by decide +kernel

private theorem box17503_7_gram448_run : box17503_7_gram446_right.bind (run row17503Orientation.signs 11 0x927692857285978182a0a25075a850a850a287a1a081) = box17503_7_gram448_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927692857285978182a0a25075a850a850a287a1a081 box17503_7_gram448_run0_eq (box17503_7_gram448_run8_eq)

def box17503_7_gram448 : Tree 11 := .close 11 0x927692857285978182a0a25075a850a850a287a1a081
private theorem box17503_7_gram448_checked : box17503_7_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram446_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram448_run (by decide +kernel)

def box17503_7_gram446 : Tree 11 := .split 16 0x50a2a251519891a4a981408195809184908484a0408184a051a887a3a381a081 8 10 (-108957103927982) box17503_7_gram447 box17503_7_gram448
private theorem box17503_7_gram446_checked : box17503_7_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram445_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram446_run box17503_7_gram446_left_eq box17503_7_gram446_right_eq box17503_7_gram447_checked box17503_7_gram448_checked

private def box17503_7_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram445_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_7_gram449_run0 : Option (Grid 11) := box17503_7_gram449_run0Rows.map Grid.ofRows
private theorem box17503_7_gram449_run0_eq : (box17503_7_gram445_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_7_gram449_run0 := by decide +kernel

private theorem box17503_7_gram449_run : box17503_7_gram445_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_7_gram449_run0 :=
  box17503_7_gram449_run0_eq

private def box17503_7_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram449_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram449_left : Option (Grid 11) := box17503_7_gram449_leftRows.map Grid.ofRows
private theorem box17503_7_gram449_left_eq : splitChild? row17503Orientation.signs box17503_7_gram449_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram449_left := by decide +kernel

private def box17503_7_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram449_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram449_right : Option (Grid 11) := box17503_7_gram449_rightRows.map Grid.ofRows
private theorem box17503_7_gram449_right_eq : splitChild? row17503Orientation.signs box17503_7_gram449_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram449_right := by decide +kernel

private def box17503_7_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram449_left.bind (run row17503Orientation.signs 5 0x918484a082a5408184a0))).map Grid.toRows)
private def box17503_7_gram450_run0 : Option (Grid 11) := box17503_7_gram450_run0Rows.map Grid.ofRows
private theorem box17503_7_gram450_run0_eq : (box17503_7_gram449_left.bind (run row17503Orientation.signs 5 0x918484a082a5408184a0)) = box17503_7_gram450_run0 := by decide +kernel

private theorem box17503_7_gram450_run : box17503_7_gram449_left.bind (run row17503Orientation.signs 5 0x918484a082a5408184a0) = box17503_7_gram450_run0 :=
  box17503_7_gram450_run0_eq

private def box17503_7_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram450_run0 0 0 1 8 (87139180771916) false).map Grid.toRows)
private def box17503_7_gram450_left : Option (Grid 11) := box17503_7_gram450_leftRows.map Grid.ofRows
private theorem box17503_7_gram450_left_eq : splitChild? row17503Orientation.signs box17503_7_gram450_run0 0 0 1 8 (87139180771916) false = box17503_7_gram450_left := by decide +kernel

private def box17503_7_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram450_run0 0 0 1 8 (87139180771916) true).map Grid.toRows)
private def box17503_7_gram450_right : Option (Grid 11) := box17503_7_gram450_rightRows.map Grid.ofRows
private theorem box17503_7_gram450_right_eq : splitChild? row17503Orientation.signs box17503_7_gram450_run0 0 0 1 8 (87139180771916) true = box17503_7_gram450_right := by decide +kernel

private def box17503_7_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram450_left.bind (run row17503Orientation.signs 8 0x905292a1a291a9819081a25121a09580218051a891849084a0818031))).map Grid.toRows)
private def box17503_7_gram451_run0 : Option (Grid 11) := box17503_7_gram451_run0Rows.map Grid.ofRows
private theorem box17503_7_gram451_run0_eq : (box17503_7_gram450_left.bind (run row17503Orientation.signs 8 0x905292a1a291a9819081a25121a09580218051a891849084a0818031)) = box17503_7_gram451_run0 := by decide +kernel

private def box17503_7_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram451_run0.bind (run row17503Orientation.signs 6 0x905292a1a291a9819081a251))).map Grid.toRows)
private def box17503_7_gram451_run8 : Option (Grid 11) := box17503_7_gram451_run8Rows.map Grid.ofRows
private theorem box17503_7_gram451_run8_eq : (box17503_7_gram451_run0.bind (run row17503Orientation.signs 6 0x905292a1a291a9819081a251)) = box17503_7_gram451_run8 := by decide +kernel

private theorem box17503_7_gram451_run : box17503_7_gram450_left.bind (run row17503Orientation.signs 14 0x905292a1a291a9819081a25121a09580218051a891849084a0818031) = box17503_7_gram451_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905292a1a291a9819081a25121a09580218051a891849084a0818031 box17503_7_gram451_run0_eq (box17503_7_gram451_run8_eq)

def box17503_7_gram451 : Tree 11 := .close 14 0x905292a1a291a9819081a25121a09580218051a891849084a0818031
private theorem box17503_7_gram451_checked : box17503_7_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram450_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram451_run (by decide +kernel)

private def box17503_7_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram450_right.bind (run row17503Orientation.signs 8 0x905292a1a2919081a25195802180215051a850a891849084a9818031))).map Grid.toRows)
private def box17503_7_gram452_run0 : Option (Grid 11) := box17503_7_gram452_run0Rows.map Grid.ofRows
private theorem box17503_7_gram452_run0_eq : (box17503_7_gram450_right.bind (run row17503Orientation.signs 8 0x905292a1a2919081a25195802180215051a850a891849084a9818031)) = box17503_7_gram452_run0 := by decide +kernel

private def box17503_7_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram452_run0.bind (run row17503Orientation.signs 6 0x905292a1a2919081a2519580))).map Grid.toRows)
private def box17503_7_gram452_run8 : Option (Grid 11) := box17503_7_gram452_run8Rows.map Grid.ofRows
private theorem box17503_7_gram452_run8_eq : (box17503_7_gram452_run0.bind (run row17503Orientation.signs 6 0x905292a1a2919081a2519580)) = box17503_7_gram452_run8 := by decide +kernel

private theorem box17503_7_gram452_run : box17503_7_gram450_right.bind (run row17503Orientation.signs 14 0x905292a1a2919081a25195802180215051a850a891849084a9818031) = box17503_7_gram452_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905292a1a2919081a25195802180215051a850a891849084a9818031 box17503_7_gram452_run0_eq (box17503_7_gram452_run8_eq)

def box17503_7_gram452 : Tree 11 := .close 14 0x905292a1a2919081a25195802180215051a850a891849084a9818031
private theorem box17503_7_gram452_checked : box17503_7_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram450_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram452_run (by decide +kernel)

def box17503_7_gram450 : Tree 11 := .split 5 0x918484a082a5408184a0 1 8 (87139180771916) box17503_7_gram451 box17503_7_gram452
private theorem box17503_7_gram450_checked : box17503_7_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram449_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram450_run box17503_7_gram450_left_eq box17503_7_gram450_right_eq box17503_7_gram451_checked box17503_7_gram452_checked

private def box17503_7_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram449_right.bind (run row17503Orientation.signs 8 0x429882a742a77296a2859285728574a1978182a042a0958075a8918490847483718387a143814081a25184a051a850a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_7_gram453_run0 : Option (Grid 11) := box17503_7_gram453_run0Rows.map Grid.ofRows
private theorem box17503_7_gram453_run0_eq : (box17503_7_gram449_right.bind (run row17503Orientation.signs 8 0x429882a742a77296a2859285728574a1978182a042a0958075a8918490847483718387a143814081a25184a051a850a887a3a381a081408184a0)) = box17503_7_gram453_run0 := by decide +kernel

private def box17503_7_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram453_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296a2859285728574a1978182a042a0958075a8918490847483718387a143814081a251))).map Grid.toRows)
private def box17503_7_gram453_run8 : Option (Grid 11) := box17503_7_gram453_run8Rows.map Grid.ofRows
private theorem box17503_7_gram453_run8_eq : (box17503_7_gram453_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296a2859285728574a1978182a042a0958075a8918490847483718387a143814081a251)) = box17503_7_gram453_run8 := by decide +kernel

private def box17503_7_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram453_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296a2859285728574a1978182a042a0958075a8))).map Grid.toRows)
private def box17503_7_gram453_run16 : Option (Grid 11) := box17503_7_gram453_run16Rows.map Grid.ofRows
private theorem box17503_7_gram453_run16_eq : (box17503_7_gram453_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296a2859285728574a1978182a042a0958075a8)) = box17503_7_gram453_run16 := by decide +kernel

private def box17503_7_gram453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram453_run16.bind (run row17503Orientation.signs 5 0x429882a742a77296a285))).map Grid.toRows)
private def box17503_7_gram453_run24 : Option (Grid 11) := box17503_7_gram453_run24Rows.map Grid.ofRows
private theorem box17503_7_gram453_run24_eq : (box17503_7_gram453_run16.bind (run row17503Orientation.signs 5 0x429882a742a77296a285)) = box17503_7_gram453_run24 := by decide +kernel

private theorem box17503_7_gram453_run : box17503_7_gram449_right.bind (run row17503Orientation.signs 29 0x429882a742a77296a2859285728574a1978182a042a0958075a8918490847483718387a143814081a25184a051a850a887a3a381a081408184a0) = box17503_7_gram453_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x429882a742a77296a2859285728574a1978182a042a0958075a8918490847483718387a143814081a25184a051a850a887a3a381a081408184a0 box17503_7_gram453_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x429882a742a77296a2859285728574a1978182a042a0958075a8918490847483718387a143814081a251 box17503_7_gram453_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x429882a742a77296a2859285728574a1978182a042a0958075a8 box17503_7_gram453_run16_eq (box17503_7_gram453_run24_eq)))

def box17503_7_gram453 : Tree 11 := .close 29 0x429882a742a77296a2859285728574a1978182a042a0958075a8918490847483718387a143814081a25184a051a850a887a3a381a081408184a0
private theorem box17503_7_gram453_checked : box17503_7_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram449_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram453_run (by decide +kernel)

def box17503_7_gram449 : Tree 11 := .split 1 0xa041 8 10 (-108957103927982) box17503_7_gram450 box17503_7_gram453
private theorem box17503_7_gram449_checked : box17503_7_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram445_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram449_run box17503_7_gram449_left_eq box17503_7_gram449_right_eq box17503_7_gram450_checked box17503_7_gram453_checked

def box17503_7_gram445 : Tree 11 := .split 5 0x904151a050a8a0818031 1 10 (134299832650932) box17503_7_gram446 box17503_7_gram449
private theorem box17503_7_gram445_checked : box17503_7_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram443_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram445_run box17503_7_gram445_left_eq box17503_7_gram445_right_eq box17503_7_gram446_checked box17503_7_gram449_checked

def box17503_7_gram443 : Tree 11 := .split 3 0xa041408184a1 1 8 (74859461473427) box17503_7_gram444 box17503_7_gram445
private theorem box17503_7_gram443_checked : box17503_7_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram439_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram443_run box17503_7_gram443_left_eq box17503_7_gram443_right_eq box17503_7_gram444_checked box17503_7_gram445_checked

def box17503_7_gram439 : Tree 11 := .split 1 0x91a4 8 10 (-121628468289458) box17503_7_gram440 box17503_7_gram443
private theorem box17503_7_gram439_checked : box17503_7_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram429_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram439_run box17503_7_gram439_left_eq box17503_7_gram439_right_eq box17503_7_gram440_checked box17503_7_gram443_checked

def box17503_7_gram429 : Tree 11 := .split 1 0x8031 1 10 (121628468289456) box17503_7_gram430 box17503_7_gram439
private theorem box17503_7_gram429_checked : box17503_7_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram425_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram429_run box17503_7_gram429_left_eq box17503_7_gram429_right_eq box17503_7_gram430_checked box17503_7_gram439_checked

def box17503_7_gram425 : Tree 11 := .split 0 0x0 1 8 (50300022876450) box17503_7_gram426 box17503_7_gram429
theorem box17503_7_gram425_checked : box17503_7_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram399_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram425_run box17503_7_gram425_left_eq box17503_7_gram425_right_eq box17503_7_gram426_checked box17503_7_gram429_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
