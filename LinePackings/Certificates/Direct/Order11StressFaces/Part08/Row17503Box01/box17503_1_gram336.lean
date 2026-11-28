module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram336_run : box17503_1_gram314_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram314_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram314_right

private def box17503_1_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram314_right 0 0 1 8 (44730220579950) false).map Grid.toRows)
private def box17503_1_gram336_left : Option (Grid 11) := box17503_1_gram336_leftRows.map Grid.ofRows
private theorem box17503_1_gram336_left_eq : splitChild? row17503Orientation.signs box17503_1_gram314_right 0 0 1 8 (44730220579950) false = box17503_1_gram336_left := by decide +kernel

private def box17503_1_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram314_right 0 0 1 8 (44730220579950) true).map Grid.toRows)
private def box17503_1_gram336_right : Option (Grid 11) := box17503_1_gram336_rightRows.map Grid.ofRows
private theorem box17503_1_gram336_right_eq : splitChild? row17503Orientation.signs box17503_1_gram314_right 0 0 1 8 (44730220579950) true = box17503_1_gram336_right := by decide +kernel

private def box17503_1_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram336_left.bind (run row17503Orientation.signs 8 0x40314310403143104031438170818731))).map Grid.toRows)
private def box17503_1_gram337_run0 : Option (Grid 11) := box17503_1_gram337_run0Rows.map Grid.ofRows
private theorem box17503_1_gram337_run0_eq : (box17503_1_gram336_left.bind (run row17503Orientation.signs 8 0x40314310403143104031438170818731)) = box17503_1_gram337_run0 := by decide +kernel

private theorem box17503_1_gram337_run : box17503_1_gram336_left.bind (run row17503Orientation.signs 8 0x40314310403143104031438170818731) = box17503_1_gram337_run0 :=
  box17503_1_gram337_run0_eq

private def box17503_1_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram337_run0 0 0 1 10 (169159435637610) false).map Grid.toRows)
private def box17503_1_gram337_left : Option (Grid 11) := box17503_1_gram337_leftRows.map Grid.ofRows
private theorem box17503_1_gram337_left_eq : splitChild? row17503Orientation.signs box17503_1_gram337_run0 0 0 1 10 (169159435637610) false = box17503_1_gram337_left := by decide +kernel

private def box17503_1_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram337_run0 0 0 1 10 (169159435637610) true).map Grid.toRows)
private def box17503_1_gram337_right : Option (Grid 11) := box17503_1_gram337_rightRows.map Grid.ofRows
private theorem box17503_1_gram337_right_eq : splitChild? row17503Orientation.signs box17503_1_gram337_run0 0 0 1 10 (169159435637610) true = box17503_1_gram337_right := by decide +kernel

private def box17503_1_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram337_left.bind (run row17503Orientation.signs 8 0x90626052908192718041403184a081a02180431050a891846084978143814081867180418431403184a043106194a081a0414031431091a44031a9804310403143104381408190418431431091a484a14081a07184314310))).map Grid.toRows)
private def box17503_1_gram338_run0 : Option (Grid 11) := box17503_1_gram338_run0Rows.map Grid.ofRows
private theorem box17503_1_gram338_run0_eq : (box17503_1_gram337_left.bind (run row17503Orientation.signs 8 0x90626052908192718041403184a081a02180431050a891846084978143814081867180418431403184a043106194a081a0414031431091a44031a9804310403143104381408190418431431091a484a14081a07184314310)) = box17503_1_gram338_run0 := by decide +kernel

private def box17503_1_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram338_run0.bind (run row17503Orientation.signs 8 0x90626052908192718041403184a081a02180431050a891846084978143814081867180418431403184a043106194a081a0414031431091a44031a980431040314310438140819041))).map Grid.toRows)
private def box17503_1_gram338_run8 : Option (Grid 11) := box17503_1_gram338_run8Rows.map Grid.ofRows
private theorem box17503_1_gram338_run8_eq : (box17503_1_gram338_run0.bind (run row17503Orientation.signs 8 0x90626052908192718041403184a081a02180431050a891846084978143814081867180418431403184a043106194a081a0414031431091a44031a980431040314310438140819041)) = box17503_1_gram338_run8 := by decide +kernel

private def box17503_1_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram338_run8.bind (run row17503Orientation.signs 8 0x90626052908192718041403184a081a02180431050a891846084978143814081867180418431403184a043106194a081a0414031431091a4))).map Grid.toRows)
private def box17503_1_gram338_run16 : Option (Grid 11) := box17503_1_gram338_run16Rows.map Grid.ofRows
private theorem box17503_1_gram338_run16_eq : (box17503_1_gram338_run8.bind (run row17503Orientation.signs 8 0x90626052908192718041403184a081a02180431050a891846084978143814081867180418431403184a043106194a081a0414031431091a4)) = box17503_1_gram338_run16 := by decide +kernel

private def box17503_1_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram338_run16.bind (run row17503Orientation.signs 8 0x90626052908192718041403184a081a02180431050a8918460849781438140818671804184314031))).map Grid.toRows)
private def box17503_1_gram338_run24 : Option (Grid 11) := box17503_1_gram338_run24Rows.map Grid.ofRows
private theorem box17503_1_gram338_run24_eq : (box17503_1_gram338_run16.bind (run row17503Orientation.signs 8 0x90626052908192718041403184a081a02180431050a8918460849781438140818671804184314031)) = box17503_1_gram338_run24 := by decide +kernel

private def box17503_1_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram338_run24.bind (run row17503Orientation.signs 8 0x90626052908192718041403184a081a02180431050a89184))).map Grid.toRows)
private def box17503_1_gram338_run32 : Option (Grid 11) := box17503_1_gram338_run32Rows.map Grid.ofRows
private theorem box17503_1_gram338_run32_eq : (box17503_1_gram338_run24.bind (run row17503Orientation.signs 8 0x90626052908192718041403184a081a02180431050a89184)) = box17503_1_gram338_run32 := by decide +kernel

private def box17503_1_gram338_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram338_run32.bind (run row17503Orientation.signs 4 0x9062605290819271))).map Grid.toRows)
private def box17503_1_gram338_run40 : Option (Grid 11) := box17503_1_gram338_run40Rows.map Grid.ofRows
private theorem box17503_1_gram338_run40_eq : (box17503_1_gram338_run32.bind (run row17503Orientation.signs 4 0x9062605290819271)) = box17503_1_gram338_run40 := by decide +kernel

private theorem box17503_1_gram338_run : box17503_1_gram337_left.bind (run row17503Orientation.signs 44 0x90626052908192718041403184a081a02180431050a891846084978143814081867180418431403184a043106194a081a0414031431091a44031a9804310403143104381408190418431431091a484a14081a07184314310) = box17503_1_gram338_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x90626052908192718041403184a081a02180431050a891846084978143814081867180418431403184a043106194a081a0414031431091a44031a9804310403143104381408190418431431091a484a14081a07184314310 box17503_1_gram338_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x90626052908192718041403184a081a02180431050a891846084978143814081867180418431403184a043106194a081a0414031431091a44031a980431040314310438140819041 box17503_1_gram338_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x90626052908192718041403184a081a02180431050a891846084978143814081867180418431403184a043106194a081a0414031431091a4 box17503_1_gram338_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x90626052908192718041403184a081a02180431050a8918460849781438140818671804184314031 box17503_1_gram338_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x90626052908192718041403184a081a02180431050a89184 box17503_1_gram338_run32_eq (box17503_1_gram338_run40_eq)))))

def box17503_1_gram338 : Tree 11 := .close 44 0x90626052908192718041403184a081a02180431050a891846084978143814081867180418431403184a043106194a081a0414031431091a44031a9804310403143104381408190418431431091a484a14081a07184314310
private theorem box17503_1_gram338_checked : box17503_1_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram337_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram338_run (by decide +kernel)

private def box17503_1_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram337_right.bind (run row17503Orientation.signs 3 0xa071a0419041))).map Grid.toRows)
private def box17503_1_gram339_run0 : Option (Grid 11) := box17503_1_gram339_run0Rows.map Grid.ofRows
private theorem box17503_1_gram339_run0_eq : (box17503_1_gram337_right.bind (run row17503Orientation.signs 3 0xa071a0419041)) = box17503_1_gram339_run0 := by decide +kernel

private theorem box17503_1_gram339_run : box17503_1_gram337_right.bind (run row17503Orientation.signs 3 0xa071a0419041) = box17503_1_gram339_run0 :=
  box17503_1_gram339_run0_eq

private def box17503_1_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram339_run0 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram339_left : Option (Grid 11) := box17503_1_gram339_leftRows.map Grid.ofRows
private theorem box17503_1_gram339_left_eq : splitChild? row17503Orientation.signs box17503_1_gram339_run0 0 0 8 10 (-117323378788146) false = box17503_1_gram339_left := by decide +kernel

private def box17503_1_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram339_run0 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram339_right : Option (Grid 11) := box17503_1_gram339_rightRows.map Grid.ofRows
private theorem box17503_1_gram339_right_eq : splitChild? row17503Orientation.signs box17503_1_gram339_run0 0 0 8 10 (-117323378788146) true = box17503_1_gram339_right := by decide +kernel

private def box17503_1_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram339_left.bind (run row17503Orientation.signs 8 0x4081843161204310321053a861944081a341904184312180431082a5a28591a440818431a9804310))).map Grid.toRows)
private def box17503_1_gram340_run0 : Option (Grid 11) := box17503_1_gram340_run0Rows.map Grid.ofRows
private theorem box17503_1_gram340_run0_eq : (box17503_1_gram339_left.bind (run row17503Orientation.signs 8 0x4081843161204310321053a861944081a341904184312180431082a5a28591a440818431a9804310)) = box17503_1_gram340_run0 := by decide +kernel

private def box17503_1_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram340_run0.bind (run row17503Orientation.signs 8 0x4081843161204310321053a861944081a341904184312180))).map Grid.toRows)
private def box17503_1_gram340_run8 : Option (Grid 11) := box17503_1_gram340_run8Rows.map Grid.ofRows
private theorem box17503_1_gram340_run8_eq : (box17503_1_gram340_run0.bind (run row17503Orientation.signs 8 0x4081843161204310321053a861944081a341904184312180)) = box17503_1_gram340_run8 := by decide +kernel

private def box17503_1_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram340_run8.bind (run row17503Orientation.signs 4 0x4081843161204310))).map Grid.toRows)
private def box17503_1_gram340_run16 : Option (Grid 11) := box17503_1_gram340_run16Rows.map Grid.ofRows
private theorem box17503_1_gram340_run16_eq : (box17503_1_gram340_run8.bind (run row17503Orientation.signs 4 0x4081843161204310)) = box17503_1_gram340_run16 := by decide +kernel

private theorem box17503_1_gram340_run : box17503_1_gram339_left.bind (run row17503Orientation.signs 20 0x4081843161204310321053a861944081a341904184312180431082a5a28591a440818431a9804310) = box17503_1_gram340_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4081843161204310321053a861944081a341904184312180431082a5a28591a440818431a9804310 box17503_1_gram340_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4081843161204310321053a861944081a341904184312180 box17503_1_gram340_run8_eq (box17503_1_gram340_run16_eq))

private def box17503_1_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram340_run16 0 0 1 8 (19672346666218) false).map Grid.toRows)
private def box17503_1_gram340_left : Option (Grid 11) := box17503_1_gram340_leftRows.map Grid.ofRows
private theorem box17503_1_gram340_left_eq : splitChild? row17503Orientation.signs box17503_1_gram340_run16 0 0 1 8 (19672346666218) false = box17503_1_gram340_left := by decide +kernel

private def box17503_1_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram340_run16 0 0 1 8 (19672346666218) true).map Grid.toRows)
private def box17503_1_gram340_right : Option (Grid 11) := box17503_1_gram340_rightRows.map Grid.ofRows
private theorem box17503_1_gram340_right_eq : splitChild? row17503Orientation.signs box17503_1_gram340_run16 0 0 1 8 (19672346666218) true = box17503_1_gram340_right := by decide +kernel

private def box17503_1_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram340_left.bind (run row17503Orientation.signs 8 0x8041803184a081a0a140a08140818431))).map Grid.toRows)
private def box17503_1_gram341_run0 : Option (Grid 11) := box17503_1_gram341_run0Rows.map Grid.ofRows
private theorem box17503_1_gram341_run0_eq : (box17503_1_gram340_left.bind (run row17503Orientation.signs 8 0x8041803184a081a0a140a08140818431)) = box17503_1_gram341_run0 := by decide +kernel

private theorem box17503_1_gram341_run : box17503_1_gram340_left.bind (run row17503Orientation.signs 8 0x8041803184a081a0a140a08140818431) = box17503_1_gram341_run0 :=
  box17503_1_gram341_run0_eq

def box17503_1_gram341 : Tree 11 := .close 8 0x8041803184a081a0a140a08140818431
private theorem box17503_1_gram341_checked : box17503_1_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram340_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram341_run (by decide +kernel)

private def box17503_1_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram340_right.bind (run row17503Orientation.signs 8 0x809490626052928140819241843184a082a042a0a28021806520431050a891a46084a25384a1a381a0814081867184318031a9804310))).map Grid.toRows)
private def box17503_1_gram342_run0 : Option (Grid 11) := box17503_1_gram342_run0Rows.map Grid.ofRows
private theorem box17503_1_gram342_run0_eq : (box17503_1_gram340_right.bind (run row17503Orientation.signs 8 0x809490626052928140819241843184a082a042a0a28021806520431050a891a46084a25384a1a381a0814081867184318031a9804310)) = box17503_1_gram342_run0 := by decide +kernel

private def box17503_1_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram342_run0.bind (run row17503Orientation.signs 8 0x809490626052928140819241843184a082a042a0a28021806520431050a891a46084a25384a1))).map Grid.toRows)
private def box17503_1_gram342_run8 : Option (Grid 11) := box17503_1_gram342_run8Rows.map Grid.ofRows
private theorem box17503_1_gram342_run8_eq : (box17503_1_gram342_run0.bind (run row17503Orientation.signs 8 0x809490626052928140819241843184a082a042a0a28021806520431050a891a46084a25384a1)) = box17503_1_gram342_run8 := by decide +kernel

private def box17503_1_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram342_run8.bind (run row17503Orientation.signs 8 0x809490626052928140819241843184a082a042a0a280))).map Grid.toRows)
private def box17503_1_gram342_run16 : Option (Grid 11) := box17503_1_gram342_run16Rows.map Grid.ofRows
private theorem box17503_1_gram342_run16_eq : (box17503_1_gram342_run8.bind (run row17503Orientation.signs 8 0x809490626052928140819241843184a082a042a0a280)) = box17503_1_gram342_run16 := by decide +kernel

private def box17503_1_gram342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram342_run16.bind (run row17503Orientation.signs 3 0x809490626052))).map Grid.toRows)
private def box17503_1_gram342_run24 : Option (Grid 11) := box17503_1_gram342_run24Rows.map Grid.ofRows
private theorem box17503_1_gram342_run24_eq : (box17503_1_gram342_run16.bind (run row17503Orientation.signs 3 0x809490626052)) = box17503_1_gram342_run24 := by decide +kernel

private theorem box17503_1_gram342_run : box17503_1_gram340_right.bind (run row17503Orientation.signs 27 0x809490626052928140819241843184a082a042a0a28021806520431050a891a46084a25384a1a381a0814081867184318031a9804310) = box17503_1_gram342_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809490626052928140819241843184a082a042a0a28021806520431050a891a46084a25384a1a381a0814081867184318031a9804310 box17503_1_gram342_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809490626052928140819241843184a082a042a0a28021806520431050a891a46084a25384a1 box17503_1_gram342_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809490626052928140819241843184a082a042a0a280 box17503_1_gram342_run16_eq (box17503_1_gram342_run24_eq)))

def box17503_1_gram342 : Tree 11 := .close 27 0x809490626052928140819241843184a082a042a0a28021806520431050a891a46084a25384a1a381a0814081867184318031a9804310
private theorem box17503_1_gram342_checked : box17503_1_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram340_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram342_run (by decide +kernel)

def box17503_1_gram340 : Tree 11 := .split 20 0x4081843161204310321053a861944081a341904184312180431082a5a28591a440818431a9804310 1 8 (19672346666218) box17503_1_gram341 box17503_1_gram342
private theorem box17503_1_gram340_checked : box17503_1_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram339_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram340_run box17503_1_gram340_left_eq box17503_1_gram340_right_eq box17503_1_gram341_checked box17503_1_gram342_checked

private def box17503_1_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram339_right.bind (run row17503Orientation.signs 8 0x42102198409890769285918442a3a2539543605243818041843184a054a082a042a032a0a250a310431053a850a880a140a19781a381a081))).map Grid.toRows)
private def box17503_1_gram343_run0 : Option (Grid 11) := box17503_1_gram343_run0Rows.map Grid.ofRows
private theorem box17503_1_gram343_run0_eq : (box17503_1_gram339_right.bind (run row17503Orientation.signs 8 0x42102198409890769285918442a3a2539543605243818041843184a054a082a042a032a0a250a310431053a850a880a140a19781a381a081)) = box17503_1_gram343_run0 := by decide +kernel

private def box17503_1_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram343_run0.bind (run row17503Orientation.signs 8 0x42102198409890769285918442a3a2539543605243818041843184a054a082a042a032a0a250a310))).map Grid.toRows)
private def box17503_1_gram343_run8 : Option (Grid 11) := box17503_1_gram343_run8Rows.map Grid.ofRows
private theorem box17503_1_gram343_run8_eq : (box17503_1_gram343_run0.bind (run row17503Orientation.signs 8 0x42102198409890769285918442a3a2539543605243818041843184a054a082a042a032a0a250a310)) = box17503_1_gram343_run8 := by decide +kernel

private def box17503_1_gram343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram343_run8.bind (run row17503Orientation.signs 8 0x42102198409890769285918442a3a2539543605243818041))).map Grid.toRows)
private def box17503_1_gram343_run16 : Option (Grid 11) := box17503_1_gram343_run16Rows.map Grid.ofRows
private theorem box17503_1_gram343_run16_eq : (box17503_1_gram343_run8.bind (run row17503Orientation.signs 8 0x42102198409890769285918442a3a2539543605243818041)) = box17503_1_gram343_run16 := by decide +kernel

private def box17503_1_gram343_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram343_run16.bind (run row17503Orientation.signs 4 0x4210219840989076))).map Grid.toRows)
private def box17503_1_gram343_run24 : Option (Grid 11) := box17503_1_gram343_run24Rows.map Grid.ofRows
private theorem box17503_1_gram343_run24_eq : (box17503_1_gram343_run16.bind (run row17503Orientation.signs 4 0x4210219840989076)) = box17503_1_gram343_run24 := by decide +kernel

private theorem box17503_1_gram343_run : box17503_1_gram339_right.bind (run row17503Orientation.signs 28 0x42102198409890769285918442a3a2539543605243818041843184a054a082a042a032a0a250a310431053a850a880a140a19781a381a081) = box17503_1_gram343_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x42102198409890769285918442a3a2539543605243818041843184a054a082a042a032a0a250a310431053a850a880a140a19781a381a081 box17503_1_gram343_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x42102198409890769285918442a3a2539543605243818041843184a054a082a042a032a0a250a310 box17503_1_gram343_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x42102198409890769285918442a3a2539543605243818041 box17503_1_gram343_run16_eq (box17503_1_gram343_run24_eq)))

def box17503_1_gram343 : Tree 11 := .close 28 0x42102198409890769285918442a3a2539543605243818041843184a054a082a042a032a0a250a310431053a850a880a140a19781a381a081
private theorem box17503_1_gram343_checked : box17503_1_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram339_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram343_run (by decide +kernel)

def box17503_1_gram339 : Tree 11 := .split 3 0xa071a0419041 8 10 (-117323378788146) box17503_1_gram340 box17503_1_gram343
private theorem box17503_1_gram339_checked : box17503_1_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram337_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram339_run box17503_1_gram339_left_eq box17503_1_gram339_right_eq box17503_1_gram340_checked box17503_1_gram343_checked

def box17503_1_gram337 : Tree 11 := .split 8 0x40314310403143104031438170818731 1 10 (169159435637610) box17503_1_gram338 box17503_1_gram339
private theorem box17503_1_gram337_checked : box17503_1_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram336_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram337_run box17503_1_gram337_left_eq box17503_1_gram337_right_eq box17503_1_gram338_checked box17503_1_gram339_checked

private theorem box17503_1_gram344_run : box17503_1_gram336_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram336_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram336_right

private def box17503_1_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram336_right 0 0 1 10 (169159435637610) false).map Grid.toRows)
private def box17503_1_gram344_left : Option (Grid 11) := box17503_1_gram344_leftRows.map Grid.ofRows
private theorem box17503_1_gram344_left_eq : splitChild? row17503Orientation.signs box17503_1_gram336_right 0 0 1 10 (169159435637610) false = box17503_1_gram344_left := by decide +kernel

private def box17503_1_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram336_right 0 0 1 10 (169159435637610) true).map Grid.toRows)
private def box17503_1_gram344_right : Option (Grid 11) := box17503_1_gram344_rightRows.map Grid.ofRows
private theorem box17503_1_gram344_right_eq : splitChild? row17503Orientation.signs box17503_1_gram336_right 0 0 1 10 (169159435637610) true = box17503_1_gram344_right := by decide +kernel

private theorem box17503_1_gram345_run : box17503_1_gram344_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram344_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram344_left

private def box17503_1_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram344_left 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram345_left : Option (Grid 11) := box17503_1_gram345_leftRows.map Grid.ofRows
private theorem box17503_1_gram345_left_eq : splitChild? row17503Orientation.signs box17503_1_gram344_left 0 0 8 10 (-117323378788146) false = box17503_1_gram345_left := by decide +kernel

private def box17503_1_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram344_left 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram345_right : Option (Grid 11) := box17503_1_gram345_rightRows.map Grid.ofRows
private theorem box17503_1_gram345_right_eq : splitChild? row17503Orientation.signs box17503_1_gram344_left 0 0 8 10 (-117323378788146) true = box17503_1_gram345_right := by decide +kernel

private def box17503_1_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram345_left.bind (run row17503Orientation.signs 8 0x91a4a980904191a4a981408182a591a484a1))).map Grid.toRows)
private def box17503_1_gram346_run0 : Option (Grid 11) := box17503_1_gram346_run0Rows.map Grid.ofRows
private theorem box17503_1_gram346_run0_eq : (box17503_1_gram345_left.bind (run row17503Orientation.signs 8 0x91a4a980904191a4a981408182a591a484a1)) = box17503_1_gram346_run0 := by decide +kernel

private def box17503_1_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram346_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_1_gram346_run8 : Option (Grid 11) := box17503_1_gram346_run8Rows.map Grid.ofRows
private theorem box17503_1_gram346_run8_eq : (box17503_1_gram346_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_1_gram346_run8 := by decide +kernel

private theorem box17503_1_gram346_run : box17503_1_gram345_left.bind (run row17503Orientation.signs 9 0x91a4a980904191a4a981408182a591a484a1) = box17503_1_gram346_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a4a980904191a4a981408182a591a484a1 box17503_1_gram346_run0_eq (box17503_1_gram346_run8_eq)

private def box17503_1_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram346_run8 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram346_left : Option (Grid 11) := box17503_1_gram346_leftRows.map Grid.ofRows
private theorem box17503_1_gram346_left_eq : splitChild? row17503Orientation.signs box17503_1_gram346_run8 0 0 1 8 (69788094493682) false = box17503_1_gram346_left := by decide +kernel

private def box17503_1_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram346_run8 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram346_right : Option (Grid 11) := box17503_1_gram346_rightRows.map Grid.ofRows
private theorem box17503_1_gram346_right_eq : splitChild? row17503Orientation.signs box17503_1_gram346_run8 0 0 1 8 (69788094493682) true = box17503_1_gram346_right := by decide +kernel

private def box17503_1_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram346_left.bind (run row17503Orientation.signs 8 0xa9212180a94021a9a2859184906260529081408184a082a0a98050a8a28591a4a081a041823132104081218084a1a98190418031))).map Grid.toRows)
private def box17503_1_gram347_run0 : Option (Grid 11) := box17503_1_gram347_run0Rows.map Grid.ofRows
private theorem box17503_1_gram347_run0_eq : (box17503_1_gram346_left.bind (run row17503Orientation.signs 8 0xa9212180a94021a9a2859184906260529081408184a082a0a98050a8a28591a4a081a041823132104081218084a1a98190418031)) = box17503_1_gram347_run0 := by decide +kernel

private def box17503_1_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram347_run0.bind (run row17503Orientation.signs 8 0xa9212180a94021a9a2859184906260529081408184a082a0a98050a8a28591a4a081a041))).map Grid.toRows)
private def box17503_1_gram347_run8 : Option (Grid 11) := box17503_1_gram347_run8Rows.map Grid.ofRows
private theorem box17503_1_gram347_run8_eq : (box17503_1_gram347_run0.bind (run row17503Orientation.signs 8 0xa9212180a94021a9a2859184906260529081408184a082a0a98050a8a28591a4a081a041)) = box17503_1_gram347_run8 := by decide +kernel

private def box17503_1_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram347_run8.bind (run row17503Orientation.signs 8 0xa9212180a94021a9a28591849062605290814081))).map Grid.toRows)
private def box17503_1_gram347_run16 : Option (Grid 11) := box17503_1_gram347_run16Rows.map Grid.ofRows
private theorem box17503_1_gram347_run16_eq : (box17503_1_gram347_run8.bind (run row17503Orientation.signs 8 0xa9212180a94021a9a28591849062605290814081)) = box17503_1_gram347_run16 := by decide +kernel

private def box17503_1_gram347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram347_run16.bind (run row17503Orientation.signs 2 0xa9212180))).map Grid.toRows)
private def box17503_1_gram347_run24 : Option (Grid 11) := box17503_1_gram347_run24Rows.map Grid.ofRows
private theorem box17503_1_gram347_run24_eq : (box17503_1_gram347_run16.bind (run row17503Orientation.signs 2 0xa9212180)) = box17503_1_gram347_run24 := by decide +kernel

private theorem box17503_1_gram347_run : box17503_1_gram346_left.bind (run row17503Orientation.signs 26 0xa9212180a94021a9a2859184906260529081408184a082a0a98050a8a28591a4a081a041823132104081218084a1a98190418031) = box17503_1_gram347_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa9212180a94021a9a2859184906260529081408184a082a0a98050a8a28591a4a081a041823132104081218084a1a98190418031 box17503_1_gram347_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa9212180a94021a9a2859184906260529081408184a082a0a98050a8a28591a4a081a041 box17503_1_gram347_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa9212180a94021a9a28591849062605290814081 box17503_1_gram347_run16_eq (box17503_1_gram347_run24_eq)))

def box17503_1_gram347 : Tree 11 := .close 26 0xa9212180a94021a9a2859184906260529081408184a082a0a98050a8a28591a4a081a041823132104081218084a1a98190418031
private theorem box17503_1_gram347_checked : box17503_1_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram346_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram347_run (by decide +kernel)

private def box17503_1_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram346_right.bind (run row17503Orientation.signs 8 0xa285a08290629281908182312180321091a48231a9802180a0829062928190818231321091a4a9802180908182312180321092a182312180a28582314210321091a4a98140819041218091a484a1a98140818031))).map Grid.toRows)
private def box17503_1_gram348_run0 : Option (Grid 11) := box17503_1_gram348_run0Rows.map Grid.ofRows
private theorem box17503_1_gram348_run0_eq : (box17503_1_gram346_right.bind (run row17503Orientation.signs 8 0xa285a08290629281908182312180321091a48231a9802180a0829062928190818231321091a4a9802180908182312180321092a182312180a28582314210321091a4a98140819041218091a484a1a98140818031)) = box17503_1_gram348_run0 := by decide +kernel

private def box17503_1_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram348_run0.bind (run row17503Orientation.signs 8 0xa285a08290629281908182312180321091a48231a9802180a0829062928190818231321091a4a9802180908182312180321092a182312180a28582314210321091a4a981))).map Grid.toRows)
private def box17503_1_gram348_run8 : Option (Grid 11) := box17503_1_gram348_run8Rows.map Grid.ofRows
private theorem box17503_1_gram348_run8_eq : (box17503_1_gram348_run0.bind (run row17503Orientation.signs 8 0xa285a08290629281908182312180321091a48231a9802180a0829062928190818231321091a4a9802180908182312180321092a182312180a28582314210321091a4a981)) = box17503_1_gram348_run8 := by decide +kernel

private def box17503_1_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram348_run8.bind (run row17503Orientation.signs 8 0xa285a08290629281908182312180321091a48231a9802180a0829062928190818231321091a4a9802180908182312180321092a1))).map Grid.toRows)
private def box17503_1_gram348_run16 : Option (Grid 11) := box17503_1_gram348_run16Rows.map Grid.ofRows
private theorem box17503_1_gram348_run16_eq : (box17503_1_gram348_run8.bind (run row17503Orientation.signs 8 0xa285a08290629281908182312180321091a48231a9802180a0829062928190818231321091a4a9802180908182312180321092a1)) = box17503_1_gram348_run16 := by decide +kernel

private def box17503_1_gram348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram348_run16.bind (run row17503Orientation.signs 8 0xa285a08290629281908182312180321091a48231a9802180a08290629281908182313210))).map Grid.toRows)
private def box17503_1_gram348_run24 : Option (Grid 11) := box17503_1_gram348_run24Rows.map Grid.ofRows
private theorem box17503_1_gram348_run24_eq : (box17503_1_gram348_run16.bind (run row17503Orientation.signs 8 0xa285a08290629281908182312180321091a48231a9802180a08290629281908182313210)) = box17503_1_gram348_run24 := by decide +kernel

private def box17503_1_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram348_run24.bind (run row17503Orientation.signs 8 0xa285a08290629281908182312180321091a48231))).map Grid.toRows)
private def box17503_1_gram348_run32 : Option (Grid 11) := box17503_1_gram348_run32Rows.map Grid.ofRows
private theorem box17503_1_gram348_run32_eq : (box17503_1_gram348_run24.bind (run row17503Orientation.signs 8 0xa285a08290629281908182312180321091a48231)) = box17503_1_gram348_run32 := by decide +kernel

private def box17503_1_gram348_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram348_run32.bind (run row17503Orientation.signs 2 0xa285a082))).map Grid.toRows)
private def box17503_1_gram348_run40 : Option (Grid 11) := box17503_1_gram348_run40Rows.map Grid.ofRows
private theorem box17503_1_gram348_run40_eq : (box17503_1_gram348_run32.bind (run row17503Orientation.signs 2 0xa285a082)) = box17503_1_gram348_run40 := by decide +kernel

private theorem box17503_1_gram348_run : box17503_1_gram346_right.bind (run row17503Orientation.signs 42 0xa285a08290629281908182312180321091a48231a9802180a0829062928190818231321091a4a9802180908182312180321092a182312180a28582314210321091a4a98140819041218091a484a1a98140818031) = box17503_1_gram348_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa285a08290629281908182312180321091a48231a9802180a0829062928190818231321091a4a9802180908182312180321092a182312180a28582314210321091a4a98140819041218091a484a1a98140818031 box17503_1_gram348_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa285a08290629281908182312180321091a48231a9802180a0829062928190818231321091a4a9802180908182312180321092a182312180a28582314210321091a4a981 box17503_1_gram348_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa285a08290629281908182312180321091a48231a9802180a0829062928190818231321091a4a9802180908182312180321092a1 box17503_1_gram348_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa285a08290629281908182312180321091a48231a9802180a08290629281908182313210 box17503_1_gram348_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa285a08290629281908182312180321091a48231 box17503_1_gram348_run32_eq (box17503_1_gram348_run40_eq)))))

private def box17503_1_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram348_run40 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram348_left : Option (Grid 11) := box17503_1_gram348_leftRows.map Grid.ofRows
private theorem box17503_1_gram348_left_eq : splitChild? row17503Orientation.signs box17503_1_gram348_run40 0 0 1 10 (156200421425244) false = box17503_1_gram348_left := by decide +kernel

private def box17503_1_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram348_run40 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram348_right : Option (Grid 11) := box17503_1_gram348_rightRows.map Grid.ofRows
private theorem box17503_1_gram348_right_eq : splitChild? row17503Orientation.signs box17503_1_gram348_run40 0 0 1 10 (156200421425244) true = box17503_1_gram348_right := by decide +kernel

private def box17503_1_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram348_left.bind (run row17503Orientation.signs 8 0xa941a921a920a28591a282a1a081a041a9802180))).map Grid.toRows)
private def box17503_1_gram349_run0 : Option (Grid 11) := box17503_1_gram349_run0Rows.map Grid.ofRows
private theorem box17503_1_gram349_run0_eq : (box17503_1_gram348_left.bind (run row17503Orientation.signs 8 0xa941a921a920a28591a282a1a081a041a9802180)) = box17503_1_gram349_run0 := by decide +kernel

private def box17503_1_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram349_run0.bind (run row17503Orientation.signs 2 0xa941a921))).map Grid.toRows)
private def box17503_1_gram349_run8 : Option (Grid 11) := box17503_1_gram349_run8Rows.map Grid.ofRows
private theorem box17503_1_gram349_run8_eq : (box17503_1_gram349_run0.bind (run row17503Orientation.signs 2 0xa941a921)) = box17503_1_gram349_run8 := by decide +kernel

private theorem box17503_1_gram349_run : box17503_1_gram348_left.bind (run row17503Orientation.signs 10 0xa941a921a920a28591a282a1a081a041a9802180) = box17503_1_gram349_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa941a921a920a28591a282a1a081a041a9802180 box17503_1_gram349_run0_eq (box17503_1_gram349_run8_eq)

def box17503_1_gram349 : Tree 11 := .close 10 0xa941a921a920a28591a282a1a081a041a9802180
private theorem box17503_1_gram349_checked : box17503_1_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram348_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram349_run (by decide +kernel)

private def box17503_1_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram348_right.bind (run row17503Orientation.signs 8 0x321032a921a991a4a9419180905250a895a3504354a242a19381438153a884a1a321))).map Grid.toRows)
private def box17503_1_gram350_run0 : Option (Grid 11) := box17503_1_gram350_run0Rows.map Grid.ofRows
private theorem box17503_1_gram350_run0_eq : (box17503_1_gram348_right.bind (run row17503Orientation.signs 8 0x321032a921a991a4a9419180905250a895a3504354a242a19381438153a884a1a321)) = box17503_1_gram350_run0 := by decide +kernel

private def box17503_1_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram350_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a4a9419180905250a895a3))).map Grid.toRows)
private def box17503_1_gram350_run8 : Option (Grid 11) := box17503_1_gram350_run8Rows.map Grid.ofRows
private theorem box17503_1_gram350_run8_eq : (box17503_1_gram350_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a4a9419180905250a895a3)) = box17503_1_gram350_run8 := by decide +kernel

private def box17503_1_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram350_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_1_gram350_run16 : Option (Grid 11) := box17503_1_gram350_run16Rows.map Grid.ofRows
private theorem box17503_1_gram350_run16_eq : (box17503_1_gram350_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_1_gram350_run16 := by decide +kernel

private theorem box17503_1_gram350_run : box17503_1_gram348_right.bind (run row17503Orientation.signs 17 0x321032a921a991a4a9419180905250a895a3504354a242a19381438153a884a1a321) = box17503_1_gram350_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321032a921a991a4a9419180905250a895a3504354a242a19381438153a884a1a321 box17503_1_gram350_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a991a4a9419180905250a895a3 box17503_1_gram350_run8_eq (box17503_1_gram350_run16_eq))

def box17503_1_gram350 : Tree 11 := .close 17 0x321032a921a991a4a9419180905250a895a3504354a242a19381438153a884a1a321
private theorem box17503_1_gram350_checked : box17503_1_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram348_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram350_run (by decide +kernel)

def box17503_1_gram348 : Tree 11 := .split 42 0xa285a08290629281908182312180321091a48231a9802180a0829062928190818231321091a4a9802180908182312180321092a182312180a28582314210321091a4a98140819041218091a484a1a98140818031 1 10 (156200421425244) box17503_1_gram349 box17503_1_gram350
private theorem box17503_1_gram348_checked : box17503_1_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram346_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram348_run box17503_1_gram348_left_eq box17503_1_gram348_right_eq box17503_1_gram349_checked box17503_1_gram350_checked

def box17503_1_gram346 : Tree 11 := .split 9 0x91a4a980904191a4a981408182a591a484a1 1 8 (69788094493682) box17503_1_gram347 box17503_1_gram348
private theorem box17503_1_gram346_checked : box17503_1_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram345_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram346_run box17503_1_gram346_left_eq box17503_1_gram346_right_eq box17503_1_gram347_checked box17503_1_gram348_checked

private theorem box17503_1_gram351_run : box17503_1_gram345_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram345_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram345_right

private def box17503_1_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram345_right 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram351_left : Option (Grid 11) := box17503_1_gram351_leftRows.map Grid.ofRows
private theorem box17503_1_gram351_left_eq : splitChild? row17503Orientation.signs box17503_1_gram345_right 0 0 1 8 (69788094493682) false = box17503_1_gram351_left := by decide +kernel

private def box17503_1_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram345_right 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram351_right : Option (Grid 11) := box17503_1_gram351_rightRows.map Grid.ofRows
private theorem box17503_1_gram351_right_eq : splitChild? row17503Orientation.signs box17503_1_gram345_right 0 0 1 8 (69788094493682) true = box17503_1_gram351_right := by decide +kernel

private def box17503_1_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram351_left.bind (run row17503Orientation.signs 8 0xa92121a0a940a2859184908490626052408184a082a0a980a25050a890a440a1a0818031))).map Grid.toRows)
private def box17503_1_gram352_run0 : Option (Grid 11) := box17503_1_gram352_run0Rows.map Grid.ofRows
private theorem box17503_1_gram352_run0_eq : (box17503_1_gram351_left.bind (run row17503Orientation.signs 8 0xa92121a0a940a2859184908490626052408184a082a0a980a25050a890a440a1a0818031)) = box17503_1_gram352_run0 := by decide +kernel

private def box17503_1_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram352_run0.bind (run row17503Orientation.signs 8 0xa92121a0a940a2859184908490626052408184a0))).map Grid.toRows)
private def box17503_1_gram352_run8 : Option (Grid 11) := box17503_1_gram352_run8Rows.map Grid.ofRows
private theorem box17503_1_gram352_run8_eq : (box17503_1_gram352_run0.bind (run row17503Orientation.signs 8 0xa92121a0a940a2859184908490626052408184a0)) = box17503_1_gram352_run8 := by decide +kernel

private def box17503_1_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram352_run8.bind (run row17503Orientation.signs 2 0xa92121a0))).map Grid.toRows)
private def box17503_1_gram352_run16 : Option (Grid 11) := box17503_1_gram352_run16Rows.map Grid.ofRows
private theorem box17503_1_gram352_run16_eq : (box17503_1_gram352_run8.bind (run row17503Orientation.signs 2 0xa92121a0)) = box17503_1_gram352_run16 := by decide +kernel

private theorem box17503_1_gram352_run : box17503_1_gram351_left.bind (run row17503Orientation.signs 18 0xa92121a0a940a2859184908490626052408184a082a0a980a25050a890a440a1a0818031) = box17503_1_gram352_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa92121a0a940a2859184908490626052408184a082a0a980a25050a890a440a1a0818031 box17503_1_gram352_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa92121a0a940a2859184908490626052408184a0 box17503_1_gram352_run8_eq (box17503_1_gram352_run16_eq))

def box17503_1_gram352 : Tree 11 := .close 18 0xa92121a0a940a2859184908490626052408184a082a0a980a25050a890a440a1a0818031
private theorem box17503_1_gram352_checked : box17503_1_gram352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram351_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram352_run (by decide +kernel)

private def box17503_1_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram351_right.bind (run row17503Orientation.signs 8 0x90814081a98091849081904184a0918490626052408184a050a8a08140818031))).map Grid.toRows)
private def box17503_1_gram353_run0 : Option (Grid 11) := box17503_1_gram353_run0Rows.map Grid.ofRows
private theorem box17503_1_gram353_run0_eq : (box17503_1_gram351_right.bind (run row17503Orientation.signs 8 0x90814081a98091849081904184a0918490626052408184a050a8a08140818031)) = box17503_1_gram353_run0 := by decide +kernel

private def box17503_1_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram353_run0.bind (run row17503Orientation.signs 8 0x90814081a98091849081904184a09184))).map Grid.toRows)
private def box17503_1_gram353_run8 : Option (Grid 11) := box17503_1_gram353_run8Rows.map Grid.ofRows
private theorem box17503_1_gram353_run8_eq : (box17503_1_gram353_run0.bind (run row17503Orientation.signs 8 0x90814081a98091849081904184a09184)) = box17503_1_gram353_run8 := by decide +kernel

private theorem box17503_1_gram353_run : box17503_1_gram351_right.bind (run row17503Orientation.signs 16 0x90814081a98091849081904184a0918490626052408184a050a8a08140818031) = box17503_1_gram353_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90814081a98091849081904184a0918490626052408184a050a8a08140818031 box17503_1_gram353_run0_eq (box17503_1_gram353_run8_eq)

private def box17503_1_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram353_run8 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram353_left : Option (Grid 11) := box17503_1_gram353_leftRows.map Grid.ofRows
private theorem box17503_1_gram353_left_eq : splitChild? row17503Orientation.signs box17503_1_gram353_run8 0 0 1 10 (156200421425244) false = box17503_1_gram353_left := by decide +kernel

private def box17503_1_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram353_run8 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram353_right : Option (Grid 11) := box17503_1_gram353_rightRows.map Grid.ofRows
private theorem box17503_1_gram353_right_eq : splitChild? row17503Orientation.signs box17503_1_gram353_run8 0 0 1 10 (156200421425244) true = box17503_1_gram353_right := by decide +kernel

private def box17503_1_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram353_left.bind (run row17503Orientation.signs 8 0xa9212180a9402130321021a9a2859184408184a082a0a25050a8a081))).map Grid.toRows)
private def box17503_1_gram354_run0 : Option (Grid 11) := box17503_1_gram354_run0Rows.map Grid.ofRows
private theorem box17503_1_gram354_run0_eq : (box17503_1_gram353_left.bind (run row17503Orientation.signs 8 0xa9212180a9402130321021a9a2859184408184a082a0a25050a8a081)) = box17503_1_gram354_run0 := by decide +kernel

private def box17503_1_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram354_run0.bind (run row17503Orientation.signs 6 0xa9212180a9402130321021a9))).map Grid.toRows)
private def box17503_1_gram354_run8 : Option (Grid 11) := box17503_1_gram354_run8Rows.map Grid.ofRows
private theorem box17503_1_gram354_run8_eq : (box17503_1_gram354_run0.bind (run row17503Orientation.signs 6 0xa9212180a9402130321021a9)) = box17503_1_gram354_run8 := by decide +kernel

private theorem box17503_1_gram354_run : box17503_1_gram353_left.bind (run row17503Orientation.signs 14 0xa9212180a9402130321021a9a2859184408184a082a0a25050a8a081) = box17503_1_gram354_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa9212180a9402130321021a9a2859184408184a082a0a25050a8a081 box17503_1_gram354_run0_eq (box17503_1_gram354_run8_eq)

def box17503_1_gram354 : Tree 11 := .close 14 0xa9212180a9402130321021a9a2859184408184a082a0a25050a8a081
private theorem box17503_1_gram354_checked : box17503_1_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram353_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram354_run (by decide +kernel)

private def box17503_1_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram353_right.bind (run row17503Orientation.signs 8 0x90a29052928121802130321021a9a2859285918484a082a0a9809580a25050a8a041))).map Grid.toRows)
private def box17503_1_gram355_run0 : Option (Grid 11) := box17503_1_gram355_run0Rows.map Grid.ofRows
private theorem box17503_1_gram355_run0_eq : (box17503_1_gram353_right.bind (run row17503Orientation.signs 8 0x90a29052928121802130321021a9a2859285918484a082a0a9809580a25050a8a041)) = box17503_1_gram355_run0 := by decide +kernel

private def box17503_1_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram355_run0.bind (run row17503Orientation.signs 8 0x90a29052928121802130321021a9a2859285))).map Grid.toRows)
private def box17503_1_gram355_run8 : Option (Grid 11) := box17503_1_gram355_run8Rows.map Grid.ofRows
private theorem box17503_1_gram355_run8_eq : (box17503_1_gram355_run0.bind (run row17503Orientation.signs 8 0x90a29052928121802130321021a9a2859285)) = box17503_1_gram355_run8 := by decide +kernel

private def box17503_1_gram355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram355_run8.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_1_gram355_run16 : Option (Grid 11) := box17503_1_gram355_run16Rows.map Grid.ofRows
private theorem box17503_1_gram355_run16_eq : (box17503_1_gram355_run8.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_1_gram355_run16 := by decide +kernel

private theorem box17503_1_gram355_run : box17503_1_gram353_right.bind (run row17503Orientation.signs 17 0x90a29052928121802130321021a9a2859285918484a082a0a9809580a25050a8a041) = box17503_1_gram355_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x90a29052928121802130321021a9a2859285918484a082a0a9809580a25050a8a041 box17503_1_gram355_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x90a29052928121802130321021a9a2859285 box17503_1_gram355_run8_eq (box17503_1_gram355_run16_eq))

def box17503_1_gram355 : Tree 11 := .close 17 0x90a29052928121802130321021a9a2859285918484a082a0a9809580a25050a8a041
private theorem box17503_1_gram355_checked : box17503_1_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram353_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram355_run (by decide +kernel)

def box17503_1_gram353 : Tree 11 := .split 16 0x90814081a98091849081904184a0918490626052408184a050a8a08140818031 1 10 (156200421425244) box17503_1_gram354 box17503_1_gram355
private theorem box17503_1_gram353_checked : box17503_1_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram351_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram353_run box17503_1_gram353_left_eq box17503_1_gram353_right_eq box17503_1_gram354_checked box17503_1_gram355_checked

def box17503_1_gram351 : Tree 11 := .split 0 0x0 1 8 (69788094493682) box17503_1_gram352 box17503_1_gram353
private theorem box17503_1_gram351_checked : box17503_1_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram345_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram351_run box17503_1_gram351_left_eq box17503_1_gram351_right_eq box17503_1_gram352_checked box17503_1_gram353_checked

def box17503_1_gram345 : Tree 11 := .split 0 0x0 8 10 (-117323378788146) box17503_1_gram346 box17503_1_gram351
private theorem box17503_1_gram345_checked : box17503_1_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram344_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram345_run box17503_1_gram345_left_eq box17503_1_gram345_right_eq box17503_1_gram346_checked box17503_1_gram351_checked

private def box17503_1_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram344_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_1_gram356_run0 : Option (Grid 11) := box17503_1_gram356_run0Rows.map Grid.ofRows
private theorem box17503_1_gram356_run0_eq : (box17503_1_gram344_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_1_gram356_run0 := by decide +kernel

private theorem box17503_1_gram356_run : box17503_1_gram344_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_1_gram356_run0 :=
  box17503_1_gram356_run0_eq

private def box17503_1_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram356_run0 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram356_left : Option (Grid 11) := box17503_1_gram356_leftRows.map Grid.ofRows
private theorem box17503_1_gram356_left_eq : splitChild? row17503Orientation.signs box17503_1_gram356_run0 0 0 8 10 (-117323378788146) false = box17503_1_gram356_left := by decide +kernel

private def box17503_1_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram356_run0 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram356_right : Option (Grid 11) := box17503_1_gram356_rightRows.map Grid.ofRows
private theorem box17503_1_gram356_right_eq : splitChild? row17503Orientation.signs box17503_1_gram356_run0 0 0 8 10 (-117323378788146) true = box17503_1_gram356_right := by decide +kernel

private def box17503_1_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram356_left.bind (run row17503Orientation.signs 5 0x91a484a582a5a285a981))).map Grid.toRows)
private def box17503_1_gram357_run0 : Option (Grid 11) := box17503_1_gram357_run0Rows.map Grid.ofRows
private theorem box17503_1_gram357_run0_eq : (box17503_1_gram356_left.bind (run row17503Orientation.signs 5 0x91a484a582a5a285a981)) = box17503_1_gram357_run0 := by decide +kernel

private theorem box17503_1_gram357_run : box17503_1_gram356_left.bind (run row17503Orientation.signs 5 0x91a484a582a5a285a981) = box17503_1_gram357_run0 :=
  box17503_1_gram357_run0_eq

private def box17503_1_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram357_run0 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram357_left : Option (Grid 11) := box17503_1_gram357_leftRows.map Grid.ofRows
private theorem box17503_1_gram357_left_eq : splitChild? row17503Orientation.signs box17503_1_gram357_run0 0 0 1 8 (69788094493682) false = box17503_1_gram357_left := by decide +kernel

private def box17503_1_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram357_run0 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram357_right : Option (Grid 11) := box17503_1_gram357_rightRows.map Grid.ofRows
private theorem box17503_1_gram357_right_eq : splitChild? row17503Orientation.signs box17503_1_gram357_run0 0 0 1 8 (69788094493682) true = box17503_1_gram357_right := by decide +kernel

private def box17503_1_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram357_left.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a98021804310321053a891a482a35183a253a981908140819041a3212180321053a891a484a1a981a3814081873180312180))).map Grid.toRows)
private def box17503_1_gram358_run0 : Option (Grid 11) := box17503_1_gram358_run0Rows.map Grid.ofRows
private theorem box17503_1_gram358_run0_eq : (box17503_1_gram357_left.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a98021804310321053a891a482a35183a253a981908140819041a3212180321053a891a484a1a981a3814081873180312180)) = box17503_1_gram358_run0 := by decide +kernel

private def box17503_1_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram358_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a98021804310321053a891a482a35183a253a981908140819041a3212180321053a8))).map Grid.toRows)
private def box17503_1_gram358_run8 : Option (Grid 11) := box17503_1_gram358_run8Rows.map Grid.ofRows
private theorem box17503_1_gram358_run8_eq : (box17503_1_gram358_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a98021804310321053a891a482a35183a253a981908140819041a3212180321053a8)) = box17503_1_gram358_run8 := by decide +kernel

private def box17503_1_gram358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram358_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a98021804310321053a891a482a35183a253))).map Grid.toRows)
private def box17503_1_gram358_run16 : Option (Grid 11) := box17503_1_gram358_run16Rows.map Grid.ofRows
private theorem box17503_1_gram358_run16_eq : (box17503_1_gram358_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a98021804310321053a891a482a35183a253)) = box17503_1_gram358_run16 := by decide +kernel

private def box17503_1_gram358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram358_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a980))).map Grid.toRows)
private def box17503_1_gram358_run24 : Option (Grid 11) := box17503_1_gram358_run24Rows.map Grid.ofRows
private theorem box17503_1_gram358_run24_eq : (box17503_1_gram358_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a980)) = box17503_1_gram358_run24 := by decide +kernel

private def box17503_1_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram358_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a4))).map Grid.toRows)
private def box17503_1_gram358_run32 : Option (Grid 11) := box17503_1_gram358_run32Rows.map Grid.ofRows
private theorem box17503_1_gram358_run32_eq : (box17503_1_gram358_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a4)) = box17503_1_gram358_run32 := by decide +kernel

private def box17503_1_gram358_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram358_run32.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a3504397819381))).map Grid.toRows)
private def box17503_1_gram358_run40 : Option (Grid 11) := box17503_1_gram358_run40Rows.map Grid.ofRows
private theorem box17503_1_gram358_run40_eq : (box17503_1_gram358_run32.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a3504397819381)) = box17503_1_gram358_run40 := by decide +kernel

private def box17503_1_gram358_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram358_run40.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a3212180))).map Grid.toRows)
private def box17503_1_gram358_run48 : Option (Grid 11) := box17503_1_gram358_run48Rows.map Grid.ofRows
private theorem box17503_1_gram358_run48_eq : (box17503_1_gram358_run40.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a3212180)) = box17503_1_gram358_run48 := by decide +kernel

private def box17503_1_gram358_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram358_run48.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180))).map Grid.toRows)
private def box17503_1_gram358_run56 : Option (Grid 11) := box17503_1_gram358_run56Rows.map Grid.ofRows
private theorem box17503_1_gram358_run56_eq : (box17503_1_gram358_run48.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a495a393818271a94191802180)) = box17503_1_gram358_run56 := by decide +kernel

private def box17503_1_gram358_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram358_run56.bind (run row17503Orientation.signs 4 0x312032a921a9a985))).map Grid.toRows)
private def box17503_1_gram358_run64 : Option (Grid 11) := box17503_1_gram358_run64Rows.map Grid.ofRows
private theorem box17503_1_gram358_run64_eq : (box17503_1_gram358_run56.bind (run row17503Orientation.signs 4 0x312032a921a9a985)) = box17503_1_gram358_run64 := by decide +kernel

private theorem box17503_1_gram358_run : box17503_1_gram357_left.bind (run row17503Orientation.signs 68 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a98021804310321053a891a482a35183a253a981908140819041a3212180321053a891a484a1a981a3814081873180312180) = box17503_1_gram358_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a98021804310321053a891a482a35183a253a981908140819041a3212180321053a891a484a1a981a3814081873180312180 box17503_1_gram358_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a98021804310321053a891a482a35183a253a981908140819041a3212180321053a8 box17503_1_gram358_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a98021804310321053a891a482a35183a253 box17503_1_gram358_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a980 box17503_1_gram358_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a4 box17503_1_gram358_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a3504397819381 box17503_1_gram358_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a3212180 box17503_1_gram358_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a9a985a28591a495a393818271a94191802180 box17503_1_gram358_run56_eq (box17503_1_gram358_run64_eq))))))))

def box17503_1_gram358 : Tree 11 := .close 68 0x312032a921a9a985a28591a495a393818271a94191802180729697629052928172818271a321218050a8729691a495a382a35043978193819281a321a9802180321053a8a28591a454a382a3a25354a192a19081a321a98021804310321053a891a482a35183a253a981908140819041a3212180321053a891a484a1a981a3814081873180312180
private theorem box17503_1_gram358_checked : box17503_1_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram357_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram358_run (by decide +kernel)

private def box17503_1_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram357_right.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941918090529281a321218050a8a28591a495a382a3508353a8a321a98092a3a25393819081321053a8a9819041a321218091a891a4a98140818031))).map Grid.toRows)
private def box17503_1_gram359_run0 : Option (Grid 11) := box17503_1_gram359_run0Rows.map Grid.ofRows
private theorem box17503_1_gram359_run0_eq : (box17503_1_gram357_right.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941918090529281a321218050a8a28591a495a382a3508353a8a321a98092a3a25393819081321053a8a9819041a321218091a891a4a98140818031)) = box17503_1_gram359_run0 := by decide +kernel

private def box17503_1_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram359_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941918090529281a321218050a8a28591a495a382a3508353a8a321a98092a3a25393819081321053a8a981))).map Grid.toRows)
private def box17503_1_gram359_run8 : Option (Grid 11) := box17503_1_gram359_run8Rows.map Grid.ofRows
private theorem box17503_1_gram359_run8_eq : (box17503_1_gram359_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941918090529281a321218050a8a28591a495a382a3508353a8a321a98092a3a25393819081321053a8a981)) = box17503_1_gram359_run8 := by decide +kernel

private def box17503_1_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram359_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941918090529281a321218050a8a28591a495a382a3508353a8a321))).map Grid.toRows)
private def box17503_1_gram359_run16 : Option (Grid 11) := box17503_1_gram359_run16Rows.map Grid.ofRows
private theorem box17503_1_gram359_run16_eq : (box17503_1_gram359_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941918090529281a321218050a8a28591a495a382a3508353a8a321)) = box17503_1_gram359_run16 := by decide +kernel

private def box17503_1_gram359_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram359_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941918090529281a3212180))).map Grid.toRows)
private def box17503_1_gram359_run24 : Option (Grid 11) := box17503_1_gram359_run24Rows.map Grid.ofRows
private theorem box17503_1_gram359_run24_eq : (box17503_1_gram359_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a985a28591a495a382a39381a941918090529281a3212180)) = box17503_1_gram359_run24 := by decide +kernel

private def box17503_1_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram359_run24.bind (run row17503Orientation.signs 7 0x321032a921a9a985a28591a495a3))).map Grid.toRows)
private def box17503_1_gram359_run32 : Option (Grid 11) := box17503_1_gram359_run32Rows.map Grid.ofRows
private theorem box17503_1_gram359_run32_eq : (box17503_1_gram359_run24.bind (run row17503Orientation.signs 7 0x321032a921a9a985a28591a495a3)) = box17503_1_gram359_run32 := by decide +kernel

private theorem box17503_1_gram359_run : box17503_1_gram357_right.bind (run row17503Orientation.signs 39 0x321032a921a9a985a28591a495a382a39381a941918090529281a321218050a8a28591a495a382a3508353a8a321a98092a3a25393819081321053a8a9819041a321218091a891a4a98140818031) = box17503_1_gram359_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321032a921a9a985a28591a495a382a39381a941918090529281a321218050a8a28591a495a382a3508353a8a321a98092a3a25393819081321053a8a9819041a321218091a891a4a98140818031 box17503_1_gram359_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a921a9a985a28591a495a382a39381a941918090529281a321218050a8a28591a495a382a3508353a8a321a98092a3a25393819081321053a8a981 box17503_1_gram359_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a9a985a28591a495a382a39381a941918090529281a321218050a8a28591a495a382a3508353a8a321 box17503_1_gram359_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a9a985a28591a495a382a39381a941918090529281a3212180 box17503_1_gram359_run24_eq (box17503_1_gram359_run32_eq))))

def box17503_1_gram359 : Tree 11 := .close 39 0x321032a921a9a985a28591a495a382a39381a941918090529281a321218050a8a28591a495a382a3508353a8a321a98092a3a25393819081321053a8a9819041a321218091a891a4a98140818031
private theorem box17503_1_gram359_checked : box17503_1_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram357_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram359_run (by decide +kernel)

def box17503_1_gram357 : Tree 11 := .split 5 0x91a484a582a5a285a981 1 8 (69788094493682) box17503_1_gram358 box17503_1_gram359
private theorem box17503_1_gram357_checked : box17503_1_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram356_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram357_run box17503_1_gram357_left_eq box17503_1_gram357_right_eq box17503_1_gram358_checked box17503_1_gram359_checked

private theorem box17503_1_gram360_run : box17503_1_gram356_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram356_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram356_right

private def box17503_1_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram356_right 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram360_left : Option (Grid 11) := box17503_1_gram360_leftRows.map Grid.ofRows
private theorem box17503_1_gram360_left_eq : splitChild? row17503Orientation.signs box17503_1_gram356_right 0 0 1 8 (69788094493682) false = box17503_1_gram360_left := by decide +kernel

private def box17503_1_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram356_right 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram360_right : Option (Grid 11) := box17503_1_gram360_rightRows.map Grid.ofRows
private theorem box17503_1_gram360_right_eq : splitChild? row17503Orientation.signs box17503_1_gram356_right 0 0 1 8 (69788094493682) true = box17503_1_gram360_right := by decide +kernel

private def box17503_1_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram360_left.bind (run row17503Orientation.signs 8 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a293814381908140819041843182a042a02130431053a8a285918490626052408184a082a032a0a250a31050a8a08140818031))).map Grid.toRows)
private def box17503_1_gram361_run0 : Option (Grid 11) := box17503_1_gram361_run0Rows.map Grid.ofRows
private theorem box17503_1_gram361_run0_eq : (box17503_1_gram360_left.bind (run row17503Orientation.signs 8 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a293814381908140819041843182a042a02130431053a8a285918490626052408184a082a032a0a250a31050a8a08140818031)) = box17503_1_gram361_run0 := by decide +kernel

private def box17503_1_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram361_run0.bind (run row17503Orientation.signs 8 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a293814381908140819041843182a042a02130431053a8a285918490626052408184a0))).map Grid.toRows)
private def box17503_1_gram361_run8 : Option (Grid 11) := box17503_1_gram361_run8Rows.map Grid.ofRows
private theorem box17503_1_gram361_run8_eq : (box17503_1_gram361_run0.bind (run row17503Orientation.signs 8 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a293814381908140819041843182a042a02130431053a8a285918490626052408184a0)) = box17503_1_gram361_run8 := by decide +kernel

private def box17503_1_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram361_run8.bind (run row17503Orientation.signs 8 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a293814381908140819041843182a042a02130))).map Grid.toRows)
private def box17503_1_gram361_run16 : Option (Grid 11) := box17503_1_gram361_run16Rows.map Grid.ofRows
private theorem box17503_1_gram361_run16_eq : (box17503_1_gram361_run8.bind (run row17503Orientation.signs 8 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a293814381908140819041843182a042a02130)) = box17503_1_gram361_run16 := by decide +kernel

private def box17503_1_gram361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram361_run16.bind (run row17503Orientation.signs 8 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a29381))).map Grid.toRows)
private def box17503_1_gram361_run24 : Option (Grid 11) := box17503_1_gram361_run24Rows.map Grid.ofRows
private theorem box17503_1_gram361_run24_eq : (box17503_1_gram361_run16.bind (run row17503Orientation.signs 8 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a29381)) = box17503_1_gram361_run24 := by decide +kernel

private def box17503_1_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram361_run24.bind (run row17503Orientation.signs 8 0xa0929052a0429281908140818431a9802180a920))).map Grid.toRows)
private def box17503_1_gram361_run32 : Option (Grid 11) := box17503_1_gram361_run32Rows.map Grid.ofRows
private theorem box17503_1_gram361_run32_eq : (box17503_1_gram361_run24.bind (run row17503Orientation.signs 8 0xa0929052a0429281908140818431a9802180a920)) = box17503_1_gram361_run32 := by decide +kernel

private def box17503_1_gram361_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram361_run32.bind (run row17503Orientation.signs 2 0xa0929052))).map Grid.toRows)
private def box17503_1_gram361_run40 : Option (Grid 11) := box17503_1_gram361_run40Rows.map Grid.ofRows
private theorem box17503_1_gram361_run40_eq : (box17503_1_gram361_run32.bind (run row17503Orientation.signs 2 0xa0929052)) = box17503_1_gram361_run40 := by decide +kernel

private theorem box17503_1_gram361_run : box17503_1_gram360_left.bind (run row17503Orientation.signs 42 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a293814381908140819041843182a042a02130431053a8a285918490626052408184a082a032a0a250a31050a8a08140818031) = box17503_1_gram361_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a293814381908140819041843182a042a02130431053a8a285918490626052408184a082a032a0a250a31050a8a08140818031 box17503_1_gram361_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a293814381908140819041843182a042a02130431053a8a285918490626052408184a0 box17503_1_gram361_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a293814381908140819041843182a042a02130 box17503_1_gram361_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a29381 box17503_1_gram361_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa0929052a0429281908140818431a9802180a920 box17503_1_gram361_run32_eq (box17503_1_gram361_run40_eq)))))

def box17503_1_gram361 : Tree 11 := .close 42 0xa0929052a0429281908140818431a9802180a92043104298a28592859184954354a293814381908140819041843182a042a02130431053a8a285918490626052408184a082a032a0a250a31050a8a08140818031
private theorem box17503_1_gram361_checked : box17503_1_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram360_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram361_run (by decide +kernel)

private def box17503_1_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram360_right.bind (run row17503Orientation.signs 2 0x91a48031))).map Grid.toRows)
private def box17503_1_gram362_run0 : Option (Grid 11) := box17503_1_gram362_run0Rows.map Grid.ofRows
private theorem box17503_1_gram362_run0_eq : (box17503_1_gram360_right.bind (run row17503Orientation.signs 2 0x91a48031)) = box17503_1_gram362_run0 := by decide +kernel

private theorem box17503_1_gram362_run : box17503_1_gram360_right.bind (run row17503Orientation.signs 2 0x91a48031) = box17503_1_gram362_run0 :=
  box17503_1_gram362_run0_eq

private def box17503_1_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram362_run0 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram362_left : Option (Grid 11) := box17503_1_gram362_leftRows.map Grid.ofRows
private theorem box17503_1_gram362_left_eq : splitChild? row17503Orientation.signs box17503_1_gram362_run0 0 0 1 10 (182118449849976) false = box17503_1_gram362_left := by decide +kernel

private def box17503_1_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram362_run0 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram362_right : Option (Grid 11) := box17503_1_gram362_rightRows.map Grid.ofRows
private theorem box17503_1_gram362_right_eq : splitChild? row17503Orientation.signs box17503_1_gram362_run0 0 0 1 10 (182118449849976) true = box17503_1_gram362_right := by decide +kernel

private def box17503_1_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram362_left.bind (run row17503Orientation.signs 8 0x809490a290529281a98095802180a28591a492a1908182a021a0a980a28591a4a9819081904184a082a0a25050a891a440a1a981a081))).map Grid.toRows)
private def box17503_1_gram363_run0 : Option (Grid 11) := box17503_1_gram363_run0Rows.map Grid.ofRows
private theorem box17503_1_gram363_run0_eq : (box17503_1_gram362_left.bind (run row17503Orientation.signs 8 0x809490a290529281a98095802180a28591a492a1908182a021a0a980a28591a4a9819081904184a082a0a25050a891a440a1a981a081)) = box17503_1_gram363_run0 := by decide +kernel

private def box17503_1_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram363_run0.bind (run row17503Orientation.signs 8 0x809490a290529281a98095802180a28591a492a1908182a021a0a980a28591a4a98190819041))).map Grid.toRows)
private def box17503_1_gram363_run8 : Option (Grid 11) := box17503_1_gram363_run8Rows.map Grid.ofRows
private theorem box17503_1_gram363_run8_eq : (box17503_1_gram363_run0.bind (run row17503Orientation.signs 8 0x809490a290529281a98095802180a28591a492a1908182a021a0a980a28591a4a98190819041)) = box17503_1_gram363_run8 := by decide +kernel

private def box17503_1_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram363_run8.bind (run row17503Orientation.signs 8 0x809490a290529281a98095802180a28591a492a19081))).map Grid.toRows)
private def box17503_1_gram363_run16 : Option (Grid 11) := box17503_1_gram363_run16Rows.map Grid.ofRows
private theorem box17503_1_gram363_run16_eq : (box17503_1_gram363_run8.bind (run row17503Orientation.signs 8 0x809490a290529281a98095802180a28591a492a19081)) = box17503_1_gram363_run16 := by decide +kernel

private def box17503_1_gram363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram363_run16.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_1_gram363_run24 : Option (Grid 11) := box17503_1_gram363_run24Rows.map Grid.ofRows
private theorem box17503_1_gram363_run24_eq : (box17503_1_gram363_run16.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_1_gram363_run24 := by decide +kernel

private theorem box17503_1_gram363_run : box17503_1_gram362_left.bind (run row17503Orientation.signs 27 0x809490a290529281a98095802180a28591a492a1908182a021a0a980a28591a4a9819081904184a082a0a25050a891a440a1a981a081) = box17503_1_gram363_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809490a290529281a98095802180a28591a492a1908182a021a0a980a28591a4a9819081904184a082a0a25050a891a440a1a981a081 box17503_1_gram363_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a290529281a98095802180a28591a492a1908182a021a0a980a28591a4a98190819041 box17503_1_gram363_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a290529281a98095802180a28591a492a19081 box17503_1_gram363_run16_eq (box17503_1_gram363_run24_eq)))

def box17503_1_gram363 : Tree 11 := .close 27 0x809490a290529281a98095802180a28591a492a1908182a021a0a980a28591a4a9819081904184a082a0a25050a891a440a1a981a081
private theorem box17503_1_gram363_checked : box17503_1_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram362_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram363_run (by decide +kernel)

private def box17503_1_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram362_right.bind (run row17503Orientation.signs 8 0x91a4a9809062605290819041431050a891a4508354a1a981408153a891a451a484a1a981a381a041a031))).map Grid.toRows)
private def box17503_1_gram364_run0 : Option (Grid 11) := box17503_1_gram364_run0Rows.map Grid.ofRows
private theorem box17503_1_gram364_run0_eq : (box17503_1_gram362_right.bind (run row17503Orientation.signs 8 0x91a4a9809062605290819041431050a891a4508354a1a981408153a891a451a484a1a981a381a041a031)) = box17503_1_gram364_run0 := by decide +kernel

private def box17503_1_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram364_run0.bind (run row17503Orientation.signs 8 0x91a4a9809062605290819041431050a891a4508354a1a9814081))).map Grid.toRows)
private def box17503_1_gram364_run8 : Option (Grid 11) := box17503_1_gram364_run8Rows.map Grid.ofRows
private theorem box17503_1_gram364_run8_eq : (box17503_1_gram364_run0.bind (run row17503Orientation.signs 8 0x91a4a9809062605290819041431050a891a4508354a1a9814081)) = box17503_1_gram364_run8 := by decide +kernel

private def box17503_1_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram364_run8.bind (run row17503Orientation.signs 5 0x91a4a980906260529081))).map Grid.toRows)
private def box17503_1_gram364_run16 : Option (Grid 11) := box17503_1_gram364_run16Rows.map Grid.ofRows
private theorem box17503_1_gram364_run16_eq : (box17503_1_gram364_run8.bind (run row17503Orientation.signs 5 0x91a4a980906260529081)) = box17503_1_gram364_run16 := by decide +kernel

private theorem box17503_1_gram364_run : box17503_1_gram362_right.bind (run row17503Orientation.signs 21 0x91a4a9809062605290819041431050a891a4508354a1a981408153a891a451a484a1a981a381a041a031) = box17503_1_gram364_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x91a4a9809062605290819041431050a891a4508354a1a981408153a891a451a484a1a981a381a041a031 box17503_1_gram364_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x91a4a9809062605290819041431050a891a4508354a1a9814081 box17503_1_gram364_run8_eq (box17503_1_gram364_run16_eq))

private def box17503_1_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram364_run16 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram364_left : Option (Grid 11) := box17503_1_gram364_leftRows.map Grid.ofRows
private theorem box17503_1_gram364_left_eq : splitChild? row17503Orientation.signs box17503_1_gram364_run16 0 0 8 10 (-104364364575780) false = box17503_1_gram364_left := by decide +kernel

private def box17503_1_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram364_run16 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram364_right : Option (Grid 11) := box17503_1_gram364_rightRows.map Grid.ofRows
private theorem box17503_1_gram364_right_eq : splitChild? row17503Orientation.signs box17503_1_gram364_run16 0 0 8 10 (-104364364575780) true = box17503_1_gram364_right := by decide +kernel

private def box17503_1_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram364_left.bind (run row17503Orientation.signs 8 0xa9329381a941a321918032102198a28591a482a390529281a321a9802180a28591a495a392a382a3a25393819081a980321091a49081a980218053a882a5))).map Grid.toRows)
private def box17503_1_gram365_run0 : Option (Grid 11) := box17503_1_gram365_run0Rows.map Grid.ofRows
private theorem box17503_1_gram365_run0_eq : (box17503_1_gram364_left.bind (run row17503Orientation.signs 8 0xa9329381a941a321918032102198a28591a482a390529281a321a9802180a28591a495a392a382a3a25393819081a980321091a49081a980218053a882a5)) = box17503_1_gram365_run0 := by decide +kernel

private def box17503_1_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram365_run0.bind (run row17503Orientation.signs 8 0xa9329381a941a321918032102198a28591a482a390529281a321a9802180a28591a495a392a382a3a25393819081))).map Grid.toRows)
private def box17503_1_gram365_run8 : Option (Grid 11) := box17503_1_gram365_run8Rows.map Grid.ofRows
private theorem box17503_1_gram365_run8_eq : (box17503_1_gram365_run0.bind (run row17503Orientation.signs 8 0xa9329381a941a321918032102198a28591a482a390529281a321a9802180a28591a495a392a382a3a25393819081)) = box17503_1_gram365_run8 := by decide +kernel

private def box17503_1_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram365_run8.bind (run row17503Orientation.signs 8 0xa9329381a941a321918032102198a28591a482a390529281a321a9802180))).map Grid.toRows)
private def box17503_1_gram365_run16 : Option (Grid 11) := box17503_1_gram365_run16Rows.map Grid.ofRows
private theorem box17503_1_gram365_run16_eq : (box17503_1_gram365_run8.bind (run row17503Orientation.signs 8 0xa9329381a941a321918032102198a28591a482a390529281a321a9802180)) = box17503_1_gram365_run16 := by decide +kernel

private def box17503_1_gram365_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram365_run16.bind (run row17503Orientation.signs 7 0xa9329381a941a321918032102198))).map Grid.toRows)
private def box17503_1_gram365_run24 : Option (Grid 11) := box17503_1_gram365_run24Rows.map Grid.ofRows
private theorem box17503_1_gram365_run24_eq : (box17503_1_gram365_run16.bind (run row17503Orientation.signs 7 0xa9329381a941a321918032102198)) = box17503_1_gram365_run24 := by decide +kernel

private theorem box17503_1_gram365_run : box17503_1_gram364_left.bind (run row17503Orientation.signs 31 0xa9329381a941a321918032102198a28591a482a390529281a321a9802180a28591a495a392a382a3a25393819081a980321091a49081a980218053a882a5) = box17503_1_gram365_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa9329381a941a321918032102198a28591a482a390529281a321a9802180a28591a495a392a382a3a25393819081a980321091a49081a980218053a882a5 box17503_1_gram365_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa9329381a941a321918032102198a28591a482a390529281a321a9802180a28591a495a392a382a3a25393819081 box17503_1_gram365_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa9329381a941a321918032102198a28591a482a390529281a321a9802180 box17503_1_gram365_run16_eq (box17503_1_gram365_run24_eq)))

def box17503_1_gram365 : Tree 11 := .close 31 0xa9329381a941a321918032102198a28591a482a390529281a321a9802180a28591a495a392a382a3a25393819081a980321091a49081a980218053a882a5
private theorem box17503_1_gram365_checked : box17503_1_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram364_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram365_run (by decide +kernel)

private def box17503_1_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram364_right.bind (run row17503Orientation.signs 8 0x84104098905292812180928591a482a0a9809580a250215051a850a851a454a384a140a1a381a0819081))).map Grid.toRows)
private def box17503_1_gram366_run0 : Option (Grid 11) := box17503_1_gram366_run0Rows.map Grid.ofRows
private theorem box17503_1_gram366_run0_eq : (box17503_1_gram364_right.bind (run row17503Orientation.signs 8 0x84104098905292812180928591a482a0a9809580a250215051a850a851a454a384a140a1a381a0819081)) = box17503_1_gram366_run0 := by decide +kernel

private def box17503_1_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram366_run0.bind (run row17503Orientation.signs 8 0x84104098905292812180928591a482a0a9809580a250215051a8))).map Grid.toRows)
private def box17503_1_gram366_run8 : Option (Grid 11) := box17503_1_gram366_run8Rows.map Grid.ofRows
private theorem box17503_1_gram366_run8_eq : (box17503_1_gram366_run0.bind (run row17503Orientation.signs 8 0x84104098905292812180928591a482a0a9809580a250215051a8)) = box17503_1_gram366_run8 := by decide +kernel

private def box17503_1_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram366_run8.bind (run row17503Orientation.signs 5 0x84104098905292812180))).map Grid.toRows)
private def box17503_1_gram366_run16 : Option (Grid 11) := box17503_1_gram366_run16Rows.map Grid.ofRows
private theorem box17503_1_gram366_run16_eq : (box17503_1_gram366_run8.bind (run row17503Orientation.signs 5 0x84104098905292812180)) = box17503_1_gram366_run16 := by decide +kernel

private theorem box17503_1_gram366_run : box17503_1_gram364_right.bind (run row17503Orientation.signs 21 0x84104098905292812180928591a482a0a9809580a250215051a850a851a454a384a140a1a381a0819081) = box17503_1_gram366_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x84104098905292812180928591a482a0a9809580a250215051a850a851a454a384a140a1a381a0819081 box17503_1_gram366_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x84104098905292812180928591a482a0a9809580a250215051a8 box17503_1_gram366_run8_eq (box17503_1_gram366_run16_eq))

def box17503_1_gram366 : Tree 11 := .close 21 0x84104098905292812180928591a482a0a9809580a250215051a850a851a454a384a140a1a381a0819081
private theorem box17503_1_gram366_checked : box17503_1_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram364_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram366_run (by decide +kernel)

def box17503_1_gram364 : Tree 11 := .split 21 0x91a4a9809062605290819041431050a891a4508354a1a981408153a891a451a484a1a981a381a041a031 8 10 (-104364364575780) box17503_1_gram365 box17503_1_gram366
private theorem box17503_1_gram364_checked : box17503_1_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram362_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram364_run box17503_1_gram364_left_eq box17503_1_gram364_right_eq box17503_1_gram365_checked box17503_1_gram366_checked

def box17503_1_gram362 : Tree 11 := .split 2 0x91a48031 1 10 (182118449849976) box17503_1_gram363 box17503_1_gram364
private theorem box17503_1_gram362_checked : box17503_1_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram360_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram362_run box17503_1_gram362_left_eq box17503_1_gram362_right_eq box17503_1_gram363_checked box17503_1_gram364_checked

def box17503_1_gram360 : Tree 11 := .split 0 0x0 1 8 (69788094493682) box17503_1_gram361 box17503_1_gram362
private theorem box17503_1_gram360_checked : box17503_1_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram356_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram360_run box17503_1_gram360_left_eq box17503_1_gram360_right_eq box17503_1_gram361_checked box17503_1_gram362_checked

def box17503_1_gram356 : Tree 11 := .split 1 0xa041 8 10 (-117323378788146) box17503_1_gram357 box17503_1_gram360
private theorem box17503_1_gram356_checked : box17503_1_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram344_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram356_run box17503_1_gram356_left_eq box17503_1_gram356_right_eq box17503_1_gram357_checked box17503_1_gram360_checked

def box17503_1_gram344 : Tree 11 := .split 0 0x0 1 10 (169159435637610) box17503_1_gram345 box17503_1_gram356
private theorem box17503_1_gram344_checked : box17503_1_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram336_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram344_run box17503_1_gram344_left_eq box17503_1_gram344_right_eq box17503_1_gram345_checked box17503_1_gram356_checked

def box17503_1_gram336 : Tree 11 := .split 0 0x0 1 8 (44730220579950) box17503_1_gram337 box17503_1_gram344
theorem box17503_1_gram336_checked : box17503_1_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram314_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram336_run box17503_1_gram336_left_eq box17503_1_gram336_right_eq box17503_1_gram337_checked box17503_1_gram344_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
