module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram366_run : box17503_3_gram342_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram342_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram342_right

private def box17503_3_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram342_right 0 0 1 8 (46575634123925) false).map Grid.toRows)
private def box17503_3_gram366_left : Option (Grid 11) := box17503_3_gram366_leftRows.map Grid.ofRows
private theorem box17503_3_gram366_left_eq : splitChild? row17503Orientation.signs box17503_3_gram342_right 0 0 1 8 (46575634123925) false = box17503_3_gram366_left := by decide +kernel

private def box17503_3_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram342_right 0 0 1 8 (46575634123925) true).map Grid.toRows)
private def box17503_3_gram366_right : Option (Grid 11) := box17503_3_gram366_rightRows.map Grid.ofRows
private theorem box17503_3_gram366_right_eq : splitChild? row17503Orientation.signs box17503_3_gram342_right 0 0 1 8 (46575634123925) true = box17503_3_gram366_right := by decide +kernel

private def box17503_3_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram366_left.bind (run row17503Orientation.signs 4 0x4031438170818731))).map Grid.toRows)
private def box17503_3_gram367_run0 : Option (Grid 11) := box17503_3_gram367_run0Rows.map Grid.ofRows
private theorem box17503_3_gram367_run0_eq : (box17503_3_gram366_left.bind (run row17503Orientation.signs 4 0x4031438170818731)) = box17503_3_gram367_run0 := by decide +kernel

private theorem box17503_3_gram367_run : box17503_3_gram366_left.bind (run row17503Orientation.signs 4 0x4031438170818731) = box17503_3_gram367_run0 :=
  box17503_3_gram367_run0_eq

private def box17503_3_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram367_run0 0 0 1 10 (170209619367749) false).map Grid.toRows)
private def box17503_3_gram367_left : Option (Grid 11) := box17503_3_gram367_leftRows.map Grid.ofRows
private theorem box17503_3_gram367_left_eq : splitChild? row17503Orientation.signs box17503_3_gram367_run0 0 0 1 10 (170209619367749) false = box17503_3_gram367_left := by decide +kernel

private def box17503_3_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram367_run0 0 0 1 10 (170209619367749) true).map Grid.toRows)
private def box17503_3_gram367_right : Option (Grid 11) := box17503_3_gram367_rightRows.map Grid.ofRows
private theorem box17503_3_gram367_right_eq : splitChild? row17503Orientation.signs box17503_3_gram367_run0 0 0 1 10 (170209619367749) true = box17503_3_gram367_right := by decide +kernel

private def box17503_3_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram367_left.bind (run row17503Orientation.signs 5 0x40314310438184a1a071))).map Grid.toRows)
private def box17503_3_gram368_run0 : Option (Grid 11) := box17503_3_gram368_run0Rows.map Grid.ofRows
private theorem box17503_3_gram368_run0_eq : (box17503_3_gram367_left.bind (run row17503Orientation.signs 5 0x40314310438184a1a071)) = box17503_3_gram368_run0 := by decide +kernel

private theorem box17503_3_gram368_run : box17503_3_gram367_left.bind (run row17503Orientation.signs 5 0x40314310438184a1a071) = box17503_3_gram368_run0 :=
  box17503_3_gram368_run0_eq

private def box17503_3_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram368_run0 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram368_left : Option (Grid 11) := box17503_3_gram368_leftRows.map Grid.ofRows
private theorem box17503_3_gram368_left_eq : splitChild? row17503Orientation.signs box17503_3_gram368_run0 0 0 8 10 (-118754469714583) false = box17503_3_gram368_left := by decide +kernel

private def box17503_3_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram368_run0 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram368_right : Option (Grid 11) := box17503_3_gram368_rightRows.map Grid.ofRows
private theorem box17503_3_gram368_right_eq : splitChild? row17503Orientation.signs box17503_3_gram368_run0 0 0 8 10 (-118754469714583) true = box17503_3_gram368_right := by decide +kernel

private def box17503_3_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram368_left.bind (run row17503Orientation.signs 8 0x8671619491a48431a98061204310904140312180431082a5a28591a440314310))).map Grid.toRows)
private def box17503_3_gram369_run0 : Option (Grid 11) := box17503_3_gram369_run0Rows.map Grid.ofRows
private theorem box17503_3_gram369_run0_eq : (box17503_3_gram368_left.bind (run row17503Orientation.signs 8 0x8671619491a48431a98061204310904140312180431082a5a28591a440314310)) = box17503_3_gram369_run0 := by decide +kernel

private def box17503_3_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram369_run0.bind (run row17503Orientation.signs 8 0x8671619491a48431a980612043109041))).map Grid.toRows)
private def box17503_3_gram369_run8 : Option (Grid 11) := box17503_3_gram369_run8Rows.map Grid.ofRows
private theorem box17503_3_gram369_run8_eq : (box17503_3_gram369_run0.bind (run row17503Orientation.signs 8 0x8671619491a48431a980612043109041)) = box17503_3_gram369_run8 := by decide +kernel

private theorem box17503_3_gram369_run : box17503_3_gram368_left.bind (run row17503Orientation.signs 16 0x8671619491a48431a98061204310904140312180431082a5a28591a440314310) = box17503_3_gram369_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8671619491a48431a98061204310904140312180431082a5a28591a440314310 box17503_3_gram369_run0_eq (box17503_3_gram369_run8_eq)

private def box17503_3_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram369_run8 0 0 1 8 (21682040778857) false).map Grid.toRows)
private def box17503_3_gram369_left : Option (Grid 11) := box17503_3_gram369_leftRows.map Grid.ofRows
private theorem box17503_3_gram369_left_eq : splitChild? row17503Orientation.signs box17503_3_gram369_run8 0 0 1 8 (21682040778857) false = box17503_3_gram369_left := by decide +kernel

private def box17503_3_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram369_run8 0 0 1 8 (21682040778857) true).map Grid.toRows)
private def box17503_3_gram369_right : Option (Grid 11) := box17503_3_gram369_rightRows.map Grid.ofRows
private theorem box17503_3_gram369_right_eq : splitChild? row17503Orientation.signs box17503_3_gram369_run8 0 0 1 8 (21682040778857) true = box17503_3_gram369_right := by decide +kernel

private def box17503_3_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram369_left.bind (run row17503Orientation.signs 6 0xa180a140a081408180418431))).map Grid.toRows)
private def box17503_3_gram370_run0 : Option (Grid 11) := box17503_3_gram370_run0Rows.map Grid.ofRows
private theorem box17503_3_gram370_run0_eq : (box17503_3_gram369_left.bind (run row17503Orientation.signs 6 0xa180a140a081408180418431)) = box17503_3_gram370_run0 := by decide +kernel

private theorem box17503_3_gram370_run : box17503_3_gram369_left.bind (run row17503Orientation.signs 6 0xa180a140a081408180418431) = box17503_3_gram370_run0 :=
  box17503_3_gram370_run0_eq

def box17503_3_gram370 : Tree 11 := .close 6 0xa180a140a081408180418431
private theorem box17503_3_gram370_checked : box17503_3_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram369_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram370_run (by decide +kernel)

private def box17503_3_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram369_right.bind (run row17503Orientation.signs 8 0x209692a460949084608490626452605292a1428140818041843184a054a082a042a02180a250a9406520431050a89076608450a284a19781a0819081708140818031))).map Grid.toRows)
private def box17503_3_gram371_run0 : Option (Grid 11) := box17503_3_gram371_run0Rows.map Grid.ofRows
private theorem box17503_3_gram371_run0_eq : (box17503_3_gram369_right.bind (run row17503Orientation.signs 8 0x209692a460949084608490626452605292a1428140818041843184a054a082a042a02180a250a9406520431050a89076608450a284a19781a0819081708140818031)) = box17503_3_gram371_run0 := by decide +kernel

private def box17503_3_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram371_run0.bind (run row17503Orientation.signs 8 0x209692a460949084608490626452605292a1428140818041843184a054a082a042a02180a250a9406520431050a890766084))).map Grid.toRows)
private def box17503_3_gram371_run8 : Option (Grid 11) := box17503_3_gram371_run8Rows.map Grid.ofRows
private theorem box17503_3_gram371_run8_eq : (box17503_3_gram371_run0.bind (run row17503Orientation.signs 8 0x209692a460949084608490626452605292a1428140818041843184a054a082a042a02180a250a9406520431050a890766084)) = box17503_3_gram371_run8 := by decide +kernel

private def box17503_3_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram371_run8.bind (run row17503Orientation.signs 8 0x209692a460949084608490626452605292a1428140818041843184a054a082a042a0))).map Grid.toRows)
private def box17503_3_gram371_run16 : Option (Grid 11) := box17503_3_gram371_run16Rows.map Grid.ofRows
private theorem box17503_3_gram371_run16_eq : (box17503_3_gram371_run8.bind (run row17503Orientation.signs 8 0x209692a460949084608490626452605292a1428140818041843184a054a082a042a0)) = box17503_3_gram371_run16 := by decide +kernel

private def box17503_3_gram371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram371_run16.bind (run row17503Orientation.signs 8 0x209692a460949084608490626452605292a1))).map Grid.toRows)
private def box17503_3_gram371_run24 : Option (Grid 11) := box17503_3_gram371_run24Rows.map Grid.ofRows
private theorem box17503_3_gram371_run24_eq : (box17503_3_gram371_run16.bind (run row17503Orientation.signs 8 0x209692a460949084608490626452605292a1)) = box17503_3_gram371_run24 := by decide +kernel

private def box17503_3_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram371_run24.bind (run row17503Orientation.signs 1 0x2096))).map Grid.toRows)
private def box17503_3_gram371_run32 : Option (Grid 11) := box17503_3_gram371_run32Rows.map Grid.ofRows
private theorem box17503_3_gram371_run32_eq : (box17503_3_gram371_run24.bind (run row17503Orientation.signs 1 0x2096)) = box17503_3_gram371_run32 := by decide +kernel

private theorem box17503_3_gram371_run : box17503_3_gram369_right.bind (run row17503Orientation.signs 33 0x209692a460949084608490626452605292a1428140818041843184a054a082a042a02180a250a9406520431050a89076608450a284a19781a0819081708140818031) = box17503_3_gram371_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x209692a460949084608490626452605292a1428140818041843184a054a082a042a02180a250a9406520431050a89076608450a284a19781a0819081708140818031 box17503_3_gram371_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x209692a460949084608490626452605292a1428140818041843184a054a082a042a02180a250a9406520431050a890766084 box17503_3_gram371_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x209692a460949084608490626452605292a1428140818041843184a054a082a042a0 box17503_3_gram371_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x209692a460949084608490626452605292a1 box17503_3_gram371_run24_eq (box17503_3_gram371_run32_eq))))

def box17503_3_gram371 : Tree 11 := .close 33 0x209692a460949084608490626452605292a1428140818041843184a054a082a042a02180a250a9406520431050a89076608450a284a19781a0819081708140818031
private theorem box17503_3_gram371_checked : box17503_3_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram369_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram371_run (by decide +kernel)

def box17503_3_gram369 : Tree 11 := .split 16 0x8671619491a48431a98061204310904140312180431082a5a28591a440314310 1 8 (21682040778857) box17503_3_gram370 box17503_3_gram371
private theorem box17503_3_gram369_checked : box17503_3_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram368_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram369_run box17503_3_gram369_left_eq box17503_3_gram369_right_eq box17503_3_gram370_checked box17503_3_gram371_checked

private def box17503_3_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram368_right.bind (run row17503Orientation.signs 8 0x8041403184a043a0a310431080a140a1a081))).map Grid.toRows)
private def box17503_3_gram372_run0 : Option (Grid 11) := box17503_3_gram372_run0Rows.map Grid.ofRows
private theorem box17503_3_gram372_run0_eq : (box17503_3_gram368_right.bind (run row17503Orientation.signs 8 0x8041403184a043a0a310431080a140a1a081)) = box17503_3_gram372_run0 := by decide +kernel

private def box17503_3_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram372_run0.bind (run row17503Orientation.signs 1 0x8041))).map Grid.toRows)
private def box17503_3_gram372_run8 : Option (Grid 11) := box17503_3_gram372_run8Rows.map Grid.ofRows
private theorem box17503_3_gram372_run8_eq : (box17503_3_gram372_run0.bind (run row17503Orientation.signs 1 0x8041)) = box17503_3_gram372_run8 := by decide +kernel

private theorem box17503_3_gram372_run : box17503_3_gram368_right.bind (run row17503Orientation.signs 9 0x8041403184a043a0a310431080a140a1a081) = box17503_3_gram372_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x8041403184a043a0a310431080a140a1a081 box17503_3_gram372_run0_eq (box17503_3_gram372_run8_eq)

def box17503_3_gram372 : Tree 11 := .close 9 0x8041403184a043a0a310431080a140a1a081
private theorem box17503_3_gram372_checked : box17503_3_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram368_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram372_run (by decide +kernel)

def box17503_3_gram368 : Tree 11 := .split 5 0x40314310438184a1a071 8 10 (-118754469714583) box17503_3_gram369 box17503_3_gram372
private theorem box17503_3_gram368_checked : box17503_3_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram367_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram368_run box17503_3_gram368_left_eq box17503_3_gram368_right_eq box17503_3_gram369_checked box17503_3_gram372_checked

private def box17503_3_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram367_right.bind (run row17503Orientation.signs 8 0x904191a440818431a9804310408190418431431091a440818431a9804310408190418431431091a44081843143104081a071a04184314310))).map Grid.toRows)
private def box17503_3_gram373_run0 : Option (Grid 11) := box17503_3_gram373_run0Rows.map Grid.ofRows
private theorem box17503_3_gram373_run0_eq : (box17503_3_gram367_right.bind (run row17503Orientation.signs 8 0x904191a440818431a9804310408190418431431091a440818431a9804310408190418431431091a44081843143104081a071a04184314310)) = box17503_3_gram373_run0 := by decide +kernel

private def box17503_3_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram373_run0.bind (run row17503Orientation.signs 8 0x904191a440818431a9804310408190418431431091a440818431a9804310408190418431431091a4))).map Grid.toRows)
private def box17503_3_gram373_run8 : Option (Grid 11) := box17503_3_gram373_run8Rows.map Grid.ofRows
private theorem box17503_3_gram373_run8_eq : (box17503_3_gram373_run0.bind (run row17503Orientation.signs 8 0x904191a440818431a9804310408190418431431091a440818431a9804310408190418431431091a4)) = box17503_3_gram373_run8 := by decide +kernel

private def box17503_3_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram373_run8.bind (run row17503Orientation.signs 8 0x904191a440818431a9804310408190418431431091a44081))).map Grid.toRows)
private def box17503_3_gram373_run16 : Option (Grid 11) := box17503_3_gram373_run16Rows.map Grid.ofRows
private theorem box17503_3_gram373_run16_eq : (box17503_3_gram373_run8.bind (run row17503Orientation.signs 8 0x904191a440818431a9804310408190418431431091a44081)) = box17503_3_gram373_run16 := by decide +kernel

private def box17503_3_gram373_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram373_run16.bind (run row17503Orientation.signs 4 0x904191a440818431))).map Grid.toRows)
private def box17503_3_gram373_run24 : Option (Grid 11) := box17503_3_gram373_run24Rows.map Grid.ofRows
private theorem box17503_3_gram373_run24_eq : (box17503_3_gram373_run16.bind (run row17503Orientation.signs 4 0x904191a440818431)) = box17503_3_gram373_run24 := by decide +kernel

private theorem box17503_3_gram373_run : box17503_3_gram367_right.bind (run row17503Orientation.signs 28 0x904191a440818431a9804310408190418431431091a440818431a9804310408190418431431091a44081843143104081a071a04184314310) = box17503_3_gram373_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x904191a440818431a9804310408190418431431091a440818431a9804310408190418431431091a44081843143104081a071a04184314310 box17503_3_gram373_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x904191a440818431a9804310408190418431431091a440818431a9804310408190418431431091a4 box17503_3_gram373_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x904191a440818431a9804310408190418431431091a44081 box17503_3_gram373_run16_eq (box17503_3_gram373_run24_eq)))

private def box17503_3_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram373_run24 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram373_left : Option (Grid 11) := box17503_3_gram373_leftRows.map Grid.ofRows
private theorem box17503_3_gram373_left_eq : splitChild? row17503Orientation.signs box17503_3_gram373_run24 0 0 8 10 (-118754469714583) false = box17503_3_gram373_left := by decide +kernel

private def box17503_3_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram373_run24 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram373_right : Option (Grid 11) := box17503_3_gram373_rightRows.map Grid.ofRows
private theorem box17503_3_gram373_right_eq : splitChild? row17503Orientation.signs box17503_3_gram373_run24 0 0 8 10 (-118754469714583) true = box17503_3_gram373_right := by decide +kernel

private def box17503_3_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram373_left.bind (run row17503Orientation.signs 8 0x6194908140818431431053a891a440818431a980431090814081a341843161204310321091a440818431a9802180431082a5a285))).map Grid.toRows)
private def box17503_3_gram374_run0 : Option (Grid 11) := box17503_3_gram374_run0Rows.map Grid.ofRows
private theorem box17503_3_gram374_run0_eq : (box17503_3_gram373_left.bind (run row17503Orientation.signs 8 0x6194908140818431431053a891a440818431a980431090814081a341843161204310321091a440818431a9802180431082a5a285)) = box17503_3_gram374_run0 := by decide +kernel

private def box17503_3_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram374_run0.bind (run row17503Orientation.signs 8 0x6194908140818431431053a891a440818431a980431090814081a3418431612043103210))).map Grid.toRows)
private def box17503_3_gram374_run8 : Option (Grid 11) := box17503_3_gram374_run8Rows.map Grid.ofRows
private theorem box17503_3_gram374_run8_eq : (box17503_3_gram374_run0.bind (run row17503Orientation.signs 8 0x6194908140818431431053a891a440818431a980431090814081a3418431612043103210)) = box17503_3_gram374_run8 := by decide +kernel

private def box17503_3_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram374_run8.bind (run row17503Orientation.signs 8 0x6194908140818431431053a891a440818431a980))).map Grid.toRows)
private def box17503_3_gram374_run16 : Option (Grid 11) := box17503_3_gram374_run16Rows.map Grid.ofRows
private theorem box17503_3_gram374_run16_eq : (box17503_3_gram374_run8.bind (run row17503Orientation.signs 8 0x6194908140818431431053a891a440818431a980)) = box17503_3_gram374_run16 := by decide +kernel

private def box17503_3_gram374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram374_run16.bind (run row17503Orientation.signs 2 0x61949081))).map Grid.toRows)
private def box17503_3_gram374_run24 : Option (Grid 11) := box17503_3_gram374_run24Rows.map Grid.ofRows
private theorem box17503_3_gram374_run24_eq : (box17503_3_gram374_run16.bind (run row17503Orientation.signs 2 0x61949081)) = box17503_3_gram374_run24 := by decide +kernel

private theorem box17503_3_gram374_run : box17503_3_gram373_left.bind (run row17503Orientation.signs 26 0x6194908140818431431053a891a440818431a980431090814081a341843161204310321091a440818431a9802180431082a5a285) = box17503_3_gram374_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x6194908140818431431053a891a440818431a980431090814081a341843161204310321091a440818431a9802180431082a5a285 box17503_3_gram374_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x6194908140818431431053a891a440818431a980431090814081a3418431612043103210 box17503_3_gram374_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x6194908140818431431053a891a440818431a980 box17503_3_gram374_run16_eq (box17503_3_gram374_run24_eq)))

private def box17503_3_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram374_run24 0 0 1 8 (21682040778857) false).map Grid.toRows)
private def box17503_3_gram374_left : Option (Grid 11) := box17503_3_gram374_leftRows.map Grid.ofRows
private theorem box17503_3_gram374_left_eq : splitChild? row17503Orientation.signs box17503_3_gram374_run24 0 0 1 8 (21682040778857) false = box17503_3_gram374_left := by decide +kernel

private def box17503_3_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram374_run24 0 0 1 8 (21682040778857) true).map Grid.toRows)
private def box17503_3_gram374_right : Option (Grid 11) := box17503_3_gram374_rightRows.map Grid.ofRows
private theorem box17503_3_gram374_right_eq : splitChild? row17503Orientation.signs box17503_3_gram374_run24 0 0 1 8 (21682040778857) true = box17503_3_gram374_right := by decide +kernel

private def box17503_3_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram374_left.bind (run row17503Orientation.signs 8 0x8041403184a0431080a14381a08140818431))).map Grid.toRows)
private def box17503_3_gram375_run0 : Option (Grid 11) := box17503_3_gram375_run0Rows.map Grid.ofRows
private theorem box17503_3_gram375_run0_eq : (box17503_3_gram374_left.bind (run row17503Orientation.signs 8 0x8041403184a0431080a14381a08140818431)) = box17503_3_gram375_run0 := by decide +kernel

private def box17503_3_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram375_run0.bind (run row17503Orientation.signs 1 0x8041))).map Grid.toRows)
private def box17503_3_gram375_run8 : Option (Grid 11) := box17503_3_gram375_run8Rows.map Grid.ofRows
private theorem box17503_3_gram375_run8_eq : (box17503_3_gram375_run0.bind (run row17503Orientation.signs 1 0x8041)) = box17503_3_gram375_run8 := by decide +kernel

private theorem box17503_3_gram375_run : box17503_3_gram374_left.bind (run row17503Orientation.signs 9 0x8041403184a0431080a14381a08140818431) = box17503_3_gram375_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x8041403184a0431080a14381a08140818431 box17503_3_gram375_run0_eq (box17503_3_gram375_run8_eq)

def box17503_3_gram375 : Tree 11 := .close 9 0x8041403184a0431080a14381a08140818431
private theorem box17503_3_gram375_checked : box17503_3_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram374_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram375_run (by decide +kernel)

private def box17503_3_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram374_right.bind (run row17503Orientation.signs 8 0x84304310409880949062605243819281408192719241843184a082a042a0a28021806520431050a891a4608482a3a25384a19781a381a0814081867184318031a9804310))).map Grid.toRows)
private def box17503_3_gram376_run0 : Option (Grid 11) := box17503_3_gram376_run0Rows.map Grid.ofRows
private theorem box17503_3_gram376_run0_eq : (box17503_3_gram374_right.bind (run row17503Orientation.signs 8 0x84304310409880949062605243819281408192719241843184a082a042a0a28021806520431050a891a4608482a3a25384a19781a381a0814081867184318031a9804310)) = box17503_3_gram376_run0 := by decide +kernel

private def box17503_3_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram376_run0.bind (run row17503Orientation.signs 8 0x84304310409880949062605243819281408192719241843184a082a042a0a28021806520431050a891a4608482a3a25384a19781))).map Grid.toRows)
private def box17503_3_gram376_run8 : Option (Grid 11) := box17503_3_gram376_run8Rows.map Grid.ofRows
private theorem box17503_3_gram376_run8_eq : (box17503_3_gram376_run0.bind (run row17503Orientation.signs 8 0x84304310409880949062605243819281408192719241843184a082a042a0a28021806520431050a891a4608482a3a25384a19781)) = box17503_3_gram376_run8 := by decide +kernel

private def box17503_3_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram376_run8.bind (run row17503Orientation.signs 8 0x84304310409880949062605243819281408192719241843184a082a042a0a28021806520))).map Grid.toRows)
private def box17503_3_gram376_run16 : Option (Grid 11) := box17503_3_gram376_run16Rows.map Grid.ofRows
private theorem box17503_3_gram376_run16_eq : (box17503_3_gram376_run8.bind (run row17503Orientation.signs 8 0x84304310409880949062605243819281408192719241843184a082a042a0a28021806520)) = box17503_3_gram376_run16 := by decide +kernel

private def box17503_3_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram376_run16.bind (run row17503Orientation.signs 8 0x8430431040988094906260524381928140819271))).map Grid.toRows)
private def box17503_3_gram376_run24 : Option (Grid 11) := box17503_3_gram376_run24Rows.map Grid.ofRows
private theorem box17503_3_gram376_run24_eq : (box17503_3_gram376_run16.bind (run row17503Orientation.signs 8 0x8430431040988094906260524381928140819271)) = box17503_3_gram376_run24 := by decide +kernel

private def box17503_3_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram376_run24.bind (run row17503Orientation.signs 2 0x84304310))).map Grid.toRows)
private def box17503_3_gram376_run32 : Option (Grid 11) := box17503_3_gram376_run32Rows.map Grid.ofRows
private theorem box17503_3_gram376_run32_eq : (box17503_3_gram376_run24.bind (run row17503Orientation.signs 2 0x84304310)) = box17503_3_gram376_run32 := by decide +kernel

private theorem box17503_3_gram376_run : box17503_3_gram374_right.bind (run row17503Orientation.signs 34 0x84304310409880949062605243819281408192719241843184a082a042a0a28021806520431050a891a4608482a3a25384a19781a381a0814081867184318031a9804310) = box17503_3_gram376_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x84304310409880949062605243819281408192719241843184a082a042a0a28021806520431050a891a4608482a3a25384a19781a381a0814081867184318031a9804310 box17503_3_gram376_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x84304310409880949062605243819281408192719241843184a082a042a0a28021806520431050a891a4608482a3a25384a19781 box17503_3_gram376_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x84304310409880949062605243819281408192719241843184a082a042a0a28021806520 box17503_3_gram376_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8430431040988094906260524381928140819271 box17503_3_gram376_run24_eq (box17503_3_gram376_run32_eq))))

def box17503_3_gram376 : Tree 11 := .close 34 0x84304310409880949062605243819281408192719241843184a082a042a0a28021806520431050a891a4608482a3a25384a19781a381a0814081867184318031a9804310
private theorem box17503_3_gram376_checked : box17503_3_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram374_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram376_run (by decide +kernel)

def box17503_3_gram374 : Tree 11 := .split 26 0x6194908140818431431053a891a440818431a980431090814081a341843161204310321091a440818431a9802180431082a5a285 1 8 (21682040778857) box17503_3_gram375 box17503_3_gram376
private theorem box17503_3_gram374_checked : box17503_3_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram373_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram374_run box17503_3_gram374_left_eq box17503_3_gram374_right_eq box17503_3_gram375_checked box17503_3_gram376_checked

private def box17503_3_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram373_right.bind (run row17503Orientation.signs 8 0xa940a9209076a28590846052978140818041843184a082a0431050a880a140a1a081))).map Grid.toRows)
private def box17503_3_gram377_run0 : Option (Grid 11) := box17503_3_gram377_run0Rows.map Grid.ofRows
private theorem box17503_3_gram377_run0_eq : (box17503_3_gram373_right.bind (run row17503Orientation.signs 8 0xa940a9209076a28590846052978140818041843184a082a0431050a880a140a1a081)) = box17503_3_gram377_run0 := by decide +kernel

private def box17503_3_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram377_run0.bind (run row17503Orientation.signs 8 0xa940a9209076a28590846052978140818041))).map Grid.toRows)
private def box17503_3_gram377_run8 : Option (Grid 11) := box17503_3_gram377_run8Rows.map Grid.ofRows
private theorem box17503_3_gram377_run8_eq : (box17503_3_gram377_run0.bind (run row17503Orientation.signs 8 0xa940a9209076a28590846052978140818041)) = box17503_3_gram377_run8 := by decide +kernel

private def box17503_3_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram377_run8.bind (run row17503Orientation.signs 1 0xa940))).map Grid.toRows)
private def box17503_3_gram377_run16 : Option (Grid 11) := box17503_3_gram377_run16Rows.map Grid.ofRows
private theorem box17503_3_gram377_run16_eq : (box17503_3_gram377_run8.bind (run row17503Orientation.signs 1 0xa940)) = box17503_3_gram377_run16 := by decide +kernel

private theorem box17503_3_gram377_run : box17503_3_gram373_right.bind (run row17503Orientation.signs 17 0xa940a9209076a28590846052978140818041843184a082a0431050a880a140a1a081) = box17503_3_gram377_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa940a9209076a28590846052978140818041843184a082a0431050a880a140a1a081 box17503_3_gram377_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa940a9209076a28590846052978140818041 box17503_3_gram377_run8_eq (box17503_3_gram377_run16_eq))

def box17503_3_gram377 : Tree 11 := .close 17 0xa940a9209076a28590846052978140818041843184a082a0431050a880a140a1a081
private theorem box17503_3_gram377_checked : box17503_3_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram373_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram377_run (by decide +kernel)

def box17503_3_gram373 : Tree 11 := .split 28 0x904191a440818431a9804310408190418431431091a440818431a9804310408190418431431091a44081843143104081a071a04184314310 8 10 (-118754469714583) box17503_3_gram374 box17503_3_gram377
private theorem box17503_3_gram373_checked : box17503_3_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram367_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram373_run box17503_3_gram373_left_eq box17503_3_gram373_right_eq box17503_3_gram374_checked box17503_3_gram377_checked

def box17503_3_gram367 : Tree 11 := .split 4 0x4031438170818731 1 10 (170209619367749) box17503_3_gram368 box17503_3_gram373
private theorem box17503_3_gram367_checked : box17503_3_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram366_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram367_run box17503_3_gram367_left_eq box17503_3_gram367_right_eq box17503_3_gram368_checked box17503_3_gram373_checked

private def box17503_3_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram366_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram378_run0 : Option (Grid 11) := box17503_3_gram378_run0Rows.map Grid.ofRows
private theorem box17503_3_gram378_run0_eq : (box17503_3_gram366_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram378_run0 := by decide +kernel

private theorem box17503_3_gram378_run : box17503_3_gram366_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram378_run0 :=
  box17503_3_gram378_run0_eq

private def box17503_3_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram378_run0 0 0 1 10 (170209619367749) false).map Grid.toRows)
private def box17503_3_gram378_left : Option (Grid 11) := box17503_3_gram378_leftRows.map Grid.ofRows
private theorem box17503_3_gram378_left_eq : splitChild? row17503Orientation.signs box17503_3_gram378_run0 0 0 1 10 (170209619367749) false = box17503_3_gram378_left := by decide +kernel

private def box17503_3_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram378_run0 0 0 1 10 (170209619367749) true).map Grid.toRows)
private def box17503_3_gram378_right : Option (Grid 11) := box17503_3_gram378_rightRows.map Grid.ofRows
private theorem box17503_3_gram378_right_eq : splitChild? row17503Orientation.signs box17503_3_gram378_run0 0 0 1 10 (170209619367749) true = box17503_3_gram378_right := by decide +kernel

private theorem box17503_3_gram379_run : box17503_3_gram378_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram378_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram378_left

private def box17503_3_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram378_left 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram379_left : Option (Grid 11) := box17503_3_gram379_leftRows.map Grid.ofRows
private theorem box17503_3_gram379_left_eq : splitChild? row17503Orientation.signs box17503_3_gram378_left 0 0 8 10 (-118754469714583) false = box17503_3_gram379_left := by decide +kernel

private def box17503_3_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram378_left 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram379_right : Option (Grid 11) := box17503_3_gram379_rightRows.map Grid.ofRows
private theorem box17503_3_gram379_right_eq : splitChild? row17503Orientation.signs box17503_3_gram378_left 0 0 8 10 (-118754469714583) true = box17503_3_gram379_right := by decide +kernel

private def box17503_3_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram379_left.bind (run row17503Orientation.signs 6 0x91a4a981408182a591a484a1))).map Grid.toRows)
private def box17503_3_gram380_run0 : Option (Grid 11) := box17503_3_gram380_run0Rows.map Grid.ofRows
private theorem box17503_3_gram380_run0_eq : (box17503_3_gram379_left.bind (run row17503Orientation.signs 6 0x91a4a981408182a591a484a1)) = box17503_3_gram380_run0 := by decide +kernel

private theorem box17503_3_gram380_run : box17503_3_gram379_left.bind (run row17503Orientation.signs 6 0x91a4a981408182a591a484a1) = box17503_3_gram380_run0 :=
  box17503_3_gram380_run0_eq

private def box17503_3_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram380_run0 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram380_left : Option (Grid 11) := box17503_3_gram380_leftRows.map Grid.ofRows
private theorem box17503_3_gram380_left_eq : splitChild? row17503Orientation.signs box17503_3_gram380_run0 0 0 1 8 (71469227468993) false = box17503_3_gram380_left := by decide +kernel

private def box17503_3_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram380_run0 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram380_right : Option (Grid 11) := box17503_3_gram380_rightRows.map Grid.ofRows
private theorem box17503_3_gram380_right_eq : splitChild? row17503Orientation.signs box17503_3_gram380_run0 0 0 1 8 (71469227468993) true = box17503_3_gram380_right := by decide +kernel

private def box17503_3_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram380_left.bind (run row17503Orientation.signs 8 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254605242819081408184a0a98050a891a454a19781a081a041a980421051834081218053a884a1a3817081904187318031))).map Grid.toRows)
private def box17503_3_gram381_run0 : Option (Grid 11) := box17503_3_gram381_run0Rows.map Grid.ofRows
private theorem box17503_3_gram381_run0_eq : (box17503_3_gram380_left.bind (run row17503Orientation.signs 8 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254605242819081408184a0a98050a891a454a19781a081a041a980421051834081218053a884a1a3817081904187318031)) = box17503_3_gram381_run0 := by decide +kernel

private def box17503_3_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram381_run0.bind (run row17503Orientation.signs 8 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254605242819081408184a0a98050a891a454a19781a081a041a980421051834081))).map Grid.toRows)
private def box17503_3_gram381_run8 : Option (Grid 11) := box17503_3_gram381_run8Rows.map Grid.ofRows
private theorem box17503_3_gram381_run8_eq : (box17503_3_gram381_run0.bind (run row17503Orientation.signs 8 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254605242819081408184a0a98050a891a454a19781a081a041a980421051834081)) = box17503_3_gram381_run8 := by decide +kernel

private def box17503_3_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram381_run8.bind (run row17503Orientation.signs 8 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254605242819081408184a0a98050a891a4))).map Grid.toRows)
private def box17503_3_gram381_run16 : Option (Grid 11) := box17503_3_gram381_run16Rows.map Grid.ofRows
private theorem box17503_3_gram381_run16_eq : (box17503_3_gram381_run8.bind (run row17503Orientation.signs 8 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254605242819081408184a0a98050a891a4)) = box17503_3_gram381_run16 := by decide +kernel

private def box17503_3_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram381_run16.bind (run row17503Orientation.signs 8 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254))).map Grid.toRows)
private def box17503_3_gram381_run24 : Option (Grid 11) := box17503_3_gram381_run24Rows.map Grid.ofRows
private theorem box17503_3_gram381_run24_eq : (box17503_3_gram381_run16.bind (run row17503Orientation.signs 8 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254)) = box17503_3_gram381_run24 := by decide +kernel

private def box17503_3_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram381_run24.bind (run row17503Orientation.signs 8 0x609490a29052a28192819081408184a082a095806480))).map Grid.toRows)
private def box17503_3_gram381_run32 : Option (Grid 11) := box17503_3_gram381_run32Rows.map Grid.ofRows
private theorem box17503_3_gram381_run32_eq : (box17503_3_gram381_run24.bind (run row17503Orientation.signs 8 0x609490a29052a28192819081408184a082a095806480)) = box17503_3_gram381_run32 := by decide +kernel

private def box17503_3_gram381_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram381_run32.bind (run row17503Orientation.signs 3 0x609490a29052))).map Grid.toRows)
private def box17503_3_gram381_run40 : Option (Grid 11) := box17503_3_gram381_run40Rows.map Grid.ofRows
private theorem box17503_3_gram381_run40_eq : (box17503_3_gram381_run32.bind (run row17503Orientation.signs 3 0x609490a29052)) = box17503_3_gram381_run40 := by decide +kernel

private theorem box17503_3_gram381_run : box17503_3_gram380_left.bind (run row17503Orientation.signs 43 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254605242819081408184a0a98050a891a454a19781a081a041a980421051834081218053a884a1a3817081904187318031) = box17503_3_gram381_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254605242819081408184a0a98050a891a454a19781a081a041a980421051834081218053a884a1a3817081904187318031 box17503_3_gram381_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254605242819081408184a0a98050a891a454a19781a081a041a980421051834081 box17503_3_gram381_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254605242819081408184a0a98050a891a4 box17503_3_gram381_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254 box17503_3_gram381_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x609490a29052a28192819081408184a082a095806480 box17503_3_gram381_run32_eq (box17503_3_gram381_run40_eq)))))

def box17503_3_gram381 : Tree 11 := .close 43 0x609490a29052a28192819081408184a082a0958064802180a94064209076a28592a491848254605242819081408184a0a98050a891a454a19781a081a041a980421051834081218053a884a1a3817081904187318031
private theorem box17503_3_gram381_checked : box17503_3_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram380_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram381_run (by decide +kernel)

private def box17503_3_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram380_right.bind (run row17503Orientation.signs 8 0xa082a28590818231321021808231321040819041218091a484a1a98140818031))).map Grid.toRows)
private def box17503_3_gram382_run0 : Option (Grid 11) := box17503_3_gram382_run0Rows.map Grid.ofRows
private theorem box17503_3_gram382_run0_eq : (box17503_3_gram380_right.bind (run row17503Orientation.signs 8 0xa082a28590818231321021808231321040819041218091a484a1a98140818031)) = box17503_3_gram382_run0 := by decide +kernel

private def box17503_3_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram382_run0.bind (run row17503Orientation.signs 8 0xa082a285908182313210218082313210))).map Grid.toRows)
private def box17503_3_gram382_run8 : Option (Grid 11) := box17503_3_gram382_run8Rows.map Grid.ofRows
private theorem box17503_3_gram382_run8_eq : (box17503_3_gram382_run0.bind (run row17503Orientation.signs 8 0xa082a285908182313210218082313210)) = box17503_3_gram382_run8 := by decide +kernel

private theorem box17503_3_gram382_run : box17503_3_gram380_right.bind (run row17503Orientation.signs 16 0xa082a28590818231321021808231321040819041218091a484a1a98140818031) = box17503_3_gram382_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa082a28590818231321021808231321040819041218091a484a1a98140818031 box17503_3_gram382_run0_eq (box17503_3_gram382_run8_eq)

private def box17503_3_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram382_run8 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram382_left : Option (Grid 11) := box17503_3_gram382_leftRows.map Grid.ofRows
private theorem box17503_3_gram382_left_eq : splitChild? row17503Orientation.signs box17503_3_gram382_run8 0 0 1 10 (157345831954457) false = box17503_3_gram382_left := by decide +kernel

private def box17503_3_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram382_run8 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram382_right : Option (Grid 11) := box17503_3_gram382_rightRows.map Grid.ofRows
private theorem box17503_3_gram382_right_eq : splitChild? row17503Orientation.signs box17503_3_gram382_run8 0 0 1 10 (157345831954457) true = box17503_3_gram382_right := by decide +kernel

private def box17503_3_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram382_left.bind (run row17503Orientation.signs 8 0x109891a491a290a2a08290529281a9809580a92050a8a285906292a182a1a081a041a9802180))).map Grid.toRows)
private def box17503_3_gram383_run0 : Option (Grid 11) := box17503_3_gram383_run0Rows.map Grid.ofRows
private theorem box17503_3_gram383_run0_eq : (box17503_3_gram382_left.bind (run row17503Orientation.signs 8 0x109891a491a290a2a08290529281a9809580a92050a8a285906292a182a1a081a041a9802180)) = box17503_3_gram383_run0 := by decide +kernel

private def box17503_3_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram383_run0.bind (run row17503Orientation.signs 8 0x109891a491a290a2a08290529281a9809580a92050a8))).map Grid.toRows)
private def box17503_3_gram383_run8 : Option (Grid 11) := box17503_3_gram383_run8Rows.map Grid.ofRows
private theorem box17503_3_gram383_run8_eq : (box17503_3_gram383_run0.bind (run row17503Orientation.signs 8 0x109891a491a290a2a08290529281a9809580a92050a8)) = box17503_3_gram383_run8 := by decide +kernel

private def box17503_3_gram383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram383_run8.bind (run row17503Orientation.signs 3 0x109891a491a2))).map Grid.toRows)
private def box17503_3_gram383_run16 : Option (Grid 11) := box17503_3_gram383_run16Rows.map Grid.ofRows
private theorem box17503_3_gram383_run16_eq : (box17503_3_gram383_run8.bind (run row17503Orientation.signs 3 0x109891a491a2)) = box17503_3_gram383_run16 := by decide +kernel

private theorem box17503_3_gram383_run : box17503_3_gram382_left.bind (run row17503Orientation.signs 19 0x109891a491a290a2a08290529281a9809580a92050a8a285906292a182a1a081a041a9802180) = box17503_3_gram383_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x109891a491a290a2a08290529281a9809580a92050a8a285906292a182a1a081a041a9802180 box17503_3_gram383_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x109891a491a290a2a08290529281a9809580a92050a8 box17503_3_gram383_run8_eq (box17503_3_gram383_run16_eq))

def box17503_3_gram383 : Tree 11 := .close 19 0x109891a491a290a2a08290529281a9809580a92050a8a285906292a182a1a081a041a9802180
private theorem box17503_3_gram383_checked : box17503_3_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram382_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram383_run (by decide +kernel)

private def box17503_3_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram382_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a94182319180321091a4905292a1a98050a8a28595a3504393819081a04153a891a454a1438140818231a321a980218051a484a1))).map Grid.toRows)
private def box17503_3_gram384_run0 : Option (Grid 11) := box17503_3_gram384_run0Rows.map Grid.ofRows
private theorem box17503_3_gram384_run0_eq : (box17503_3_gram382_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a94182319180321091a4905292a1a98050a8a28595a3504393819081a04153a891a454a1438140818231a321a980218051a484a1)) = box17503_3_gram384_run0 := by decide +kernel

private def box17503_3_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram384_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a94182319180321091a4905292a1a98050a8a28595a3504393819081a04153a891a454a1))).map Grid.toRows)
private def box17503_3_gram384_run8 : Option (Grid 11) := box17503_3_gram384_run8Rows.map Grid.ofRows
private theorem box17503_3_gram384_run8_eq : (box17503_3_gram384_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a94182319180321091a4905292a1a98050a8a28595a3504393819081a04153a891a454a1)) = box17503_3_gram384_run8 := by decide +kernel

private def box17503_3_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram384_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a94182319180321091a4905292a1a98050a8a285))).map Grid.toRows)
private def box17503_3_gram384_run16 : Option (Grid 11) := box17503_3_gram384_run16Rows.map Grid.ofRows
private theorem box17503_3_gram384_run16_eq : (box17503_3_gram384_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a94182319180321091a4905292a1a98050a8a285)) = box17503_3_gram384_run16 := by decide +kernel

private def box17503_3_gram384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram384_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231))).map Grid.toRows)
private def box17503_3_gram384_run24 : Option (Grid 11) := box17503_3_gram384_run24Rows.map Grid.ofRows
private theorem box17503_3_gram384_run24_eq : (box17503_3_gram384_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a49381a9418231)) = box17503_3_gram384_run24 := by decide +kernel

private theorem box17503_3_gram384_run : box17503_3_gram382_right.bind (run row17503Orientation.signs 32 0x312032a921a9a28591a49381a94182319180321091a4905292a1a98050a8a28595a3504393819081a04153a891a454a1438140818231a321a980218051a484a1) = box17503_3_gram384_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x312032a921a9a28591a49381a94182319180321091a4905292a1a98050a8a28595a3504393819081a04153a891a454a1438140818231a321a980218051a484a1 box17503_3_gram384_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x312032a921a9a28591a49381a94182319180321091a4905292a1a98050a8a28595a3504393819081a04153a891a454a1 box17503_3_gram384_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a9a28591a49381a94182319180321091a4905292a1a98050a8a285 box17503_3_gram384_run16_eq (box17503_3_gram384_run24_eq)))

def box17503_3_gram384 : Tree 11 := .close 32 0x312032a921a9a28591a49381a94182319180321091a4905292a1a98050a8a28595a3504393819081a04153a891a454a1438140818231a321a980218051a484a1
private theorem box17503_3_gram384_checked : box17503_3_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram382_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram384_run (by decide +kernel)

def box17503_3_gram382 : Tree 11 := .split 16 0xa082a28590818231321021808231321040819041218091a484a1a98140818031 1 10 (157345831954457) box17503_3_gram383 box17503_3_gram384
private theorem box17503_3_gram382_checked : box17503_3_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram380_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram382_run box17503_3_gram382_left_eq box17503_3_gram382_right_eq box17503_3_gram383_checked box17503_3_gram384_checked

def box17503_3_gram380 : Tree 11 := .split 6 0x91a4a981408182a591a484a1 1 8 (71469227468993) box17503_3_gram381 box17503_3_gram382
private theorem box17503_3_gram380_checked : box17503_3_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram379_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram380_run box17503_3_gram380_left_eq box17503_3_gram380_right_eq box17503_3_gram381_checked box17503_3_gram382_checked

private theorem box17503_3_gram385_run : box17503_3_gram379_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram379_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram379_right

private def box17503_3_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram379_right 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram385_left : Option (Grid 11) := box17503_3_gram385_leftRows.map Grid.ofRows
private theorem box17503_3_gram385_left_eq : splitChild? row17503Orientation.signs box17503_3_gram379_right 0 0 1 8 (71469227468993) false = box17503_3_gram385_left := by decide +kernel

private def box17503_3_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram379_right 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram385_right : Option (Grid 11) := box17503_3_gram385_rightRows.map Grid.ofRows
private theorem box17503_3_gram385_right_eq : splitChild? row17503Orientation.signs box17503_3_gram379_right 0 0 1 8 (71469227468993) true = box17503_3_gram385_right := by decide +kernel

private def box17503_3_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram385_left.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a340a28593849184438184a082a0a25050a840a1a0818031))).map Grid.toRows)
private def box17503_3_gram386_run0 : Option (Grid 11) := box17503_3_gram386_run0Rows.map Grid.ofRows
private theorem box17503_3_gram386_run0_eq : (box17503_3_gram385_left.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a340a28593849184438184a082a0a25050a840a1a0818031)) = box17503_3_gram386_run0 := by decide +kernel

private def box17503_3_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram386_run0.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a340a28593849184))).map Grid.toRows)
private def box17503_3_gram386_run8 : Option (Grid 11) := box17503_3_gram386_run8Rows.map Grid.ofRows
private theorem box17503_3_gram386_run8_eq : (box17503_3_gram386_run0.bind (run row17503Orientation.signs 8 0x82919281923182a032a021a0a340a28593849184)) = box17503_3_gram386_run8 := by decide +kernel

private def box17503_3_gram386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram386_run8.bind (run row17503Orientation.signs 2 0x82919281))).map Grid.toRows)
private def box17503_3_gram386_run16 : Option (Grid 11) := box17503_3_gram386_run16Rows.map Grid.ofRows
private theorem box17503_3_gram386_run16_eq : (box17503_3_gram386_run8.bind (run row17503Orientation.signs 2 0x82919281)) = box17503_3_gram386_run16 := by decide +kernel

private theorem box17503_3_gram386_run : box17503_3_gram385_left.bind (run row17503Orientation.signs 18 0x82919281923182a032a021a0a340a28593849184438184a082a0a25050a840a1a0818031) = box17503_3_gram386_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x82919281923182a032a021a0a340a28593849184438184a082a0a25050a840a1a0818031 box17503_3_gram386_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x82919281923182a032a021a0a340a28593849184 box17503_3_gram386_run8_eq (box17503_3_gram386_run16_eq))

def box17503_3_gram386 : Tree 11 := .close 18 0x82919281923182a032a021a0a340a28593849184438184a082a0a25050a840a1a0818031
private theorem box17503_3_gram386_checked : box17503_3_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram385_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram386_run (by decide +kernel)

private def box17503_3_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram385_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram387_run0 : Option (Grid 11) := box17503_3_gram387_run0Rows.map Grid.ofRows
private theorem box17503_3_gram387_run0_eq : (box17503_3_gram385_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram387_run0 := by decide +kernel

private theorem box17503_3_gram387_run : box17503_3_gram385_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram387_run0 :=
  box17503_3_gram387_run0_eq

private def box17503_3_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram387_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram387_left : Option (Grid 11) := box17503_3_gram387_leftRows.map Grid.ofRows
private theorem box17503_3_gram387_left_eq : splitChild? row17503Orientation.signs box17503_3_gram387_run0 0 0 1 10 (157345831954457) false = box17503_3_gram387_left := by decide +kernel

private def box17503_3_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram387_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram387_right : Option (Grid 11) := box17503_3_gram387_rightRows.map Grid.ofRows
private theorem box17503_3_gram387_right_eq : splitChild? row17503Orientation.signs box17503_3_gram387_run0 0 0 1 10 (157345831954457) true = box17503_3_gram387_right := by decide +kernel

private def box17503_3_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram387_left.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a9809580a28591849084904184a082a0a25050a8918484a140a1a081))).map Grid.toRows)
private def box17503_3_gram388_run0 : Option (Grid 11) := box17503_3_gram388_run0Rows.map Grid.ofRows
private theorem box17503_3_gram388_run0_eq : (box17503_3_gram387_left.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a9809580a28591849084904184a082a0a25050a8918484a140a1a081)) = box17503_3_gram388_run0 := by decide +kernel

private def box17503_3_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram388_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a9809580a285918490849041))).map Grid.toRows)
private def box17503_3_gram388_run8 : Option (Grid 11) := box17503_3_gram388_run8Rows.map Grid.ofRows
private theorem box17503_3_gram388_run8_eq : (box17503_3_gram388_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a9809580a285918490849041)) = box17503_3_gram388_run8 := by decide +kernel

private def box17503_3_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram388_run8.bind (run row17503Orientation.signs 3 0x90a2905292a1))).map Grid.toRows)
private def box17503_3_gram388_run16 : Option (Grid 11) := box17503_3_gram388_run16Rows.map Grid.ofRows
private theorem box17503_3_gram388_run16_eq : (box17503_3_gram388_run8.bind (run row17503Orientation.signs 3 0x90a2905292a1)) = box17503_3_gram388_run16 := by decide +kernel

private theorem box17503_3_gram388_run : box17503_3_gram387_left.bind (run row17503Orientation.signs 19 0x90a2905292a1908121a0a9809580a28591849084904184a082a0a25050a8918484a140a1a081) = box17503_3_gram388_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90a2905292a1908121a0a9809580a28591849084904184a082a0a25050a8918484a140a1a081 box17503_3_gram388_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90a2905292a1908121a0a9809580a285918490849041 box17503_3_gram388_run8_eq (box17503_3_gram388_run16_eq))

def box17503_3_gram388 : Tree 11 := .close 19 0x90a2905292a1908121a0a9809580a28591849084904184a082a0a25050a8918484a140a1a081
private theorem box17503_3_gram388_checked : box17503_3_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram387_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram388_run (by decide +kernel)

private def box17503_3_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram387_right.bind (run row17503Orientation.signs 8 0xa940a920905292a1908121a0a9809580a28591849081904184a082a0a25050a891a440a1a981a081a041))).map Grid.toRows)
private def box17503_3_gram389_run0 : Option (Grid 11) := box17503_3_gram389_run0Rows.map Grid.ofRows
private theorem box17503_3_gram389_run0_eq : (box17503_3_gram387_right.bind (run row17503Orientation.signs 8 0xa940a920905292a1908121a0a9809580a28591849081904184a082a0a25050a891a440a1a981a081a041)) = box17503_3_gram389_run0 := by decide +kernel

private def box17503_3_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram389_run0.bind (run row17503Orientation.signs 8 0xa940a920905292a1908121a0a9809580a28591849081904184a0))).map Grid.toRows)
private def box17503_3_gram389_run8 : Option (Grid 11) := box17503_3_gram389_run8Rows.map Grid.ofRows
private theorem box17503_3_gram389_run8_eq : (box17503_3_gram389_run0.bind (run row17503Orientation.signs 8 0xa940a920905292a1908121a0a9809580a28591849081904184a0)) = box17503_3_gram389_run8 := by decide +kernel

private def box17503_3_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram389_run8.bind (run row17503Orientation.signs 5 0xa940a920905292a19081))).map Grid.toRows)
private def box17503_3_gram389_run16 : Option (Grid 11) := box17503_3_gram389_run16Rows.map Grid.ofRows
private theorem box17503_3_gram389_run16_eq : (box17503_3_gram389_run8.bind (run row17503Orientation.signs 5 0xa940a920905292a19081)) = box17503_3_gram389_run16 := by decide +kernel

private theorem box17503_3_gram389_run : box17503_3_gram387_right.bind (run row17503Orientation.signs 21 0xa940a920905292a1908121a0a9809580a28591849081904184a082a0a25050a891a440a1a981a081a041) = box17503_3_gram389_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa940a920905292a1908121a0a9809580a28591849081904184a082a0a25050a891a440a1a981a081a041 box17503_3_gram389_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa940a920905292a1908121a0a9809580a28591849081904184a0 box17503_3_gram389_run8_eq (box17503_3_gram389_run16_eq))

def box17503_3_gram389 : Tree 11 := .close 21 0xa940a920905292a1908121a0a9809580a28591849081904184a082a0a25050a891a440a1a981a081a041
private theorem box17503_3_gram389_checked : box17503_3_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram387_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram389_run (by decide +kernel)

def box17503_3_gram387 : Tree 11 := .split 1 0x8031 1 10 (157345831954457) box17503_3_gram388 box17503_3_gram389
private theorem box17503_3_gram387_checked : box17503_3_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram385_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram387_run box17503_3_gram387_left_eq box17503_3_gram387_right_eq box17503_3_gram388_checked box17503_3_gram389_checked

def box17503_3_gram385 : Tree 11 := .split 0 0x0 1 8 (71469227468993) box17503_3_gram386 box17503_3_gram387
private theorem box17503_3_gram385_checked : box17503_3_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram379_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram385_run box17503_3_gram385_left_eq box17503_3_gram385_right_eq box17503_3_gram386_checked box17503_3_gram387_checked

def box17503_3_gram379 : Tree 11 := .split 0 0x0 8 10 (-118754469714583) box17503_3_gram380 box17503_3_gram385
private theorem box17503_3_gram379_checked : box17503_3_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram378_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram379_run box17503_3_gram379_left_eq box17503_3_gram379_right_eq box17503_3_gram380_checked box17503_3_gram385_checked

private def box17503_3_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram378_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_3_gram390_run0 : Option (Grid 11) := box17503_3_gram390_run0Rows.map Grid.ofRows
private theorem box17503_3_gram390_run0_eq : (box17503_3_gram378_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_3_gram390_run0 := by decide +kernel

private theorem box17503_3_gram390_run : box17503_3_gram378_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_3_gram390_run0 :=
  box17503_3_gram390_run0_eq

private def box17503_3_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram390_run0 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram390_left : Option (Grid 11) := box17503_3_gram390_leftRows.map Grid.ofRows
private theorem box17503_3_gram390_left_eq : splitChild? row17503Orientation.signs box17503_3_gram390_run0 0 0 8 10 (-118754469714583) false = box17503_3_gram390_left := by decide +kernel

private def box17503_3_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram390_run0 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram390_right : Option (Grid 11) := box17503_3_gram390_rightRows.map Grid.ofRows
private theorem box17503_3_gram390_right_eq : splitChild? row17503Orientation.signs box17503_3_gram390_run0 0 0 8 10 (-118754469714583) true = box17503_3_gram390_right := by decide +kernel

private def box17503_3_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram390_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a981408184a582a5a28591a4))).map Grid.toRows)
private def box17503_3_gram391_run0 : Option (Grid 11) := box17503_3_gram391_run0Rows.map Grid.ofRows
private theorem box17503_3_gram391_run0_eq : (box17503_3_gram390_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a981408184a582a5a28591a4)) = box17503_3_gram391_run0 := by decide +kernel

private def box17503_3_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram391_run0.bind (run row17503Orientation.signs 3 0x91a4a98191a4))).map Grid.toRows)
private def box17503_3_gram391_run8 : Option (Grid 11) := box17503_3_gram391_run8Rows.map Grid.ofRows
private theorem box17503_3_gram391_run8_eq : (box17503_3_gram391_run0.bind (run row17503Orientation.signs 3 0x91a4a98191a4)) = box17503_3_gram391_run8 := by decide +kernel

private theorem box17503_3_gram391_run : box17503_3_gram390_left.bind (run row17503Orientation.signs 11 0x91a4a98191a4a98191a4a981408184a582a5a28591a4) = box17503_3_gram391_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a4a98191a4a98191a4a981408184a582a5a28591a4 box17503_3_gram391_run0_eq (box17503_3_gram391_run8_eq)

private def box17503_3_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram391_run8 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram391_left : Option (Grid 11) := box17503_3_gram391_leftRows.map Grid.ofRows
private theorem box17503_3_gram391_left_eq : splitChild? row17503Orientation.signs box17503_3_gram391_run8 0 0 1 8 (71469227468993) false = box17503_3_gram391_left := by decide +kernel

private def box17503_3_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram391_run8 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram391_right : Option (Grid 11) := box17503_3_gram391_rightRows.map Grid.ofRows
private theorem box17503_3_gram391_right_eq : splitChild? row17503Orientation.signs box17503_3_gram391_run8 0 0 1 8 (71469227468993) true = box17503_3_gram391_right := by decide +kernel

private def box17503_3_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram391_left.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8a28582a3a253a3212180321053a891a492a382a3a2539381a071a321a9802180321053a8a38190817081904180312180))).map Grid.toRows)
private def box17503_3_gram392_run0 : Option (Grid 11) := box17503_3_gram392_run0Rows.map Grid.ofRows
private theorem box17503_3_gram392_run0_eq : (box17503_3_gram391_left.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8a28582a3a253a3212180321053a891a492a382a3a2539381a071a321a9802180321053a8a38190817081904180312180)) = box17503_3_gram392_run0 := by decide +kernel

private def box17503_3_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram392_run0.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8a28582a3a253a3212180321053a891a492a382a3a2539381a071a321a9802180))).map Grid.toRows)
private def box17503_3_gram392_run8 : Option (Grid 11) := box17503_3_gram392_run8Rows.map Grid.ofRows
private theorem box17503_3_gram392_run8_eq : (box17503_3_gram392_run0.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8a28582a3a253a3212180321053a891a492a382a3a2539381a071a321a9802180)) = box17503_3_gram392_run8 := by decide +kernel

private def box17503_3_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram392_run8.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8a28582a3a253a3212180321053a891a4))).map Grid.toRows)
private def box17503_3_gram392_run16 : Option (Grid 11) := box17503_3_gram392_run16Rows.map Grid.ofRows
private theorem box17503_3_gram392_run16_eq : (box17503_3_gram392_run8.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8a28582a3a253a3212180321053a891a4)) = box17503_3_gram392_run16 := by decide +kernel

private def box17503_3_gram392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram392_run16.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8))).map Grid.toRows)
private def box17503_3_gram392_run24 : Option (Grid 11) := box17503_3_gram392_run24Rows.map Grid.ofRows
private theorem box17503_3_gram392_run24_eq : (box17503_3_gram392_run16.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8)) = box17503_3_gram392_run24 := by decide +kernel

private def box17503_3_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram392_run24.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a3))).map Grid.toRows)
private def box17503_3_gram392_run32 : Option (Grid 11) := box17503_3_gram392_run32Rows.map Grid.ofRows
private theorem box17503_3_gram392_run32_eq : (box17503_3_gram392_run24.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a3)) = box17503_3_gram392_run32 := by decide +kernel

private def box17503_3_gram392_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram392_run32.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321))).map Grid.toRows)
private def box17503_3_gram392_run40 : Option (Grid 11) := box17503_3_gram392_run40Rows.map Grid.ofRows
private theorem box17503_3_gram392_run40_eq : (box17503_3_gram392_run32.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321)) = box17503_3_gram392_run40 := by decide +kernel

private def box17503_3_gram392_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram392_run40.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a3219180))).map Grid.toRows)
private def box17503_3_gram392_run48 : Option (Grid 11) := box17503_3_gram392_run48Rows.map Grid.ofRows
private theorem box17503_3_gram392_run48_eq : (box17503_3_gram392_run40.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a3219180)) = box17503_3_gram392_run48 := by decide +kernel

private def box17503_3_gram392_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram392_run48.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9))).map Grid.toRows)
private def box17503_3_gram392_run56 : Option (Grid 11) := box17503_3_gram392_run56Rows.map Grid.ofRows
private theorem box17503_3_gram392_run56_eq : (box17503_3_gram392_run48.bind (run row17503Orientation.signs 8 0x813282913291938192312130321032a921a9)) = box17503_3_gram392_run56 := by decide +kernel

private def box17503_3_gram392_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram392_run56.bind (run row17503Orientation.signs 1 0x8132))).map Grid.toRows)
private def box17503_3_gram392_run64 : Option (Grid 11) := box17503_3_gram392_run64Rows.map Grid.ofRows
private theorem box17503_3_gram392_run64_eq : (box17503_3_gram392_run56.bind (run row17503Orientation.signs 1 0x8132)) = box17503_3_gram392_run64 := by decide +kernel

private theorem box17503_3_gram392_run : box17503_3_gram391_left.bind (run row17503Orientation.signs 65 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8a28582a3a253a3212180321053a891a492a382a3a2539381a071a321a9802180321053a8a38190817081904180312180) = box17503_3_gram392_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8a28582a3a253a3212180321053a891a492a382a3a2539381a071a321a9802180321053a8a38190817081904180312180 box17503_3_gram392_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8a28582a3a253a3212180321053a891a492a382a3a2539381a071a321a9802180 box17503_3_gram392_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8a28582a3a253a3212180321053a891a4 box17503_3_gram392_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8 box17503_3_gram392_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a3 box17503_3_gram392_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321 box17503_3_gram392_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a3219180 box17503_3_gram392_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x813282913291938192312130321032a921a9 box17503_3_gram392_run56_eq (box17503_3_gram392_run64_eq))))))))

def box17503_3_gram392 : Tree 11 := .close 65 0x813282913291938192312130321032a921a9a28591a482a391a29381a941a321918021803210a28591a482a390529281a321a9802180321050a8a28591a495a382a350a293819081a321a9802180321053a8a28582a3a253a3212180321053a891a492a382a3a2539381a071a321a9802180321053a8a38190817081904180312180
private theorem box17503_3_gram392_checked : box17503_3_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram391_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram392_run (by decide +kernel)

private def box17503_3_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram391_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a28591a495a382a35083321053a8a2858231a321a9802180a28590819231823132109381218091a891a490a4a98140818031))).map Grid.toRows)
private def box17503_3_gram393_run0 : Option (Grid 11) := box17503_3_gram393_run0Rows.map Grid.ofRows
private theorem box17503_3_gram393_run0_eq : (box17503_3_gram391_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a28591a495a382a35083321053a8a2858231a321a9802180a28590819231823132109381218091a891a490a4a98140818031)) = box17503_3_gram393_run0 := by decide +kernel

private def box17503_3_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram393_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a28591a495a382a35083321053a8a2858231a321a9802180a2859081923182313210))).map Grid.toRows)
private def box17503_3_gram393_run8 : Option (Grid 11) := box17503_3_gram393_run8Rows.map Grid.ofRows
private theorem box17503_3_gram393_run8_eq : (box17503_3_gram393_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a28591a495a382a35083321053a8a2858231a321a9802180a2859081923182313210)) = box17503_3_gram393_run8 := by decide +kernel

private def box17503_3_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram393_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a28591a495a382a35083321053a8a2858231))).map Grid.toRows)
private def box17503_3_gram393_run16 : Option (Grid 11) := box17503_3_gram393_run16Rows.map Grid.ofRows
private theorem box17503_3_gram393_run16_eq : (box17503_3_gram393_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a28591a495a382a35083321053a8a2858231)) = box17503_3_gram393_run16 := by decide +kernel

private def box17503_3_gram393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram393_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a285))).map Grid.toRows)
private def box17503_3_gram393_run24 : Option (Grid 11) := box17503_3_gram393_run24Rows.map Grid.ofRows
private theorem box17503_3_gram393_run24_eq : (box17503_3_gram393_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a285)) = box17503_3_gram393_run24 := by decide +kernel

private def box17503_3_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram393_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a321918021803210))).map Grid.toRows)
private def box17503_3_gram393_run32 : Option (Grid 11) := box17503_3_gram393_run32Rows.map Grid.ofRows
private theorem box17503_3_gram393_run32_eq : (box17503_3_gram393_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a321918021803210)) = box17503_3_gram393_run32 := by decide +kernel

private def box17503_3_gram393_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram393_run32.bind (run row17503Orientation.signs 4 0x312032a921a9a285))).map Grid.toRows)
private def box17503_3_gram393_run40 : Option (Grid 11) := box17503_3_gram393_run40Rows.map Grid.ofRows
private theorem box17503_3_gram393_run40_eq : (box17503_3_gram393_run32.bind (run row17503Orientation.signs 4 0x312032a921a9a285)) = box17503_3_gram393_run40 := by decide +kernel

private theorem box17503_3_gram393_run : box17503_3_gram391_right.bind (run row17503Orientation.signs 44 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a28591a495a382a35083321053a8a2858231a321a9802180a28590819231823132109381218091a891a490a4a98140818031) = box17503_3_gram393_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a28591a495a382a35083321053a8a2858231a321a9802180a28590819231823132109381218091a891a490a4a98140818031 box17503_3_gram393_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a28591a495a382a35083321053a8a2858231a321a9802180a2859081923182313210 box17503_3_gram393_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a28591a495a382a35083321053a8a2858231 box17503_3_gram393_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a285 box17503_3_gram393_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a9a28591a482a39381a941a321918021803210 box17503_3_gram393_run32_eq (box17503_3_gram393_run40_eq)))))

def box17503_3_gram393 : Tree 11 := .close 44 0x312032a921a9a28591a482a39381a941a321918021803210a28582a390529281a321218050a8a28591a495a382a35083321053a8a2858231a321a9802180a28590819231823132109381218091a891a490a4a98140818031
private theorem box17503_3_gram393_checked : box17503_3_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram391_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram393_run (by decide +kernel)

def box17503_3_gram391 : Tree 11 := .split 11 0x91a4a98191a4a98191a4a981408184a582a5a28591a4 1 8 (71469227468993) box17503_3_gram392 box17503_3_gram393
private theorem box17503_3_gram391_checked : box17503_3_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram390_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram391_run box17503_3_gram391_left_eq box17503_3_gram391_right_eq box17503_3_gram392_checked box17503_3_gram393_checked

private theorem box17503_3_gram394_run : box17503_3_gram390_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram390_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram390_right

private def box17503_3_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram390_right 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram394_left : Option (Grid 11) := box17503_3_gram394_leftRows.map Grid.ofRows
private theorem box17503_3_gram394_left_eq : splitChild? row17503Orientation.signs box17503_3_gram390_right 0 0 1 8 (71469227468993) false = box17503_3_gram394_left := by decide +kernel

private def box17503_3_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram390_right 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram394_right : Option (Grid 11) := box17503_3_gram394_rightRows.map Grid.ofRows
private theorem box17503_3_gram394_right_eq : splitChild? row17503Orientation.signs box17503_3_gram390_right 0 0 1 8 (71469227468993) true = box17503_3_gram394_right := by decide +kernel

private def box17503_3_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram394_left.bind (run row17503Orientation.signs 8 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0a9804310a28590a4918490626052408184a082a0a980a25050a890a4a0814081a0718431431084a17081408187318031))).map Grid.toRows)
private def box17503_3_gram395_run0 : Option (Grid 11) := box17503_3_gram395_run0Rows.map Grid.ofRows
private theorem box17503_3_gram395_run0_eq : (box17503_3_gram394_left.bind (run row17503Orientation.signs 8 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0a9804310a28590a4918490626052408184a082a0a980a25050a890a4a0814081a0718431431084a17081408187318031)) = box17503_3_gram395_run0 := by decide +kernel

private def box17503_3_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram395_run0.bind (run row17503Orientation.signs 8 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0a9804310a28590a4918490626052408184a082a0a980a25050a890a4a0814081))).map Grid.toRows)
private def box17503_3_gram395_run8 : Option (Grid 11) := box17503_3_gram395_run8Rows.map Grid.ofRows
private theorem box17503_3_gram395_run8_eq : (box17503_3_gram395_run0.bind (run row17503Orientation.signs 8 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0a9804310a28590a4918490626052408184a082a0a980a25050a890a4a0814081)) = box17503_3_gram395_run8 := by decide +kernel

private def box17503_3_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram395_run8.bind (run row17503Orientation.signs 8 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0a9804310a28590a49184906260524081))).map Grid.toRows)
private def box17503_3_gram395_run16 : Option (Grid 11) := box17503_3_gram395_run16Rows.map Grid.ofRows
private theorem box17503_3_gram395_run16_eq : (box17503_3_gram395_run8.bind (run row17503Orientation.signs 8 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0a9804310a28590a49184906260524081)) = box17503_3_gram395_run16 := by decide +kernel

private def box17503_3_gram395_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram395_run16.bind (run row17503Orientation.signs 8 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0))).map Grid.toRows)
private def box17503_3_gram395_run24 : Option (Grid 11) := box17503_3_gram395_run24Rows.map Grid.ofRows
private theorem box17503_3_gram395_run24_eq : (box17503_3_gram395_run16.bind (run row17503Orientation.signs 8 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0)) = box17503_3_gram395_run24 := by decide +kernel

private def box17503_3_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram395_run24.bind (run row17503Orientation.signs 8 0x809490a2905292819271a9809580218092a4))).map Grid.toRows)
private def box17503_3_gram395_run32 : Option (Grid 11) := box17503_3_gram395_run32Rows.map Grid.ofRows
private theorem box17503_3_gram395_run32_eq : (box17503_3_gram395_run24.bind (run row17503Orientation.signs 8 0x809490a2905292819271a9809580218092a4)) = box17503_3_gram395_run32 := by decide +kernel

private def box17503_3_gram395_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram395_run32.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_3_gram395_run40 : Option (Grid 11) := box17503_3_gram395_run40Rows.map Grid.ofRows
private theorem box17503_3_gram395_run40_eq : (box17503_3_gram395_run32.bind (run row17503Orientation.signs 1 0x8094)) = box17503_3_gram395_run40 := by decide +kernel

private theorem box17503_3_gram395_run : box17503_3_gram394_left.bind (run row17503Orientation.signs 41 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0a9804310a28590a4918490626052408184a082a0a980a25050a890a4a0814081a0718431431084a17081408187318031) = box17503_3_gram395_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0a9804310a28590a4918490626052408184a082a0a980a25050a890a4a0814081a0718431431084a17081408187318031 box17503_3_gram395_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0a9804310a28590a4918490626052408184a082a0a980a25050a890a4a0814081 box17503_3_gram395_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0a9804310a28590a49184906260524081 box17503_3_gram395_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0 box17503_3_gram395_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292819271a9809580218092a4 box17503_3_gram395_run32_eq (box17503_3_gram395_run40_eq)))))

def box17503_3_gram395 : Tree 11 := .close 41 0x809490a2905292819271a9809580218092a4918497819081843184a082a042a021a0a9804310a28590a4918490626052408184a082a0a980a25050a890a4a0814081a0718431431084a17081408187318031
private theorem box17503_3_gram395_checked : box17503_3_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram394_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram395_run (by decide +kernel)

private def box17503_3_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram394_right.bind (run row17503Orientation.signs 6 0x91a4a98191a4a98191a48031))).map Grid.toRows)
private def box17503_3_gram396_run0 : Option (Grid 11) := box17503_3_gram396_run0Rows.map Grid.ofRows
private theorem box17503_3_gram396_run0_eq : (box17503_3_gram394_right.bind (run row17503Orientation.signs 6 0x91a4a98191a4a98191a48031)) = box17503_3_gram396_run0 := by decide +kernel

private theorem box17503_3_gram396_run : box17503_3_gram394_right.bind (run row17503Orientation.signs 6 0x91a4a98191a4a98191a48031) = box17503_3_gram396_run0 :=
  box17503_3_gram396_run0_eq

private def box17503_3_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram396_run0 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram396_left : Option (Grid 11) := box17503_3_gram396_leftRows.map Grid.ofRows
private theorem box17503_3_gram396_left_eq : splitChild? row17503Orientation.signs box17503_3_gram396_run0 0 0 1 10 (183073406781041) false = box17503_3_gram396_left := by decide +kernel

private def box17503_3_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram396_run0 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram396_right : Option (Grid 11) := box17503_3_gram396_rightRows.map Grid.ofRows
private theorem box17503_3_gram396_right_eq : splitChild? row17503Orientation.signs box17503_3_gram396_run0 0 0 1 10 (183073406781041) true = box17503_3_gram396_right := by decide +kernel

private def box17503_3_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram396_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a920905292a1908191802180a28591a4906292a182a021a0a9809580a28560529081904182a0a25050a891a440a1a981a081a031))).map Grid.toRows)
private def box17503_3_gram397_run0 : Option (Grid 11) := box17503_3_gram397_run0Rows.map Grid.ofRows
private theorem box17503_3_gram397_run0_eq : (box17503_3_gram396_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a920905292a1908191802180a28591a4906292a182a021a0a9809580a28560529081904182a0a25050a891a440a1a981a081a031)) = box17503_3_gram397_run0 := by decide +kernel

private def box17503_3_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram397_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a920905292a1908191802180a28591a4906292a182a021a0a9809580a285605290819041))).map Grid.toRows)
private def box17503_3_gram397_run8 : Option (Grid 11) := box17503_3_gram397_run8Rows.map Grid.ofRows
private theorem box17503_3_gram397_run8_eq : (box17503_3_gram397_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a920905292a1908191802180a28591a4906292a182a021a0a9809580a285605290819041)) = box17503_3_gram397_run8 := by decide +kernel

private def box17503_3_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram397_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a920905292a1908191802180a28591a4906292a1))).map Grid.toRows)
private def box17503_3_gram397_run16 : Option (Grid 11) := box17503_3_gram397_run16Rows.map Grid.ofRows
private theorem box17503_3_gram397_run16_eq : (box17503_3_gram397_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a920905292a1908191802180a28591a4906292a1)) = box17503_3_gram397_run16 := by decide +kernel

private def box17503_3_gram397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram397_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a9209052))).map Grid.toRows)
private def box17503_3_gram397_run24 : Option (Grid 11) := box17503_3_gram397_run24Rows.map Grid.ofRows
private theorem box17503_3_gram397_run24_eq : (box17503_3_gram397_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a9209052)) = box17503_3_gram397_run24 := by decide +kernel

private theorem box17503_3_gram397_run : box17503_3_gram396_left.bind (run row17503Orientation.signs 32 0x90a2a092905292a1a9419180a920905292a1908191802180a28591a4906292a182a021a0a9809580a28560529081904182a0a25050a891a440a1a981a081a031) = box17503_3_gram397_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x90a2a092905292a1a9419180a920905292a1908191802180a28591a4906292a182a021a0a9809580a28560529081904182a0a25050a891a440a1a981a081a031 box17503_3_gram397_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x90a2a092905292a1a9419180a920905292a1908191802180a28591a4906292a182a021a0a9809580a285605290819041 box17503_3_gram397_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2a092905292a1a9419180a920905292a1908191802180a28591a4906292a1 box17503_3_gram397_run16_eq (box17503_3_gram397_run24_eq)))

def box17503_3_gram397 : Tree 11 := .close 32 0x90a2a092905292a1a9419180a920905292a1908191802180a28591a4906292a182a021a0a9809580a28560529081904182a0a25050a891a440a1a981a081a031
private theorem box17503_3_gram397_checked : box17503_3_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram396_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram397_run (by decide +kernel)

private def box17503_3_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram396_right.bind (run row17503Orientation.signs 8 0x508354a1a981904153a891a451a440a1a981a381a041a031))).map Grid.toRows)
private def box17503_3_gram398_run0 : Option (Grid 11) := box17503_3_gram398_run0Rows.map Grid.ofRows
private theorem box17503_3_gram398_run0_eq : (box17503_3_gram396_right.bind (run row17503Orientation.signs 8 0x508354a1a981904153a891a451a440a1a981a381a041a031)) = box17503_3_gram398_run0 := by decide +kernel

private def box17503_3_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram398_run0.bind (run row17503Orientation.signs 4 0x508354a1a9819041))).map Grid.toRows)
private def box17503_3_gram398_run8 : Option (Grid 11) := box17503_3_gram398_run8Rows.map Grid.ofRows
private theorem box17503_3_gram398_run8_eq : (box17503_3_gram398_run0.bind (run row17503Orientation.signs 4 0x508354a1a9819041)) = box17503_3_gram398_run8 := by decide +kernel

private theorem box17503_3_gram398_run : box17503_3_gram396_right.bind (run row17503Orientation.signs 12 0x508354a1a981904153a891a451a440a1a981a381a041a031) = box17503_3_gram398_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x508354a1a981904153a891a451a440a1a981a381a041a031 box17503_3_gram398_run0_eq (box17503_3_gram398_run8_eq)

private def box17503_3_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram398_run8 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram398_left : Option (Grid 11) := box17503_3_gram398_leftRows.map Grid.ofRows
private theorem box17503_3_gram398_left_eq : splitChild? row17503Orientation.signs box17503_3_gram398_run8 0 0 8 10 (-105890682301291) false = box17503_3_gram398_left := by decide +kernel

private def box17503_3_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram398_run8 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram398_right : Option (Grid 11) := box17503_3_gram398_rightRows.map Grid.ofRows
private theorem box17503_3_gram398_right_eq : splitChild? row17503Orientation.signs box17503_3_gram398_run8 0 0 8 10 (-105890682301291) true = box17503_3_gram398_right := by decide +kernel

private def box17503_3_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram398_left.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a9806052908153a891a850a882a5a28584a1a381))).map Grid.toRows)
private def box17503_3_gram399_run0 : Option (Grid 11) := box17503_3_gram399_run0Rows.map Grid.ofRows
private theorem box17503_3_gram399_run0_eq : (box17503_3_gram398_left.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a9806052908153a891a850a882a5a28584a1a381)) = box17503_3_gram399_run0 := by decide +kernel

private def box17503_3_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram399_run0.bind (run row17503Orientation.signs 6 0x91a4a980908191a4a9806052))).map Grid.toRows)
private def box17503_3_gram399_run8 : Option (Grid 11) := box17503_3_gram399_run8Rows.map Grid.ofRows
private theorem box17503_3_gram399_run8_eq : (box17503_3_gram399_run0.bind (run row17503Orientation.signs 6 0x91a4a980908191a4a9806052)) = box17503_3_gram399_run8 := by decide +kernel

private theorem box17503_3_gram399_run : box17503_3_gram398_left.bind (run row17503Orientation.signs 14 0x91a4a980908191a4a9806052908153a891a850a882a5a28584a1a381) = box17503_3_gram399_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x91a4a980908191a4a9806052908153a891a850a882a5a28584a1a381 box17503_3_gram399_run0_eq (box17503_3_gram399_run8_eq)

private def box17503_3_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram399_run8 0 0 1 8 (83916024141527) false).map Grid.toRows)
private def box17503_3_gram399_left : Option (Grid 11) := box17503_3_gram399_leftRows.map Grid.ofRows
private theorem box17503_3_gram399_left_eq : splitChild? row17503Orientation.signs box17503_3_gram399_run8 0 0 1 8 (83916024141527) false = box17503_3_gram399_left := by decide +kernel

private def box17503_3_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram399_run8 0 0 1 8 (83916024141527) true).map Grid.toRows)
private def box17503_3_gram399_right : Option (Grid 11) := box17503_3_gram399_rightRows.map Grid.ofRows
private theorem box17503_3_gram399_right_eq : splitChild? row17503Orientation.signs box17503_3_gram399_run8 0 0 1 8 (83916024141527) true = box17503_3_gram399_right := by decide +kernel

private def box17503_3_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram399_left.bind (run row17503Orientation.signs 8 0x806486926092905292819081408182a06480218086a792a382a3a25387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_3_gram400_run0 : Option (Grid 11) := box17503_3_gram400_run0Rows.map Grid.ofRows
private theorem box17503_3_gram400_run0_eq : (box17503_3_gram399_left.bind (run row17503Orientation.signs 8 0x806486926092905292819081408182a06480218086a792a382a3a25387a184a1a3819381a0818031)) = box17503_3_gram400_run0 := by decide +kernel

private def box17503_3_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram400_run0.bind (run row17503Orientation.signs 8 0x806486926092905292819081408182a06480218086a792a3))).map Grid.toRows)
private def box17503_3_gram400_run8 : Option (Grid 11) := box17503_3_gram400_run8Rows.map Grid.ofRows
private theorem box17503_3_gram400_run8_eq : (box17503_3_gram400_run0.bind (run row17503Orientation.signs 8 0x806486926092905292819081408182a06480218086a792a3)) = box17503_3_gram400_run8 := by decide +kernel

private def box17503_3_gram400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram400_run8.bind (run row17503Orientation.signs 4 0x8064869260929052))).map Grid.toRows)
private def box17503_3_gram400_run16 : Option (Grid 11) := box17503_3_gram400_run16Rows.map Grid.ofRows
private theorem box17503_3_gram400_run16_eq : (box17503_3_gram400_run8.bind (run row17503Orientation.signs 4 0x8064869260929052)) = box17503_3_gram400_run16 := by decide +kernel

private theorem box17503_3_gram400_run : box17503_3_gram399_left.bind (run row17503Orientation.signs 20 0x806486926092905292819081408182a06480218086a792a382a3a25387a184a1a3819381a0818031) = box17503_3_gram400_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x806486926092905292819081408182a06480218086a792a382a3a25387a184a1a3819381a0818031 box17503_3_gram400_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x806486926092905292819081408182a06480218086a792a3 box17503_3_gram400_run8_eq (box17503_3_gram400_run16_eq))

def box17503_3_gram400 : Tree 11 := .close 20 0x806486926092905292819081408182a06480218086a792a382a3a25387a184a1a3819381a0818031
private theorem box17503_3_gram400_checked : box17503_3_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram399_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram400_run (by decide +kernel)

private def box17503_3_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram399_right.bind (run row17503Orientation.signs 8 0x60946092905292a190814081a9416480218091a886a7a985a28591a495a382a3a253a94387a1a381938143818031))).map Grid.toRows)
private def box17503_3_gram401_run0 : Option (Grid 11) := box17503_3_gram401_run0Rows.map Grid.ofRows
private theorem box17503_3_gram401_run0_eq : (box17503_3_gram399_right.bind (run row17503Orientation.signs 8 0x60946092905292a190814081a9416480218091a886a7a985a28591a495a382a3a253a94387a1a381938143818031)) = box17503_3_gram401_run0 := by decide +kernel

private def box17503_3_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram401_run0.bind (run row17503Orientation.signs 8 0x60946092905292a190814081a9416480218091a886a7a985a28591a495a3))).map Grid.toRows)
private def box17503_3_gram401_run8 : Option (Grid 11) := box17503_3_gram401_run8Rows.map Grid.ofRows
private theorem box17503_3_gram401_run8_eq : (box17503_3_gram401_run0.bind (run row17503Orientation.signs 8 0x60946092905292a190814081a9416480218091a886a7a985a28591a495a3)) = box17503_3_gram401_run8 := by decide +kernel

private def box17503_3_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram401_run8.bind (run row17503Orientation.signs 7 0x60946092905292a190814081a941))).map Grid.toRows)
private def box17503_3_gram401_run16 : Option (Grid 11) := box17503_3_gram401_run16Rows.map Grid.ofRows
private theorem box17503_3_gram401_run16_eq : (box17503_3_gram401_run8.bind (run row17503Orientation.signs 7 0x60946092905292a190814081a941)) = box17503_3_gram401_run16 := by decide +kernel

private theorem box17503_3_gram401_run : box17503_3_gram399_right.bind (run row17503Orientation.signs 23 0x60946092905292a190814081a9416480218091a886a7a985a28591a495a382a3a253a94387a1a381938143818031) = box17503_3_gram401_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x60946092905292a190814081a9416480218091a886a7a985a28591a495a382a3a253a94387a1a381938143818031 box17503_3_gram401_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x60946092905292a190814081a9416480218091a886a7a985a28591a495a3 box17503_3_gram401_run8_eq (box17503_3_gram401_run16_eq))

def box17503_3_gram401 : Tree 11 := .close 23 0x60946092905292a190814081a9416480218091a886a7a985a28591a495a382a3a253a94387a1a381938143818031
private theorem box17503_3_gram401_checked : box17503_3_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram399_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram401_run (by decide +kernel)

def box17503_3_gram399 : Tree 11 := .split 14 0x91a4a980908191a4a9806052908153a891a850a882a5a28584a1a381 1 8 (83916024141527) box17503_3_gram400 box17503_3_gram401
private theorem box17503_3_gram399_checked : box17503_3_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram398_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram399_run box17503_3_gram399_left_eq box17503_3_gram399_right_eq box17503_3_gram400_checked box17503_3_gram401_checked

private def box17503_3_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram398_right.bind (run row17503Orientation.signs 8 0x90a2a042a94191804296905292819081642091a492a142a142a0a98095802180215051a8a28551a454a36052908182a0a250a310431050a891a440a1a081))).map Grid.toRows)
private def box17503_3_gram402_run0 : Option (Grid 11) := box17503_3_gram402_run0Rows.map Grid.ofRows
private theorem box17503_3_gram402_run0_eq : (box17503_3_gram398_right.bind (run row17503Orientation.signs 8 0x90a2a042a94191804296905292819081642091a492a142a142a0a98095802180215051a8a28551a454a36052908182a0a250a310431050a891a440a1a081)) = box17503_3_gram402_run0 := by decide +kernel

private def box17503_3_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram402_run0.bind (run row17503Orientation.signs 8 0x90a2a042a94191804296905292819081642091a492a142a142a0a98095802180215051a8a28551a454a360529081))).map Grid.toRows)
private def box17503_3_gram402_run8 : Option (Grid 11) := box17503_3_gram402_run8Rows.map Grid.ofRows
private theorem box17503_3_gram402_run8_eq : (box17503_3_gram402_run0.bind (run row17503Orientation.signs 8 0x90a2a042a94191804296905292819081642091a492a142a142a0a98095802180215051a8a28551a454a360529081)) = box17503_3_gram402_run8 := by decide +kernel

private def box17503_3_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram402_run8.bind (run row17503Orientation.signs 8 0x90a2a042a94191804296905292819081642091a492a142a142a0a9809580))).map Grid.toRows)
private def box17503_3_gram402_run16 : Option (Grid 11) := box17503_3_gram402_run16Rows.map Grid.ofRows
private theorem box17503_3_gram402_run16_eq : (box17503_3_gram402_run8.bind (run row17503Orientation.signs 8 0x90a2a042a94191804296905292819081642091a492a142a142a0a9809580)) = box17503_3_gram402_run16 := by decide +kernel

private def box17503_3_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram402_run16.bind (run row17503Orientation.signs 7 0x90a2a042a9419180429690529281))).map Grid.toRows)
private def box17503_3_gram402_run24 : Option (Grid 11) := box17503_3_gram402_run24Rows.map Grid.ofRows
private theorem box17503_3_gram402_run24_eq : (box17503_3_gram402_run16.bind (run row17503Orientation.signs 7 0x90a2a042a9419180429690529281)) = box17503_3_gram402_run24 := by decide +kernel

private theorem box17503_3_gram402_run : box17503_3_gram398_right.bind (run row17503Orientation.signs 31 0x90a2a042a94191804296905292819081642091a492a142a142a0a98095802180215051a8a28551a454a36052908182a0a250a310431050a891a440a1a081) = box17503_3_gram402_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x90a2a042a94191804296905292819081642091a492a142a142a0a98095802180215051a8a28551a454a36052908182a0a250a310431050a891a440a1a081 box17503_3_gram402_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x90a2a042a94191804296905292819081642091a492a142a142a0a98095802180215051a8a28551a454a360529081 box17503_3_gram402_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2a042a94191804296905292819081642091a492a142a142a0a9809580 box17503_3_gram402_run16_eq (box17503_3_gram402_run24_eq)))

def box17503_3_gram402 : Tree 11 := .close 31 0x90a2a042a94191804296905292819081642091a492a142a142a0a98095802180215051a8a28551a454a36052908182a0a250a310431050a891a440a1a081
private theorem box17503_3_gram402_checked : box17503_3_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram398_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram402_run (by decide +kernel)

def box17503_3_gram398 : Tree 11 := .split 12 0x508354a1a981904153a891a451a440a1a981a381a041a031 8 10 (-105890682301291) box17503_3_gram399 box17503_3_gram402
private theorem box17503_3_gram398_checked : box17503_3_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram396_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram398_run box17503_3_gram398_left_eq box17503_3_gram398_right_eq box17503_3_gram399_checked box17503_3_gram402_checked

def box17503_3_gram396 : Tree 11 := .split 6 0x91a4a98191a4a98191a48031 1 10 (183073406781041) box17503_3_gram397 box17503_3_gram398
private theorem box17503_3_gram396_checked : box17503_3_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram394_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram396_run box17503_3_gram396_left_eq box17503_3_gram396_right_eq box17503_3_gram397_checked box17503_3_gram398_checked

def box17503_3_gram394 : Tree 11 := .split 0 0x0 1 8 (71469227468993) box17503_3_gram395 box17503_3_gram396
private theorem box17503_3_gram394_checked : box17503_3_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram390_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram394_run box17503_3_gram394_left_eq box17503_3_gram394_right_eq box17503_3_gram395_checked box17503_3_gram396_checked

def box17503_3_gram390 : Tree 11 := .split 1 0xa041 8 10 (-118754469714583) box17503_3_gram391 box17503_3_gram394
private theorem box17503_3_gram390_checked : box17503_3_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram378_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram390_run box17503_3_gram390_left_eq box17503_3_gram390_right_eq box17503_3_gram391_checked box17503_3_gram394_checked

def box17503_3_gram378 : Tree 11 := .split 1 0x8031 1 10 (170209619367749) box17503_3_gram379 box17503_3_gram390
private theorem box17503_3_gram378_checked : box17503_3_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram366_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram378_run box17503_3_gram378_left_eq box17503_3_gram378_right_eq box17503_3_gram379_checked box17503_3_gram390_checked

def box17503_3_gram366 : Tree 11 := .split 0 0x0 1 8 (46575634123925) box17503_3_gram367 box17503_3_gram378
theorem box17503_3_gram366_checked : box17503_3_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram342_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram366_run box17503_3_gram366_left_eq box17503_3_gram366_right_eq box17503_3_gram367_checked box17503_3_gram378_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
