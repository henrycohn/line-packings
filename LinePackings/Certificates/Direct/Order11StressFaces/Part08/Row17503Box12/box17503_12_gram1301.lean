module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram1301_run : box17503_12_gram1300_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1300_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1300_left

private def box17503_12_gram1301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1300_left 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1301_left : Option (Grid 11) := box17503_12_gram1301_leftRows.map Grid.ofRows
private theorem box17503_12_gram1301_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1300_left 0 0 1 10 (112815980040712) false = box17503_12_gram1301_left := by decide +kernel

private def box17503_12_gram1301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1300_left 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1301_right : Option (Grid 11) := box17503_12_gram1301_rightRows.map Grid.ofRows
private theorem box17503_12_gram1301_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1300_left 0 0 1 10 (112815980040712) true = box17503_12_gram1301_right := by decide +kernel

private theorem box17503_12_gram1302_run : box17503_12_gram1301_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1301_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1301_left

private def box17503_12_gram1302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1301_left 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1302_left : Option (Grid 11) := box17503_12_gram1302_leftRows.map Grid.ofRows
private theorem box17503_12_gram1302_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1301_left 0 0 8 10 (-87961694398549) false = box17503_12_gram1302_left := by decide +kernel

private def box17503_12_gram1302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1301_left 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1302_right : Option (Grid 11) := box17503_12_gram1302_rightRows.map Grid.ofRows
private theorem box17503_12_gram1302_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1301_left 0 0 8 10 (-87961694398549) true = box17503_12_gram1302_right := by decide +kernel

private def box17503_12_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1302_left.bind (run row17503Orientation.signs 5 0xa251a03191a851a8a381))).map Grid.toRows)
private def box17503_12_gram1303_run0 : Option (Grid 11) := box17503_12_gram1303_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1303_run0_eq : (box17503_12_gram1302_left.bind (run row17503Orientation.signs 5 0xa251a03191a851a8a381)) = box17503_12_gram1303_run0 := by decide +kernel

private theorem box17503_12_gram1303_run : box17503_12_gram1302_left.bind (run row17503Orientation.signs 5 0xa251a03191a851a8a381) = box17503_12_gram1303_run0 :=
  box17503_12_gram1303_run0_eq

private def box17503_12_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1303_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1303_left : Option (Grid 11) := box17503_12_gram1303_leftRows.map Grid.ofRows
private theorem box17503_12_gram1303_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1303_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1303_left := by decide +kernel

private def box17503_12_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1303_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1303_right : Option (Grid 11) := box17503_12_gram1303_rightRows.map Grid.ofRows
private theorem box17503_12_gram1303_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1303_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1303_right := by decide +kernel

private def box17503_12_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1303_left.bind (run row17503Orientation.signs 8 0x927697a1a940a920a2859285905292a1725182a021a0a2859084954375a154a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1304_run0 : Option (Grid 11) := box17503_12_gram1304_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1304_run0_eq : (box17503_12_gram1303_left.bind (run row17503Orientation.signs 8 0x927697a1a940a920a2859285905292a1725182a021a0a2859084954375a154a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031)) = box17503_12_gram1304_run0 := by decide +kernel

private def box17503_12_gram1304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1304_run0.bind (run row17503Orientation.signs 8 0x927697a1a940a920a2859285905292a1725182a021a0a2859084954375a154a1a981938143814081903182a053a8))).map Grid.toRows)
private def box17503_12_gram1304_run8 : Option (Grid 11) := box17503_12_gram1304_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1304_run8_eq : (box17503_12_gram1304_run0.bind (run row17503Orientation.signs 8 0x927697a1a940a920a2859285905292a1725182a021a0a2859084954375a154a1a981938143814081903182a053a8)) = box17503_12_gram1304_run8 := by decide +kernel

private def box17503_12_gram1304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1304_run8.bind (run row17503Orientation.signs 8 0x927697a1a940a920a2859285905292a1725182a021a0a2859084954375a1))).map Grid.toRows)
private def box17503_12_gram1304_run16 : Option (Grid 11) := box17503_12_gram1304_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1304_run16_eq : (box17503_12_gram1304_run8.bind (run row17503Orientation.signs 8 0x927697a1a940a920a2859285905292a1725182a021a0a2859084954375a1)) = box17503_12_gram1304_run16 := by decide +kernel

private def box17503_12_gram1304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1304_run16.bind (run row17503Orientation.signs 7 0x927697a1a940a920a28592859052))).map Grid.toRows)
private def box17503_12_gram1304_run24 : Option (Grid 11) := box17503_12_gram1304_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1304_run24_eq : (box17503_12_gram1304_run16.bind (run row17503Orientation.signs 7 0x927697a1a940a920a28592859052)) = box17503_12_gram1304_run24 := by decide +kernel

private theorem box17503_12_gram1304_run : box17503_12_gram1303_left.bind (run row17503Orientation.signs 31 0x927697a1a940a920a2859285905292a1725182a021a0a2859084954375a154a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031) = box17503_12_gram1304_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x927697a1a940a920a2859285905292a1725182a021a0a2859084954375a154a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031 box17503_12_gram1304_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x927697a1a940a920a2859285905292a1725182a021a0a2859084954375a154a1a981938143814081903182a053a8 box17503_12_gram1304_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x927697a1a940a920a2859285905292a1725182a021a0a2859084954375a1 box17503_12_gram1304_run16_eq (box17503_12_gram1304_run24_eq)))

def box17503_12_gram1304 : Tree 11 := .close 31 0x927697a1a940a920a2859285905292a1725182a021a0a2859084954375a154a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_12_gram1304_checked : box17503_12_gram1304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1303_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1304_run (by decide +kernel)

private def box17503_12_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1303_right.bind (run row17503Orientation.signs 8 0xa28582a0a2859381438182a091a8918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram1305_run0 : Option (Grid 11) := box17503_12_gram1305_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1305_run0_eq : (box17503_12_gram1303_right.bind (run row17503Orientation.signs 8 0xa28582a0a2859381438182a091a8918484a1a0818031)) = box17503_12_gram1305_run0 := by decide +kernel

private def box17503_12_gram1305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1305_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_12_gram1305_run8 : Option (Grid 11) := box17503_12_gram1305_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1305_run8_eq : (box17503_12_gram1305_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_12_gram1305_run8 := by decide +kernel

private theorem box17503_12_gram1305_run : box17503_12_gram1303_right.bind (run row17503Orientation.signs 11 0xa28582a0a2859381438182a091a8918484a1a0818031) = box17503_12_gram1305_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a2859381438182a091a8918484a1a0818031 box17503_12_gram1305_run0_eq (box17503_12_gram1305_run8_eq)

private def box17503_12_gram1305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1305_run8 0 0 1 10 (106602408630171) false).map Grid.toRows)
private def box17503_12_gram1305_left : Option (Grid 11) := box17503_12_gram1305_leftRows.map Grid.ofRows
private theorem box17503_12_gram1305_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1305_run8 0 0 1 10 (106602408630171) false = box17503_12_gram1305_left := by decide +kernel

private def box17503_12_gram1305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1305_run8 0 0 1 10 (106602408630171) true).map Grid.toRows)
private def box17503_12_gram1305_right : Option (Grid 11) := box17503_12_gram1305_rightRows.map Grid.ofRows
private theorem box17503_12_gram1305_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1305_run8 0 0 1 10 (106602408630171) true = box17503_12_gram1305_right := by decide +kernel

private def box17503_12_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1305_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918475a184a1))).map Grid.toRows)
private def box17503_12_gram1306_run0 : Option (Grid 11) := box17503_12_gram1306_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1306_run0_eq : (box17503_12_gram1305_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918475a184a1)) = box17503_12_gram1306_run0 := by decide +kernel

private def box17503_12_gram1306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1306_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_12_gram1306_run8 : Option (Grid 11) := box17503_12_gram1306_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1306_run8_eq : (box17503_12_gram1306_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_12_gram1306_run8 := by decide +kernel

private theorem box17503_12_gram1306_run : box17503_12_gram1305_left.bind (run row17503Orientation.signs 9 0x927697a192a1a981725121a0918475a184a1) = box17503_12_gram1306_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a981725121a0918475a184a1 box17503_12_gram1306_run0_eq (box17503_12_gram1306_run8_eq)

def box17503_12_gram1306 : Tree 11 := .close 9 0x927697a192a1a981725121a0918475a184a1
private theorem box17503_12_gram1306_checked : box17503_12_gram1306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1305_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1306_run (by decide +kernel)

private def box17503_12_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1305_right.bind (run row17503Orientation.signs 8 0x927697a192a1725121a051a89184a94375a184a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1307_run0 : Option (Grid 11) := box17503_12_gram1307_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1307_run0_eq : (box17503_12_gram1305_right.bind (run row17503Orientation.signs 8 0x927697a192a1725121a051a89184a94375a184a1a381a081a941)) = box17503_12_gram1307_run0 := by decide +kernel

private def box17503_12_gram1307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1307_run0.bind (run row17503Orientation.signs 5 0x927697a192a1725121a0))).map Grid.toRows)
private def box17503_12_gram1307_run8 : Option (Grid 11) := box17503_12_gram1307_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1307_run8_eq : (box17503_12_gram1307_run0.bind (run row17503Orientation.signs 5 0x927697a192a1725121a0)) = box17503_12_gram1307_run8 := by decide +kernel

private theorem box17503_12_gram1307_run : box17503_12_gram1305_right.bind (run row17503Orientation.signs 13 0x927697a192a1725121a051a89184a94375a184a1a381a081a941) = box17503_12_gram1307_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a1725121a051a89184a94375a184a1a381a081a941 box17503_12_gram1307_run0_eq (box17503_12_gram1307_run8_eq)

def box17503_12_gram1307 : Tree 11 := .close 13 0x927697a192a1725121a051a89184a94375a184a1a381a081a941
private theorem box17503_12_gram1307_checked : box17503_12_gram1307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1305_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1307_run (by decide +kernel)

def box17503_12_gram1305 : Tree 11 := .split 11 0xa28582a0a2859381438182a091a8918484a1a0818031 1 10 (106602408630171) box17503_12_gram1306 box17503_12_gram1307
private theorem box17503_12_gram1305_checked : box17503_12_gram1305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1303_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1305_run box17503_12_gram1305_left_eq box17503_12_gram1305_right_eq box17503_12_gram1306_checked box17503_12_gram1307_checked

def box17503_12_gram1303 : Tree 11 := .split 5 0xa251a03191a851a8a381 1 8 (163608991697155) box17503_12_gram1304 box17503_12_gram1305
private theorem box17503_12_gram1303_checked : box17503_12_gram1303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1302_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1303_run box17503_12_gram1303_left_eq box17503_12_gram1303_right_eq box17503_12_gram1304_checked box17503_12_gram1305_checked

private def box17503_12_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1302_right.bind (run row17503Orientation.signs 5 0x87a575a1a25191a851a8))).map Grid.toRows)
private def box17503_12_gram1308_run0 : Option (Grid 11) := box17503_12_gram1308_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1308_run0_eq : (box17503_12_gram1302_right.bind (run row17503Orientation.signs 5 0x87a575a1a25191a851a8)) = box17503_12_gram1308_run0 := by decide +kernel

private theorem box17503_12_gram1308_run : box17503_12_gram1302_right.bind (run row17503Orientation.signs 5 0x87a575a1a25191a851a8) = box17503_12_gram1308_run0 :=
  box17503_12_gram1308_run0_eq

private def box17503_12_gram1308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1308_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1308_left : Option (Grid 11) := box17503_12_gram1308_leftRows.map Grid.ofRows
private theorem box17503_12_gram1308_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1308_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1308_left := by decide +kernel

private def box17503_12_gram1308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1308_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1308_right : Option (Grid 11) := box17503_12_gram1308_rightRows.map Grid.ofRows
private theorem box17503_12_gram1308_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1308_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1308_right := by decide +kernel

private def box17503_12_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1308_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a197819381725182a021a072969276a28592859183954375a154a1a981978193814381725182a0215053a851a850a8918487a184a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1309_run0 : Option (Grid 11) := box17503_12_gram1309_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1309_run0_eq : (box17503_12_gram1308_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a197819381725182a021a072969276a28592859183954375a154a1a981978193814381725182a0215053a851a850a8918487a184a1a381a0818031)) = box17503_12_gram1309_run0 := by decide +kernel

private def box17503_12_gram1309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1309_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a197819381725182a021a072969276a28592859183954375a154a1a981978193814381725182a0215053a8))).map Grid.toRows)
private def box17503_12_gram1309_run8 : Option (Grid 11) := box17503_12_gram1309_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1309_run8_eq : (box17503_12_gram1309_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a197819381725182a021a072969276a28592859183954375a154a1a981978193814381725182a0215053a8)) = box17503_12_gram1309_run8 := by decide +kernel

private def box17503_12_gram1309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1309_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a197819381725182a021a072969276a28592859183954375a154a1))).map Grid.toRows)
private def box17503_12_gram1309_run16 : Option (Grid 11) := box17503_12_gram1309_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1309_run16_eq : (box17503_12_gram1309_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a197819381725182a021a072969276a28592859183954375a154a1)) = box17503_12_gram1309_run16 := by decide +kernel

private def box17503_12_gram1309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1309_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a197819381725182a021a0))).map Grid.toRows)
private def box17503_12_gram1309_run24 : Option (Grid 11) := box17503_12_gram1309_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1309_run24_eq : (box17503_12_gram1309_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976292a197819381725182a021a0)) = box17503_12_gram1309_run24 := by decide +kernel

private def box17503_12_gram1309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1309_run24.bind (run row17503Orientation.signs 6 0x21a7219772969276a2859285))).map Grid.toRows)
private def box17503_12_gram1309_run32 : Option (Grid 11) := box17503_12_gram1309_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1309_run32_eq : (box17503_12_gram1309_run24.bind (run row17503Orientation.signs 6 0x21a7219772969276a2859285)) = box17503_12_gram1309_run32 := by decide +kernel

private theorem box17503_12_gram1309_run : box17503_12_gram1308_left.bind (run row17503Orientation.signs 38 0x21a7219772969276a28592859543976292a197819381725182a021a072969276a28592859183954375a154a1a981978193814381725182a0215053a851a850a8918487a184a1a381a0818031) = box17503_12_gram1309_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x21a7219772969276a28592859543976292a197819381725182a021a072969276a28592859183954375a154a1a981978193814381725182a0215053a851a850a8918487a184a1a381a0818031 box17503_12_gram1309_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x21a7219772969276a28592859543976292a197819381725182a021a072969276a28592859183954375a154a1a981978193814381725182a0215053a8 box17503_12_gram1309_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x21a7219772969276a28592859543976292a197819381725182a021a072969276a28592859183954375a154a1 box17503_12_gram1309_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x21a7219772969276a28592859543976292a197819381725182a021a0 box17503_12_gram1309_run24_eq (box17503_12_gram1309_run32_eq))))

def box17503_12_gram1309 : Tree 11 := .close 38 0x21a7219772969276a28592859543976292a197819381725182a021a072969276a28592859183954375a154a1a981978193814381725182a0215053a851a850a8918487a184a1a381a0818031
private theorem box17503_12_gram1309_checked : box17503_12_gram1309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1308_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1309_run (by decide +kernel)

private def box17503_12_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1308_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a940905292a121a0a28582a0a2859084954354a1a981938143814081903182a053a891a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_12_gram1310_run0 : Option (Grid 11) := box17503_12_gram1310_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1310_run0_eq : (box17503_12_gram1308_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a940905292a121a0a28582a0a2859084954354a1a981938143814081903182a053a891a851a850a89384918484a14381a0818031)) = box17503_12_gram1310_run0 := by decide +kernel

private def box17503_12_gram1310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1310_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a940905292a121a0a28582a0a2859084954354a1a981938143814081903182a053a891a8))).map Grid.toRows)
private def box17503_12_gram1310_run8 : Option (Grid 11) := box17503_12_gram1310_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1310_run8_eq : (box17503_12_gram1310_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a940905292a121a0a28582a0a2859084954354a1a981938143814081903182a053a891a8)) = box17503_12_gram1310_run8 := by decide +kernel

private def box17503_12_gram1310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1310_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a940905292a121a0a28582a0a2859084954354a1))).map Grid.toRows)
private def box17503_12_gram1310_run16 : Option (Grid 11) := box17503_12_gram1310_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1310_run16_eq : (box17503_12_gram1310_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a940905292a121a0a28582a0a2859084954354a1)) = box17503_12_gram1310_run16 := by decide +kernel

private def box17503_12_gram1310_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1310_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a9409052))).map Grid.toRows)
private def box17503_12_gram1310_run24 : Option (Grid 11) := box17503_12_gram1310_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1310_run24_eq : (box17503_12_gram1310_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251a9409052)) = box17503_12_gram1310_run24 := by decide +kernel

private def box17503_12_gram1310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1310_run24.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_12_gram1310_run32 : Option (Grid 11) := box17503_12_gram1310_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1310_run32_eq : (box17503_12_gram1310_run24.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_12_gram1310_run32 := by decide +kernel

private theorem box17503_12_gram1310_run : box17503_12_gram1308_right.bind (run row17503Orientation.signs 34 0x21a7219772969276976297a192a17251a940905292a121a0a28582a0a2859084954354a1a981938143814081903182a053a891a851a850a89384918484a14381a0818031) = box17503_12_gram1310_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21a7219772969276976297a192a17251a940905292a121a0a28582a0a2859084954354a1a981938143814081903182a053a891a851a850a89384918484a14381a0818031 box17503_12_gram1310_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276976297a192a17251a940905292a121a0a28582a0a2859084954354a1a981938143814081903182a053a891a8 box17503_12_gram1310_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276976297a192a17251a940905292a121a0a28582a0a2859084954354a1 box17503_12_gram1310_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276976297a192a17251a9409052 box17503_12_gram1310_run24_eq (box17503_12_gram1310_run32_eq))))

def box17503_12_gram1310 : Tree 11 := .close 34 0x21a7219772969276976297a192a17251a940905292a121a0a28582a0a2859084954354a1a981938143814081903182a053a891a851a850a89384918484a14381a0818031
private theorem box17503_12_gram1310_checked : box17503_12_gram1310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1308_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1310_run (by decide +kernel)

def box17503_12_gram1308 : Tree 11 := .split 5 0x87a575a1a25191a851a8 1 8 (163608991697155) box17503_12_gram1309 box17503_12_gram1310
private theorem box17503_12_gram1308_checked : box17503_12_gram1308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1302_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1308_run box17503_12_gram1308_left_eq box17503_12_gram1308_right_eq box17503_12_gram1309_checked box17503_12_gram1310_checked

def box17503_12_gram1302 : Tree 11 := .split 0 0x0 8 10 (-87961694398549) box17503_12_gram1303 box17503_12_gram1308
private theorem box17503_12_gram1302_checked : box17503_12_gram1302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1301_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1302_run box17503_12_gram1302_left_eq box17503_12_gram1302_right_eq box17503_12_gram1303_checked box17503_12_gram1308_checked

private def box17503_12_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1301_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_12_gram1311_run0 : Option (Grid 11) := box17503_12_gram1311_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1311_run0_eq : (box17503_12_gram1301_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_12_gram1311_run0 := by decide +kernel

private theorem box17503_12_gram1311_run : box17503_12_gram1301_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_12_gram1311_run0 :=
  box17503_12_gram1311_run0_eq

private def box17503_12_gram1311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1311_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1311_left : Option (Grid 11) := box17503_12_gram1311_leftRows.map Grid.ofRows
private theorem box17503_12_gram1311_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1311_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1311_left := by decide +kernel

private def box17503_12_gram1311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1311_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1311_right : Option (Grid 11) := box17503_12_gram1311_rightRows.map Grid.ofRows
private theorem box17503_12_gram1311_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1311_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1311_right := by decide +kernel

private def box17503_12_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1311_left.bind (run row17503Orientation.signs 7 0x90319381a251a03191a851a8a381))).map Grid.toRows)
private def box17503_12_gram1312_run0 : Option (Grid 11) := box17503_12_gram1312_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1312_run0_eq : (box17503_12_gram1311_left.bind (run row17503Orientation.signs 7 0x90319381a251a03191a851a8a381)) = box17503_12_gram1312_run0 := by decide +kernel

private theorem box17503_12_gram1312_run : box17503_12_gram1311_left.bind (run row17503Orientation.signs 7 0x90319381a251a03191a851a8a381) = box17503_12_gram1312_run0 :=
  box17503_12_gram1312_run0_eq

private def box17503_12_gram1312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1312_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1312_left : Option (Grid 11) := box17503_12_gram1312_leftRows.map Grid.ofRows
private theorem box17503_12_gram1312_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1312_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1312_left := by decide +kernel

private def box17503_12_gram1312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1312_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1312_right : Option (Grid 11) := box17503_12_gram1312_rightRows.map Grid.ofRows
private theorem box17503_12_gram1312_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1312_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1312_right := by decide +kernel

private def box17503_12_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1312_left.bind (run row17503Orientation.signs 8 0x809490a2a941918091a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184908484a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram1313_run0 : Option (Grid 11) := box17503_12_gram1313_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1313_run0_eq : (box17503_12_gram1312_left.bind (run row17503Orientation.signs 8 0x809490a2a941918091a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184908484a190a140a1a981a381a0818031)) = box17503_12_gram1313_run0 := by decide +kernel

private def box17503_12_gram1313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1313_run0.bind (run row17503Orientation.signs 8 0x809490a2a941918091a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184))).map Grid.toRows)
private def box17503_12_gram1313_run8 : Option (Grid 11) := box17503_12_gram1313_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1313_run8_eq : (box17503_12_gram1313_run0.bind (run row17503Orientation.signs 8 0x809490a2a941918091a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184)) = box17503_12_gram1313_run8 := by decide +kernel

private def box17503_12_gram1313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1313_run8.bind (run row17503Orientation.signs 8 0x809490a2a941918091a2905292a121a0a28582a0a285a9439543))).map Grid.toRows)
private def box17503_12_gram1313_run16 : Option (Grid 11) := box17503_12_gram1313_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1313_run16_eq : (box17503_12_gram1313_run8.bind (run row17503Orientation.signs 8 0x809490a2a941918091a2905292a121a0a28582a0a285a9439543)) = box17503_12_gram1313_run16 := by decide +kernel

private def box17503_12_gram1313_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1313_run16.bind (run row17503Orientation.signs 5 0x809490a2a941918091a2))).map Grid.toRows)
private def box17503_12_gram1313_run24 : Option (Grid 11) := box17503_12_gram1313_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1313_run24_eq : (box17503_12_gram1313_run16.bind (run row17503Orientation.signs 5 0x809490a2a941918091a2)) = box17503_12_gram1313_run24 := by decide +kernel

private theorem box17503_12_gram1313_run : box17503_12_gram1312_left.bind (run row17503Orientation.signs 29 0x809490a2a941918091a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184908484a190a140a1a981a381a0818031) = box17503_12_gram1313_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x809490a2a941918091a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184908484a190a140a1a981a381a0818031 box17503_12_gram1313_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a2a941918091a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184 box17503_12_gram1313_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2a941918091a2905292a121a0a28582a0a285a9439543 box17503_12_gram1313_run16_eq (box17503_12_gram1313_run24_eq)))

def box17503_12_gram1313 : Tree 11 := .close 29 0x809490a2a941918091a2905292a121a0a28582a0a285a943954354a19381438182a0a98053a850a89184908484a190a140a1a981a381a0818031
private theorem box17503_12_gram1313_checked : box17503_12_gram1313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1312_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1313_run (by decide +kernel)

private def box17503_12_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1312_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093814381a251a94121a091a851a884a1a0818031))).map Grid.toRows)
private def box17503_12_gram1314_run0 : Option (Grid 11) := box17503_12_gram1314_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1314_run0_eq : (box17503_12_gram1312_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093814381a251a94121a091a851a884a1a0818031)) = box17503_12_gram1314_run0 := by decide +kernel

private def box17503_12_gram1314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1314_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a093814381))).map Grid.toRows)
private def box17503_12_gram1314_run8 : Option (Grid 11) := box17503_12_gram1314_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1314_run8_eq : (box17503_12_gram1314_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a093814381)) = box17503_12_gram1314_run8 := by decide +kernel

private theorem box17503_12_gram1314_run : box17503_12_gram1312_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a093814381a251a94121a091a851a884a1a0818031) = box17503_12_gram1314_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a093814381a251a94121a091a851a884a1a0818031 box17503_12_gram1314_run0_eq (box17503_12_gram1314_run8_eq)

private def box17503_12_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1314_run8 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1314_left : Option (Grid 11) := box17503_12_gram1314_leftRows.map Grid.ofRows
private theorem box17503_12_gram1314_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1314_run8 0 0 1 10 (119029551451253) false = box17503_12_gram1314_left := by decide +kernel

private def box17503_12_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1314_run8 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1314_right : Option (Grid 11) := box17503_12_gram1314_rightRows.map Grid.ofRows
private theorem box17503_12_gram1314_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1314_run8 0 0 1 10 (119029551451253) true = box17503_12_gram1314_right := by decide +kernel

private def box17503_12_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1314_left.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a09276a285a943954397a175a154a193814381725182a021a051a850a891849084a94375a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1315_run0 : Option (Grid 11) := box17503_12_gram1315_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1315_run0_eq : (box17503_12_gram1314_left.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a09276a285a943954397a175a154a193814381725182a021a051a850a891849084a94375a184a140a1a381a081a25121a0)) = box17503_12_gram1315_run0 := by decide +kernel

private def box17503_12_gram1315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1315_run0.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a09276a285a943954397a175a154a193814381725182a021a051a850a891849084))).map Grid.toRows)
private def box17503_12_gram1315_run8 : Option (Grid 11) := box17503_12_gram1315_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1315_run8_eq : (box17503_12_gram1315_run0.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a09276a285a943954397a175a154a193814381725182a021a051a850a891849084)) = box17503_12_gram1315_run8 := by decide +kernel

private def box17503_12_gram1315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1315_run8.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a09276a285a943954397a175a154a19381))).map Grid.toRows)
private def box17503_12_gram1315_run16 : Option (Grid 11) := box17503_12_gram1315_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1315_run16_eq : (box17503_12_gram1315_run8.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a09276a285a943954397a175a154a19381)) = box17503_12_gram1315_run16 := by decide +kernel

private def box17503_12_gram1315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1315_run16.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a0))).map Grid.toRows)
private def box17503_12_gram1315_run24 : Option (Grid 11) := box17503_12_gram1315_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1315_run24_eq : (box17503_12_gram1315_run16.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a0)) = box17503_12_gram1315_run24 := by decide +kernel

private def box17503_12_gram1315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1315_run24.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a1a941a0419180a92040987296))).map Grid.toRows)
private def box17503_12_gram1315_run32 : Option (Grid 11) := box17503_12_gram1315_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1315_run32_eq : (box17503_12_gram1315_run24.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a1a941a0419180a92040987296)) = box17503_12_gram1315_run32 := by decide +kernel

private def box17503_12_gram1315_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1315_run32.bind (run row17503Orientation.signs 4 0x9072976297a192a1))).map Grid.toRows)
private def box17503_12_gram1315_run40 : Option (Grid 11) := box17503_12_gram1315_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1315_run40_eq : (box17503_12_gram1315_run32.bind (run row17503Orientation.signs 4 0x9072976297a192a1)) = box17503_12_gram1315_run40 := by decide +kernel

private theorem box17503_12_gram1315_run : box17503_12_gram1314_left.bind (run row17503Orientation.signs 44 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a09276a285a943954397a175a154a193814381725182a021a051a850a891849084a94375a184a140a1a381a081a25121a0) = box17503_12_gram1315_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a09276a285a943954397a175a154a193814381725182a021a051a850a891849084a94375a184a140a1a381a081a25121a0 box17503_12_gram1315_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a09276a285a943954397a175a154a193814381725182a021a051a850a891849084 box17503_12_gram1315_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a09276a285a943954397a175a154a19381 box17503_12_gram1315_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a0 box17503_12_gram1315_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x9072976297a192a190a170a1a941a0419180a92040987296 box17503_12_gram1315_run32_eq (box17503_12_gram1315_run40_eq)))))

def box17503_12_gram1315 : Tree 11 := .close 44 0x9072976297a192a190a170a1a941a0419180a92040987296927690a29762905297a192a1725121a09276a285a943954397a175a154a193814381725182a021a051a850a891849084a94375a184a140a1a381a081a25121a0
private theorem box17503_12_gram1315_checked : box17503_12_gram1315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1314_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1315_run (by decide +kernel)

private def box17503_12_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1314_right.bind (run row17503Orientation.signs 8 0x93a8a94375a19381438191a851a891a487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1316_run0 : Option (Grid 11) := box17503_12_gram1316_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1316_run0_eq : (box17503_12_gram1314_right.bind (run row17503Orientation.signs 8 0x93a8a94375a19381438191a851a891a487a384a1a381a081)) = box17503_12_gram1316_run0 := by decide +kernel

private def box17503_12_gram1316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1316_run0.bind (run row17503Orientation.signs 4 0x93a8a94375a19381))).map Grid.toRows)
private def box17503_12_gram1316_run8 : Option (Grid 11) := box17503_12_gram1316_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1316_run8_eq : (box17503_12_gram1316_run0.bind (run row17503Orientation.signs 4 0x93a8a94375a19381)) = box17503_12_gram1316_run8 := by decide +kernel

private theorem box17503_12_gram1316_run : box17503_12_gram1314_right.bind (run row17503Orientation.signs 12 0x93a8a94375a19381438191a851a891a487a384a1a381a081) = box17503_12_gram1316_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a94375a19381438191a851a891a487a384a1a381a081 box17503_12_gram1316_run0_eq (box17503_12_gram1316_run8_eq)

private def box17503_12_gram1316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1316_run8 0 0 8 10 (-94175265809090) false).map Grid.toRows)
private def box17503_12_gram1316_left : Option (Grid 11) := box17503_12_gram1316_leftRows.map Grid.ofRows
private theorem box17503_12_gram1316_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1316_run8 0 0 8 10 (-94175265809090) false = box17503_12_gram1316_left := by decide +kernel

private def box17503_12_gram1316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1316_run8 0 0 8 10 (-94175265809090) true).map Grid.toRows)
private def box17503_12_gram1316_right : Option (Grid 11) := box17503_12_gram1316_rightRows.map Grid.ofRows
private theorem box17503_12_gram1316_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1316_run8 0 0 8 10 (-94175265809090) true = box17503_12_gram1316_right := by decide +kernel

private def box17503_12_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1316_left.bind (run row17503Orientation.signs 8 0x321032a993a89276217661946453a9436592637297a192a1a251725121306120321093a872967183a943954397a187a175a154a192a1a251325121a053a891a851a8a285718387a1a381a081))).map Grid.toRows)
private def box17503_12_gram1317_run0 : Option (Grid 11) := box17503_12_gram1317_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1317_run0_eq : (box17503_12_gram1316_left.bind (run row17503Orientation.signs 8 0x321032a993a89276217661946453a9436592637297a192a1a251725121306120321093a872967183a943954397a187a175a154a192a1a251325121a053a891a851a8a285718387a1a381a081)) = box17503_12_gram1317_run0 := by decide +kernel

private def box17503_12_gram1317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1317_run0.bind (run row17503Orientation.signs 8 0x321032a993a89276217661946453a9436592637297a192a1a251725121306120321093a872967183a943954397a187a175a154a192a1a251325121a0))).map Grid.toRows)
private def box17503_12_gram1317_run8 : Option (Grid 11) := box17503_12_gram1317_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1317_run8_eq : (box17503_12_gram1317_run0.bind (run row17503Orientation.signs 8 0x321032a993a89276217661946453a9436592637297a192a1a251725121306120321093a872967183a943954397a187a175a154a192a1a251325121a0)) = box17503_12_gram1317_run8 := by decide +kernel

private def box17503_12_gram1317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1317_run8.bind (run row17503Orientation.signs 8 0x321032a993a89276217661946453a9436592637297a192a1a251725121306120321093a872967183a9439543))).map Grid.toRows)
private def box17503_12_gram1317_run16 : Option (Grid 11) := box17503_12_gram1317_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1317_run16_eq : (box17503_12_gram1317_run8.bind (run row17503Orientation.signs 8 0x321032a993a89276217661946453a9436592637297a192a1a251725121306120321093a872967183a9439543)) = box17503_12_gram1317_run16 := by decide +kernel

private def box17503_12_gram1317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1317_run16.bind (run row17503Orientation.signs 8 0x321032a993a89276217661946453a9436592637297a192a1a2517251))).map Grid.toRows)
private def box17503_12_gram1317_run24 : Option (Grid 11) := box17503_12_gram1317_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1317_run24_eq : (box17503_12_gram1317_run16.bind (run row17503Orientation.signs 8 0x321032a993a89276217661946453a9436592637297a192a1a2517251)) = box17503_12_gram1317_run24 := by decide +kernel

private def box17503_12_gram1317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1317_run24.bind (run row17503Orientation.signs 6 0x321032a993a8927621766194))).map Grid.toRows)
private def box17503_12_gram1317_run32 : Option (Grid 11) := box17503_12_gram1317_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1317_run32_eq : (box17503_12_gram1317_run24.bind (run row17503Orientation.signs 6 0x321032a993a8927621766194)) = box17503_12_gram1317_run32 := by decide +kernel

private theorem box17503_12_gram1317_run : box17503_12_gram1316_left.bind (run row17503Orientation.signs 38 0x321032a993a89276217661946453a9436592637297a192a1a251725121306120321093a872967183a943954397a187a175a154a192a1a251325121a053a891a851a8a285718387a1a381a081) = box17503_12_gram1317_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321032a993a89276217661946453a9436592637297a192a1a251725121306120321093a872967183a943954397a187a175a154a192a1a251325121a053a891a851a8a285718387a1a381a081 box17503_12_gram1317_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a993a89276217661946453a9436592637297a192a1a251725121306120321093a872967183a943954397a187a175a154a192a1a251325121a0 box17503_12_gram1317_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a993a89276217661946453a9436592637297a192a1a251725121306120321093a872967183a9439543 box17503_12_gram1317_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a993a89276217661946453a9436592637297a192a1a2517251 box17503_12_gram1317_run24_eq (box17503_12_gram1317_run32_eq))))

def box17503_12_gram1317 : Tree 11 := .close 38 0x321032a993a89276217661946453a9436592637297a192a1a251725121306120321093a872967183a943954397a187a175a154a192a1a251325121a053a891a851a8a285718387a1a381a081
private theorem box17503_12_gram1317_checked : box17503_12_gram1317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1316_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1317_run (by decide +kernel)

private def box17503_12_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1316_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a285a9439543976254a192a14381a251725182a021a097a893a853a891a851a8a285918487a37183a94387a184a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram1318_run0 : Option (Grid 11) := box17503_12_gram1318_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1318_run0_eq : (box17503_12_gram1316_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a285a9439543976254a192a14381a251725182a021a097a893a853a891a851a8a285918487a37183a94387a184a1a381a08182a0)) = box17503_12_gram1318_run0 := by decide +kernel

private def box17503_12_gram1318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1318_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a285a9439543976254a192a14381a251725182a021a097a893a853a891a851a8a2859184))).map Grid.toRows)
private def box17503_12_gram1318_run8 : Option (Grid 11) := box17503_12_gram1318_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1318_run8_eq : (box17503_12_gram1318_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a285a9439543976254a192a14381a251725182a021a097a893a853a891a851a8a2859184)) = box17503_12_gram1318_run8 := by decide +kernel

private def box17503_12_gram1318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1318_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a285a9439543976254a192a14381a251725182a0))).map Grid.toRows)
private def box17503_12_gram1318_run16 : Option (Grid 11) := box17503_12_gram1318_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1318_run16_eq : (box17503_12_gram1318_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a285a9439543976254a192a14381a251725182a0)) = box17503_12_gram1318_run16 := by decide +kernel

private def box17503_12_gram1318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1318_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a285a943))).map Grid.toRows)
private def box17503_12_gram1318_run24 : Option (Grid 11) := box17503_12_gram1318_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1318_run24_eq : (box17503_12_gram1318_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a285a943)) = box17503_12_gram1318_run24 := by decide +kernel

private def box17503_12_gram1318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1318_run24.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_12_gram1318_run32 : Option (Grid 11) := box17503_12_gram1318_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1318_run32_eq : (box17503_12_gram1318_run24.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_12_gram1318_run32 := by decide +kernel

private theorem box17503_12_gram1318_run : box17503_12_gram1316_right.bind (run row17503Orientation.signs 35 0x321032a921a993a8a29882a7729692768295a285a9439543976254a192a14381a251725182a021a097a893a853a891a851a8a285918487a37183a94387a184a1a381a08182a0) = box17503_12_gram1318_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321032a921a993a8a29882a7729692768295a285a9439543976254a192a14381a251725182a021a097a893a853a891a851a8a285918487a37183a94387a184a1a381a08182a0 box17503_12_gram1318_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a921a993a8a29882a7729692768295a285a9439543976254a192a14381a251725182a021a097a893a853a891a851a8a2859184 box17503_12_gram1318_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a8a29882a7729692768295a285a9439543976254a192a14381a251725182a0 box17503_12_gram1318_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8a29882a7729692768295a285a943 box17503_12_gram1318_run24_eq (box17503_12_gram1318_run32_eq))))

def box17503_12_gram1318 : Tree 11 := .close 35 0x321032a921a993a8a29882a7729692768295a285a9439543976254a192a14381a251725182a021a097a893a853a891a851a8a285918487a37183a94387a184a1a381a08182a0
private theorem box17503_12_gram1318_checked : box17503_12_gram1318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1316_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1318_run (by decide +kernel)

def box17503_12_gram1316 : Tree 11 := .split 12 0x93a8a94375a19381438191a851a891a487a384a1a381a081 8 10 (-94175265809090) box17503_12_gram1317 box17503_12_gram1318
private theorem box17503_12_gram1316_checked : box17503_12_gram1316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1314_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1316_run box17503_12_gram1316_left_eq box17503_12_gram1316_right_eq box17503_12_gram1317_checked box17503_12_gram1318_checked

def box17503_12_gram1314 : Tree 11 := .split 14 0xa28582a0a28582a093814381a251a94121a091a851a884a1a0818031 1 10 (119029551451253) box17503_12_gram1315 box17503_12_gram1316
private theorem box17503_12_gram1314_checked : box17503_12_gram1314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1312_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1314_run box17503_12_gram1314_left_eq box17503_12_gram1314_right_eq box17503_12_gram1315_checked box17503_12_gram1316_checked

def box17503_12_gram1312 : Tree 11 := .split 7 0x90319381a251a03191a851a8a381 1 8 (163608991697155) box17503_12_gram1313 box17503_12_gram1314
private theorem box17503_12_gram1312_checked : box17503_12_gram1312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1311_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1312_run box17503_12_gram1312_left_eq box17503_12_gram1312_right_eq box17503_12_gram1313_checked box17503_12_gram1314_checked

private def box17503_12_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1311_right.bind (run row17503Orientation.signs 3 0xa25191a851a8))).map Grid.toRows)
private def box17503_12_gram1319_run0 : Option (Grid 11) := box17503_12_gram1319_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1319_run0_eq : (box17503_12_gram1311_right.bind (run row17503Orientation.signs 3 0xa25191a851a8)) = box17503_12_gram1319_run0 := by decide +kernel

private theorem box17503_12_gram1319_run : box17503_12_gram1311_right.bind (run row17503Orientation.signs 3 0xa25191a851a8) = box17503_12_gram1319_run0 :=
  box17503_12_gram1319_run0_eq

private def box17503_12_gram1319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1319_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1319_left : Option (Grid 11) := box17503_12_gram1319_leftRows.map Grid.ofRows
private theorem box17503_12_gram1319_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1319_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1319_left := by decide +kernel

private def box17503_12_gram1319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1319_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1319_right : Option (Grid 11) := box17503_12_gram1319_rightRows.map Grid.ofRows
private theorem box17503_12_gram1319_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1319_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1319_right := by decide +kernel

private def box17503_12_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1319_left.bind (run row17503Orientation.signs 8 0xa09292a19081a941918091a2905221a0a285928582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1320_run0 : Option (Grid 11) := box17503_12_gram1320_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1320_run0_eq : (box17503_12_gram1319_left.bind (run row17503Orientation.signs 8 0xa09292a19081a941918091a2905221a0a285928582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031)) = box17503_12_gram1320_run0 := by decide +kernel

private def box17503_12_gram1320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1320_run0.bind (run row17503Orientation.signs 8 0xa09292a19081a941918091a2905221a0a285928582a0a2859084954354a1a981938143814081903182a053a8))).map Grid.toRows)
private def box17503_12_gram1320_run8 : Option (Grid 11) := box17503_12_gram1320_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1320_run8_eq : (box17503_12_gram1320_run0.bind (run row17503Orientation.signs 8 0xa09292a19081a941918091a2905221a0a285928582a0a2859084954354a1a981938143814081903182a053a8)) = box17503_12_gram1320_run8 := by decide +kernel

private def box17503_12_gram1320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1320_run8.bind (run row17503Orientation.signs 8 0xa09292a19081a941918091a2905221a0a285928582a0a28590849543))).map Grid.toRows)
private def box17503_12_gram1320_run16 : Option (Grid 11) := box17503_12_gram1320_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1320_run16_eq : (box17503_12_gram1320_run8.bind (run row17503Orientation.signs 8 0xa09292a19081a941918091a2905221a0a285928582a0a28590849543)) = box17503_12_gram1320_run16 := by decide +kernel

private def box17503_12_gram1320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1320_run16.bind (run row17503Orientation.signs 6 0xa09292a19081a941918091a2))).map Grid.toRows)
private def box17503_12_gram1320_run24 : Option (Grid 11) := box17503_12_gram1320_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1320_run24_eq : (box17503_12_gram1320_run16.bind (run row17503Orientation.signs 6 0xa09292a19081a941918091a2)) = box17503_12_gram1320_run24 := by decide +kernel

private theorem box17503_12_gram1320_run : box17503_12_gram1319_left.bind (run row17503Orientation.signs 30 0xa09292a19081a941918091a2905221a0a285928582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031) = box17503_12_gram1320_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa09292a19081a941918091a2905221a0a285928582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031 box17503_12_gram1320_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa09292a19081a941918091a2905221a0a285928582a0a2859084954354a1a981938143814081903182a053a8 box17503_12_gram1320_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa09292a19081a941918091a2905221a0a285928582a0a28590849543 box17503_12_gram1320_run16_eq (box17503_12_gram1320_run24_eq)))

def box17503_12_gram1320 : Tree 11 := .close 30 0xa09292a19081a941918091a2905221a0a285928582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_12_gram1320_checked : box17503_12_gram1320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1319_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1320_run (by decide +kernel)

private def box17503_12_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1319_right.bind (run row17503Orientation.signs 8 0x93a8a285a94382a0a28582a093814381a251a941903121a053a891a851a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1321_run0 : Option (Grid 11) := box17503_12_gram1321_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1321_run0_eq : (box17503_12_gram1319_right.bind (run row17503Orientation.signs 8 0x93a8a285a94382a0a28582a093814381a251a941903121a053a891a851a8918484a1a3819381a0818031)) = box17503_12_gram1321_run0 := by decide +kernel

private def box17503_12_gram1321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1321_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a0a28582a093814381a251a941903121a053a8))).map Grid.toRows)
private def box17503_12_gram1321_run8 : Option (Grid 11) := box17503_12_gram1321_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1321_run8_eq : (box17503_12_gram1321_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a0a28582a093814381a251a941903121a053a8)) = box17503_12_gram1321_run8 := by decide +kernel

private def box17503_12_gram1321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1321_run8.bind (run row17503Orientation.signs 5 0x93a8a285a94382a0a285))).map Grid.toRows)
private def box17503_12_gram1321_run16 : Option (Grid 11) := box17503_12_gram1321_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1321_run16_eq : (box17503_12_gram1321_run8.bind (run row17503Orientation.signs 5 0x93a8a285a94382a0a285)) = box17503_12_gram1321_run16 := by decide +kernel

private theorem box17503_12_gram1321_run : box17503_12_gram1319_right.bind (run row17503Orientation.signs 21 0x93a8a285a94382a0a28582a093814381a251a941903121a053a891a851a8918484a1a3819381a0818031) = box17503_12_gram1321_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93a8a285a94382a0a28582a093814381a251a941903121a053a891a851a8918484a1a3819381a0818031 box17503_12_gram1321_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93a8a285a94382a0a28582a093814381a251a941903121a053a8 box17503_12_gram1321_run8_eq (box17503_12_gram1321_run16_eq))

private def box17503_12_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1321_run16 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1321_left : Option (Grid 11) := box17503_12_gram1321_leftRows.map Grid.ofRows
private theorem box17503_12_gram1321_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1321_run16 0 0 1 10 (119029551451253) false = box17503_12_gram1321_left := by decide +kernel

private def box17503_12_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1321_run16 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1321_right : Option (Grid 11) := box17503_12_gram1321_rightRows.map Grid.ofRows
private theorem box17503_12_gram1321_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1321_run16 0 0 1 10 (119029551451253) true = box17503_12_gram1321_right := by decide +kernel

private def box17503_12_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1321_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1725172969184a94375a184a192a1a38121a0))).map Grid.toRows)
private def box17503_12_gram1322_run0 : Option (Grid 11) := box17503_12_gram1322_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1322_run0_eq : (box17503_12_gram1321_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1725172969184a94375a184a192a1a38121a0)) = box17503_12_gram1322_run0 := by decide +kernel

private def box17503_12_gram1322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1322_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251))).map Grid.toRows)
private def box17503_12_gram1322_run8 : Option (Grid 11) := box17503_12_gram1322_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1322_run8_eq : (box17503_12_gram1322_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a17251)) = box17503_12_gram1322_run8 := by decide +kernel

private theorem box17503_12_gram1322_run : box17503_12_gram1321_left.bind (run row17503Orientation.signs 16 0x21a7219772969276976297a192a1725172969184a94375a184a192a1a38121a0) = box17503_12_gram1322_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276976297a192a1725172969184a94375a184a192a1a38121a0 box17503_12_gram1322_run0_eq (box17503_12_gram1322_run8_eq)

def box17503_12_gram1322 : Tree 11 := .close 16 0x21a7219772969276976297a192a1725172969184a94375a184a192a1a38121a0
private theorem box17503_12_gram1322_checked : box17503_12_gram1322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1321_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1322_run (by decide +kernel)

private def box17503_12_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1321_right.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a17251a941a041a9809140913093a8409872969276a94390a29762905297a175a192a14381725121a091a851a850a891849084a943954375a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1323_run0 : Option (Grid 11) := box17503_12_gram1323_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1323_run0_eq : (box17503_12_gram1321_right.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a17251a941a041a9809140913093a8409872969276a94390a29762905297a175a192a14381725121a091a851a850a891849084a943954375a184a154a140a1a381a081)) = box17503_12_gram1323_run0 := by decide +kernel

private def box17503_12_gram1323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1323_run0.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a17251a941a041a9809140913093a8409872969276a94390a29762905297a175a192a14381725121a091a851a850a891849084))).map Grid.toRows)
private def box17503_12_gram1323_run8 : Option (Grid 11) := box17503_12_gram1323_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1323_run8_eq : (box17503_12_gram1323_run0.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a17251a941a041a9809140913093a8409872969276a94390a29762905297a175a192a14381725121a091a851a850a891849084)) = box17503_12_gram1323_run8 := by decide +kernel

private def box17503_12_gram1323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1323_run8.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a17251a941a041a9809140913093a8409872969276a94390a29762905297a175a192a1))).map Grid.toRows)
private def box17503_12_gram1323_run16 : Option (Grid 11) := box17503_12_gram1323_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1323_run16_eq : (box17503_12_gram1323_run8.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a17251a941a041a9809140913093a8409872969276a94390a29762905297a175a192a1)) = box17503_12_gram1323_run16 := by decide +kernel

private def box17503_12_gram1323_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1323_run16.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a17251a941a041a9809140913093a840987296))).map Grid.toRows)
private def box17503_12_gram1323_run24 : Option (Grid 11) := box17503_12_gram1323_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1323_run24_eq : (box17503_12_gram1323_run16.bind (run row17503Orientation.signs 8 0x9072976297a192a190a170a17251a941a041a9809140913093a840987296)) = box17503_12_gram1323_run24 := by decide +kernel

private def box17503_12_gram1323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1323_run24.bind (run row17503Orientation.signs 7 0x9072976297a192a190a170a17251))).map Grid.toRows)
private def box17503_12_gram1323_run32 : Option (Grid 11) := box17503_12_gram1323_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1323_run32_eq : (box17503_12_gram1323_run24.bind (run row17503Orientation.signs 7 0x9072976297a192a190a170a17251)) = box17503_12_gram1323_run32 := by decide +kernel

private theorem box17503_12_gram1323_run : box17503_12_gram1321_right.bind (run row17503Orientation.signs 39 0x9072976297a192a190a170a17251a941a041a9809140913093a8409872969276a94390a29762905297a175a192a14381725121a091a851a850a891849084a943954375a184a154a140a1a381a081) = box17503_12_gram1323_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9072976297a192a190a170a17251a941a041a9809140913093a8409872969276a94390a29762905297a175a192a14381725121a091a851a850a891849084a943954375a184a154a140a1a381a081 box17503_12_gram1323_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9072976297a192a190a170a17251a941a041a9809140913093a8409872969276a94390a29762905297a175a192a14381725121a091a851a850a891849084 box17503_12_gram1323_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9072976297a192a190a170a17251a941a041a9809140913093a8409872969276a94390a29762905297a175a192a1 box17503_12_gram1323_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9072976297a192a190a170a17251a941a041a9809140913093a840987296 box17503_12_gram1323_run24_eq (box17503_12_gram1323_run32_eq))))

def box17503_12_gram1323 : Tree 11 := .close 39 0x9072976297a192a190a170a17251a941a041a9809140913093a8409872969276a94390a29762905297a175a192a14381725121a091a851a850a891849084a943954375a184a154a140a1a381a081
private theorem box17503_12_gram1323_checked : box17503_12_gram1323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1321_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1323_run (by decide +kernel)

def box17503_12_gram1321 : Tree 11 := .split 21 0x93a8a285a94382a0a28582a093814381a251a941903121a053a891a851a8918484a1a3819381a0818031 1 10 (119029551451253) box17503_12_gram1322 box17503_12_gram1323
private theorem box17503_12_gram1321_checked : box17503_12_gram1321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1319_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1321_run box17503_12_gram1321_left_eq box17503_12_gram1321_right_eq box17503_12_gram1322_checked box17503_12_gram1323_checked

def box17503_12_gram1319 : Tree 11 := .split 3 0xa25191a851a8 1 8 (163608991697155) box17503_12_gram1320 box17503_12_gram1321
private theorem box17503_12_gram1319_checked : box17503_12_gram1319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1311_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1319_run box17503_12_gram1319_left_eq box17503_12_gram1319_right_eq box17503_12_gram1320_checked box17503_12_gram1321_checked

def box17503_12_gram1311 : Tree 11 := .split 2 0x91a451a4 8 10 (-87961694398549) box17503_12_gram1312 box17503_12_gram1319
private theorem box17503_12_gram1311_checked : box17503_12_gram1311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1301_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1311_run box17503_12_gram1311_left_eq box17503_12_gram1311_right_eq box17503_12_gram1312_checked box17503_12_gram1319_checked

def box17503_12_gram1301 : Tree 11 := .split 0 0x0 1 10 (112815980040712) box17503_12_gram1302 box17503_12_gram1311
theorem box17503_12_gram1301_checked : box17503_12_gram1301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1300_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1301_run box17503_12_gram1301_left_eq box17503_12_gram1301_right_eq box17503_12_gram1302_checked box17503_12_gram1311_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
