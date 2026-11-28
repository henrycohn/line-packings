module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram563_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_13_gram577_run0 : Option (Grid 11) := box17503_13_gram577_run0Rows.map Grid.ofRows
private theorem box17503_13_gram577_run0_eq : (box17503_13_gram563_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram577_run0 := by decide +kernel

private theorem box17503_13_gram577_run : box17503_13_gram563_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram577_run0 :=
  box17503_13_gram577_run0_eq

private def box17503_13_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram577_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram577_left : Option (Grid 11) := box17503_13_gram577_leftRows.map Grid.ofRows
private theorem box17503_13_gram577_left_eq : splitChild? row17503Orientation.signs box17503_13_gram577_run0 0 0 1 10 (88835589508000) false = box17503_13_gram577_left := by decide +kernel

private def box17503_13_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram577_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram577_right : Option (Grid 11) := box17503_13_gram577_rightRows.map Grid.ofRows
private theorem box17503_13_gram577_right_eq : splitChild? row17503Orientation.signs box17503_13_gram577_run0 0 0 1 10 (88835589508000) true = box17503_13_gram577_right := by decide +kernel

private theorem box17503_13_gram578_run : box17503_13_gram577_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram577_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram577_left

private def box17503_13_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram577_left 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram578_left : Option (Grid 11) := box17503_13_gram578_leftRows.map Grid.ofRows
private theorem box17503_13_gram578_left_eq : splitChild? row17503Orientation.signs box17503_13_gram577_left 0 0 8 10 (-88835589508002) false = box17503_13_gram578_left := by decide +kernel

private def box17503_13_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram577_left 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram578_right : Option (Grid 11) := box17503_13_gram578_rightRows.map Grid.ofRows
private theorem box17503_13_gram578_right_eq : splitChild? row17503Orientation.signs box17503_13_gram577_left 0 0 8 10 (-88835589508002) true = box17503_13_gram578_right := by decide +kernel

private def box17503_13_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram578_left.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_13_gram579_run0 : Option (Grid 11) := box17503_13_gram579_run0Rows.map Grid.ofRows
private theorem box17503_13_gram579_run0_eq : (box17503_13_gram578_left.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_13_gram579_run0 := by decide +kernel

private theorem box17503_13_gram579_run : box17503_13_gram578_left.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_13_gram579_run0 :=
  box17503_13_gram579_run0_eq

private def box17503_13_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram579_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram579_left : Option (Grid 11) := box17503_13_gram579_leftRows.map Grid.ofRows
private theorem box17503_13_gram579_left_eq : splitChild? row17503Orientation.signs box17503_13_gram579_run0 0 0 1 8 (188213684013902) false = box17503_13_gram579_left := by decide +kernel

private def box17503_13_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram579_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram579_right : Option (Grid 11) := box17503_13_gram579_rightRows.map Grid.ofRows
private theorem box17503_13_gram579_right_eq : splitChild? row17503Orientation.signs box17503_13_gram579_run0 0 0 1 8 (188213684013902) true = box17503_13_gram579_right := by decide +kernel

private def box17503_13_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram579_left.bind (run row17503Orientation.signs 8 0x927697a192a1a94191a221a09276a285725182a021a0a28582a0a25121a075a1a981a25151a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram580_run0 : Option (Grid 11) := box17503_13_gram580_run0Rows.map Grid.ofRows
private theorem box17503_13_gram580_run0_eq : (box17503_13_gram579_left.bind (run row17503Orientation.signs 8 0x927697a192a1a94191a221a09276a285725182a021a0a28582a0a25121a075a1a981a25151a8918484a1a0818031)) = box17503_13_gram580_run0 := by decide +kernel

private def box17503_13_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram580_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a94191a221a09276a285725182a021a0a28582a0a25121a0))).map Grid.toRows)
private def box17503_13_gram580_run8 : Option (Grid 11) := box17503_13_gram580_run8Rows.map Grid.ofRows
private theorem box17503_13_gram580_run8_eq : (box17503_13_gram580_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a94191a221a09276a285725182a021a0a28582a0a25121a0)) = box17503_13_gram580_run8 := by decide +kernel

private def box17503_13_gram580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram580_run8.bind (run row17503Orientation.signs 7 0x927697a192a1a94191a221a09276))).map Grid.toRows)
private def box17503_13_gram580_run16 : Option (Grid 11) := box17503_13_gram580_run16Rows.map Grid.ofRows
private theorem box17503_13_gram580_run16_eq : (box17503_13_gram580_run8.bind (run row17503Orientation.signs 7 0x927697a192a1a94191a221a09276)) = box17503_13_gram580_run16 := by decide +kernel

private theorem box17503_13_gram580_run : box17503_13_gram579_left.bind (run row17503Orientation.signs 23 0x927697a192a1a94191a221a09276a285725182a021a0a28582a0a25121a075a1a981a25151a8918484a1a0818031) = box17503_13_gram580_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x927697a192a1a94191a221a09276a285725182a021a0a28582a0a25121a075a1a981a25151a8918484a1a0818031 box17503_13_gram580_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x927697a192a1a94191a221a09276a285725182a021a0a28582a0a25121a0 box17503_13_gram580_run8_eq (box17503_13_gram580_run16_eq))

def box17503_13_gram580 : Tree 11 := .close 23 0x927697a192a1a94191a221a09276a285725182a021a0a28582a0a25121a075a1a981a25151a8918484a1a0818031
private theorem box17503_13_gram580_checked : box17503_13_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram579_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram580_run (by decide +kernel)

private def box17503_13_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram579_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram581_run0 : Option (Grid 11) := box17503_13_gram581_run0Rows.map Grid.ofRows
private theorem box17503_13_gram581_run0_eq : (box17503_13_gram579_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram581_run0 := by decide +kernel

private theorem box17503_13_gram581_run : box17503_13_gram579_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram581_run0 :=
  box17503_13_gram581_run0_eq

private def box17503_13_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram581_run0 0 0 1 10 (82646686433206) false).map Grid.toRows)
private def box17503_13_gram581_left : Option (Grid 11) := box17503_13_gram581_leftRows.map Grid.ofRows
private theorem box17503_13_gram581_left_eq : splitChild? row17503Orientation.signs box17503_13_gram581_run0 0 0 1 10 (82646686433206) false = box17503_13_gram581_left := by decide +kernel

private def box17503_13_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram581_run0 0 0 1 10 (82646686433206) true).map Grid.toRows)
private def box17503_13_gram581_right : Option (Grid 11) := box17503_13_gram581_rightRows.map Grid.ofRows
private theorem box17503_13_gram581_right_eq : splitChild? row17503Orientation.signs box17503_13_gram581_run0 0 0 1 10 (82646686433206) true = box17503_13_gram581_right := by decide +kernel

private def box17503_13_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram581_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a097a175a1a251a94151a8918484a1a081))).map Grid.toRows)
private def box17503_13_gram582_run0 : Option (Grid 11) := box17503_13_gram582_run0Rows.map Grid.ofRows
private theorem box17503_13_gram582_run0_eq : (box17503_13_gram581_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a097a175a1a251a94151a8918484a1a081)) = box17503_13_gram582_run0 := by decide +kernel

private def box17503_13_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram582_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a251725121a0))).map Grid.toRows)
private def box17503_13_gram582_run8 : Option (Grid 11) := box17503_13_gram582_run8Rows.map Grid.ofRows
private theorem box17503_13_gram582_run8_eq : (box17503_13_gram582_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a251725121a0)) = box17503_13_gram582_run8 := by decide +kernel

private theorem box17503_13_gram582_run : box17503_13_gram581_left.bind (run row17503Orientation.signs 14 0xa21021a99276a251725121a097a175a1a251a94151a8918484a1a081) = box17503_13_gram582_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a251725121a097a175a1a251a94151a8918484a1a081 box17503_13_gram582_run0_eq (box17503_13_gram582_run8_eq)

def box17503_13_gram582 : Tree 11 := .close 14 0xa21021a99276a251725121a097a175a1a251a94151a8918484a1a081
private theorem box17503_13_gram582_checked : box17503_13_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram581_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram582_run (by decide +kernel)

private def box17503_13_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram581_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a097a175a1a251a941215091a851a850a851a4918484a1a081))).map Grid.toRows)
private def box17503_13_gram583_run0 : Option (Grid 11) := box17503_13_gram583_run0Rows.map Grid.ofRows
private theorem box17503_13_gram583_run0_eq : (box17503_13_gram581_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a097a175a1a251a941215091a851a850a851a4918484a1a081)) = box17503_13_gram583_run0 := by decide +kernel

private def box17503_13_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram583_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a097a175a1a251a941))).map Grid.toRows)
private def box17503_13_gram583_run8 : Option (Grid 11) := box17503_13_gram583_run8Rows.map Grid.ofRows
private theorem box17503_13_gram583_run8_eq : (box17503_13_gram583_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a097a175a1a251a941)) = box17503_13_gram583_run8 := by decide +kernel

private def box17503_13_gram583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram583_run8.bind (run row17503Orientation.signs 3 0x8051512021a9))).map Grid.toRows)
private def box17503_13_gram583_run16 : Option (Grid 11) := box17503_13_gram583_run16Rows.map Grid.ofRows
private theorem box17503_13_gram583_run16_eq : (box17503_13_gram583_run8.bind (run row17503Orientation.signs 3 0x8051512021a9)) = box17503_13_gram583_run16 := by decide +kernel

private theorem box17503_13_gram583_run : box17503_13_gram581_right.bind (run row17503Orientation.signs 19 0x8051512021a99276a251725121a097a175a1a251a941215091a851a850a851a4918484a1a081) = box17503_13_gram583_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8051512021a99276a251725121a097a175a1a251a941215091a851a850a851a4918484a1a081 box17503_13_gram583_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8051512021a99276a251725121a097a175a1a251a941 box17503_13_gram583_run8_eq (box17503_13_gram583_run16_eq))

def box17503_13_gram583 : Tree 11 := .close 19 0x8051512021a99276a251725121a097a175a1a251a941215091a851a850a851a4918484a1a081
private theorem box17503_13_gram583_checked : box17503_13_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram581_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram583_run (by decide +kernel)

def box17503_13_gram581 : Tree 11 := .split 1 0x8031 1 10 (82646686433206) box17503_13_gram582 box17503_13_gram583
private theorem box17503_13_gram581_checked : box17503_13_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram579_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram581_run box17503_13_gram581_left_eq box17503_13_gram581_right_eq box17503_13_gram582_checked box17503_13_gram583_checked

def box17503_13_gram579 : Tree 11 := .split 3 0xa04140314381 1 8 (188213684013902) box17503_13_gram580 box17503_13_gram581
private theorem box17503_13_gram579_checked : box17503_13_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram578_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram579_run box17503_13_gram579_left_eq box17503_13_gram579_right_eq box17503_13_gram580_checked box17503_13_gram581_checked

private def box17503_13_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram578_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_13_gram584_run0 : Option (Grid 11) := box17503_13_gram584_run0Rows.map Grid.ofRows
private theorem box17503_13_gram584_run0_eq : (box17503_13_gram578_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_13_gram584_run0 := by decide +kernel

private theorem box17503_13_gram584_run : box17503_13_gram578_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_13_gram584_run0 :=
  box17503_13_gram584_run0_eq

private def box17503_13_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram584_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram584_left : Option (Grid 11) := box17503_13_gram584_leftRows.map Grid.ofRows
private theorem box17503_13_gram584_left_eq : splitChild? row17503Orientation.signs box17503_13_gram584_run0 0 0 1 8 (188213684013902) false = box17503_13_gram584_left := by decide +kernel

private def box17503_13_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram584_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram584_right : Option (Grid 11) := box17503_13_gram584_rightRows.map Grid.ofRows
private theorem box17503_13_gram584_right_eq : splitChild? row17503Orientation.signs box17503_13_gram584_run0 0 0 1 8 (188213684013902) true = box17503_13_gram584_right := by decide +kernel

private def box17503_13_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram584_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183954382a0938487a175a154a190a1a98143814081a2519031215053a851a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram585_run0 : Option (Grid 11) := box17503_13_gram585_run0Rows.map Grid.ofRows
private theorem box17503_13_gram585_run0_eq : (box17503_13_gram584_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183954382a0938487a175a154a190a1a98143814081a2519031215053a851a850a89384918487a384a1a3814381a0818031)) = box17503_13_gram585_run0 := by decide +kernel

private def box17503_13_gram585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram585_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183954382a0938487a175a154a190a1a98143814081a2519031215053a851a850a8))).map Grid.toRows)
private def box17503_13_gram585_run8 : Option (Grid 11) := box17503_13_gram585_run8Rows.map Grid.ofRows
private theorem box17503_13_gram585_run8_eq : (box17503_13_gram585_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183954382a0938487a175a154a190a1a98143814081a2519031215053a851a850a8)) = box17503_13_gram585_run8 := by decide +kernel

private def box17503_13_gram585_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram585_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183954382a0938487a175a154a190a1a981))).map Grid.toRows)
private def box17503_13_gram585_run16 : Option (Grid 11) := box17503_13_gram585_run16Rows.map Grid.ofRows
private theorem box17503_13_gram585_run16_eq : (box17503_13_gram585_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183954382a0938487a175a154a190a1a981)) = box17503_13_gram585_run16 := by decide +kernel

private def box17503_13_gram585_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram585_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183))).map Grid.toRows)
private def box17503_13_gram585_run24 : Option (Grid 11) := box17503_13_gram585_run24Rows.map Grid.ofRows
private theorem box17503_13_gram585_run24_eq : (box17503_13_gram585_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183)) = box17503_13_gram585_run24 := by decide +kernel

private def box17503_13_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram585_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276))).map Grid.toRows)
private def box17503_13_gram585_run32 : Option (Grid 11) := box17503_13_gram585_run32Rows.map Grid.ofRows
private theorem box17503_13_gram585_run32_eq : (box17503_13_gram585_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276)) = box17503_13_gram585_run32 := by decide +kernel

private def box17503_13_gram585_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram585_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9719571a0419780a9404098))).map Grid.toRows)
private def box17503_13_gram585_run40 : Option (Grid 11) := box17503_13_gram585_run40Rows.map Grid.ofRows
private theorem box17503_13_gram585_run40_eq : (box17503_13_gram585_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9719571a0419780a9404098)) = box17503_13_gram585_run40 := by decide +kernel

private def box17503_13_gram585_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram585_run40.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_13_gram585_run48 : Option (Grid 11) := box17503_13_gram585_run48Rows.map Grid.ofRows
private theorem box17503_13_gram585_run48_eq : (box17503_13_gram585_run40.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_13_gram585_run48 := by decide +kernel

private theorem box17503_13_gram585_run : box17503_13_gram584_left.bind (run row17503Orientation.signs 50 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183954382a0938487a175a154a190a1a98143814081a2519031215053a851a850a89384918487a384a1a3814381a0818031) = box17503_13_gram585_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183954382a0938487a175a154a190a1a98143814081a2519031215053a851a850a89384918487a384a1a3814381a0818031 box17503_13_gram585_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183954382a0938487a175a154a190a1a98143814081a2519031215053a851a850a8 box17503_13_gram585_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183954382a0938487a175a154a190a1a981 box17503_13_gram585_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183 box17503_13_gram585_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276 box17503_13_gram585_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a190a150a1a9719571a0419780a9404098 box17503_13_gram585_run40_eq (box17503_13_gram585_run48_eq))))))

def box17503_13_gram585 : Tree 11 := .close 50 0x905292a190a150a1a9719571a0419780a940409892769762905292a1725121a072969276a28592859781725182a021a0a2859183954382a0938487a175a154a190a1a98143814081a2519031215053a851a850a89384918487a384a1a3814381a0818031
private theorem box17503_13_gram585_checked : box17503_13_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram584_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram585_run (by decide +kernel)

private def box17503_13_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram584_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a075a1a251215091a851a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram586_run0 : Option (Grid 11) := box17503_13_gram586_run0Rows.map Grid.ofRows
private theorem box17503_13_gram586_run0_eq : (box17503_13_gram584_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a075a1a251215091a851a850a8918484a1a0818031)) = box17503_13_gram586_run0 := by decide +kernel

private def box17503_13_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram586_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a075a1a251))).map Grid.toRows)
private def box17503_13_gram586_run8 : Option (Grid 11) := box17503_13_gram586_run8Rows.map Grid.ofRows
private theorem box17503_13_gram586_run8_eq : (box17503_13_gram586_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a075a1a251)) = box17503_13_gram586_run8 := by decide +kernel

private def box17503_13_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram586_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram586_run16 : Option (Grid 11) := box17503_13_gram586_run16Rows.map Grid.ofRows
private theorem box17503_13_gram586_run16_eq : (box17503_13_gram586_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_13_gram586_run16 := by decide +kernel

private theorem box17503_13_gram586_run : box17503_13_gram584_right.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a0a28582a075a1a251215091a851a850a8918484a1a0818031) = box17503_13_gram586_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a075a1a251215091a851a850a8918484a1a0818031 box17503_13_gram586_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a075a1a251 box17503_13_gram586_run8_eq (box17503_13_gram586_run16_eq))

private def box17503_13_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram586_run16 0 0 1 10 (82646686433206) false).map Grid.toRows)
private def box17503_13_gram586_left : Option (Grid 11) := box17503_13_gram586_leftRows.map Grid.ofRows
private theorem box17503_13_gram586_left_eq : splitChild? row17503Orientation.signs box17503_13_gram586_run16 0 0 1 10 (82646686433206) false = box17503_13_gram586_left := by decide +kernel

private def box17503_13_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram586_run16 0 0 1 10 (82646686433206) true).map Grid.toRows)
private def box17503_13_gram586_right : Option (Grid 11) := box17503_13_gram586_rightRows.map Grid.ofRows
private theorem box17503_13_gram586_right_eq : splitChild? row17503Orientation.signs box17503_13_gram586_run16 0 0 1 10 (82646686433206) true = box17503_13_gram586_right := by decide +kernel

private def box17503_13_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram586_left.bind (run row17503Orientation.signs 8 0xa21021a99276918497a184a1a2517251a94121a0))).map Grid.toRows)
private def box17503_13_gram587_run0 : Option (Grid 11) := box17503_13_gram587_run0Rows.map Grid.ofRows
private theorem box17503_13_gram587_run0_eq : (box17503_13_gram586_left.bind (run row17503Orientation.signs 8 0xa21021a99276918497a184a1a2517251a94121a0)) = box17503_13_gram587_run0 := by decide +kernel

private def box17503_13_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram587_run0.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_13_gram587_run8 : Option (Grid 11) := box17503_13_gram587_run8Rows.map Grid.ofRows
private theorem box17503_13_gram587_run8_eq : (box17503_13_gram587_run0.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_13_gram587_run8 := by decide +kernel

private theorem box17503_13_gram587_run : box17503_13_gram586_left.bind (run row17503Orientation.signs 10 0xa21021a99276918497a184a1a2517251a94121a0) = box17503_13_gram587_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa21021a99276918497a184a1a2517251a94121a0 box17503_13_gram587_run0_eq (box17503_13_gram587_run8_eq)

def box17503_13_gram587 : Tree 11 := .close 10 0xa21021a99276918497a184a1a2517251a94121a0
private theorem box17503_13_gram587_checked : box17503_13_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram586_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram587_run (by decide +kernel)

private def box17503_13_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram586_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a285918497a184a1a0817251a94182a021a0))).map Grid.toRows)
private def box17503_13_gram588_run0 : Option (Grid 11) := box17503_13_gram588_run0Rows.map Grid.ofRows
private theorem box17503_13_gram588_run0_eq : (box17503_13_gram586_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a285918497a184a1a0817251a94182a021a0)) = box17503_13_gram588_run0 := by decide +kernel

private def box17503_13_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram588_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a285))).map Grid.toRows)
private def box17503_13_gram588_run8 : Option (Grid 11) := box17503_13_gram588_run8Rows.map Grid.ofRows
private theorem box17503_13_gram588_run8_eq : (box17503_13_gram588_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a285)) = box17503_13_gram588_run8 := by decide +kernel

private theorem box17503_13_gram588_run : box17503_13_gram586_right.bind (run row17503Orientation.signs 16 0xa52121a05120a21021a950a89276a285918497a184a1a0817251a94182a021a0) = box17503_13_gram588_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa52121a05120a21021a950a89276a285918497a184a1a0817251a94182a021a0 box17503_13_gram588_run0_eq (box17503_13_gram588_run8_eq)

def box17503_13_gram588 : Tree 11 := .close 16 0xa52121a05120a21021a950a89276a285918497a184a1a0817251a94182a021a0
private theorem box17503_13_gram588_checked : box17503_13_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram586_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram588_run (by decide +kernel)

def box17503_13_gram586 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a0a28582a075a1a251215091a851a850a8918484a1a0818031 1 10 (82646686433206) box17503_13_gram587 box17503_13_gram588
private theorem box17503_13_gram586_checked : box17503_13_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram584_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram586_run box17503_13_gram586_left_eq box17503_13_gram586_right_eq box17503_13_gram587_checked box17503_13_gram588_checked

def box17503_13_gram584 : Tree 11 := .split 2 0xa083a381 1 8 (188213684013902) box17503_13_gram585 box17503_13_gram586
private theorem box17503_13_gram584_checked : box17503_13_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram578_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram584_run box17503_13_gram584_left_eq box17503_13_gram584_right_eq box17503_13_gram585_checked box17503_13_gram586_checked

def box17503_13_gram578 : Tree 11 := .split 0 0x0 8 10 (-88835589508002) box17503_13_gram579 box17503_13_gram584
private theorem box17503_13_gram578_checked : box17503_13_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram577_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram578_run box17503_13_gram578_left_eq box17503_13_gram578_right_eq box17503_13_gram579_checked box17503_13_gram584_checked

private def box17503_13_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram577_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_13_gram589_run0 : Option (Grid 11) := box17503_13_gram589_run0Rows.map Grid.ofRows
private theorem box17503_13_gram589_run0_eq : (box17503_13_gram577_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_13_gram589_run0 := by decide +kernel

private theorem box17503_13_gram589_run : box17503_13_gram577_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_13_gram589_run0 :=
  box17503_13_gram589_run0_eq

private def box17503_13_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram589_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram589_left : Option (Grid 11) := box17503_13_gram589_leftRows.map Grid.ofRows
private theorem box17503_13_gram589_left_eq : splitChild? row17503Orientation.signs box17503_13_gram589_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram589_left := by decide +kernel

private def box17503_13_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram589_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram589_right : Option (Grid 11) := box17503_13_gram589_rightRows.map Grid.ofRows
private theorem box17503_13_gram589_right_eq : splitChild? row17503Orientation.signs box17503_13_gram589_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram589_right := by decide +kernel

private def box17503_13_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram589_left.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1))).map Grid.toRows)
private def box17503_13_gram590_run0 : Option (Grid 11) := box17503_13_gram590_run0Rows.map Grid.ofRows
private theorem box17503_13_gram590_run0_eq : (box17503_13_gram589_left.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1)) = box17503_13_gram590_run0 := by decide +kernel

private theorem box17503_13_gram590_run : box17503_13_gram589_left.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1) = box17503_13_gram590_run0 :=
  box17503_13_gram590_run0_eq

private def box17503_13_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram590_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram590_left : Option (Grid 11) := box17503_13_gram590_leftRows.map Grid.ofRows
private theorem box17503_13_gram590_left_eq : splitChild? row17503Orientation.signs box17503_13_gram590_run0 0 0 1 8 (188213684013902) false = box17503_13_gram590_left := by decide +kernel

private def box17503_13_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram590_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram590_right : Option (Grid 11) := box17503_13_gram590_rightRows.map Grid.ofRows
private theorem box17503_13_gram590_right_eq : splitChild? row17503Orientation.signs box17503_13_gram590_run0 0 0 1 8 (188213684013902) true = box17503_13_gram590_right := by decide +kernel

private def box17503_13_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram590_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a075a190a14381a251a941903151a89384918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram591_run0 : Option (Grid 11) := box17503_13_gram591_run0Rows.map Grid.ofRows
private theorem box17503_13_gram591_run0_eq : (box17503_13_gram590_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a075a190a14381a251a941903151a89384918484a1a0818031)) = box17503_13_gram591_run0 := by decide +kernel

private def box17503_13_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram591_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a075a190a14381a251))).map Grid.toRows)
private def box17503_13_gram591_run8 : Option (Grid 11) := box17503_13_gram591_run8Rows.map Grid.ofRows
private theorem box17503_13_gram591_run8_eq : (box17503_13_gram591_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a075a190a14381a251)) = box17503_13_gram591_run8 := by decide +kernel

private def box17503_13_gram591_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram591_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_13_gram591_run16 : Option (Grid 11) := box17503_13_gram591_run16Rows.map Grid.ofRows
private theorem box17503_13_gram591_run16_eq : (box17503_13_gram591_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_13_gram591_run16 := by decide +kernel

private theorem box17503_13_gram591_run : box17503_13_gram590_left.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a25121a075a190a14381a251a941903151a89384918484a1a0818031) = box17503_13_gram591_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a25121a075a190a14381a251a941903151a89384918484a1a0818031 box17503_13_gram591_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a25121a075a190a14381a251 box17503_13_gram591_run8_eq (box17503_13_gram591_run16_eq))

private def box17503_13_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram591_run16 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram591_left : Option (Grid 11) := box17503_13_gram591_leftRows.map Grid.ofRows
private theorem box17503_13_gram591_left_eq : splitChild? row17503Orientation.signs box17503_13_gram591_run16 0 0 1 10 (95024492582794) false = box17503_13_gram591_left := by decide +kernel

private def box17503_13_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram591_run16 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram591_right : Option (Grid 11) := box17503_13_gram591_rightRows.map Grid.ofRows
private theorem box17503_13_gram591_right_eq : splitChild? row17503Orientation.signs box17503_13_gram591_run16 0 0 1 10 (95024492582794) true = box17503_13_gram591_right := by decide +kernel

private def box17503_13_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram591_left.bind (run row17503Orientation.signs 8 0x709390a270929762905297a192a1a2517251a94121a051a850a87296927693849184908497a175a184a192a170a140a1a081a2517251a94121a0))).map Grid.toRows)
private def box17503_13_gram592_run0 : Option (Grid 11) := box17503_13_gram592_run0Rows.map Grid.ofRows
private theorem box17503_13_gram592_run0_eq : (box17503_13_gram591_left.bind (run row17503Orientation.signs 8 0x709390a270929762905297a192a1a2517251a94121a051a850a87296927693849184908497a175a184a192a170a140a1a081a2517251a94121a0)) = box17503_13_gram592_run0 := by decide +kernel

private def box17503_13_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram592_run0.bind (run row17503Orientation.signs 8 0x709390a270929762905297a192a1a2517251a94121a051a850a87296927693849184908497a175a184a1))).map Grid.toRows)
private def box17503_13_gram592_run8 : Option (Grid 11) := box17503_13_gram592_run8Rows.map Grid.ofRows
private theorem box17503_13_gram592_run8_eq : (box17503_13_gram592_run0.bind (run row17503Orientation.signs 8 0x709390a270929762905297a192a1a2517251a94121a051a850a87296927693849184908497a175a184a1)) = box17503_13_gram592_run8 := by decide +kernel

private def box17503_13_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram592_run8.bind (run row17503Orientation.signs 8 0x709390a270929762905297a192a1a2517251a94121a051a850a8))).map Grid.toRows)
private def box17503_13_gram592_run16 : Option (Grid 11) := box17503_13_gram592_run16Rows.map Grid.ofRows
private theorem box17503_13_gram592_run16_eq : (box17503_13_gram592_run8.bind (run row17503Orientation.signs 8 0x709390a270929762905297a192a1a2517251a94121a051a850a8)) = box17503_13_gram592_run16 := by decide +kernel

private def box17503_13_gram592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram592_run16.bind (run row17503Orientation.signs 5 0x709390a2709297629052))).map Grid.toRows)
private def box17503_13_gram592_run24 : Option (Grid 11) := box17503_13_gram592_run24Rows.map Grid.ofRows
private theorem box17503_13_gram592_run24_eq : (box17503_13_gram592_run16.bind (run row17503Orientation.signs 5 0x709390a2709297629052)) = box17503_13_gram592_run24 := by decide +kernel

private theorem box17503_13_gram592_run : box17503_13_gram591_left.bind (run row17503Orientation.signs 29 0x709390a270929762905297a192a1a2517251a94121a051a850a87296927693849184908497a175a184a192a170a140a1a081a2517251a94121a0) = box17503_13_gram592_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x709390a270929762905297a192a1a2517251a94121a051a850a87296927693849184908497a175a184a192a170a140a1a081a2517251a94121a0 box17503_13_gram592_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x709390a270929762905297a192a1a2517251a94121a051a850a87296927693849184908497a175a184a1 box17503_13_gram592_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x709390a270929762905297a192a1a2517251a94121a051a850a8 box17503_13_gram592_run16_eq (box17503_13_gram592_run24_eq)))

def box17503_13_gram592 : Tree 11 := .close 29 0x709390a270929762905297a192a1a2517251a94121a051a850a87296927693849184908497a175a184a192a170a140a1a081a2517251a94121a0
private theorem box17503_13_gram592_checked : box17503_13_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram591_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram592_run (by decide +kernel)

private def box17503_13_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram591_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a091a851a8918484a1a081))).map Grid.toRows)
private def box17503_13_gram593_run0 : Option (Grid 11) := box17503_13_gram593_run0Rows.map Grid.ofRows
private theorem box17503_13_gram593_run0_eq : (box17503_13_gram591_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a091a851a8918484a1a081)) = box17503_13_gram593_run0 := by decide +kernel

private def box17503_13_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram593_run0.bind (run row17503Orientation.signs 5 0xa21021a9927697a1a251))).map Grid.toRows)
private def box17503_13_gram593_run8 : Option (Grid 11) := box17503_13_gram593_run8Rows.map Grid.ofRows
private theorem box17503_13_gram593_run8_eq : (box17503_13_gram593_run0.bind (run row17503Orientation.signs 5 0xa21021a9927697a1a251)) = box17503_13_gram593_run8 := by decide +kernel

private theorem box17503_13_gram593_run : box17503_13_gram591_right.bind (run row17503Orientation.signs 13 0xa21021a9927697a1a2517251a94121a091a851a8918484a1a081) = box17503_13_gram593_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa21021a9927697a1a2517251a94121a091a851a8918484a1a081 box17503_13_gram593_run0_eq (box17503_13_gram593_run8_eq)

def box17503_13_gram593 : Tree 11 := .close 13 0xa21021a9927697a1a2517251a94121a091a851a8918484a1a081
private theorem box17503_13_gram593_checked : box17503_13_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram591_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram593_run (by decide +kernel)

def box17503_13_gram591 : Tree 11 := .split 18 0xa28582a0a28582a0a25121a075a190a14381a251a941903151a89384918484a1a0818031 1 10 (95024492582794) box17503_13_gram592 box17503_13_gram593
private theorem box17503_13_gram591_checked : box17503_13_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram590_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram591_run box17503_13_gram591_left_eq box17503_13_gram591_right_eq box17503_13_gram592_checked box17503_13_gram593_checked

private def box17503_13_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram590_right.bind (run row17503Orientation.signs 8 0x90a1a081a941a0419041403191a851a843818031))).map Grid.toRows)
private def box17503_13_gram594_run0 : Option (Grid 11) := box17503_13_gram594_run0Rows.map Grid.ofRows
private theorem box17503_13_gram594_run0_eq : (box17503_13_gram590_right.bind (run row17503Orientation.signs 8 0x90a1a081a941a0419041403191a851a843818031)) = box17503_13_gram594_run0 := by decide +kernel

private def box17503_13_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram594_run0.bind (run row17503Orientation.signs 2 0x90a1a081))).map Grid.toRows)
private def box17503_13_gram594_run8 : Option (Grid 11) := box17503_13_gram594_run8Rows.map Grid.ofRows
private theorem box17503_13_gram594_run8_eq : (box17503_13_gram594_run0.bind (run row17503Orientation.signs 2 0x90a1a081)) = box17503_13_gram594_run8 := by decide +kernel

private theorem box17503_13_gram594_run : box17503_13_gram590_right.bind (run row17503Orientation.signs 10 0x90a1a081a941a0419041403191a851a843818031) = box17503_13_gram594_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90a1a081a941a0419041403191a851a843818031 box17503_13_gram594_run0_eq (box17503_13_gram594_run8_eq)

private def box17503_13_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram594_run8 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram594_left : Option (Grid 11) := box17503_13_gram594_leftRows.map Grid.ofRows
private theorem box17503_13_gram594_left_eq : splitChild? row17503Orientation.signs box17503_13_gram594_run8 0 0 1 10 (95024492582794) false = box17503_13_gram594_left := by decide +kernel

private def box17503_13_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram594_run8 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram594_right : Option (Grid 11) := box17503_13_gram594_rightRows.map Grid.ofRows
private theorem box17503_13_gram594_right_eq : splitChild? row17503Orientation.signs box17503_13_gram594_run8 0 0 1 10 (95024492582794) true = box17503_13_gram594_right := by decide +kernel

private def box17503_13_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram594_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251725121a09543a251403121a0938497a175a174a154a143817451a251a941215053a851a850a8918484a154a1a381a081))).map Grid.toRows)
private def box17503_13_gram595_run0 : Option (Grid 11) := box17503_13_gram595_run0Rows.map Grid.ofRows
private theorem box17503_13_gram595_run0_eq : (box17503_13_gram594_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251725121a09543a251403121a0938497a175a174a154a143817451a251a941215053a851a850a8918484a154a1a381a081)) = box17503_13_gram595_run0 := by decide +kernel

private def box17503_13_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram595_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251725121a09543a251403121a0938497a175a174a154a143817451a251a9412150))).map Grid.toRows)
private def box17503_13_gram595_run8 : Option (Grid 11) := box17503_13_gram595_run8Rows.map Grid.ofRows
private theorem box17503_13_gram595_run8_eq : (box17503_13_gram595_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251725121a09543a251403121a0938497a175a174a154a143817451a251a9412150)) = box17503_13_gram595_run8 := by decide +kernel

private def box17503_13_gram595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram595_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251725121a09543a251403121a0938497a1))).map Grid.toRows)
private def box17503_13_gram595_run16 : Option (Grid 11) := box17503_13_gram595_run16Rows.map Grid.ofRows
private theorem box17503_13_gram595_run16_eq : (box17503_13_gram595_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251725121a09543a251403121a0938497a1)) = box17503_13_gram595_run16 := by decide +kernel

private def box17503_13_gram595_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram595_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251))).map Grid.toRows)
private def box17503_13_gram595_run24 : Option (Grid 11) := box17503_13_gram595_run24Rows.map Grid.ofRows
private theorem box17503_13_gram595_run24_eq : (box17503_13_gram595_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251)) = box17503_13_gram595_run24 := by decide +kernel

private def box17503_13_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram595_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a04098729692769052))).map Grid.toRows)
private def box17503_13_gram595_run32 : Option (Grid 11) := box17503_13_gram595_run32Rows.map Grid.ofRows
private theorem box17503_13_gram595_run32_eq : (box17503_13_gram595_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a04098729692769052)) = box17503_13_gram595_run32 := by decide +kernel

private def box17503_13_gram595_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram595_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1))).map Grid.toRows)
private def box17503_13_gram595_run40 : Option (Grid 11) := box17503_13_gram595_run40Rows.map Grid.ofRows
private theorem box17503_13_gram595_run40_eq : (box17503_13_gram595_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1)) = box17503_13_gram595_run40 := by decide +kernel

private def box17503_13_gram595_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram595_run40.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a25193802130427632949084938042103210))).map Grid.toRows)
private def box17503_13_gram595_run48 : Option (Grid 11) := box17503_13_gram595_run48Rows.map Grid.ofRows
private theorem box17503_13_gram595_run48_eq : (box17503_13_gram595_run40.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a25193802130427632949084938042103210)) = box17503_13_gram595_run48 := by decide +kernel

private def box17503_13_gram595_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram595_run48.bind (run row17503Orientation.signs 7 0x321021a43294429392a142a1a251))).map Grid.toRows)
private def box17503_13_gram595_run56 : Option (Grid 11) := box17503_13_gram595_run56Rows.map Grid.ofRows
private theorem box17503_13_gram595_run56_eq : (box17503_13_gram595_run48.bind (run row17503Orientation.signs 7 0x321021a43294429392a142a1a251)) = box17503_13_gram595_run56 := by decide +kernel

private theorem box17503_13_gram595_run : box17503_13_gram594_left.bind (run row17503Orientation.signs 63 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251725121a09543a251403121a0938497a175a174a154a143817451a251a941215053a851a850a8918484a154a1a381a081) = box17503_13_gram595_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251725121a09543a251403121a0938497a175a174a154a143817451a251a941215053a851a850a8918484a154a1a381a081 box17503_13_gram595_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251725121a09543a251403121a0938497a175a174a154a143817451a251a9412150 box17503_13_gram595_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251725121a09543a251403121a0938497a1 box17503_13_gram595_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251 box17503_13_gram595_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a04098729692769052 box17503_13_gram595_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1 box17503_13_gram595_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a43294429392a142a1a25193802130427632949084938042103210 box17503_13_gram595_run48_eq (box17503_13_gram595_run56_eq)))))))

def box17503_13_gram595 : Tree 11 := .close 63 0x321021a43294429392a142a1a2519380213042763294908493804210321040986497927690849762905292a142a1a2517251502121a0409872969276905292a1a25172514251502121a09276a251725121a09543a251403121a0938497a175a174a154a143817451a251a941215053a851a850a8918484a154a1a381a081
private theorem box17503_13_gram595_checked : box17503_13_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram594_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram595_run (by decide +kernel)

private def box17503_13_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram594_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a097a175a1a251a941215051a850a891a451a4a081))).map Grid.toRows)
private def box17503_13_gram596_run0 : Option (Grid 11) := box17503_13_gram596_run0Rows.map Grid.ofRows
private theorem box17503_13_gram596_run0_eq : (box17503_13_gram594_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a097a175a1a251a941215051a850a891a451a4a081)) = box17503_13_gram596_run0 := by decide +kernel

private def box17503_13_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram596_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a097a175a1))).map Grid.toRows)
private def box17503_13_gram596_run8 : Option (Grid 11) := box17503_13_gram596_run8Rows.map Grid.ofRows
private theorem box17503_13_gram596_run8_eq : (box17503_13_gram596_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a097a175a1)) = box17503_13_gram596_run8 := by decide +kernel

private theorem box17503_13_gram596_run : box17503_13_gram594_right.bind (run row17503Orientation.signs 14 0xa25121a0a25121a097a175a1a251a941215051a850a891a451a4a081) = box17503_13_gram596_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121a0a25121a097a175a1a251a941215051a850a891a451a4a081 box17503_13_gram596_run0_eq (box17503_13_gram596_run8_eq)

private def box17503_13_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram596_run8 0 0 8 10 (-95024492582796) false).map Grid.toRows)
private def box17503_13_gram596_left : Option (Grid 11) := box17503_13_gram596_leftRows.map Grid.ofRows
private theorem box17503_13_gram596_left_eq : splitChild? row17503Orientation.signs box17503_13_gram596_run8 0 0 8 10 (-95024492582796) false = box17503_13_gram596_left := by decide +kernel

private def box17503_13_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram596_run8 0 0 8 10 (-95024492582796) true).map Grid.toRows)
private def box17503_13_gram596_right : Option (Grid 11) := box17503_13_gram596_rightRows.map Grid.ofRows
private theorem box17503_13_gram596_right_eq : splitChild? row17503Orientation.signs box17503_13_gram596_run8 0 0 8 10 (-95024492582796) true = box17503_13_gram596_right := by decide +kernel

private def box17503_13_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram596_left.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a251725132512130321095a893a887a5954375a154a193813251a94121a053a891a851a887a184a170a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram597_run0 : Option (Grid 11) := box17503_13_gram597_run0Rows.map Grid.ofRows
private theorem box17503_13_gram597_run0_eq : (box17503_13_gram596_left.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a251725132512130321095a893a887a5954375a154a193813251a94121a053a891a851a887a184a170a140a1a381a081a25121a0)) = box17503_13_gram597_run0 := by decide +kernel

private def box17503_13_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram597_run0.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a251725132512130321095a893a887a5954375a154a193813251a94121a053a891a851a8))).map Grid.toRows)
private def box17503_13_gram597_run8 : Option (Grid 11) := box17503_13_gram597_run8Rows.map Grid.ofRows
private theorem box17503_13_gram597_run8_eq : (box17503_13_gram597_run0.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a251725132512130321095a893a887a5954375a154a193813251a94121a053a891a851a8)) = box17503_13_gram597_run8 := by decide +kernel

private def box17503_13_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram597_run8.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a251725132512130321095a893a887a5954375a1))).map Grid.toRows)
private def box17503_13_gram597_run16 : Option (Grid 11) := box17503_13_gram597_run16Rows.map Grid.ofRows
private theorem box17503_13_gram597_run16_eq : (box17503_13_gram597_run8.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a251725132512130321095a893a887a5954375a1)) = box17503_13_gram597_run16 := by decide +kernel

private def box17503_13_gram597_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram597_run16.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a2517251))).map Grid.toRows)
private def box17503_13_gram597_run24 : Option (Grid 11) := box17503_13_gram597_run24Rows.map Grid.ofRows
private theorem box17503_13_gram597_run24_eq : (box17503_13_gram597_run16.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a2517251)) = box17503_13_gram597_run24 := by decide +kernel

private def box17503_13_gram597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram597_run24.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130))).map Grid.toRows)
private def box17503_13_gram597_run32 : Option (Grid 11) := box17503_13_gram597_run32Rows.map Grid.ofRows
private theorem box17503_13_gram597_run32_eq : (box17503_13_gram597_run24.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130)) = box17503_13_gram597_run32 := by decide +kernel

private def box17503_13_gram597_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram597_run32.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a26372607297629052))).map Grid.toRows)
private def box17503_13_gram597_run40 : Option (Grid 11) := box17503_13_gram597_run40Rows.map Grid.ofRows
private theorem box17503_13_gram597_run40_eq : (box17503_13_gram597_run32.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a26372607297629052)) = box17503_13_gram597_run40 := by decide +kernel

private def box17503_13_gram597_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram597_run40.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a39772969276))).map Grid.toRows)
private def box17503_13_gram597_run48 : Option (Grid 11) := box17503_13_gram597_run48Rows.map Grid.ofRows
private theorem box17503_13_gram597_run48_eq : (box17503_13_gram597_run40.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a39772969276)) = box17503_13_gram597_run48 := by decide +kernel

private def box17503_13_gram597_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram597_run48.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a94191802130))).map Grid.toRows)
private def box17503_13_gram597_run56 : Option (Grid 11) := box17503_13_gram597_run56Rows.map Grid.ofRows
private theorem box17503_13_gram597_run56_eq : (box17503_13_gram597_run48.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a94191802130)) = box17503_13_gram597_run56 := by decide +kernel

private def box17503_13_gram597_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram597_run56.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1))).map Grid.toRows)
private def box17503_13_gram597_run64 : Option (Grid 11) := box17503_13_gram597_run64Rows.map Grid.ofRows
private theorem box17503_13_gram597_run64_eq : (box17503_13_gram597_run56.bind (run row17503Orientation.signs 8 0x216461542154649342936143659264924392937263726172976263429732643292a142a1)) = box17503_13_gram597_run64 := by decide +kernel

private def box17503_13_gram597_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram597_run64.bind (run row17503Orientation.signs 8 0x2164615421546493429361436592649243929372))).map Grid.toRows)
private def box17503_13_gram597_run72 : Option (Grid 11) := box17503_13_gram597_run72Rows.map Grid.ofRows
private theorem box17503_13_gram597_run72_eq : (box17503_13_gram597_run64.bind (run row17503Orientation.signs 8 0x2164615421546493429361436592649243929372)) = box17503_13_gram597_run72 := by decide +kernel

private def box17503_13_gram597_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram597_run72.bind (run row17503Orientation.signs 2 0x21646154))).map Grid.toRows)
private def box17503_13_gram597_run80 : Option (Grid 11) := box17503_13_gram597_run80Rows.map Grid.ofRows
private theorem box17503_13_gram597_run80_eq : (box17503_13_gram597_run72.bind (run row17503Orientation.signs 2 0x21646154)) = box17503_13_gram597_run80 := by decide +kernel

private theorem box17503_13_gram597_run : box17503_13_gram596_left.bind (run row17503Orientation.signs 82 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a251725132512130321095a893a887a5954375a154a193813251a94121a053a891a851a887a184a170a140a1a381a081a25121a0) = box17503_13_gram597_run80 :=
  run_from_eq row17503Orientation.signs 8 74 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a251725132512130321095a893a887a5954375a154a193813251a94121a053a891a851a887a184a170a140a1a381a081a25121a0 box17503_13_gram597_run0_eq (run_from_eq row17503Orientation.signs 8 66 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a251725132512130321095a893a887a5954375a154a193813251a94121a053a891a851a8 box17503_13_gram597_run8_eq (run_from_eq row17503Orientation.signs 8 58 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a251725132512130321095a893a887a5954375a1 box17503_13_gram597_run16_eq (run_from_eq row17503Orientation.signs 8 50 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a2517251 box17503_13_gram597_run24_eq (run_from_eq row17503Orientation.signs 8 42 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130 box17503_13_gram597_run32_eq (run_from_eq row17503Orientation.signs 8 34 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a26372607297629052 box17503_13_gram597_run40_eq (run_from_eq row17503Orientation.signs 8 26 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a39772969276 box17503_13_gram597_run48_eq (run_from_eq row17503Orientation.signs 8 18 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a94191802130 box17503_13_gram597_run56_eq (run_from_eq row17503Orientation.signs 8 10 0x216461542154649342936143659264924392937263726172976263429732643292a142a1 box17503_13_gram597_run64_eq (run_from_eq row17503Orientation.signs 8 2 0x2164615421546493429361436592649243929372 box17503_13_gram597_run72_eq (box17503_13_gram597_run80_eq))))))))))

def box17503_13_gram597 : Tree 11 := .close 82 0x216461542154649342936143659264924392937263726172976263429732643292a142a1a2714351a25172513251a941918021306120321093a853a84298a3977296927682953294908491a2637260729762905292a142a1a25172514251823150212130321072969276708392a14351a251725132512130321095a893a887a5954375a154a193813251a94121a053a891a851a887a184a170a140a1a381a081a25121a0
private theorem box17503_13_gram597_checked : box17503_13_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram596_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram597_run (by decide +kernel)

private def box17503_13_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram596_right.bind (run row17503Orientation.signs 8 0x312021a9329772969276976292a1725121a093a87296927697a175a192a1a25172513251a94121a053a891a851a89384918484a1a381a081))).map Grid.toRows)
private def box17503_13_gram598_run0 : Option (Grid 11) := box17503_13_gram598_run0Rows.map Grid.ofRows
private theorem box17503_13_gram598_run0_eq : (box17503_13_gram596_right.bind (run row17503Orientation.signs 8 0x312021a9329772969276976292a1725121a093a87296927697a175a192a1a25172513251a94121a053a891a851a89384918484a1a381a081)) = box17503_13_gram598_run0 := by decide +kernel

private def box17503_13_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram598_run0.bind (run row17503Orientation.signs 8 0x312021a9329772969276976292a1725121a093a87296927697a175a192a1a25172513251a94121a0))).map Grid.toRows)
private def box17503_13_gram598_run8 : Option (Grid 11) := box17503_13_gram598_run8Rows.map Grid.ofRows
private theorem box17503_13_gram598_run8_eq : (box17503_13_gram598_run0.bind (run row17503Orientation.signs 8 0x312021a9329772969276976292a1725121a093a87296927697a175a192a1a25172513251a94121a0)) = box17503_13_gram598_run8 := by decide +kernel

private def box17503_13_gram598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram598_run8.bind (run row17503Orientation.signs 8 0x312021a9329772969276976292a1725121a093a872969276))).map Grid.toRows)
private def box17503_13_gram598_run16 : Option (Grid 11) := box17503_13_gram598_run16Rows.map Grid.ofRows
private theorem box17503_13_gram598_run16_eq : (box17503_13_gram598_run8.bind (run row17503Orientation.signs 8 0x312021a9329772969276976292a1725121a093a872969276)) = box17503_13_gram598_run16 := by decide +kernel

private def box17503_13_gram598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram598_run16.bind (run row17503Orientation.signs 4 0x312021a932977296))).map Grid.toRows)
private def box17503_13_gram598_run24 : Option (Grid 11) := box17503_13_gram598_run24Rows.map Grid.ofRows
private theorem box17503_13_gram598_run24_eq : (box17503_13_gram598_run16.bind (run row17503Orientation.signs 4 0x312021a932977296)) = box17503_13_gram598_run24 := by decide +kernel

private theorem box17503_13_gram598_run : box17503_13_gram596_right.bind (run row17503Orientation.signs 28 0x312021a9329772969276976292a1725121a093a87296927697a175a192a1a25172513251a94121a053a891a851a89384918484a1a381a081) = box17503_13_gram598_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312021a9329772969276976292a1725121a093a87296927697a175a192a1a25172513251a94121a053a891a851a89384918484a1a381a081 box17503_13_gram598_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a9329772969276976292a1725121a093a87296927697a175a192a1a25172513251a94121a0 box17503_13_gram598_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a9329772969276976292a1725121a093a872969276 box17503_13_gram598_run16_eq (box17503_13_gram598_run24_eq)))

def box17503_13_gram598 : Tree 11 := .close 28 0x312021a9329772969276976292a1725121a093a87296927697a175a192a1a25172513251a94121a053a891a851a89384918484a1a381a081
private theorem box17503_13_gram598_checked : box17503_13_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram596_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram598_run (by decide +kernel)

def box17503_13_gram596 : Tree 11 := .split 14 0xa25121a0a25121a097a175a1a251a941215051a850a891a451a4a081 8 10 (-95024492582796) box17503_13_gram597 box17503_13_gram598
private theorem box17503_13_gram596_checked : box17503_13_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram594_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram596_run box17503_13_gram596_left_eq box17503_13_gram596_right_eq box17503_13_gram597_checked box17503_13_gram598_checked

def box17503_13_gram594 : Tree 11 := .split 10 0x90a1a081a941a0419041403191a851a843818031 1 10 (95024492582794) box17503_13_gram595 box17503_13_gram596
private theorem box17503_13_gram594_checked : box17503_13_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram590_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram594_run box17503_13_gram594_left_eq box17503_13_gram594_right_eq box17503_13_gram595_checked box17503_13_gram596_checked

def box17503_13_gram590 : Tree 11 := .split 5 0xa0414031438191a884a1 1 8 (188213684013902) box17503_13_gram591 box17503_13_gram594
private theorem box17503_13_gram590_checked : box17503_13_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram589_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram590_run box17503_13_gram590_left_eq box17503_13_gram590_right_eq box17503_13_gram591_checked box17503_13_gram594_checked

private def box17503_13_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram589_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_13_gram599_run0 : Option (Grid 11) := box17503_13_gram599_run0Rows.map Grid.ofRows
private theorem box17503_13_gram599_run0_eq : (box17503_13_gram589_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_13_gram599_run0 := by decide +kernel

private theorem box17503_13_gram599_run : box17503_13_gram589_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_13_gram599_run0 :=
  box17503_13_gram599_run0_eq

private def box17503_13_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram599_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram599_left : Option (Grid 11) := box17503_13_gram599_leftRows.map Grid.ofRows
private theorem box17503_13_gram599_left_eq : splitChild? row17503Orientation.signs box17503_13_gram599_run0 0 0 1 8 (188213684013902) false = box17503_13_gram599_left := by decide +kernel

private def box17503_13_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram599_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram599_right : Option (Grid 11) := box17503_13_gram599_rightRows.map Grid.ofRows
private theorem box17503_13_gram599_right_eq : splitChild? row17503Orientation.signs box17503_13_gram599_run0 0 0 1 8 (188213684013902) true = box17503_13_gram599_right := by decide +kernel

private def box17503_13_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram599_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a8a0818031))).map Grid.toRows)
private def box17503_13_gram600_run0 : Option (Grid 11) := box17503_13_gram600_run0Rows.map Grid.ofRows
private theorem box17503_13_gram600_run0_eq : (box17503_13_gram599_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a8a0818031)) = box17503_13_gram600_run0 := by decide +kernel

private theorem box17503_13_gram600_run : box17503_13_gram599_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a8a0818031) = box17503_13_gram600_run0 :=
  box17503_13_gram600_run0_eq

private def box17503_13_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram600_run0 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram600_left : Option (Grid 11) := box17503_13_gram600_leftRows.map Grid.ofRows
private theorem box17503_13_gram600_left_eq : splitChild? row17503Orientation.signs box17503_13_gram600_run0 0 0 1 10 (95024492582794) false = box17503_13_gram600_left := by decide +kernel

private def box17503_13_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram600_run0 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram600_right : Option (Grid 11) := box17503_13_gram600_rightRows.map Grid.ofRows
private theorem box17503_13_gram600_right_eq : splitChild? row17503Orientation.signs box17503_13_gram600_run0 0 0 1 10 (95024492582794) true = box17503_13_gram600_right := by decide +kernel

private def box17503_13_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram600_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918475a184a1))).map Grid.toRows)
private def box17503_13_gram601_run0 : Option (Grid 11) := box17503_13_gram601_run0Rows.map Grid.ofRows
private theorem box17503_13_gram601_run0_eq : (box17503_13_gram600_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918475a184a1)) = box17503_13_gram601_run0 := by decide +kernel

private def box17503_13_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram601_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_13_gram601_run8 : Option (Grid 11) := box17503_13_gram601_run8Rows.map Grid.ofRows
private theorem box17503_13_gram601_run8_eq : (box17503_13_gram601_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_13_gram601_run8 := by decide +kernel

private theorem box17503_13_gram601_run : box17503_13_gram600_left.bind (run row17503Orientation.signs 9 0x927697a192a1a981725121a0918475a184a1) = box17503_13_gram601_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a981725121a0918475a184a1 box17503_13_gram601_run0_eq (box17503_13_gram601_run8_eq)

def box17503_13_gram601 : Tree 11 := .close 9 0x927697a192a1a981725121a0918475a184a1
private theorem box17503_13_gram601_checked : box17503_13_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram600_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram601_run (by decide +kernel)

private def box17503_13_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram600_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a8918475a184a1a081))).map Grid.toRows)
private def box17503_13_gram602_run0 : Option (Grid 11) := box17503_13_gram602_run0Rows.map Grid.ofRows
private theorem box17503_13_gram602_run0_eq : (box17503_13_gram600_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a8918475a184a1a081)) = box17503_13_gram602_run0 := by decide +kernel

private def box17503_13_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram602_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_13_gram602_run8 : Option (Grid 11) := box17503_13_gram602_run8Rows.map Grid.ofRows
private theorem box17503_13_gram602_run8_eq : (box17503_13_gram602_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_13_gram602_run8 := by decide +kernel

private theorem box17503_13_gram602_run : box17503_13_gram600_right.bind (run row17503Orientation.signs 11 0x927697a192a17251a94121a091a8918475a184a1a081) = box17503_13_gram602_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a17251a94121a091a8918475a184a1a081 box17503_13_gram602_run0_eq (box17503_13_gram602_run8_eq)

def box17503_13_gram602 : Tree 11 := .close 11 0x927697a192a17251a94121a091a8918475a184a1a081
private theorem box17503_13_gram602_checked : box17503_13_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram600_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram602_run (by decide +kernel)

def box17503_13_gram600 : Tree 11 := .split 8 0xa28582a0a28582a0a25151a8a0818031 1 10 (95024492582794) box17503_13_gram601 box17503_13_gram602
private theorem box17503_13_gram600_checked : box17503_13_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram599_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram600_run box17503_13_gram600_left_eq box17503_13_gram600_right_eq box17503_13_gram601_checked box17503_13_gram602_checked

private def box17503_13_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram599_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a090a14381a251a941904191a851a884a140a1a0818031))).map Grid.toRows)
private def box17503_13_gram603_run0 : Option (Grid 11) := box17503_13_gram603_run0Rows.map Grid.ofRows
private theorem box17503_13_gram603_run0_eq : (box17503_13_gram599_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a090a14381a251a941904191a851a884a140a1a0818031)) = box17503_13_gram603_run0 := by decide +kernel

private def box17503_13_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram603_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a090a14381a251))).map Grid.toRows)
private def box17503_13_gram603_run8 : Option (Grid 11) := box17503_13_gram603_run8Rows.map Grid.ofRows
private theorem box17503_13_gram603_run8_eq : (box17503_13_gram603_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a090a14381a251)) = box17503_13_gram603_run8 := by decide +kernel

private def box17503_13_gram603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram603_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_13_gram603_run16 : Option (Grid 11) := box17503_13_gram603_run16Rows.map Grid.ofRows
private theorem box17503_13_gram603_run16_eq : (box17503_13_gram603_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a251)) = box17503_13_gram603_run16 := by decide +kernel

private def box17503_13_gram603_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram603_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251))).map Grid.toRows)
private def box17503_13_gram603_run24 : Option (Grid 11) := box17503_13_gram603_run24Rows.map Grid.ofRows
private theorem box17503_13_gram603_run24_eq : (box17503_13_gram603_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251)) = box17503_13_gram603_run24 := by decide +kernel

private theorem box17503_13_gram603_run : box17503_13_gram599_right.bind (run row17503Orientation.signs 27 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a090a14381a251a941904191a851a884a140a1a0818031) = box17503_13_gram603_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a090a14381a251a941904191a851a884a140a1a0818031 box17503_13_gram603_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a090a14381a251 box17503_13_gram603_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a0a25121a0a25121a0a25121a0a25121a0a251 box17503_13_gram603_run16_eq (box17503_13_gram603_run24_eq)))

private def box17503_13_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram603_run24 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram603_left : Option (Grid 11) := box17503_13_gram603_leftRows.map Grid.ofRows
private theorem box17503_13_gram603_left_eq : splitChild? row17503Orientation.signs box17503_13_gram603_run24 0 0 1 10 (95024492582794) false = box17503_13_gram603_left := by decide +kernel

private def box17503_13_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram603_run24 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram603_right : Option (Grid 11) := box17503_13_gram603_rightRows.map Grid.ofRows
private theorem box17503_13_gram603_right_eq : splitChild? row17503Orientation.signs box17503_13_gram603_run24 0 0 1 10 (95024492582794) true = box17503_13_gram603_right := by decide +kernel

private def box17503_13_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram603_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a051a8918475a184a1a081a251))).map Grid.toRows)
private def box17503_13_gram604_run0 : Option (Grid 11) := box17503_13_gram604_run0Rows.map Grid.ofRows
private theorem box17503_13_gram604_run0_eq : (box17503_13_gram603_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a051a8918475a184a1a081a251)) = box17503_13_gram604_run0 := by decide +kernel

private def box17503_13_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram604_run0.bind (run row17503Orientation.signs 6 0xa21021a9927697a1a2517251))).map Grid.toRows)
private def box17503_13_gram604_run8 : Option (Grid 11) := box17503_13_gram604_run8Rows.map Grid.ofRows
private theorem box17503_13_gram604_run8_eq : (box17503_13_gram604_run0.bind (run row17503Orientation.signs 6 0xa21021a9927697a1a2517251)) = box17503_13_gram604_run8 := by decide +kernel

private theorem box17503_13_gram604_run : box17503_13_gram603_left.bind (run row17503Orientation.signs 14 0xa21021a9927697a1a2517251a94121a051a8918475a184a1a081a251) = box17503_13_gram604_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a9927697a1a2517251a94121a051a8918475a184a1a081a251 box17503_13_gram604_run0_eq (box17503_13_gram604_run8_eq)

def box17503_13_gram604 : Tree 11 := .close 14 0xa21021a9927697a1a2517251a94121a051a8918475a184a1a081a251
private theorem box17503_13_gram604_checked : box17503_13_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram603_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram604_run (by decide +kernel)

private def box17503_13_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram603_right.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a175a154a192a14381a25172514251a94121a053a891a851a850a893849184908475a184a154a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram605_run0 : Option (Grid 11) := box17503_13_gram605_run0Rows.map Grid.ofRows
private theorem box17503_13_gram605_run0_eq : (box17503_13_gram603_right.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a175a154a192a14381a25172514251a94121a053a891a851a850a893849184908475a184a154a140a1a381a081a25121a0)) = box17503_13_gram605_run0 := by decide +kernel

private def box17503_13_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram605_run0.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a175a154a192a14381a25172514251a94121a053a891a851a850a8938491849084))).map Grid.toRows)
private def box17503_13_gram605_run8 : Option (Grid 11) := box17503_13_gram605_run8Rows.map Grid.ofRows
private theorem box17503_13_gram605_run8_eq : (box17503_13_gram605_run0.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a175a154a192a14381a25172514251a94121a053a891a851a850a8938491849084)) = box17503_13_gram605_run8 := by decide +kernel

private def box17503_13_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram605_run8.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a175a154a192a14381a25172514251a941))).map Grid.toRows)
private def box17503_13_gram605_run16 : Option (Grid 11) := box17503_13_gram605_run16Rows.map Grid.ofRows
private theorem box17503_13_gram605_run16_eq : (box17503_13_gram605_run8.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a175a154a192a14381a25172514251a941)) = box17503_13_gram605_run16 := by decide +kernel

private def box17503_13_gram605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram605_run16.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a1))).map Grid.toRows)
private def box17503_13_gram605_run24 : Option (Grid 11) := box17503_13_gram605_run24Rows.map Grid.ofRows
private theorem box17503_13_gram605_run24_eq : (box17503_13_gram605_run16.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a1)) = box17503_13_gram605_run24 := by decide +kernel

private def box17503_13_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram605_run24.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a251))).map Grid.toRows)
private def box17503_13_gram605_run32 : Option (Grid 11) := box17503_13_gram605_run32Rows.map Grid.ofRows
private theorem box17503_13_gram605_run32_eq : (box17503_13_gram605_run24.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a251)) = box17503_13_gram605_run32 := by decide +kernel

private def box17503_13_gram605_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram605_run32.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a9409892763294))).map Grid.toRows)
private def box17503_13_gram605_run40 : Option (Grid 11) := box17503_13_gram605_run40Rows.map Grid.ofRows
private theorem box17503_13_gram605_run40_eq : (box17503_13_gram605_run32.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a9409892763294)) = box17503_13_gram605_run40 := by decide +kernel

private def box17503_13_gram605_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram605_run40.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_13_gram605_run48 : Option (Grid 11) := box17503_13_gram605_run48Rows.map Grid.ofRows
private theorem box17503_13_gram605_run48_eq : (box17503_13_gram605_run40.bind (run row17503Orientation.signs 1 0xa941)) = box17503_13_gram605_run48 := by decide +kernel

private theorem box17503_13_gram605_run : box17503_13_gram603_right.bind (run row17503Orientation.signs 49 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a175a154a192a14381a25172514251a94121a053a891a851a850a893849184908475a184a154a140a1a381a081a25121a0) = box17503_13_gram605_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a175a154a192a14381a25172514251a94121a053a891a851a850a893849184908475a184a154a140a1a381a081a25121a0 box17503_13_gram605_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a175a154a192a14381a25172514251a94121a053a891a851a850a8938491849084 box17503_13_gram605_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a175a154a192a14381a25172514251a941 box17503_13_gram605_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a1 box17503_13_gram605_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a251 box17503_13_gram605_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa941a92191402130321021a9409892763294 box17503_13_gram605_run40_eq (box17503_13_gram605_run48_eq))))))

def box17503_13_gram605 : Tree 11 := .close 49 0xa941a92191402130321021a940989276329490a291729762905292a142a1a271a2517251502121a093a872969276954397a175a154a192a14381a25172514251a94121a053a891a851a850a893849184908475a184a154a140a1a381a081a25121a0
private theorem box17503_13_gram605_checked : box17503_13_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram603_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram605_run (by decide +kernel)

def box17503_13_gram603 : Tree 11 := .split 27 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a090a14381a251a941904191a851a884a140a1a0818031 1 10 (95024492582794) box17503_13_gram604 box17503_13_gram605
private theorem box17503_13_gram603_checked : box17503_13_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram599_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram603_run box17503_13_gram603_left_eq box17503_13_gram603_right_eq box17503_13_gram604_checked box17503_13_gram605_checked

def box17503_13_gram599 : Tree 11 := .split 2 0xa083a381 1 8 (188213684013902) box17503_13_gram600 box17503_13_gram603
private theorem box17503_13_gram599_checked : box17503_13_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram589_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram599_run box17503_13_gram599_left_eq box17503_13_gram599_right_eq box17503_13_gram600_checked box17503_13_gram603_checked

def box17503_13_gram589 : Tree 11 := .split 1 0x51a4 8 10 (-88835589508002) box17503_13_gram590 box17503_13_gram599
private theorem box17503_13_gram589_checked : box17503_13_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram577_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram589_run box17503_13_gram589_left_eq box17503_13_gram589_right_eq box17503_13_gram590_checked box17503_13_gram599_checked

def box17503_13_gram577 : Tree 11 := .split 1 0x8431 1 10 (88835589508000) box17503_13_gram578 box17503_13_gram589
theorem box17503_13_gram577_checked : box17503_13_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram563_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram577_run box17503_13_gram577_left_eq box17503_13_gram577_right_eq box17503_13_gram578_checked box17503_13_gram589_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
