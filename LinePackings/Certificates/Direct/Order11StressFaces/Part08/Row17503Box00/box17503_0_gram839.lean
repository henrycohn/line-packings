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
private def box17503_0_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram815_right.bind (run row17503Orientation.signs 5 0x84a184a554a151a8a083))).map Grid.toRows)
private def box17503_0_gram839_run0 : Option (Grid 11) := box17503_0_gram839_run0Rows.map Grid.ofRows
private theorem box17503_0_gram839_run0_eq : (box17503_0_gram815_right.bind (run row17503Orientation.signs 5 0x84a184a554a151a8a083)) = box17503_0_gram839_run0 := by decide +kernel

private theorem box17503_0_gram839_run : box17503_0_gram815_right.bind (run row17503Orientation.signs 5 0x84a184a554a151a8a083) = box17503_0_gram839_run0 :=
  box17503_0_gram839_run0_eq

private def box17503_0_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram839_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram839_left : Option (Grid 11) := box17503_0_gram839_leftRows.map Grid.ofRows
private theorem box17503_0_gram839_left_eq : splitChild? row17503Orientation.signs box17503_0_gram839_run0 0 0 1 8 (169508286910362) false = box17503_0_gram839_left := by decide +kernel

private def box17503_0_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram839_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram839_right : Option (Grid 11) := box17503_0_gram839_rightRows.map Grid.ofRows
private theorem box17503_0_gram839_right_eq : splitChild? row17503Orientation.signs box17503_0_gram839_run0 0 0 1 8 (169508286910362) true = box17503_0_gram839_right := by decide +kernel

private def box17503_0_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram839_left.bind (run row17503Orientation.signs 4 0x93814381a0818031))).map Grid.toRows)
private def box17503_0_gram840_run0 : Option (Grid 11) := box17503_0_gram840_run0Rows.map Grid.ofRows
private theorem box17503_0_gram840_run0_eq : (box17503_0_gram839_left.bind (run row17503Orientation.signs 4 0x93814381a0818031)) = box17503_0_gram840_run0 := by decide +kernel

private theorem box17503_0_gram840_run : box17503_0_gram839_left.bind (run row17503Orientation.signs 4 0x93814381a0818031) = box17503_0_gram840_run0 :=
  box17503_0_gram840_run0_eq

private def box17503_0_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram840_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram840_left : Option (Grid 11) := box17503_0_gram840_leftRows.map Grid.ofRows
private theorem box17503_0_gram840_left_eq : splitChild? row17503Orientation.signs box17503_0_gram840_run0 0 0 1 10 (155628454705762) false = box17503_0_gram840_left := by decide +kernel

private def box17503_0_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram840_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram840_right : Option (Grid 11) := box17503_0_gram840_rightRows.map Grid.ofRows
private theorem box17503_0_gram840_right_eq : splitChild? row17503Orientation.signs box17503_0_gram840_run0 0 0 1 10 (155628454705762) true = box17503_0_gram840_right := by decide +kernel

private def box17503_0_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram840_left.bind (run row17503Orientation.signs 8 0xa251a9419031a38051a851a49184918384a1a081))).map Grid.toRows)
private def box17503_0_gram841_run0 : Option (Grid 11) := box17503_0_gram841_run0Rows.map Grid.ofRows
private theorem box17503_0_gram841_run0_eq : (box17503_0_gram840_left.bind (run row17503Orientation.signs 8 0xa251a9419031a38051a851a49184918384a1a081)) = box17503_0_gram841_run0 := by decide +kernel

private def box17503_0_gram841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram841_run0.bind (run row17503Orientation.signs 2 0xa251a941))).map Grid.toRows)
private def box17503_0_gram841_run8 : Option (Grid 11) := box17503_0_gram841_run8Rows.map Grid.ofRows
private theorem box17503_0_gram841_run8_eq : (box17503_0_gram841_run0.bind (run row17503Orientation.signs 2 0xa251a941)) = box17503_0_gram841_run8 := by decide +kernel

private theorem box17503_0_gram841_run : box17503_0_gram840_left.bind (run row17503Orientation.signs 10 0xa251a9419031a38051a851a49184918384a1a081) = box17503_0_gram841_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa251a9419031a38051a851a49184918384a1a081 box17503_0_gram841_run0_eq (box17503_0_gram841_run8_eq)

private def box17503_0_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram841_run8 0 0 8 10 (448122456577) false).map Grid.toRows)
private def box17503_0_gram841_left : Option (Grid 11) := box17503_0_gram841_leftRows.map Grid.ofRows
private theorem box17503_0_gram841_left_eq : splitChild? row17503Orientation.signs box17503_0_gram841_run8 0 0 8 10 (448122456577) false = box17503_0_gram841_left := by decide +kernel

private def box17503_0_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram841_run8 0 0 8 10 (448122456577) true).map Grid.toRows)
private def box17503_0_gram841_right : Option (Grid 11) := box17503_0_gram841_rightRows.map Grid.ofRows
private theorem box17503_0_gram841_right_eq : splitChild? row17503Orientation.signs box17503_0_gram841_run8 0 0 8 10 (448122456577) true = box17503_0_gram841_right := by decide +kernel

private def box17503_0_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram841_left.bind (run row17503Orientation.signs 8 0x9076607297627251213097a875a892a832a871a870a87296a28592859783954387a154a182a093a853a851a890a8a28587a3a38182a0))).map Grid.toRows)
private def box17503_0_gram842_run0 : Option (Grid 11) := box17503_0_gram842_run0Rows.map Grid.ofRows
private theorem box17503_0_gram842_run0_eq : (box17503_0_gram841_left.bind (run row17503Orientation.signs 8 0x9076607297627251213097a875a892a832a871a870a87296a28592859783954387a154a182a093a853a851a890a8a28587a3a38182a0)) = box17503_0_gram842_run0 := by decide +kernel

private def box17503_0_gram842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram842_run0.bind (run row17503Orientation.signs 8 0x9076607297627251213097a875a892a832a871a870a87296a28592859783954387a154a182a0))).map Grid.toRows)
private def box17503_0_gram842_run8 : Option (Grid 11) := box17503_0_gram842_run8Rows.map Grid.ofRows
private theorem box17503_0_gram842_run8_eq : (box17503_0_gram842_run0.bind (run row17503Orientation.signs 8 0x9076607297627251213097a875a892a832a871a870a87296a28592859783954387a154a182a0)) = box17503_0_gram842_run8 := by decide +kernel

private def box17503_0_gram842_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram842_run8.bind (run row17503Orientation.signs 8 0x9076607297627251213097a875a892a832a871a870a8))).map Grid.toRows)
private def box17503_0_gram842_run16 : Option (Grid 11) := box17503_0_gram842_run16Rows.map Grid.ofRows
private theorem box17503_0_gram842_run16_eq : (box17503_0_gram842_run8.bind (run row17503Orientation.signs 8 0x9076607297627251213097a875a892a832a871a870a8)) = box17503_0_gram842_run16 := by decide +kernel

private def box17503_0_gram842_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram842_run16.bind (run row17503Orientation.signs 3 0x907660729762))).map Grid.toRows)
private def box17503_0_gram842_run24 : Option (Grid 11) := box17503_0_gram842_run24Rows.map Grid.ofRows
private theorem box17503_0_gram842_run24_eq : (box17503_0_gram842_run16.bind (run row17503Orientation.signs 3 0x907660729762)) = box17503_0_gram842_run24 := by decide +kernel

private theorem box17503_0_gram842_run : box17503_0_gram841_left.bind (run row17503Orientation.signs 27 0x9076607297627251213097a875a892a832a871a870a87296a28592859783954387a154a182a093a853a851a890a8a28587a3a38182a0) = box17503_0_gram842_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9076607297627251213097a875a892a832a871a870a87296a28592859783954387a154a182a093a853a851a890a8a28587a3a38182a0 box17503_0_gram842_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9076607297627251213097a875a892a832a871a870a87296a28592859783954387a154a182a0 box17503_0_gram842_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9076607297627251213097a875a892a832a871a870a8 box17503_0_gram842_run16_eq (box17503_0_gram842_run24_eq)))

def box17503_0_gram842 : Tree 11 := .close 27 0x9076607297627251213097a875a892a832a871a870a87296a28592859783954387a154a182a093a853a851a890a8a28587a3a38182a0
private theorem box17503_0_gram842_checked : box17503_0_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram841_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram842_run (by decide +kernel)

private def box17503_0_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram841_right.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_0_gram843_run0 : Option (Grid 11) := box17503_0_gram843_run0Rows.map Grid.ofRows
private theorem box17503_0_gram843_run0_eq : (box17503_0_gram841_right.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_0_gram843_run0 := by decide +kernel

private theorem box17503_0_gram843_run : box17503_0_gram841_right.bind (run row17503Orientation.signs 1 0x41a8) = box17503_0_gram843_run0 :=
  box17503_0_gram843_run0_eq

def box17503_0_gram843 : Tree 11 := .close 1 0x41a8
private theorem box17503_0_gram843_checked : box17503_0_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram841_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram843_run (by decide +kernel)

def box17503_0_gram841 : Tree 11 := .split 10 0xa251a9419031a38051a851a49184918384a1a081 8 10 (448122456577) box17503_0_gram842 box17503_0_gram843
private theorem box17503_0_gram841_checked : box17503_0_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram840_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram841_run box17503_0_gram841_left_eq box17503_0_gram841_right_eq box17503_0_gram842_checked box17503_0_gram843_checked

private def box17503_0_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram840_right.bind (run row17503Orientation.signs 8 0xa251a94151a4918393a854a1a9419031a38051a8439851a49184918384a140a1a041))).map Grid.toRows)
private def box17503_0_gram844_run0 : Option (Grid 11) := box17503_0_gram844_run0Rows.map Grid.ofRows
private theorem box17503_0_gram844_run0_eq : (box17503_0_gram840_right.bind (run row17503Orientation.signs 8 0xa251a94151a4918393a854a1a9419031a38051a8439851a49184918384a140a1a041)) = box17503_0_gram844_run0 := by decide +kernel

private def box17503_0_gram844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram844_run0.bind (run row17503Orientation.signs 8 0xa251a94151a4918393a854a1a9419031a380))).map Grid.toRows)
private def box17503_0_gram844_run8 : Option (Grid 11) := box17503_0_gram844_run8Rows.map Grid.ofRows
private theorem box17503_0_gram844_run8_eq : (box17503_0_gram844_run0.bind (run row17503Orientation.signs 8 0xa251a94151a4918393a854a1a9419031a380)) = box17503_0_gram844_run8 := by decide +kernel

private def box17503_0_gram844_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram844_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_0_gram844_run16 : Option (Grid 11) := box17503_0_gram844_run16Rows.map Grid.ofRows
private theorem box17503_0_gram844_run16_eq : (box17503_0_gram844_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_0_gram844_run16 := by decide +kernel

private theorem box17503_0_gram844_run : box17503_0_gram840_right.bind (run row17503Orientation.signs 17 0xa251a94151a4918393a854a1a9419031a38051a8439851a49184918384a140a1a041) = box17503_0_gram844_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa251a94151a4918393a854a1a9419031a38051a8439851a49184918384a140a1a041 box17503_0_gram844_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa251a94151a4918393a854a1a9419031a380 box17503_0_gram844_run8_eq (box17503_0_gram844_run16_eq))

private def box17503_0_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram844_run16 0 0 8 10 (448122456577) false).map Grid.toRows)
private def box17503_0_gram844_left : Option (Grid 11) := box17503_0_gram844_leftRows.map Grid.ofRows
private theorem box17503_0_gram844_left_eq : splitChild? row17503Orientation.signs box17503_0_gram844_run16 0 0 8 10 (448122456577) false = box17503_0_gram844_left := by decide +kernel

private def box17503_0_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram844_run16 0 0 8 10 (448122456577) true).map Grid.toRows)
private def box17503_0_gram844_right : Option (Grid 11) := box17503_0_gram844_rightRows.map Grid.ofRows
private theorem box17503_0_gram844_right_eq : splitChild? row17503Orientation.signs box17503_0_gram844_run16 0 0 8 10 (448122456577) true = box17503_0_gram844_right := by decide +kernel

private def box17503_0_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram844_left.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a042a0324092a832a84298a28592859543425182a093a853a8a285a38182a0))).map Grid.toRows)
private def box17503_0_gram845_run0 : Option (Grid 11) := box17503_0_gram845_run0Rows.map Grid.ofRows
private theorem box17503_0_gram845_run0_eq : (box17503_0_gram844_left.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a042a0324092a832a84298a28592859543425182a093a853a8a285a38182a0)) = box17503_0_gram845_run0 := by decide +kernel

private def box17503_0_gram845_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram845_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a042a0324092a832a84298a2859285))).map Grid.toRows)
private def box17503_0_gram845_run8 : Option (Grid 11) := box17503_0_gram845_run8Rows.map Grid.ofRows
private theorem box17503_0_gram845_run8_eq : (box17503_0_gram845_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a042a0324092a832a84298a2859285)) = box17503_0_gram845_run8 := by decide +kernel

private def box17503_0_gram845_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram845_run8.bind (run row17503Orientation.signs 5 0xa210a28521a4a2934293))).map Grid.toRows)
private def box17503_0_gram845_run16 : Option (Grid 11) := box17503_0_gram845_run16Rows.map Grid.ofRows
private theorem box17503_0_gram845_run16_eq : (box17503_0_gram845_run8.bind (run row17503Orientation.signs 5 0xa210a28521a4a2934293)) = box17503_0_gram845_run16 := by decide +kernel

private theorem box17503_0_gram845_run : box17503_0_gram844_left.bind (run row17503Orientation.signs 21 0xa210a28521a4a293429382a042a0324092a832a84298a28592859543425182a093a853a8a285a38182a0) = box17503_0_gram845_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa210a28521a4a293429382a042a0324092a832a84298a28592859543425182a093a853a8a285a38182a0 box17503_0_gram845_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa210a28521a4a293429382a042a0324092a832a84298a2859285 box17503_0_gram845_run8_eq (box17503_0_gram845_run16_eq))

def box17503_0_gram845 : Tree 11 := .close 21 0xa210a28521a4a293429382a042a0324092a832a84298a28592859543425182a093a853a8a285a38182a0
private theorem box17503_0_gram845_checked : box17503_0_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram844_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram845_run (by decide +kernel)

private def box17503_0_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram844_right.bind (run row17503Orientation.signs 8 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a842989285328595a451a4a984a084a98354a14251a941403182a0a38093a853a851a843989184a08484a1a381a081a380))).map Grid.toRows)
private def box17503_0_gram846_run0 : Option (Grid 11) := box17503_0_gram846_run0Rows.map Grid.ofRows
private theorem box17503_0_gram846_run0_eq : (box17503_0_gram844_right.bind (run row17503Orientation.signs 8 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a842989285328595a451a4a984a084a98354a14251a941403182a0a38093a853a851a843989184a08484a1a381a081a380)) = box17503_0_gram846_run0 := by decide +kernel

private def box17503_0_gram846_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram846_run0.bind (run row17503Orientation.signs 8 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a842989285328595a451a4a984a084a98354a14251a941403182a0a38093a853a8))).map Grid.toRows)
private def box17503_0_gram846_run8 : Option (Grid 11) := box17503_0_gram846_run8Rows.map Grid.ofRows
private theorem box17503_0_gram846_run8_eq : (box17503_0_gram846_run0.bind (run row17503Orientation.signs 8 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a842989285328595a451a4a984a084a98354a14251a941403182a0a38093a853a8)) = box17503_0_gram846_run8 := by decide +kernel

private def box17503_0_gram846_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram846_run8.bind (run row17503Orientation.signs 8 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a842989285328595a451a4a984a084a983))).map Grid.toRows)
private def box17503_0_gram846_run16 : Option (Grid 11) := box17503_0_gram846_run16Rows.map Grid.ofRows
private theorem box17503_0_gram846_run16_eq : (box17503_0_gram846_run8.bind (run row17503Orientation.signs 8 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a842989285328595a451a4a984a084a983)) = box17503_0_gram846_run16 := by decide +kernel

private def box17503_0_gram846_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram846_run16.bind (run row17503Orientation.signs 8 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a8))).map Grid.toRows)
private def box17503_0_gram846_run24 : Option (Grid 11) := box17503_0_gram846_run24Rows.map Grid.ofRows
private theorem box17503_0_gram846_run24_eq : (box17503_0_gram846_run16.bind (run row17503Orientation.signs 8 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a8)) = box17503_0_gram846_run24 := by decide +kernel

private def box17503_0_gram846_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram846_run24.bind (run row17503Orientation.signs 8 0x20a5a09450646054a2934093a983659260925092905295a150a1a391))).map Grid.toRows)
private def box17503_0_gram846_run32 : Option (Grid 11) := box17503_0_gram846_run32Rows.map Grid.ofRows
private theorem box17503_0_gram846_run32_eq : (box17503_0_gram846_run24.bind (run row17503Orientation.signs 8 0x20a5a09450646054a2934093a983659260925092905295a150a1a391)) = box17503_0_gram846_run32 := by decide +kernel

private def box17503_0_gram846_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram846_run32.bind (run row17503Orientation.signs 6 0x20a5a09450646054a2934093))).map Grid.toRows)
private def box17503_0_gram846_run40 : Option (Grid 11) := box17503_0_gram846_run40Rows.map Grid.ofRows
private theorem box17503_0_gram846_run40_eq : (box17503_0_gram846_run32.bind (run row17503Orientation.signs 6 0x20a5a09450646054a2934093)) = box17503_0_gram846_run40 := by decide +kernel

private theorem box17503_0_gram846_run : box17503_0_gram844_right.bind (run row17503Orientation.signs 46 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a842989285328595a451a4a984a084a98354a14251a941403182a0a38093a853a851a843989184a08484a1a381a081a380) = box17503_0_gram846_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a842989285328595a451a4a984a084a98354a14251a941403182a0a38093a853a851a843989184a08484a1a381a081a380 box17503_0_gram846_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a842989285328595a451a4a984a084a98354a14251a941403182a0a38093a853a8 box17503_0_gram846_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a842989285328595a451a4a984a084a983 box17503_0_gram846_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a8 box17503_0_gram846_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x20a5a09450646054a2934093a983659260925092905295a150a1a391 box17503_0_gram846_run32_eq (box17503_0_gram846_run40_eq)))))

def box17503_0_gram846 : Tree 11 := .close 46 0x20a5a09450646054a2934093a983659260925092905295a150a1a39192313240213095a893a891a890a850a842989285328595a451a4a984a084a98354a14251a941403182a0a38093a853a851a843989184a08484a1a381a081a380
private theorem box17503_0_gram846_checked : box17503_0_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram844_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram846_run (by decide +kernel)

def box17503_0_gram844 : Tree 11 := .split 17 0xa251a94151a4918393a854a1a9419031a38051a8439851a49184918384a140a1a041 8 10 (448122456577) box17503_0_gram845 box17503_0_gram846
private theorem box17503_0_gram844_checked : box17503_0_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram840_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram844_run box17503_0_gram844_left_eq box17503_0_gram844_right_eq box17503_0_gram845_checked box17503_0_gram846_checked

def box17503_0_gram840 : Tree 11 := .split 4 0x93814381a0818031 1 10 (155628454705762) box17503_0_gram841 box17503_0_gram844
private theorem box17503_0_gram840_checked : box17503_0_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram839_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram840_run box17503_0_gram840_left_eq box17503_0_gram840_right_eq box17503_0_gram841_checked box17503_0_gram844_checked

private def box17503_0_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram839_right.bind (run row17503Orientation.signs 7 0x9031938151a89183a08343818031))).map Grid.toRows)
private def box17503_0_gram847_run0 : Option (Grid 11) := box17503_0_gram847_run0Rows.map Grid.ofRows
private theorem box17503_0_gram847_run0_eq : (box17503_0_gram839_right.bind (run row17503Orientation.signs 7 0x9031938151a89183a08343818031)) = box17503_0_gram847_run0 := by decide +kernel

private theorem box17503_0_gram847_run : box17503_0_gram839_right.bind (run row17503Orientation.signs 7 0x9031938151a89183a08343818031) = box17503_0_gram847_run0 :=
  box17503_0_gram847_run0_eq

private def box17503_0_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram847_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram847_left : Option (Grid 11) := box17503_0_gram847_leftRows.map Grid.ofRows
private theorem box17503_0_gram847_left_eq : splitChild? row17503Orientation.signs box17503_0_gram847_run0 0 0 1 10 (155628454705762) false = box17503_0_gram847_left := by decide +kernel

private def box17503_0_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram847_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram847_right : Option (Grid 11) := box17503_0_gram847_rightRows.map Grid.ofRows
private theorem box17503_0_gram847_right_eq : splitChild? row17503Orientation.signs box17503_0_gram847_run0 0 0 1 10 (155628454705762) true = box17503_0_gram847_right := by decide +kernel

private def box17503_0_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram847_left.bind (run row17503Orientation.signs 8 0x93a891a8a391a94191a8a94191a89183a94193a891a8a941918375a193a875a451a474a154a17451a251a94151a851a49184918384a154a1a081a371))).map Grid.toRows)
private def box17503_0_gram848_run0 : Option (Grid 11) := box17503_0_gram848_run0Rows.map Grid.ofRows
private theorem box17503_0_gram848_run0_eq : (box17503_0_gram847_left.bind (run row17503Orientation.signs 8 0x93a891a8a391a94191a8a94191a89183a94193a891a8a941918375a193a875a451a474a154a17451a251a94151a851a49184918384a154a1a081a371)) = box17503_0_gram848_run0 := by decide +kernel

private def box17503_0_gram848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram848_run0.bind (run row17503Orientation.signs 8 0x93a891a8a391a94191a8a94191a89183a94193a891a8a941918375a193a875a451a474a154a17451a251a941))).map Grid.toRows)
private def box17503_0_gram848_run8 : Option (Grid 11) := box17503_0_gram848_run8Rows.map Grid.ofRows
private theorem box17503_0_gram848_run8_eq : (box17503_0_gram848_run0.bind (run row17503Orientation.signs 8 0x93a891a8a391a94191a8a94191a89183a94193a891a8a941918375a193a875a451a474a154a17451a251a941)) = box17503_0_gram848_run8 := by decide +kernel

private def box17503_0_gram848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram848_run8.bind (run row17503Orientation.signs 8 0x93a891a8a391a94191a8a94191a89183a94193a891a8a941918375a1))).map Grid.toRows)
private def box17503_0_gram848_run16 : Option (Grid 11) := box17503_0_gram848_run16Rows.map Grid.ofRows
private theorem box17503_0_gram848_run16_eq : (box17503_0_gram848_run8.bind (run row17503Orientation.signs 8 0x93a891a8a391a94191a8a94191a89183a94193a891a8a941918375a1)) = box17503_0_gram848_run16 := by decide +kernel

private def box17503_0_gram848_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram848_run16.bind (run row17503Orientation.signs 6 0x93a891a8a391a94191a8a941))).map Grid.toRows)
private def box17503_0_gram848_run24 : Option (Grid 11) := box17503_0_gram848_run24Rows.map Grid.ofRows
private theorem box17503_0_gram848_run24_eq : (box17503_0_gram848_run16.bind (run row17503Orientation.signs 6 0x93a891a8a391a94191a8a941)) = box17503_0_gram848_run24 := by decide +kernel

private theorem box17503_0_gram848_run : box17503_0_gram847_left.bind (run row17503Orientation.signs 30 0x93a891a8a391a94191a8a94191a89183a94193a891a8a941918375a193a875a451a474a154a17451a251a94151a851a49184918384a154a1a081a371) = box17503_0_gram848_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x93a891a8a391a94191a8a94191a89183a94193a891a8a941918375a193a875a451a474a154a17451a251a94151a851a49184918384a154a1a081a371 box17503_0_gram848_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x93a891a8a391a94191a8a94191a89183a94193a891a8a941918375a193a875a451a474a154a17451a251a941 box17503_0_gram848_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x93a891a8a391a94191a8a94191a89183a94193a891a8a941918375a1 box17503_0_gram848_run16_eq (box17503_0_gram848_run24_eq)))

private def box17503_0_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram848_run24 0 0 8 10 (448122456577) false).map Grid.toRows)
private def box17503_0_gram848_left : Option (Grid 11) := box17503_0_gram848_leftRows.map Grid.ofRows
private theorem box17503_0_gram848_left_eq : splitChild? row17503Orientation.signs box17503_0_gram848_run24 0 0 8 10 (448122456577) false = box17503_0_gram848_left := by decide +kernel

private def box17503_0_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram848_run24 0 0 8 10 (448122456577) true).map Grid.toRows)
private def box17503_0_gram848_right : Option (Grid 11) := box17503_0_gram848_rightRows.map Grid.ofRows
private theorem box17503_0_gram848_right_eq : splitChild? row17503Orientation.signs box17503_0_gram848_run24 0 0 8 10 (448122456577) true = box17503_0_gram848_right := by decide +kernel

private def box17503_0_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram848_left.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183a391a251a94193a891a851a4918354a1a391a94193a891a887a551a454a1a391a941918393a891a851a892a1a391a941))).map Grid.toRows)
private def box17503_0_gram849_run0 : Option (Grid 11) := box17503_0_gram849_run0Rows.map Grid.ofRows
private theorem box17503_0_gram849_run0_eq : (box17503_0_gram848_left.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183a391a251a94193a891a851a4918354a1a391a94193a891a887a551a454a1a391a941918393a891a851a892a1a391a941)) = box17503_0_gram849_run0 := by decide +kernel

private def box17503_0_gram849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram849_run0.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183a391a251a94193a891a851a4918354a1a391a94193a891a887a551a454a1a391))).map Grid.toRows)
private def box17503_0_gram849_run8 : Option (Grid 11) := box17503_0_gram849_run8Rows.map Grid.ofRows
private theorem box17503_0_gram849_run8_eq : (box17503_0_gram849_run0.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183a391a251a94193a891a851a4918354a1a391a94193a891a887a551a454a1a391)) = box17503_0_gram849_run8 := by decide +kernel

private def box17503_0_gram849_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram849_run8.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183a391a251a94193a891a851a4918354a1))).map Grid.toRows)
private def box17503_0_gram849_run16 : Option (Grid 11) := box17503_0_gram849_run16Rows.map Grid.ofRows
private theorem box17503_0_gram849_run16_eq : (box17503_0_gram849_run8.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183a391a251a94193a891a851a4918354a1)) = box17503_0_gram849_run16 := by decide +kernel

private def box17503_0_gram849_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram849_run16.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183))).map Grid.toRows)
private def box17503_0_gram849_run24 : Option (Grid 11) := box17503_0_gram849_run24Rows.map Grid.ofRows
private theorem box17503_0_gram849_run24_eq : (box17503_0_gram849_run16.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183)) = box17503_0_gram849_run24 := by decide +kernel

private def box17503_0_gram849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram849_run24.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a8))).map Grid.toRows)
private def box17503_0_gram849_run32 : Option (Grid 11) := box17503_0_gram849_run32Rows.map Grid.ofRows
private theorem box17503_0_gram849_run32_eq : (box17503_0_gram849_run24.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a8)) = box17503_0_gram849_run32 := by decide +kernel

private def box17503_0_gram849_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram849_run32.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183))).map Grid.toRows)
private def box17503_0_gram849_run40 : Option (Grid 11) := box17503_0_gram849_run40Rows.map Grid.ofRows
private theorem box17503_0_gram849_run40_eq : (box17503_0_gram849_run32.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183)) = box17503_0_gram849_run40 := by decide +kernel

private def box17503_0_gram849_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram849_run40.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a941))).map Grid.toRows)
private def box17503_0_gram849_run48 : Option (Grid 11) := box17503_0_gram849_run48Rows.map Grid.ofRows
private theorem box17503_0_gram849_run48_eq : (box17503_0_gram849_run40.bind (run row17503Orientation.signs 8 0x53a892a8a391a94182a091a8a2939183a391a941)) = box17503_0_gram849_run48 := by decide +kernel

private def box17503_0_gram849_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram849_run48.bind (run row17503Orientation.signs 2 0x53a892a8))).map Grid.toRows)
private def box17503_0_gram849_run56 : Option (Grid 11) := box17503_0_gram849_run56Rows.map Grid.ofRows
private theorem box17503_0_gram849_run56_eq : (box17503_0_gram849_run48.bind (run row17503Orientation.signs 2 0x53a892a8)) = box17503_0_gram849_run56 := by decide +kernel

private theorem box17503_0_gram849_run : box17503_0_gram848_left.bind (run row17503Orientation.signs 58 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183a391a251a94193a891a851a4918354a1a391a94193a891a887a551a454a1a391a941918393a891a851a892a1a391a941) = box17503_0_gram849_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183a391a251a94193a891a851a4918354a1a391a94193a891a887a551a454a1a391a941918393a891a851a892a1a391a941 box17503_0_gram849_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183a391a251a94193a891a851a4918354a1a391a94193a891a887a551a454a1a391 box17503_0_gram849_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183a391a251a94193a891a851a4918354a1 box17503_0_gram849_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183 box17503_0_gram849_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a8 box17503_0_gram849_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183 box17503_0_gram849_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x53a892a8a391a94182a091a8a2939183a391a941 box17503_0_gram849_run48_eq (box17503_0_gram849_run56_eq)))))))

private def box17503_0_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram849_run56 0 0 1 8 (182077942953354) false).map Grid.toRows)
private def box17503_0_gram849_left : Option (Grid 11) := box17503_0_gram849_leftRows.map Grid.ofRows
private theorem box17503_0_gram849_left_eq : splitChild? row17503Orientation.signs box17503_0_gram849_run56 0 0 1 8 (182077942953354) false = box17503_0_gram849_left := by decide +kernel

private def box17503_0_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram849_run56 0 0 1 8 (182077942953354) true).map Grid.toRows)
private def box17503_0_gram849_right : Option (Grid 11) := box17503_0_gram849_rightRows.map Grid.ofRows
private theorem box17503_0_gram849_right_eq : splitChild? row17503Orientation.signs box17503_0_gram849_run56 0 0 1 8 (182077942953354) true = box17503_0_gram849_right := by decide +kernel

private def box17503_0_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram849_left.bind (run row17503Orientation.signs 8 0xa9323291a251a94132a021a0a2903290a38090a8a098927691a49783905287a1a981a0815081954180315031))).map Grid.toRows)
private def box17503_0_gram850_run0 : Option (Grid 11) := box17503_0_gram850_run0Rows.map Grid.ofRows
private theorem box17503_0_gram850_run0_eq : (box17503_0_gram849_left.bind (run row17503Orientation.signs 8 0xa9323291a251a94132a021a0a2903290a38090a8a098927691a49783905287a1a981a0815081954180315031)) = box17503_0_gram850_run0 := by decide +kernel

private def box17503_0_gram850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram850_run0.bind (run row17503Orientation.signs 8 0xa9323291a251a94132a021a0a2903290a38090a8a098927691a49783))).map Grid.toRows)
private def box17503_0_gram850_run8 : Option (Grid 11) := box17503_0_gram850_run8Rows.map Grid.ofRows
private theorem box17503_0_gram850_run8_eq : (box17503_0_gram850_run0.bind (run row17503Orientation.signs 8 0xa9323291a251a94132a021a0a2903290a38090a8a098927691a49783)) = box17503_0_gram850_run8 := by decide +kernel

private def box17503_0_gram850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram850_run8.bind (run row17503Orientation.signs 6 0xa9323291a251a94132a021a0))).map Grid.toRows)
private def box17503_0_gram850_run16 : Option (Grid 11) := box17503_0_gram850_run16Rows.map Grid.ofRows
private theorem box17503_0_gram850_run16_eq : (box17503_0_gram850_run8.bind (run row17503Orientation.signs 6 0xa9323291a251a94132a021a0)) = box17503_0_gram850_run16 := by decide +kernel

private theorem box17503_0_gram850_run : box17503_0_gram849_left.bind (run row17503Orientation.signs 22 0xa9323291a251a94132a021a0a2903290a38090a8a098927691a49783905287a1a981a0815081954180315031) = box17503_0_gram850_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa9323291a251a94132a021a0a2903290a38090a8a098927691a49783905287a1a981a0815081954180315031 box17503_0_gram850_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa9323291a251a94132a021a0a2903290a38090a8a098927691a49783 box17503_0_gram850_run8_eq (box17503_0_gram850_run16_eq))

def box17503_0_gram850 : Tree 11 := .close 22 0xa9323291a251a94132a021a0a2903290a38090a8a098927691a49783905287a1a981a0815081954180315031
private theorem box17503_0_gram850_checked : box17503_0_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram849_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram850_run (by decide +kernel)

private def box17503_0_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram849_right.bind (run row17503Orientation.signs 8 0x8430431040988493905284a140a14381a0815081954180315031))).map Grid.toRows)
private def box17503_0_gram851_run0 : Option (Grid 11) := box17503_0_gram851_run0Rows.map Grid.ofRows
private theorem box17503_0_gram851_run0_eq : (box17503_0_gram849_right.bind (run row17503Orientation.signs 8 0x8430431040988493905284a140a14381a0815081954180315031)) = box17503_0_gram851_run0 := by decide +kernel

private def box17503_0_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram851_run0.bind (run row17503Orientation.signs 5 0x84304310409884939052))).map Grid.toRows)
private def box17503_0_gram851_run8 : Option (Grid 11) := box17503_0_gram851_run8Rows.map Grid.ofRows
private theorem box17503_0_gram851_run8_eq : (box17503_0_gram851_run0.bind (run row17503Orientation.signs 5 0x84304310409884939052)) = box17503_0_gram851_run8 := by decide +kernel

private theorem box17503_0_gram851_run : box17503_0_gram849_right.bind (run row17503Orientation.signs 13 0x8430431040988493905284a140a14381a0815081954180315031) = box17503_0_gram851_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8430431040988493905284a140a14381a0815081954180315031 box17503_0_gram851_run0_eq (box17503_0_gram851_run8_eq)

def box17503_0_gram851 : Tree 11 := .close 13 0x8430431040988493905284a140a14381a0815081954180315031
private theorem box17503_0_gram851_checked : box17503_0_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram849_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram851_run (by decide +kernel)

def box17503_0_gram849 : Tree 11 := .split 58 0x53a892a8a391a94182a091a8a2939183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a3917251a94193a891a89183a391a251a94193a891a851a4918354a1a391a94193a891a887a551a454a1a391a941918393a891a851a892a1a391a941 1 8 (182077942953354) box17503_0_gram850 box17503_0_gram851
private theorem box17503_0_gram849_checked : box17503_0_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram848_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram849_run box17503_0_gram849_left_eq box17503_0_gram849_right_eq box17503_0_gram850_checked box17503_0_gram851_checked

private def box17503_0_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram848_right.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298219772969276928591a4a983a391a2517251a941954197a893a891a851a887a582a5a9839183a391a381a941))).map Grid.toRows)
private def box17503_0_gram852_run0 : Option (Grid 11) := box17503_0_gram852_run0Rows.map Grid.ofRows
private theorem box17503_0_gram852_run0_eq : (box17503_0_gram848_right.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298219772969276928591a4a983a391a2517251a941954197a893a891a851a887a582a5a9839183a391a381a941)) = box17503_0_gram852_run0 := by decide +kernel

private def box17503_0_gram852_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram852_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298219772969276928591a4a983a391a2517251a941954197a893a891a8))).map Grid.toRows)
private def box17503_0_gram852_run8 : Option (Grid 11) := box17503_0_gram852_run8Rows.map Grid.ofRows
private theorem box17503_0_gram852_run8_eq : (box17503_0_gram852_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298219772969276928591a4a983a391a2517251a941954197a893a891a8)) = box17503_0_gram852_run8 := by decide +kernel

private def box17503_0_gram852_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram852_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298219772969276928591a4a983))).map Grid.toRows)
private def box17503_0_gram852_run16 : Option (Grid 11) := box17503_0_gram852_run16Rows.map Grid.ofRows
private theorem box17503_0_gram852_run16_eq : (box17503_0_gram852_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298219772969276928591a4a983)) = box17503_0_gram852_run16 := by decide +kernel

private def box17503_0_gram852_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram852_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_0_gram852_run24 : Option (Grid 11) := box17503_0_gram852_run24Rows.map Grid.ofRows
private theorem box17503_0_gram852_run24_eq : (box17503_0_gram852_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_0_gram852_run24 := by decide +kernel

private theorem box17503_0_gram852_run : box17503_0_gram848_right.bind (run row17503Orientation.signs 28 0x321032a921a993a892a8a298219772969276928591a4a983a391a2517251a941954197a893a891a851a887a582a5a9839183a391a381a941) = box17503_0_gram852_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a921a993a892a8a298219772969276928591a4a983a391a2517251a941954197a893a891a851a887a582a5a9839183a391a381a941 box17503_0_gram852_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a892a8a298219772969276928591a4a983a391a2517251a941954197a893a891a8 box17503_0_gram852_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a892a8a298219772969276928591a4a983 box17503_0_gram852_run16_eq (box17503_0_gram852_run24_eq)))

def box17503_0_gram852 : Tree 11 := .close 28 0x321032a921a993a892a8a298219772969276928591a4a983a391a2517251a941954197a893a891a851a887a582a5a9839183a391a381a941
private theorem box17503_0_gram852_checked : box17503_0_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram848_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram852_run (by decide +kernel)

def box17503_0_gram848 : Tree 11 := .split 30 0x93a891a8a391a94191a8a94191a89183a94193a891a8a941918375a193a875a451a474a154a17451a251a94151a851a49184918384a154a1a081a371 8 10 (448122456577) box17503_0_gram849 box17503_0_gram852
private theorem box17503_0_gram848_checked : box17503_0_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram847_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram848_run box17503_0_gram848_left_eq box17503_0_gram848_right_eq box17503_0_gram849_checked box17503_0_gram852_checked

private def box17503_0_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram847_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a94193a891a851a454a1a94151a4918354a193a891a4a94191a451a4918354a1a94193a851a891a4918384a1a081a371a941))).map Grid.toRows)
private def box17503_0_gram853_run0 : Option (Grid 11) := box17503_0_gram853_run0Rows.map Grid.ofRows
private theorem box17503_0_gram853_run0_eq : (box17503_0_gram847_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a94193a891a851a454a1a94151a4918354a193a891a4a94191a451a4918354a1a94193a851a891a4918384a1a081a371a941)) = box17503_0_gram853_run0 := by decide +kernel

private def box17503_0_gram853_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram853_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a94193a891a851a454a1a94151a4918354a193a891a4a94191a451a4918354a1a941))).map Grid.toRows)
private def box17503_0_gram853_run8 : Option (Grid 11) := box17503_0_gram853_run8Rows.map Grid.ofRows
private theorem box17503_0_gram853_run8_eq : (box17503_0_gram853_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a94193a891a851a454a1a94151a4918354a193a891a4a94191a451a4918354a1a941)) = box17503_0_gram853_run8 := by decide +kernel

private def box17503_0_gram853_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram853_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a94193a891a851a454a1a94151a4918354a1))).map Grid.toRows)
private def box17503_0_gram853_run16 : Option (Grid 11) := box17503_0_gram853_run16Rows.map Grid.ofRows
private theorem box17503_0_gram853_run16_eq : (box17503_0_gram853_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a94193a891a851a454a1a94151a4918354a1)) = box17503_0_gram853_run16 := by decide +kernel

private def box17503_0_gram853_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram853_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a941))).map Grid.toRows)
private def box17503_0_gram853_run24 : Option (Grid 11) := box17503_0_gram853_run24Rows.map Grid.ofRows
private theorem box17503_0_gram853_run24_eq : (box17503_0_gram853_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a941)) = box17503_0_gram853_run24 := by decide +kernel

private def box17503_0_gram853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram853_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251))).map Grid.toRows)
private def box17503_0_gram853_run32 : Option (Grid 11) := box17503_0_gram853_run32Rows.map Grid.ofRows
private theorem box17503_0_gram853_run32_eq : (box17503_0_gram853_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251)) = box17503_0_gram853_run32 := by decide +kernel

private def box17503_0_gram853_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram853_run32.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_0_gram853_run40 : Option (Grid 11) := box17503_0_gram853_run40Rows.map Grid.ofRows
private theorem box17503_0_gram853_run40_eq : (box17503_0_gram853_run32.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a941)) = box17503_0_gram853_run40 := by decide +kernel

private def box17503_0_gram853_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram853_run40.bind (run row17503Orientation.signs 4 0x93a891a89183a941))).map Grid.toRows)
private def box17503_0_gram853_run48 : Option (Grid 11) := box17503_0_gram853_run48Rows.map Grid.ofRows
private theorem box17503_0_gram853_run48_eq : (box17503_0_gram853_run40.bind (run row17503Orientation.signs 4 0x93a891a89183a941)) = box17503_0_gram853_run48 := by decide +kernel

private theorem box17503_0_gram853_run : box17503_0_gram847_right.bind (run row17503Orientation.signs 52 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a94193a891a851a454a1a94151a4918354a193a891a4a94191a451a4918354a1a94193a851a891a4918384a1a081a371a941) = box17503_0_gram853_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a94193a891a851a454a1a94151a4918354a193a891a4a94191a451a4918354a1a94193a851a891a4918384a1a081a371a941 box17503_0_gram853_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a94193a891a851a454a1a94151a4918354a193a891a4a94191a451a4918354a1a941 box17503_0_gram853_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a94193a891a851a454a1a94151a4918354a1 box17503_0_gram853_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a941 box17503_0_gram853_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251 box17503_0_gram853_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x93a891a89183a94193a891a89183a94193a891a89183a941 box17503_0_gram853_run40_eq (box17503_0_gram853_run48_eq))))))

private def box17503_0_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram853_run48 0 0 8 10 (448122456577) false).map Grid.toRows)
private def box17503_0_gram853_left : Option (Grid 11) := box17503_0_gram853_leftRows.map Grid.ofRows
private theorem box17503_0_gram853_left_eq : splitChild? row17503Orientation.signs box17503_0_gram853_run48 0 0 8 10 (448122456577) false = box17503_0_gram853_left := by decide +kernel

private def box17503_0_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram853_run48 0 0 8 10 (448122456577) true).map Grid.toRows)
private def box17503_0_gram853_right : Option (Grid 11) := box17503_0_gram853_rightRows.map Grid.ofRows
private theorem box17503_0_gram853_right_eq : splitChild? row17503Orientation.signs box17503_0_gram853_run48 0 0 8 10 (448122456577) true = box17503_0_gram853_right := by decide +kernel

private def box17503_0_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram853_left.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a49183905254a15081a251a9419541503193a892a891a882a5928551a4918354a1a251a941954193a853a891a851a882a59183a941))).map Grid.toRows)
private def box17503_0_gram854_run0 : Option (Grid 11) := box17503_0_gram854_run0Rows.map Grid.ofRows
private theorem box17503_0_gram854_run0_eq : (box17503_0_gram853_left.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a49183905254a15081a251a9419541503193a892a891a882a5928551a4918354a1a251a941954193a853a891a851a882a59183a941)) = box17503_0_gram854_run0 := by decide +kernel

private def box17503_0_gram854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram854_run0.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a49183905254a15081a251a9419541503193a892a891a882a5928551a4918354a1a251a941))).map Grid.toRows)
private def box17503_0_gram854_run8 : Option (Grid 11) := box17503_0_gram854_run8Rows.map Grid.ofRows
private theorem box17503_0_gram854_run8_eq : (box17503_0_gram854_run0.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a49183905254a15081a251a9419541503193a892a891a882a5928551a4918354a1a251a941)) = box17503_0_gram854_run8 := by decide +kernel

private def box17503_0_gram854_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram854_run8.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a49183905254a15081a251a9419541503193a892a8))).map Grid.toRows)
private def box17503_0_gram854_run16 : Option (Grid 11) := box17503_0_gram854_run16Rows.map Grid.ofRows
private theorem box17503_0_gram854_run16_eq : (box17503_0_gram854_run8.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a49183905254a15081a251a9419541503193a892a8)) = box17503_0_gram854_run16 := by decide +kernel

private def box17503_0_gram854_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram854_run16.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a491839052))).map Grid.toRows)
private def box17503_0_gram854_run24 : Option (Grid 11) := box17503_0_gram854_run24Rows.map Grid.ofRows
private theorem box17503_0_gram854_run24_eq : (box17503_0_gram854_run16.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a491839052)) = box17503_0_gram854_run24 := by decide +kernel

private def box17503_0_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram854_run24.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a94195415031))).map Grid.toRows)
private def box17503_0_gram854_run32 : Option (Grid 11) := box17503_0_gram854_run32Rows.map Grid.ofRows
private theorem box17503_0_gram854_run32_eq : (box17503_0_gram854_run24.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a94195415031)) = box17503_0_gram854_run32 := by decide +kernel

private def box17503_0_gram854_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram854_run32.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a4))).map Grid.toRows)
private def box17503_0_gram854_run40 : Option (Grid 11) := box17503_0_gram854_run40Rows.map Grid.ofRows
private theorem box17503_0_gram854_run40_eq : (box17503_0_gram854_run32.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a4)) = box17503_0_gram854_run40 := by decide +kernel

private def box17503_0_gram854_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram854_run40.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a9419541))).map Grid.toRows)
private def box17503_0_gram854_run48 : Option (Grid 11) := box17503_0_gram854_run48Rows.map Grid.ofRows
private theorem box17503_0_gram854_run48_eq : (box17503_0_gram854_run40.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a9419541)) = box17503_0_gram854_run48 := by decide +kernel

private def box17503_0_gram854_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram854_run48.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098))).map Grid.toRows)
private def box17503_0_gram854_run56 : Option (Grid 11) := box17503_0_gram854_run56Rows.map Grid.ofRows
private theorem box17503_0_gram854_run56_eq : (box17503_0_gram854_run48.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098)) = box17503_0_gram854_run56 := by decide +kernel

private def box17503_0_gram854_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram854_run56.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a0415031))).map Grid.toRows)
private def box17503_0_gram854_run64 : Option (Grid 11) := box17503_0_gram854_run64Rows.map Grid.ofRows
private theorem box17503_0_gram854_run64_eq : (box17503_0_gram854_run56.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a0415031)) = box17503_0_gram854_run64 := by decide +kernel

private def box17503_0_gram854_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram854_run64.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285))).map Grid.toRows)
private def box17503_0_gram854_run72 : Option (Grid 11) := box17503_0_gram854_run72Rows.map Grid.ofRows
private theorem box17503_0_gram854_run72_eq : (box17503_0_gram854_run64.bind (run row17503Orientation.signs 8 0x4098809484934093905250a19541a0419130431093a891a890a840989285)) = box17503_0_gram854_run72 := by decide +kernel

private def box17503_0_gram854_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram854_run72.bind (run row17503Orientation.signs 7 0x4098809484934093905250a19541))).map Grid.toRows)
private def box17503_0_gram854_run80 : Option (Grid 11) := box17503_0_gram854_run80Rows.map Grid.ofRows
private theorem box17503_0_gram854_run80_eq : (box17503_0_gram854_run72.bind (run row17503Orientation.signs 7 0x4098809484934093905250a19541)) = box17503_0_gram854_run80 := by decide +kernel

private theorem box17503_0_gram854_run : box17503_0_gram853_left.bind (run row17503Orientation.signs 87 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a49183905254a15081a251a9419541503193a892a891a882a5928551a4918354a1a251a941954193a853a891a851a882a59183a941) = box17503_0_gram854_run80 :=
  run_from_eq row17503Orientation.signs 8 79 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a49183905254a15081a251a9419541503193a892a891a882a5928551a4918354a1a251a941954193a853a891a851a882a59183a941 box17503_0_gram854_run0_eq (run_from_eq row17503Orientation.signs 8 71 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a49183905254a15081a251a9419541503193a892a891a882a5928551a4918354a1a251a941 box17503_0_gram854_run8_eq (run_from_eq row17503Orientation.signs 8 63 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a49183905254a15081a251a9419541503193a892a8 box17503_0_gram854_run16_eq (run_from_eq row17503Orientation.signs 8 55 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a491839052 box17503_0_gram854_run24_eq (run_from_eq row17503Orientation.signs 8 47 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a94195415031 box17503_0_gram854_run32_eq (run_from_eq row17503Orientation.signs 8 39 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a4 box17503_0_gram854_run40_eq (run_from_eq row17503Orientation.signs 8 31 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a9419541 box17503_0_gram854_run48_eq (run_from_eq row17503Orientation.signs 8 23 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098 box17503_0_gram854_run56_eq (run_from_eq row17503Orientation.signs 8 15 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a0415031 box17503_0_gram854_run64_eq (run_from_eq row17503Orientation.signs 8 7 0x4098809484934093905250a19541a0419130431093a891a890a840989285 box17503_0_gram854_run72_eq (box17503_0_gram854_run80_eq))))))))))

def box17503_0_gram854 : Tree 11 := .close 87 0x4098809484934093905250a19541a0419130431093a891a890a840989285905254a150a140a1a9419541a041503182a0a380913093a892a891a890a8a098409851a4a293905254a150a1a94195415031a38093a892a891a8a09882a551a49183905254a150a1a251a9419541503193a892a891a8a09882a551a49183905254a15081a251a9419541503193a892a891a882a5928551a4918354a1a251a941954193a853a891a851a882a59183a941
private theorem box17503_0_gram854_checked : box17503_0_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram853_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram854_run (by decide +kernel)

private def box17503_0_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram853_right.bind (run row17503Orientation.signs 8 0x84304310409884a5905254a192a195415031403153a891a851a8439884a1))).map Grid.toRows)
private def box17503_0_gram855_run0 : Option (Grid 11) := box17503_0_gram855_run0Rows.map Grid.ofRows
private theorem box17503_0_gram855_run0_eq : (box17503_0_gram853_right.bind (run row17503Orientation.signs 8 0x84304310409884a5905254a192a195415031403153a891a851a8439884a1)) = box17503_0_gram855_run0 := by decide +kernel

private def box17503_0_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram855_run0.bind (run row17503Orientation.signs 7 0x84304310409884a5905254a192a1))).map Grid.toRows)
private def box17503_0_gram855_run8 : Option (Grid 11) := box17503_0_gram855_run8Rows.map Grid.ofRows
private theorem box17503_0_gram855_run8_eq : (box17503_0_gram855_run0.bind (run row17503Orientation.signs 7 0x84304310409884a5905254a192a1)) = box17503_0_gram855_run8 := by decide +kernel

private theorem box17503_0_gram855_run : box17503_0_gram853_right.bind (run row17503Orientation.signs 15 0x84304310409884a5905254a192a195415031403153a891a851a8439884a1) = box17503_0_gram855_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x84304310409884a5905254a192a195415031403153a891a851a8439884a1 box17503_0_gram855_run0_eq (box17503_0_gram855_run8_eq)

def box17503_0_gram855 : Tree 11 := .close 15 0x84304310409884a5905254a192a195415031403153a891a851a8439884a1
private theorem box17503_0_gram855_checked : box17503_0_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram853_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram855_run (by decide +kernel)

def box17503_0_gram853 : Tree 11 := .split 52 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a851a4918354a15081a94193a891a851a454a1a94151a4918354a193a891a4a94191a451a4918354a1a94193a851a891a4918384a1a081a371a941 8 10 (448122456577) box17503_0_gram854 box17503_0_gram855
private theorem box17503_0_gram853_checked : box17503_0_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram847_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram853_run box17503_0_gram853_left_eq box17503_0_gram853_right_eq box17503_0_gram854_checked box17503_0_gram855_checked

def box17503_0_gram847 : Tree 11 := .split 7 0x9031938151a89183a08343818031 1 10 (155628454705762) box17503_0_gram848 box17503_0_gram853
private theorem box17503_0_gram847_checked : box17503_0_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram839_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram847_run box17503_0_gram847_left_eq box17503_0_gram847_right_eq box17503_0_gram848_checked box17503_0_gram853_checked

def box17503_0_gram839 : Tree 11 := .split 5 0x84a184a554a151a8a083 1 8 (169508286910362) box17503_0_gram840 box17503_0_gram847
theorem box17503_0_gram839_checked : box17503_0_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram815_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram839_run box17503_0_gram839_left_eq box17503_0_gram839_right_eq box17503_0_gram840_checked box17503_0_gram847_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
