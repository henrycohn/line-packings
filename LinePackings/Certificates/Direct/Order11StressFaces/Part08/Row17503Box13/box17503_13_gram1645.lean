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
private def box17503_13_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1631_right.bind (run row17503Orientation.signs 2 0xa9419031))).map Grid.toRows)
private def box17503_13_gram1645_run0 : Option (Grid 11) := box17503_13_gram1645_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1645_run0_eq : (box17503_13_gram1631_right.bind (run row17503Orientation.signs 2 0xa9419031)) = box17503_13_gram1645_run0 := by decide +kernel

private theorem box17503_13_gram1645_run : box17503_13_gram1631_right.bind (run row17503Orientation.signs 2 0xa9419031) = box17503_13_gram1645_run0 :=
  box17503_13_gram1645_run0_eq

private def box17503_13_gram1645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1645_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1645_left : Option (Grid 11) := box17503_13_gram1645_leftRows.map Grid.ofRows
private theorem box17503_13_gram1645_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1645_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1645_left := by decide +kernel

private def box17503_13_gram1645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1645_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1645_right : Option (Grid 11) := box17503_13_gram1645_rightRows.map Grid.ofRows
private theorem box17503_13_gram1645_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1645_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1645_right := by decide +kernel

private def box17503_13_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1645_left.bind (run row17503Orientation.signs 8 0x954354a1438153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_13_gram1646_run0 : Option (Grid 11) := box17503_13_gram1646_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1646_run0_eq : (box17503_13_gram1645_left.bind (run row17503Orientation.signs 8 0x954354a1438153a851a884a1a38193818031)) = box17503_13_gram1646_run0 := by decide +kernel

private def box17503_13_gram1646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1646_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_13_gram1646_run8 : Option (Grid 11) := box17503_13_gram1646_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1646_run8_eq : (box17503_13_gram1646_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_13_gram1646_run8 := by decide +kernel

private theorem box17503_13_gram1646_run : box17503_13_gram1645_left.bind (run row17503Orientation.signs 9 0x954354a1438153a851a884a1a38193818031) = box17503_13_gram1646_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a1438153a851a884a1a38193818031 box17503_13_gram1646_run0_eq (box17503_13_gram1646_run8_eq)

private def box17503_13_gram1646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1646_run8 0 0 8 10 (-57891074134034) false).map Grid.toRows)
private def box17503_13_gram1646_left : Option (Grid 11) := box17503_13_gram1646_leftRows.map Grid.ofRows
private theorem box17503_13_gram1646_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1646_run8 0 0 8 10 (-57891074134034) false = box17503_13_gram1646_left := by decide +kernel

private def box17503_13_gram1646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1646_run8 0 0 8 10 (-57891074134034) true).map Grid.toRows)
private def box17503_13_gram1646_right : Option (Grid 11) := box17503_13_gram1646_rightRows.map Grid.ofRows
private theorem box17503_13_gram1646_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1646_run8 0 0 8 10 (-57891074134034) true = box17503_13_gram1646_right := by decide +kernel

private def box17503_13_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1646_left.bind (run row17503Orientation.signs 8 0xa285928582a095a893a8a285a94382a0a28582a0a28582a0a28582a093a84381a251215051a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1647_run0 : Option (Grid 11) := box17503_13_gram1647_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1647_run0_eq : (box17503_13_gram1646_left.bind (run row17503Orientation.signs 8 0xa285928582a095a893a8a285a94382a0a28582a0a28582a0a28582a093a84381a251215051a850a8a94384a1a381a081)) = box17503_13_gram1647_run0 := by decide +kernel

private def box17503_13_gram1647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1647_run0.bind (run row17503Orientation.signs 8 0xa285928582a095a893a8a285a94382a0a28582a0a28582a0a28582a093a84381))).map Grid.toRows)
private def box17503_13_gram1647_run8 : Option (Grid 11) := box17503_13_gram1647_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1647_run8_eq : (box17503_13_gram1647_run0.bind (run row17503Orientation.signs 8 0xa285928582a095a893a8a285a94382a0a28582a0a28582a0a28582a093a84381)) = box17503_13_gram1647_run8 := by decide +kernel

private def box17503_13_gram1647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1647_run8.bind (run row17503Orientation.signs 8 0xa285928582a095a893a8a285a94382a0))).map Grid.toRows)
private def box17503_13_gram1647_run16 : Option (Grid 11) := box17503_13_gram1647_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1647_run16_eq : (box17503_13_gram1647_run8.bind (run row17503Orientation.signs 8 0xa285928582a095a893a8a285a94382a0)) = box17503_13_gram1647_run16 := by decide +kernel

private theorem box17503_13_gram1647_run : box17503_13_gram1646_left.bind (run row17503Orientation.signs 24 0xa285928582a095a893a8a285a94382a0a28582a0a28582a0a28582a093a84381a251215051a850a8a94384a1a381a081) = box17503_13_gram1647_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa285928582a095a893a8a285a94382a0a28582a0a28582a0a28582a093a84381a251215051a850a8a94384a1a381a081 box17503_13_gram1647_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa285928582a095a893a8a285a94382a0a28582a0a28582a0a28582a093a84381 box17503_13_gram1647_run8_eq (box17503_13_gram1647_run16_eq))

private def box17503_13_gram1647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1647_run16 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1647_left : Option (Grid 11) := box17503_13_gram1647_leftRows.map Grid.ofRows
private theorem box17503_13_gram1647_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1647_run16 0 0 1 10 (132157911031555) false = box17503_13_gram1647_left := by decide +kernel

private def box17503_13_gram1647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1647_run16 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1647_right : Option (Grid 11) := box17503_13_gram1647_rightRows.map Grid.ofRows
private theorem box17503_13_gram1647_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1647_run16 0 0 1 10 (132157911031555) true = box17503_13_gram1647_right := by decide +kernel

private def box17503_13_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1647_left.bind (run row17503Orientation.signs 8 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a8429840988295a2859285a9439043905254a192a14381a25182a021a095a893a851a850a89184a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1648_run0 : Option (Grid 11) := box17503_13_gram1648_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1648_run0_eq : (box17503_13_gram1647_left.bind (run row17503Orientation.signs 8 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a8429840988295a2859285a9439043905254a192a14381a25182a021a095a893a851a850a89184a94384a140a1a381a081a25121a0)) = box17503_13_gram1648_run0 := by decide +kernel

private def box17503_13_gram1648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1648_run0.bind (run row17503Orientation.signs 8 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a8429840988295a2859285a9439043905254a192a14381a25182a021a095a893a851a850a8))).map Grid.toRows)
private def box17503_13_gram1648_run8 : Option (Grid 11) := box17503_13_gram1648_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1648_run8_eq : (box17503_13_gram1648_run0.bind (run row17503Orientation.signs 8 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a8429840988295a2859285a9439043905254a192a14381a25182a021a095a893a851a850a8)) = box17503_13_gram1648_run8 := by decide +kernel

private def box17503_13_gram1648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1648_run8.bind (run row17503Orientation.signs 8 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a8429840988295a2859285a9439043905254a192a1))).map Grid.toRows)
private def box17503_13_gram1648_run16 : Option (Grid 11) := box17503_13_gram1648_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1648_run16_eq : (box17503_13_gram1648_run8.bind (run row17503Orientation.signs 8 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a8429840988295a2859285a9439043905254a192a1)) = box17503_13_gram1648_run16 := by decide +kernel

private def box17503_13_gram1648_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1648_run16.bind (run row17503Orientation.signs 8 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a842984098))).map Grid.toRows)
private def box17503_13_gram1648_run24 : Option (Grid 11) := box17503_13_gram1648_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1648_run24_eq : (box17503_13_gram1648_run16.bind (run row17503Orientation.signs 8 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a842984098)) = box17503_13_gram1648_run24 := by decide +kernel

private def box17503_13_gram1648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1648_run24.bind (run row17503Orientation.signs 8 0x20544293509292a190a150a140a14251a941a041))).map Grid.toRows)
private def box17503_13_gram1648_run32 : Option (Grid 11) := box17503_13_gram1648_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1648_run32_eq : (box17503_13_gram1648_run24.bind (run row17503Orientation.signs 8 0x20544293509292a190a150a140a14251a941a041)) = box17503_13_gram1648_run32 := by decide +kernel

private def box17503_13_gram1648_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1648_run32.bind (run row17503Orientation.signs 2 0x20544293))).map Grid.toRows)
private def box17503_13_gram1648_run40 : Option (Grid 11) := box17503_13_gram1648_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1648_run40_eq : (box17503_13_gram1648_run32.bind (run row17503Orientation.signs 2 0x20544293)) = box17503_13_gram1648_run40 := by decide +kernel

private theorem box17503_13_gram1648_run : box17503_13_gram1647_left.bind (run row17503Orientation.signs 42 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a8429840988295a2859285a9439043905254a192a14381a25182a021a095a893a851a850a89184a94384a140a1a381a081a25121a0) = box17503_13_gram1648_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a8429840988295a2859285a9439043905254a192a14381a25182a021a095a893a851a850a89184a94384a140a1a381a081a25121a0 box17503_13_gram1648_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a8429840988295a2859285a9439043905254a192a14381a25182a021a095a893a851a850a8 box17503_13_gram1648_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a8429840988295a2859285a9439043905254a192a1 box17503_13_gram1648_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a842984098 box17503_13_gram1648_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x20544293509292a190a150a140a14251a941a041 box17503_13_gram1648_run32_eq (box17503_13_gram1648_run40_eq)))))

def box17503_13_gram1648 : Tree 11 := .close 42 0x20544293509292a190a150a140a14251a941a04121a0a98091803240913095a8429840988295a2859285a9439043905254a192a14381a25182a021a095a893a851a850a89184a94384a140a1a381a081a25121a0
private theorem box17503_13_gram1648_checked : box17503_13_gram1648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1647_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1648_run (by decide +kernel)

private def box17503_13_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1647_right.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a893a840989285a94390435043905254a14381a251503182a021a095a893a853a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1649_run0 : Option (Grid 11) := box17503_13_gram1649_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1649_run0_eq : (box17503_13_gram1647_right.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a893a840989285a94390435043905254a14381a251503182a021a095a893a853a891a851a850a8a94384a140a1a381a081)) = box17503_13_gram1649_run0 := by decide +kernel

private def box17503_13_gram1649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1649_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a893a840989285a94390435043905254a14381a251503182a021a095a893a853a8))).map Grid.toRows)
private def box17503_13_gram1649_run8 : Option (Grid 11) := box17503_13_gram1649_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1649_run8_eq : (box17503_13_gram1649_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a893a840989285a94390435043905254a14381a251503182a021a095a893a853a8)) = box17503_13_gram1649_run8 := by decide +kernel

private def box17503_13_gram1649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1649_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a893a840989285a94390435043905254a1))).map Grid.toRows)
private def box17503_13_gram1649_run16 : Option (Grid 11) := box17503_13_gram1649_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1649_run16_eq : (box17503_13_gram1649_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a893a840989285a94390435043905254a1)) = box17503_13_gram1649_run16 := by decide +kernel

private def box17503_13_gram1649_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1649_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a8))).map Grid.toRows)
private def box17503_13_gram1649_run24 : Option (Grid 11) := box17503_13_gram1649_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1649_run24_eq : (box17503_13_gram1649_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a8)) = box17503_13_gram1649_run24 := by decide +kernel

private def box17503_13_gram1649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1649_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a932a993a84098829592859184a9439043))).map Grid.toRows)
private def box17503_13_gram1649_run32 : Option (Grid 11) := box17503_13_gram1649_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1649_run32_eq : (box17503_13_gram1649_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a932a993a84098829592859184a9439043)) = box17503_13_gram1649_run32 := by decide +kernel

private def box17503_13_gram1649_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1649_run32.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a9))).map Grid.toRows)
private def box17503_13_gram1649_run40 : Option (Grid 11) := box17503_13_gram1649_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1649_run40_eq : (box17503_13_gram1649_run32.bind (run row17503Orientation.signs 8 0xa932a9413290a2809140a310321082a9)) = box17503_13_gram1649_run40 := by decide +kernel

private theorem box17503_13_gram1649_run : box17503_13_gram1647_right.bind (run row17503Orientation.signs 48 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a893a840989285a94390435043905254a14381a251503182a021a095a893a853a891a851a850a8a94384a140a1a381a081) = box17503_13_gram1649_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a893a840989285a94390435043905254a14381a251503182a021a095a893a853a891a851a850a8a94384a140a1a381a081 box17503_13_gram1649_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a893a840989285a94390435043905254a14381a251503182a021a095a893a853a8 box17503_13_gram1649_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a893a840989285a94390435043905254a1 box17503_13_gram1649_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a8 box17503_13_gram1649_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa932a9413290a2809140a310321082a932a993a84098829592859184a9439043 box17503_13_gram1649_run32_eq (box17503_13_gram1649_run40_eq)))))

def box17503_13_gram1649 : Tree 11 := .close 48 0xa932a9413290a2809140a310321082a932a993a84098829592859184a943904390524381a251a04121a08490918095a893a840989285a94390435043905254a14381a251503182a021a095a893a853a891a851a850a8a94384a140a1a381a081
private theorem box17503_13_gram1649_checked : box17503_13_gram1649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1647_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1649_run (by decide +kernel)

def box17503_13_gram1647 : Tree 11 := .split 24 0xa285928582a095a893a8a285a94382a0a28582a0a28582a0a28582a093a84381a251215051a850a8a94384a1a381a081 1 10 (132157911031555) box17503_13_gram1648 box17503_13_gram1649
private theorem box17503_13_gram1647_checked : box17503_13_gram1647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1646_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1647_run box17503_13_gram1647_left_eq box17503_13_gram1647_right_eq box17503_13_gram1648_checked box17503_13_gram1649_checked

private def box17503_13_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1646_right.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a251215051a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1650_run0 : Option (Grid 11) := box17503_13_gram1650_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1650_run0_eq : (box17503_13_gram1646_right.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a251215051a850a8a94384a140a1a381a081)) = box17503_13_gram1650_run0 := by decide +kernel

private def box17503_13_gram1650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1650_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a251))).map Grid.toRows)
private def box17503_13_gram1650_run8 : Option (Grid 11) := box17503_13_gram1650_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1650_run8_eq : (box17503_13_gram1650_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a251)) = box17503_13_gram1650_run8 := by decide +kernel

private def box17503_13_gram1650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1650_run8.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285a943905282a095a893a8a2859285a943))).map Grid.toRows)
private def box17503_13_gram1650_run16 : Option (Grid 11) := box17503_13_gram1650_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1650_run16_eq : (box17503_13_gram1650_run8.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285a943905282a095a893a8a2859285a943)) = box17503_13_gram1650_run16 := by decide +kernel

private def box17503_13_gram1650_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1650_run16.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285))).map Grid.toRows)
private def box17503_13_gram1650_run24 : Option (Grid 11) := box17503_13_gram1650_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1650_run24_eq : (box17503_13_gram1650_run16.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285)) = box17503_13_gram1650_run24 := by decide +kernel

private def box17503_13_gram1650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1650_run24.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285))).map Grid.toRows)
private def box17503_13_gram1650_run32 : Option (Grid 11) := box17503_13_gram1650_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1650_run32_eq : (box17503_13_gram1650_run24.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285)) = box17503_13_gram1650_run32 := by decide +kernel

private def box17503_13_gram1650_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1650_run32.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a9439052))).map Grid.toRows)
private def box17503_13_gram1650_run40 : Option (Grid 11) := box17503_13_gram1650_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1650_run40_eq : (box17503_13_gram1650_run32.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a9439052)) = box17503_13_gram1650_run40 := by decide +kernel

private def box17503_13_gram1650_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1650_run40.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a041))).map Grid.toRows)
private def box17503_13_gram1650_run48 : Option (Grid 11) := box17503_13_gram1650_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1650_run48_eq : (box17503_13_gram1650_run40.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a041)) = box17503_13_gram1650_run48 := by decide +kernel

private def box17503_13_gram1650_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1650_run48.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a98091809130))).map Grid.toRows)
private def box17503_13_gram1650_run56 : Option (Grid 11) := box17503_13_gram1650_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1650_run56_eq : (box17503_13_gram1650_run48.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a94121a0a98091809130)) = box17503_13_gram1650_run56 := by decide +kernel

private def box17503_13_gram1650_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1650_run56.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_13_gram1650_run64 : Option (Grid 11) := box17503_13_gram1650_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1650_run64_eq : (box17503_13_gram1650_run56.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_13_gram1650_run64 := by decide +kernel

private theorem box17503_13_gram1650_run : box17503_13_gram1646_right.bind (run row17503Orientation.signs 66 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a251215051a850a8a94384a140a1a381a081) = box17503_13_gram1650_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a251215051a850a8a94384a140a1a381a081 box17503_13_gram1650_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a251 box17503_13_gram1650_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285a943905282a095a893a8a2859285a943 box17503_13_gram1650_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285 box17503_13_gram1650_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285 box17503_13_gram1650_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a9439052 box17503_13_gram1650_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a041 box17503_13_gram1650_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x40988094905292a1a251a94121a0a98091809130 box17503_13_gram1650_run56_eq (box17503_13_gram1650_run64_eq))))))))

def box17503_13_gram1650 : Tree 11 := .close 66 0x40988094905292a1a251a94121a0a9809180913050a84098a28591849084905240a1a04182a0849095a850a840989285a943905240a14381a041849095a893a840989285a9439052438182a0849095a8a2859285a943905282a095a893a8a2859285a94382a095a893a8a285a94382a093a8a251215051a850a8a94384a140a1a381a081
private theorem box17503_13_gram1650_checked : box17503_13_gram1650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1646_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1650_run (by decide +kernel)

def box17503_13_gram1646 : Tree 11 := .split 9 0x954354a1438153a851a884a1a38193818031 8 10 (-57891074134034) box17503_13_gram1647 box17503_13_gram1650
private theorem box17503_13_gram1646_checked : box17503_13_gram1646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1645_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1646_run box17503_13_gram1646_left_eq box17503_13_gram1646_right_eq box17503_13_gram1647_checked box17503_13_gram1650_checked

private def box17503_13_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1645_right.bind (run row17503Orientation.signs 8 0x954354a193a853a851a850a1a3814381a08184318031))).map Grid.toRows)
private def box17503_13_gram1651_run0 : Option (Grid 11) := box17503_13_gram1651_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1651_run0_eq : (box17503_13_gram1645_right.bind (run row17503Orientation.signs 8 0x954354a193a853a851a850a1a3814381a08184318031)) = box17503_13_gram1651_run0 := by decide +kernel

private def box17503_13_gram1651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1651_run0.bind (run row17503Orientation.signs 3 0x954354a193a8))).map Grid.toRows)
private def box17503_13_gram1651_run8 : Option (Grid 11) := box17503_13_gram1651_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1651_run8_eq : (box17503_13_gram1651_run0.bind (run row17503Orientation.signs 3 0x954354a193a8)) = box17503_13_gram1651_run8 := by decide +kernel

private theorem box17503_13_gram1651_run : box17503_13_gram1645_right.bind (run row17503Orientation.signs 11 0x954354a193a853a851a850a1a3814381a08184318031) = box17503_13_gram1651_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954354a193a853a851a850a1a3814381a08184318031 box17503_13_gram1651_run0_eq (box17503_13_gram1651_run8_eq)

private def box17503_13_gram1651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1651_run8 0 0 8 10 (-57891074134034) false).map Grid.toRows)
private def box17503_13_gram1651_left : Option (Grid 11) := box17503_13_gram1651_leftRows.map Grid.ofRows
private theorem box17503_13_gram1651_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1651_run8 0 0 8 10 (-57891074134034) false = box17503_13_gram1651_left := by decide +kernel

private def box17503_13_gram1651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1651_run8 0 0 8 10 (-57891074134034) true).map Grid.toRows)
private def box17503_13_gram1651_right : Option (Grid 11) := box17503_13_gram1651_rightRows.map Grid.ofRows
private theorem box17503_13_gram1651_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1651_run8 0 0 8 10 (-57891074134034) true = box17503_13_gram1651_right := by decide +kernel

private def box17503_13_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1651_left.bind (run row17503Orientation.signs 2 0x91a851a8))).map Grid.toRows)
private def box17503_13_gram1652_run0 : Option (Grid 11) := box17503_13_gram1652_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1652_run0_eq : (box17503_13_gram1651_left.bind (run row17503Orientation.signs 2 0x91a851a8)) = box17503_13_gram1652_run0 := by decide +kernel

private theorem box17503_13_gram1652_run : box17503_13_gram1651_left.bind (run row17503Orientation.signs 2 0x91a851a8) = box17503_13_gram1652_run0 :=
  box17503_13_gram1652_run0_eq

private def box17503_13_gram1652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1652_run0 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1652_left : Option (Grid 11) := box17503_13_gram1652_leftRows.map Grid.ofRows
private theorem box17503_13_gram1652_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1652_run0 0 0 1 10 (132157911031555) false = box17503_13_gram1652_left := by decide +kernel

private def box17503_13_gram1652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1652_run0 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1652_right : Option (Grid 11) := box17503_13_gram1652_rightRows.map Grid.ofRows
private theorem box17503_13_gram1652_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1652_run0 0 0 1 10 (132157911031555) true = box17503_13_gram1652_right := by decide +kernel

private def box17503_13_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1652_left.bind (run row17503Orientation.signs 8 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a095a893a882959285a943904395a893a882a5a9434381a251503121a093a853a851a850a884a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_13_gram1653_run0 : Option (Grid 11) := box17503_13_gram1653_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1653_run0_eq : (box17503_13_gram1652_left.bind (run row17503Orientation.signs 8 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a095a893a882959285a943904395a893a882a5a9434381a251503121a093a853a851a850a884a140a1a381a081a251a941)) = box17503_13_gram1653_run0 := by decide +kernel

private def box17503_13_gram1653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1653_run0.bind (run row17503Orientation.signs 8 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a095a893a882959285a943904395a893a882a5a9434381a251503121a093a853a8))).map Grid.toRows)
private def box17503_13_gram1653_run8 : Option (Grid 11) := box17503_13_gram1653_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1653_run8_eq : (box17503_13_gram1653_run0.bind (run row17503Orientation.signs 8 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a095a893a882959285a943904395a893a882a5a9434381a251503121a093a853a8)) = box17503_13_gram1653_run8 := by decide +kernel

private def box17503_13_gram1653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1653_run8.bind (run row17503Orientation.signs 8 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a095a893a882959285a943904395a893a8))).map Grid.toRows)
private def box17503_13_gram1653_run16 : Option (Grid 11) := box17503_13_gram1653_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1653_run16_eq : (box17503_13_gram1653_run8.bind (run row17503Orientation.signs 8 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a095a893a882959285a943904395a893a8)) = box17503_13_gram1653_run16 := by decide +kernel

private def box17503_13_gram1653_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1653_run16.bind (run row17503Orientation.signs 8 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a0))).map Grid.toRows)
private def box17503_13_gram1653_run24 : Option (Grid 11) := box17503_13_gram1653_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1653_run24_eq : (box17503_13_gram1653_run16.bind (run row17503Orientation.signs 8 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a0)) = box17503_13_gram1653_run24 := by decide +kernel

private def box17503_13_gram1653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1653_run24.bind (run row17503Orientation.signs 8 0x50989052a25121a0509892859052a25121a082a59285a25121a0))).map Grid.toRows)
private def box17503_13_gram1653_run32 : Option (Grid 11) := box17503_13_gram1653_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1653_run32_eq : (box17503_13_gram1653_run24.bind (run row17503Orientation.signs 8 0x50989052a25121a0509892859052a25121a082a59285a25121a0)) = box17503_13_gram1653_run32 := by decide +kernel

private def box17503_13_gram1653_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1653_run32.bind (run row17503Orientation.signs 5 0x50989052a25121a05098))).map Grid.toRows)
private def box17503_13_gram1653_run40 : Option (Grid 11) := box17503_13_gram1653_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1653_run40_eq : (box17503_13_gram1653_run32.bind (run row17503Orientation.signs 5 0x50989052a25121a05098)) = box17503_13_gram1653_run40 := by decide +kernel

private theorem box17503_13_gram1653_run : box17503_13_gram1652_left.bind (run row17503Orientation.signs 45 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a095a893a882959285a943904395a893a882a5a9434381a251503121a093a853a851a850a884a140a1a381a081a251a941) = box17503_13_gram1653_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a095a893a882959285a943904395a893a882a5a9434381a251503121a093a853a851a850a884a140a1a381a081a251a941 box17503_13_gram1653_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a095a893a882959285a943904395a893a882a5a9434381a251503121a093a853a8 box17503_13_gram1653_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a095a893a882959285a943904395a893a8 box17503_13_gram1653_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a0 box17503_13_gram1653_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x50989052a25121a0509892859052a25121a082a59285a25121a0 box17503_13_gram1653_run32_eq (box17503_13_gram1653_run40_eq)))))

private def box17503_13_gram1653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1653_run40 0 0 1 8 (194224764434094) false).map Grid.toRows)
private def box17503_13_gram1653_left : Option (Grid 11) := box17503_13_gram1653_leftRows.map Grid.ofRows
private theorem box17503_13_gram1653_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1653_run40 0 0 1 8 (194224764434094) false = box17503_13_gram1653_left := by decide +kernel

private def box17503_13_gram1653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1653_run40 0 0 1 8 (194224764434094) true).map Grid.toRows)
private def box17503_13_gram1653_right : Option (Grid 11) := box17503_13_gram1653_rightRows.map Grid.ofRows
private theorem box17503_13_gram1653_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1653_run40 0 0 1 8 (194224764434094) true = box17503_13_gram1653_right := by decide +kernel

private def box17503_13_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1653_left.bind (run row17503Orientation.signs 8 0x953292a1a251a941a2903290918092302130321032a993a853a891a851a890a8a943905292a1a3814381a081a251a941803121a09180))).map Grid.toRows)
private def box17503_13_gram1654_run0 : Option (Grid 11) := box17503_13_gram1654_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1654_run0_eq : (box17503_13_gram1653_left.bind (run row17503Orientation.signs 8 0x953292a1a251a941a2903290918092302130321032a993a853a891a851a890a8a943905292a1a3814381a081a251a941803121a09180)) = box17503_13_gram1654_run0 := by decide +kernel

private def box17503_13_gram1654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1654_run0.bind (run row17503Orientation.signs 8 0x953292a1a251a941a2903290918092302130321032a993a853a891a851a890a8a943905292a1))).map Grid.toRows)
private def box17503_13_gram1654_run8 : Option (Grid 11) := box17503_13_gram1654_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1654_run8_eq : (box17503_13_gram1654_run0.bind (run row17503Orientation.signs 8 0x953292a1a251a941a2903290918092302130321032a993a853a891a851a890a8a943905292a1)) = box17503_13_gram1654_run8 := by decide +kernel

private def box17503_13_gram1654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1654_run8.bind (run row17503Orientation.signs 8 0x953292a1a251a941a2903290918092302130321032a9))).map Grid.toRows)
private def box17503_13_gram1654_run16 : Option (Grid 11) := box17503_13_gram1654_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1654_run16_eq : (box17503_13_gram1654_run8.bind (run row17503Orientation.signs 8 0x953292a1a251a941a2903290918092302130321032a9)) = box17503_13_gram1654_run16 := by decide +kernel

private def box17503_13_gram1654_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1654_run16.bind (run row17503Orientation.signs 3 0x953292a1a251))).map Grid.toRows)
private def box17503_13_gram1654_run24 : Option (Grid 11) := box17503_13_gram1654_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1654_run24_eq : (box17503_13_gram1654_run16.bind (run row17503Orientation.signs 3 0x953292a1a251)) = box17503_13_gram1654_run24 := by decide +kernel

private theorem box17503_13_gram1654_run : box17503_13_gram1653_left.bind (run row17503Orientation.signs 27 0x953292a1a251a941a2903290918092302130321032a993a853a891a851a890a8a943905292a1a3814381a081a251a941803121a09180) = box17503_13_gram1654_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x953292a1a251a941a2903290918092302130321032a993a853a891a851a890a8a943905292a1a3814381a081a251a941803121a09180 box17503_13_gram1654_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x953292a1a251a941a2903290918092302130321032a993a853a891a851a890a8a943905292a1 box17503_13_gram1654_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x953292a1a251a941a2903290918092302130321032a9 box17503_13_gram1654_run16_eq (box17503_13_gram1654_run24_eq)))

def box17503_13_gram1654 : Tree 11 := .close 27 0x953292a1a251a941a2903290918092302130321032a993a853a891a851a890a8a943905292a1a3814381a081a251a941803121a09180
private theorem box17503_13_gram1654_checked : box17503_13_gram1654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1653_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1654_run (by decide +kernel)

private def box17503_13_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1653_right.bind (run row17503Orientation.signs 8 0x9043905292a15021a2802130321082a932a993a892a891a851a850a8a94340a1a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram1655_run0 : Option (Grid 11) := box17503_13_gram1655_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1655_run0_eq : (box17503_13_gram1653_right.bind (run row17503Orientation.signs 8 0x9043905292a15021a2802130321082a932a993a892a891a851a850a8a94340a1a3814381a0818031)) = box17503_13_gram1655_run0 := by decide +kernel

private def box17503_13_gram1655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1655_run0.bind (run row17503Orientation.signs 8 0x9043905292a15021a2802130321082a932a993a892a891a8))).map Grid.toRows)
private def box17503_13_gram1655_run8 : Option (Grid 11) := box17503_13_gram1655_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1655_run8_eq : (box17503_13_gram1655_run0.bind (run row17503Orientation.signs 8 0x9043905292a15021a2802130321082a932a993a892a891a8)) = box17503_13_gram1655_run8 := by decide +kernel

private def box17503_13_gram1655_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1655_run8.bind (run row17503Orientation.signs 4 0x9043905292a15021))).map Grid.toRows)
private def box17503_13_gram1655_run16 : Option (Grid 11) := box17503_13_gram1655_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1655_run16_eq : (box17503_13_gram1655_run8.bind (run row17503Orientation.signs 4 0x9043905292a15021)) = box17503_13_gram1655_run16 := by decide +kernel

private theorem box17503_13_gram1655_run : box17503_13_gram1653_right.bind (run row17503Orientation.signs 20 0x9043905292a15021a2802130321082a932a993a892a891a851a850a8a94340a1a3814381a0818031) = box17503_13_gram1655_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9043905292a15021a2802130321082a932a993a892a891a851a850a8a94340a1a3814381a0818031 box17503_13_gram1655_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9043905292a15021a2802130321082a932a993a892a891a8 box17503_13_gram1655_run8_eq (box17503_13_gram1655_run16_eq))

def box17503_13_gram1655 : Tree 11 := .close 20 0x9043905292a15021a2802130321082a932a993a892a891a851a850a8a94340a1a3814381a0818031
private theorem box17503_13_gram1655_checked : box17503_13_gram1655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1653_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1655_run (by decide +kernel)

def box17503_13_gram1653 : Tree 11 := .split 45 0x50989052a25121a0509892859052a25121a082a59285a25121a082a5a285a25121a08295a285a25121a095a893a882959285a943904395a893a882a5a9434381a251503121a093a853a851a850a884a140a1a381a081a251a941 1 8 (194224764434094) box17503_13_gram1654 box17503_13_gram1655
private theorem box17503_13_gram1653_checked : box17503_13_gram1653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1652_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1653_run box17503_13_gram1653_left_eq box17503_13_gram1653_right_eq box17503_13_gram1654_checked box17503_13_gram1655_checked

private def box17503_13_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1652_right.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a94392434351a251425121a095a893a8a94354a192a14351a251215093a853a891a851a850a891a451a454a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1656_run0 : Option (Grid 11) := box17503_13_gram1656_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1656_run0_eq : (box17503_13_gram1652_right.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a94392434351a251425121a095a893a8a94354a192a14351a251215093a853a891a851a850a891a451a454a1a381a081a941)) = box17503_13_gram1656_run0 := by decide +kernel

private def box17503_13_gram1656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1656_run0.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a94392434351a251425121a095a893a8a94354a192a14351a251215093a853a891a8))).map Grid.toRows)
private def box17503_13_gram1656_run8 : Option (Grid 11) := box17503_13_gram1656_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1656_run8_eq : (box17503_13_gram1656_run0.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a94392434351a251425121a095a893a8a94354a192a14351a251215093a853a891a8)) = box17503_13_gram1656_run8 := by decide +kernel

private def box17503_13_gram1656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1656_run8.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a94392434351a251425121a095a893a8a943))).map Grid.toRows)
private def box17503_13_gram1656_run16 : Option (Grid 11) := box17503_13_gram1656_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1656_run16_eq : (box17503_13_gram1656_run8.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a94392434351a251425121a095a893a8a943)) = box17503_13_gram1656_run16 := by decide +kernel

private def box17503_13_gram1656_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1656_run16.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a943))).map Grid.toRows)
private def box17503_13_gram1656_run24 : Option (Grid 11) := box17503_13_gram1656_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1656_run24_eq : (box17503_13_gram1656_run16.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a943)) = box17503_13_gram1656_run24 := by decide +kernel

private def box17503_13_gram1656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1656_run24.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321032a8429682a58295a285a25121303210))).map Grid.toRows)
private def box17503_13_gram1656_run32 : Option (Grid 11) := box17503_13_gram1656_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1656_run32_eq : (box17503_13_gram1656_run24.bind (run row17503Orientation.signs 8 0x312032542154429392a1a2512130321032a8429682a58295a285a25121303210)) = box17503_13_gram1656_run32 := by decide +kernel

private def box17503_13_gram1656_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1656_run32.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25121303210))).map Grid.toRows)
private def box17503_13_gram1656_run40 : Option (Grid 11) := box17503_13_gram1656_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1656_run40_eq : (box17503_13_gram1656_run32.bind (run row17503Orientation.signs 8 0x312032542154429392a1a25121303210)) = box17503_13_gram1656_run40 := by decide +kernel

private theorem box17503_13_gram1656_run : box17503_13_gram1652_right.bind (run row17503Orientation.signs 48 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a94392434351a251425121a095a893a8a94354a192a14351a251215093a853a891a851a850a891a451a454a1a381a081a941) = box17503_13_gram1656_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a94392434351a251425121a095a893a8a94354a192a14351a251215093a853a891a851a850a891a451a454a1a381a081a941 box17503_13_gram1656_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a94392434351a251425121a095a893a8a94354a192a14351a251215093a853a891a8 box17503_13_gram1656_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a94392434351a251425121a095a893a8a943 box17503_13_gram1656_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a943 box17503_13_gram1656_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x312032542154429392a1a2512130321032a8429682a58295a285a25121303210 box17503_13_gram1656_run32_eq (box17503_13_gram1656_run40_eq)))))

def box17503_13_gram1656 : Tree 11 := .close 48 0x312032542154429392a1a2512130321032a8429682a58295a285a2512130321064a995a893a892a832a882a58295a94392434351a251425121a095a893a8a94354a192a14351a251215093a853a891a851a850a891a451a454a1a381a081a941
private theorem box17503_13_gram1656_checked : box17503_13_gram1656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1652_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1656_run (by decide +kernel)

def box17503_13_gram1652 : Tree 11 := .split 2 0x91a851a8 1 10 (132157911031555) box17503_13_gram1653 box17503_13_gram1656
private theorem box17503_13_gram1652_checked : box17503_13_gram1652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1651_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1652_run box17503_13_gram1652_left_eq box17503_13_gram1652_right_eq box17503_13_gram1653_checked box17503_13_gram1656_checked

private def box17503_13_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1651_right.bind (run row17503Orientation.signs 8 0x215093a8a9434381503153a891a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram1657_run0 : Option (Grid 11) := box17503_13_gram1657_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1657_run0_eq : (box17503_13_gram1651_right.bind (run row17503Orientation.signs 8 0x215093a8a9434381503153a891a851a850a884a1a381a081)) = box17503_13_gram1657_run0 := by decide +kernel

private def box17503_13_gram1657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1657_run0.bind (run row17503Orientation.signs 4 0x215093a8a9434381))).map Grid.toRows)
private def box17503_13_gram1657_run8 : Option (Grid 11) := box17503_13_gram1657_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1657_run8_eq : (box17503_13_gram1657_run0.bind (run row17503Orientation.signs 4 0x215093a8a9434381)) = box17503_13_gram1657_run8 := by decide +kernel

private theorem box17503_13_gram1657_run : box17503_13_gram1651_right.bind (run row17503Orientation.signs 12 0x215093a8a9434381503153a891a851a850a884a1a381a081) = box17503_13_gram1657_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x215093a8a9434381503153a891a851a850a884a1a381a081 box17503_13_gram1657_run0_eq (box17503_13_gram1657_run8_eq)

private def box17503_13_gram1657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1657_run8 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1657_left : Option (Grid 11) := box17503_13_gram1657_leftRows.map Grid.ofRows
private theorem box17503_13_gram1657_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1657_run8 0 0 1 10 (132157911031555) false = box17503_13_gram1657_left := by decide +kernel

private def box17503_13_gram1657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1657_run8 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1657_right : Option (Grid 11) := box17503_13_gram1657_rightRows.map Grid.ofRows
private theorem box17503_13_gram1657_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1657_run8 0 0 1 10 (132157911031555) true = box17503_13_gram1657_right := by decide +kernel

private def box17503_13_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1657_left.bind (run row17503Orientation.signs 8 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a0849091809130409882959043905292a1a25121a095a893a8a94354a14381a251503121a093a853a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram1658_run0 : Option (Grid 11) := box17503_13_gram1658_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1658_run0_eq : (box17503_13_gram1657_left.bind (run row17503Orientation.signs 8 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a0849091809130409882959043905292a1a25121a095a893a8a94354a14381a251503121a093a853a851a850a8a94384a140a1a381a081a251)) = box17503_13_gram1658_run0 := by decide +kernel

private def box17503_13_gram1658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1658_run0.bind (run row17503Orientation.signs 8 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a0849091809130409882959043905292a1a25121a095a893a8a94354a14381a251503121a093a853a8))).map Grid.toRows)
private def box17503_13_gram1658_run8 : Option (Grid 11) := box17503_13_gram1658_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1658_run8_eq : (box17503_13_gram1658_run0.bind (run row17503Orientation.signs 8 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a0849091809130409882959043905292a1a25121a095a893a8a94354a14381a251503121a093a853a8)) = box17503_13_gram1658_run8 := by decide +kernel

private def box17503_13_gram1658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1658_run8.bind (run row17503Orientation.signs 8 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a0849091809130409882959043905292a1a25121a095a893a8))).map Grid.toRows)
private def box17503_13_gram1658_run16 : Option (Grid 11) := box17503_13_gram1658_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1658_run16_eq : (box17503_13_gram1658_run8.bind (run row17503Orientation.signs 8 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a0849091809130409882959043905292a1a25121a095a893a8)) = box17503_13_gram1658_run16 := by decide +kernel

private def box17503_13_gram1658_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1658_run16.bind (run row17503Orientation.signs 8 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a08490918091304098))).map Grid.toRows)
private def box17503_13_gram1658_run24 : Option (Grid 11) := box17503_13_gram1658_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1658_run24_eq : (box17503_13_gram1658_run16.bind (run row17503Orientation.signs 8 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a08490918091304098)) = box17503_13_gram1658_run24 := by decide +kernel

private def box17503_13_gram1658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1658_run24.bind (run row17503Orientation.signs 8 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1))).map Grid.toRows)
private def box17503_13_gram1658_run32 : Option (Grid 11) := box17503_13_gram1658_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1658_run32_eq : (box17503_13_gram1658_run24.bind (run row17503Orientation.signs 8 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1)) = box17503_13_gram1658_run32 := by decide +kernel

private def box17503_13_gram1658_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1658_run32.bind (run row17503Orientation.signs 8 0x4210409821544293905292a14381a2514251a941502121a084909180))).map Grid.toRows)
private def box17503_13_gram1658_run40 : Option (Grid 11) := box17503_13_gram1658_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1658_run40_eq : (box17503_13_gram1658_run32.bind (run row17503Orientation.signs 8 0x4210409821544293905292a14381a2514251a941502121a084909180)) = box17503_13_gram1658_run40 := by decide +kernel

private def box17503_13_gram1658_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1658_run40.bind (run row17503Orientation.signs 6 0x4210409821544293905292a1))).map Grid.toRows)
private def box17503_13_gram1658_run48 : Option (Grid 11) := box17503_13_gram1658_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1658_run48_eq : (box17503_13_gram1658_run40.bind (run row17503Orientation.signs 6 0x4210409821544293905292a1)) = box17503_13_gram1658_run48 := by decide +kernel

private theorem box17503_13_gram1658_run : box17503_13_gram1657_left.bind (run row17503Orientation.signs 54 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a0849091809130409882959043905292a1a25121a095a893a8a94354a14381a251503121a093a853a851a850a8a94384a140a1a381a081a251) = box17503_13_gram1658_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a0849091809130409882959043905292a1a25121a095a893a8a94354a14381a251503121a093a853a851a850a8a94384a140a1a381a081a251 box17503_13_gram1658_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a0849091809130409882959043905292a1a25121a095a893a8a94354a14381a251503121a093a853a8 box17503_13_gram1658_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a0849091809130409882959043905292a1a25121a095a893a8 box17503_13_gram1658_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a08490918091304098 box17503_13_gram1658_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1 box17503_13_gram1658_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x4210409821544293905292a14381a2514251a941502121a084909180 box17503_13_gram1658_run40_eq (box17503_13_gram1658_run48_eq))))))

def box17503_13_gram1658 : Tree 11 := .close 54 0x4210409821544293905292a14381a2514251a941502121a084909180321095a893a850a8a2859184905292a1a251a941a04121a0849091809130409882959043905292a1a25121a095a893a8a94354a14381a251503121a093a853a851a850a8a94384a140a1a381a081a251
private theorem box17503_13_gram1658_checked : box17503_13_gram1658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1657_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1658_run (by decide +kernel)

private def box17503_13_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1657_right.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a58295a9439043905292a1a251215095a893a8a94354a14381503193a853a851a850a891a451a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1659_run0 : Option (Grid 11) := box17503_13_gram1659_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1659_run0_eq : (box17503_13_gram1657_right.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a58295a9439043905292a1a251215095a893a8a94354a14381503193a853a851a850a891a451a4a94384a140a1a381a081)) = box17503_13_gram1659_run0 := by decide +kernel

private def box17503_13_gram1659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1659_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a58295a9439043905292a1a251215095a893a8a94354a14381503193a853a851a8))).map Grid.toRows)
private def box17503_13_gram1659_run8 : Option (Grid 11) := box17503_13_gram1659_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1659_run8_eq : (box17503_13_gram1659_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a58295a9439043905292a1a251215095a893a8a94354a14381503193a853a851a8)) = box17503_13_gram1659_run8 := by decide +kernel

private def box17503_13_gram1659_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1659_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a58295a9439043905292a1a251215095a8))).map Grid.toRows)
private def box17503_13_gram1659_run16 : Option (Grid 11) := box17503_13_gram1659_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1659_run16_eq : (box17503_13_gram1659_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a58295a9439043905292a1a251215095a8)) = box17503_13_gram1659_run16 := by decide +kernel

private def box17503_13_gram1659_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1659_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a5))).map Grid.toRows)
private def box17503_13_gram1659_run24 : Option (Grid 11) := box17503_13_gram1659_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1659_run24_eq : (box17503_13_gram1659_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a5)) = box17503_13_gram1659_run24 := by decide +kernel

private def box17503_13_gram1659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1659_run24.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295))).map Grid.toRows)
private def box17503_13_gram1659_run32 : Option (Grid 11) := box17503_13_gram1659_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1659_run32_eq : (box17503_13_gram1659_run24.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295)) = box17503_13_gram1659_run32 := by decide +kernel

private def box17503_13_gram1659_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1659_run32.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941))).map Grid.toRows)
private def box17503_13_gram1659_run40 : Option (Grid 11) := box17503_13_gram1659_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1659_run40_eq : (box17503_13_gram1659_run32.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941)) = box17503_13_gram1659_run40 := by decide +kernel

private def box17503_13_gram1659_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1659_run40.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a280))).map Grid.toRows)
private def box17503_13_gram1659_run48 : Option (Grid 11) := box17503_13_gram1659_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1659_run48_eq : (box17503_13_gram1659_run40.bind (run row17503Orientation.signs 8 0x321032542154429392a14381a25121a08490a280)) = box17503_13_gram1659_run48 := by decide +kernel

private def box17503_13_gram1659_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1659_run48.bind (run row17503Orientation.signs 2 0x32103254))).map Grid.toRows)
private def box17503_13_gram1659_run56 : Option (Grid 11) := box17503_13_gram1659_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1659_run56_eq : (box17503_13_gram1659_run48.bind (run row17503Orientation.signs 2 0x32103254)) = box17503_13_gram1659_run56 := by decide +kernel

private theorem box17503_13_gram1659_run : box17503_13_gram1657_right.bind (run row17503Orientation.signs 58 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a58295a9439043905292a1a251215095a893a8a94354a14381503193a853a851a850a891a451a4a94384a140a1a381a081) = box17503_13_gram1659_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a58295a9439043905292a1a251215095a893a8a94354a14381503193a853a851a850a891a451a4a94384a140a1a381a081 box17503_13_gram1659_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a58295a9439043905292a1a251215095a893a8a94354a14381503193a853a851a8 box17503_13_gram1659_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a58295a9439043905292a1a251215095a8 box17503_13_gram1659_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a5 box17503_13_gram1659_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295 box17503_13_gram1659_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941 box17503_13_gram1659_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x321032542154429392a14381a25121a08490a280 box17503_13_gram1659_run48_eq (box17503_13_gram1659_run56_eq)))))))

def box17503_13_gram1659 : Tree 11 := .close 58 0x321032542154429392a14381a25121a08490a2809180321093a8905292a1a2514251a941a04121a0918091305098409882a58295a2859052a25121a095a892a8509882a58295a9439043905292a1a251215095a893a8a94354a14381503193a853a851a850a891a451a4a94384a140a1a381a081
private theorem box17503_13_gram1659_checked : box17503_13_gram1659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1657_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1659_run (by decide +kernel)

def box17503_13_gram1657 : Tree 11 := .split 12 0x215093a8a9434381503153a891a851a850a884a1a381a081 1 10 (132157911031555) box17503_13_gram1658 box17503_13_gram1659
private theorem box17503_13_gram1657_checked : box17503_13_gram1657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1651_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1657_run box17503_13_gram1657_left_eq box17503_13_gram1657_right_eq box17503_13_gram1658_checked box17503_13_gram1659_checked

def box17503_13_gram1651 : Tree 11 := .split 11 0x954354a193a853a851a850a1a3814381a08184318031 8 10 (-57891074134034) box17503_13_gram1652 box17503_13_gram1657
private theorem box17503_13_gram1651_checked : box17503_13_gram1651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1645_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1651_run box17503_13_gram1651_left_eq box17503_13_gram1651_right_eq box17503_13_gram1652_checked box17503_13_gram1657_checked

def box17503_13_gram1645 : Tree 11 := .split 2 0xa9419031 1 8 (188213684013902) box17503_13_gram1646 box17503_13_gram1651
theorem box17503_13_gram1645_checked : box17503_13_gram1645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1631_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1645_run box17503_13_gram1645_left_eq box17503_13_gram1645_right_eq box17503_13_gram1646_checked box17503_13_gram1651_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
