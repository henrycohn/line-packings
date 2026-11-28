module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.Bounds

/-! # Gram checks for row 13231 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram54_left.bind (run row13231Orientation.signs 3 0x54b77584ba74))).map Grid.toRows)
private def box13231_14_gram55_run0 : Option (Grid 12) := box13231_14_gram55_run0Rows.map Grid.ofRows
private theorem box13231_14_gram55_run0_eq : (box13231_14_gram54_left.bind (run row13231Orientation.signs 3 0x54b77584ba74)) = box13231_14_gram55_run0 := by decide +kernel

private theorem box13231_14_gram55_run : box13231_14_gram54_left.bind (run row13231Orientation.signs 3 0x54b77584ba74) = box13231_14_gram55_run0 :=
  box13231_14_gram55_run0_eq

private def box13231_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram55_run0 0 0 3 4 (92612717514093) false).map Grid.toRows)
private def box13231_14_gram55_left : Option (Grid 12) := box13231_14_gram55_leftRows.map Grid.ofRows
private theorem box13231_14_gram55_left_eq : splitChild? row13231Orientation.signs box13231_14_gram55_run0 0 0 3 4 (92612717514093) false = box13231_14_gram55_left := by decide +kernel

private def box13231_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram55_run0 0 0 3 4 (92612717514093) true).map Grid.toRows)
private def box13231_14_gram55_right : Option (Grid 12) := box13231_14_gram55_rightRows.map Grid.ofRows
private theorem box13231_14_gram55_right_eq : splitChild? row13231Orientation.signs box13231_14_gram55_run0 0 0 3 4 (92612717514093) true = box13231_14_gram55_right := by decide +kernel

private def box13231_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram55_left.bind (run row13231Orientation.signs 7 0x7083804342108473a04190414031))).map Grid.toRows)
private def box13231_14_gram56_run0 : Option (Grid 12) := box13231_14_gram56_run0Rows.map Grid.ofRows
private theorem box13231_14_gram56_run0_eq : (box13231_14_gram55_left.bind (run row13231Orientation.signs 7 0x7083804342108473a04190414031)) = box13231_14_gram56_run0 := by decide +kernel

private theorem box13231_14_gram56_run : box13231_14_gram55_left.bind (run row13231Orientation.signs 7 0x7083804342108473a04190414031) = box13231_14_gram56_run0 :=
  box13231_14_gram56_run0_eq

private def box13231_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram56_run0 0 0 4 7 (-104056390865289) false).map Grid.toRows)
private def box13231_14_gram56_left : Option (Grid 12) := box13231_14_gram56_leftRows.map Grid.ofRows
private theorem box13231_14_gram56_left_eq : splitChild? row13231Orientation.signs box13231_14_gram56_run0 0 0 4 7 (-104056390865289) false = box13231_14_gram56_left := by decide +kernel

private def box13231_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram56_run0 0 0 4 7 (-104056390865289) true).map Grid.toRows)
private def box13231_14_gram56_right : Option (Grid 12) := box13231_14_gram56_rightRows.map Grid.ofRows
private theorem box13231_14_gram56_right_eq : splitChild? row13231Orientation.signs box13231_14_gram56_run0 0 0 4 7 (-104056390865289) true = box13231_14_gram56_right := by decide +kernel

private def box13231_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram56_left.bind (run row13231Orientation.signs 32 0xa9b7b9a4a9b7b9a4a9b7b9a4a9b7b9a432404210a9b7b9a42130a9b7b9a43240a9b7b9a4a9b7b9a4a9b7a8b7b9a432a0b840b140a230a9b7a0b4b9a4b6a476a46194b0747083b0438043a9b7a5b7b0a76497a084ba74b974a974a3749374917484737043))).map Grid.toRows)
private def box13231_14_gram57_run0 : Option (Grid 12) := box13231_14_gram57_run0Rows.map Grid.ofRows
private theorem box13231_14_gram57_run0_eq : (box13231_14_gram56_left.bind (run row13231Orientation.signs 32 0xa9b7b9a4a9b7b9a4a9b7b9a4a9b7b9a432404210a9b7b9a42130a9b7b9a43240a9b7b9a4a9b7b9a4a9b7a8b7b9a432a0b840b140a230a9b7a0b4b9a4b6a476a46194b0747083b0438043a9b7a5b7b0a76497a084ba74b974a974a3749374917484737043)) = box13231_14_gram57_run0 := by decide +kernel

private def box13231_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram57_run0.bind (run row13231Orientation.signs 18 0xa9b7b9a4a9b7b9a4a9b7b9a4a9b7b9a432404210a9b7b9a42130a9b7b9a43240a9b7b9a4))).map Grid.toRows)
private def box13231_14_gram57_run32 : Option (Grid 12) := box13231_14_gram57_run32Rows.map Grid.ofRows
private theorem box13231_14_gram57_run32_eq : (box13231_14_gram57_run0.bind (run row13231Orientation.signs 18 0xa9b7b9a4a9b7b9a4a9b7b9a4a9b7b9a432404210a9b7b9a42130a9b7b9a43240a9b7b9a4)) = box13231_14_gram57_run32 := by decide +kernel

private theorem box13231_14_gram57_run : box13231_14_gram56_left.bind (run row13231Orientation.signs 50 0xa9b7b9a4a9b7b9a4a9b7b9a4a9b7b9a432404210a9b7b9a42130a9b7b9a43240a9b7b9a4a9b7b9a4a9b7a8b7b9a432a0b840b140a230a9b7a0b4b9a4b6a476a46194b0747083b0438043a9b7a5b7b0a76497a084ba74b974a974a3749374917484737043) = box13231_14_gram57_run32 :=
  run_from_eq row13231Orientation.signs 32 18 0xa9b7b9a4a9b7b9a4a9b7b9a4a9b7b9a432404210a9b7b9a42130a9b7b9a43240a9b7b9a4a9b7b9a4a9b7a8b7b9a432a0b840b140a230a9b7a0b4b9a4b6a476a46194b0747083b0438043a9b7a5b7b0a76497a084ba74b974a974a3749374917484737043 box13231_14_gram57_run0_eq (box13231_14_gram57_run32_eq)

private def box13231_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram57_run32 0 0 3 4 (81973658304862) false).map Grid.toRows)
private def box13231_14_gram57_left : Option (Grid 12) := box13231_14_gram57_leftRows.map Grid.ofRows
private theorem box13231_14_gram57_left_eq : splitChild? row13231Orientation.signs box13231_14_gram57_run32 0 0 3 4 (81973658304862) false = box13231_14_gram57_left := by decide +kernel

private def box13231_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram57_run32 0 0 3 4 (81973658304862) true).map Grid.toRows)
private def box13231_14_gram57_right : Option (Grid 12) := box13231_14_gram57_rightRows.map Grid.ofRows
private theorem box13231_14_gram57_right_eq : splitChild? row13231Orientation.signs box13231_14_gram57_run32 0 0 3 4 (81973658304862) true = box13231_14_gram57_right := by decide +kernel

private def box13231_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram57_left.bind (run row13231Orientation.signs 32 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a49384607465b371838143605276a163a084906170934060b9a9b790b6b9a465b3b2536152605263a032402130a9b7b9a465b3605263a042503240a9b7b9a465b351435043605263a0425065b354b35043605263a0b3a763a7a374607465b354b3504376a163a0421051a8a9b7a8b763a7b387a3b4a1b4b9a46074a5b354b342b3b143514376a1b8402130b387b285a1b47183b14381439043804382a072a0b8403240a2307230a0b49384b374a374b174b074718384738143b043804370434031))).map Grid.toRows)
private def box13231_14_gram58_run0 : Option (Grid 12) := box13231_14_gram58_run0Rows.map Grid.ofRows
private theorem box13231_14_gram58_run0_eq : (box13231_14_gram57_left.bind (run row13231Orientation.signs 32 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a49384607465b371838143605276a163a084906170934060b9a9b790b6b9a465b3b2536152605263a032402130a9b7b9a465b3605263a042503240a9b7b9a465b351435043605263a0425065b354b35043605263a0b3a763a7a374607465b354b3504376a163a0421051a8a9b7a8b763a7b387a3b4a1b4b9a46074a5b354b342b3b143514376a1b8402130b387b285a1b47183b14381439043804382a072a0b8403240a2307230a0b49384b374a374b174b074718384738143b043804370434031)) = box13231_14_gram58_run0 := by decide +kernel

private def box13231_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram58_run0.bind (run row13231Orientation.signs 32 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a49384607465b371838143605276a163a084906170934060b9a9b790b6b9a465b3b2536152605263a032402130a9b7b9a465b3605263a042503240a9b7b9a465b351435043605263a0425065b354b35043605263a0b3a763a7a374607465b354b3504376a163a0421051a8a9b7a8b763a7b387a3b4a1b4b9a46074a5b354b342b3))).map Grid.toRows)
private def box13231_14_gram58_run32 : Option (Grid 12) := box13231_14_gram58_run32Rows.map Grid.ofRows
private theorem box13231_14_gram58_run32_eq : (box13231_14_gram58_run0.bind (run row13231Orientation.signs 32 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a49384607465b371838143605276a163a084906170934060b9a9b790b6b9a465b3b2536152605263a032402130a9b7b9a465b3605263a042503240a9b7b9a465b351435043605263a0425065b354b35043605263a0b3a763a7a374607465b354b3504376a163a0421051a8a9b7a8b763a7b387a3b4a1b4b9a46074a5b354b342b3)) = box13231_14_gram58_run32 := by decide +kernel

private def box13231_14_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram58_run32.bind (run row13231Orientation.signs 32 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a49384607465b371838143605276a163a084906170934060b9a9b790b6b9a465b3b2536152605263a032402130a9b7b9a465b3605263a042503240a9b7b9a465b3))).map Grid.toRows)
private def box13231_14_gram58_run64 : Option (Grid 12) := box13231_14_gram58_run64Rows.map Grid.ofRows
private theorem box13231_14_gram58_run64_eq : (box13231_14_gram58_run32.bind (run row13231Orientation.signs 32 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a49384607465b371838143605276a163a084906170934060b9a9b790b6b9a465b3b2536152605263a032402130a9b7b9a465b3605263a042503240a9b7b9a465b3)) = box13231_14_gram58_run64 := by decide +kernel

private def box13231_14_gram58_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram58_run64.bind (run row13231Orientation.signs 32 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a4))).map Grid.toRows)
private def box13231_14_gram58_run96 : Option (Grid 12) := box13231_14_gram58_run96Rows.map Grid.ofRows
private theorem box13231_14_gram58_run96_eq : (box13231_14_gram58_run64.bind (run row13231Orientation.signs 32 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a4)) = box13231_14_gram58_run96 := by decide +kernel

private def box13231_14_gram58_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram58_run96.bind (run row13231Orientation.signs 32 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b390436052))).map Grid.toRows)
private def box13231_14_gram58_run128 : Option (Grid 12) := box13231_14_gram58_run128Rows.map Grid.ofRows
private theorem box13231_14_gram58_run128_eq : (box13231_14_gram58_run96.bind (run row13231Orientation.signs 32 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b390436052)) = box13231_14_gram58_run128 := by decide +kernel

private def box13231_14_gram58_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram58_run128.bind (run row13231Orientation.signs 11 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094))).map Grid.toRows)
private def box13231_14_gram58_run160 : Option (Grid 12) := box13231_14_gram58_run160Rows.map Grid.ofRows
private theorem box13231_14_gram58_run160_eq : (box13231_14_gram58_run128.bind (run row13231Orientation.signs 11 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094)) = box13231_14_gram58_run160 := by decide +kernel

private theorem box13231_14_gram58_run : box13231_14_gram57_left.bind (run row13231Orientation.signs 171 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a49384607465b371838143605276a163a084906170934060b9a9b790b6b9a465b3b2536152605263a032402130a9b7b9a465b3605263a042503240a9b7b9a465b351435043605263a0425065b354b35043605263a0b3a763a7a374607465b354b3504376a163a0421051a8a9b7a8b763a7b387a3b4a1b4b9a46074a5b354b342b3b143514376a1b8402130b387b285a1b47183b14381439043804382a072a0b8403240a2307230a0b49384b374a374b174b074718384738143b043804370434031) = box13231_14_gram58_run160 :=
  run_from_eq row13231Orientation.signs 32 139 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a49384607465b371838143605276a163a084906170934060b9a9b790b6b9a465b3b2536152605263a032402130a9b7b9a465b3605263a042503240a9b7b9a465b351435043605263a0425065b354b35043605263a0b3a763a7a374607465b354b3504376a163a0421051a8a9b7a8b763a7b387a3b4a1b4b9a46074a5b354b342b3b143514376a1b8402130b387b285a1b47183b14381439043804382a072a0b8403240a2307230a0b49384b374a374b174b074718384738143b043804370434031 box13231_14_gram58_run0_eq (run_from_eq row13231Orientation.signs 32 107 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a49384607465b371838143605276a163a084906170934060b9a9b790b6b9a465b3b2536152605263a032402130a9b7b9a465b3605263a042503240a9b7b9a465b351435043605263a0425065b354b35043605263a0b3a763a7a374607465b354b3504376a163a0421051a8a9b7a8b763a7b387a3b4a1b4b9a46074a5b354b342b3 box13231_14_gram58_run32_eq (run_from_eq row13231Orientation.signs 32 75 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a49384607465b371838143605276a163a084906170934060b9a9b790b6b9a465b3b2536152605263a032402130a9b7b9a465b3605263a042503240a9b7b9a465b3 box13231_14_gram58_run64_eq (run_from_eq row13231Orientation.signs 32 43 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a4 box13231_14_gram58_run96_eq (run_from_eq row13231Orientation.signs 32 11 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b390436052 box13231_14_gram58_run128_eq (box13231_14_gram58_run160_eq)))))

private def box13231_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram58_run160 0 0 4 7 (-109433392908616) false).map Grid.toRows)
private def box13231_14_gram58_left : Option (Grid 12) := box13231_14_gram58_leftRows.map Grid.ofRows
private theorem box13231_14_gram58_left_eq : splitChild? row13231Orientation.signs box13231_14_gram58_run160 0 0 4 7 (-109433392908616) false = box13231_14_gram58_left := by decide +kernel

private def box13231_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram58_run160 0 0 4 7 (-109433392908616) true).map Grid.toRows)
private def box13231_14_gram58_right : Option (Grid 12) := box13231_14_gram58_rightRows.map Grid.ofRows
private theorem box13231_14_gram58_right_eq : splitChild? row13231Orientation.signs box13231_14_gram58_run160 0 0 4 7 (-109433392908616) true = box13231_14_gram58_right := by decide +kernel

private def box13231_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram58_left.bind (run row13231Orientation.signs 1 0xb620))).map Grid.toRows)
private def box13231_14_gram59_run0 : Option (Grid 12) := box13231_14_gram59_run0Rows.map Grid.ofRows
private theorem box13231_14_gram59_run0_eq : (box13231_14_gram58_left.bind (run row13231Orientation.signs 1 0xb620)) = box13231_14_gram59_run0 := by decide +kernel

private theorem box13231_14_gram59_run : box13231_14_gram58_left.bind (run row13231Orientation.signs 1 0xb620) = box13231_14_gram59_run0 :=
  box13231_14_gram59_run0_eq

def box13231_14_gram59 : Tree 12 := .close 1 0xb620
private theorem box13231_14_gram59_checked : box13231_14_gram59.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram59_run (by decide +kernel)

private def box13231_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram58_right.bind (run row13231Orientation.signs 1 0xb620))).map Grid.toRows)
private def box13231_14_gram60_run0 : Option (Grid 12) := box13231_14_gram60_run0Rows.map Grid.ofRows
private theorem box13231_14_gram60_run0_eq : (box13231_14_gram58_right.bind (run row13231Orientation.signs 1 0xb620)) = box13231_14_gram60_run0 := by decide +kernel

private theorem box13231_14_gram60_run : box13231_14_gram58_right.bind (run row13231Orientation.signs 1 0xb620) = box13231_14_gram60_run0 :=
  box13231_14_gram60_run0_eq

def box13231_14_gram60 : Tree 12 := .close 1 0xb620
private theorem box13231_14_gram60_checked : box13231_14_gram60.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram60_run (by decide +kernel)

def box13231_14_gram58 : Tree 12 := .split 171 0x60b9b0a790b6b09670969076b285b9a4b8a4b6a46094a084b6539043605276a18490a9806480617063408240652063986098a9b7a8b786b76197b38790b642969276b9a4b8a4b6a493845384508465b354b39043605286a176a192b063a08490a98064706170a9b7a8b76197b38790b6b9a4b6a4938465b3718381439043605276a163a0849064706170b840a9b7619790b692a6b9a49384607465b371838143605276a163a084906170934060b9a9b790b6b9a465b3b2536152605263a032402130a9b7b9a465b3605263a042503240a9b7b9a465b351435043605263a0425065b354b35043605263a0b3a763a7a374607465b354b3504376a163a0421051a8a9b7a8b763a7b387a3b4a1b4b9a46074a5b354b342b3b143514376a1b8402130b387b285a1b47183b14381439043804382a072a0b8403240a2307230a0b49384b374a374b174b074718384738143b043804370434031 4 7 (-109433392908616) box13231_14_gram59 box13231_14_gram60
private theorem box13231_14_gram58_checked : box13231_14_gram58.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram58_run box13231_14_gram58_left_eq box13231_14_gram58_right_eq box13231_14_gram59_checked box13231_14_gram60_checked

private def box13231_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram57_right.bind (run row13231Orientation.signs 32 0x504242b0429092a642a6a296b285508454b3a2b3b25390b292b08490b9408240324053a8a9b74296b9a4a384a5b3b253b04390b2423192b032b0213053a8a9b7a8b7b38792a6b285b9a4a384a5b382a0b8403240a2304210a9b7a8b7b387a0b4b9a4a584a384b874a374b074907442b370838473b04390438043704340312130))).map Grid.toRows)
private def box13231_14_gram61_run0 : Option (Grid 12) := box13231_14_gram61_run0Rows.map Grid.ofRows
private theorem box13231_14_gram61_run0_eq : (box13231_14_gram57_right.bind (run row13231Orientation.signs 32 0x504242b0429092a642a6a296b285508454b3a2b3b25390b292b08490b9408240324053a8a9b74296b9a4a384a5b3b253b04390b2423192b032b0213053a8a9b7a8b7b38792a6b285b9a4a384a5b382a0b8403240a2304210a9b7a8b7b387a0b4b9a4a584a384b874a374b074907442b370838473b04390438043704340312130)) = box13231_14_gram61_run0 := by decide +kernel

private def box13231_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram61_run0.bind (run row13231Orientation.signs 32 0x504242b0429092a642a6a296b285508454b3a2b3b25390b292b08490b9408240324053a8a9b74296b9a4a384a5b3b253b04390b2423192b032b0213053a8a9b7))).map Grid.toRows)
private def box13231_14_gram61_run32 : Option (Grid 12) := box13231_14_gram61_run32Rows.map Grid.ofRows
private theorem box13231_14_gram61_run32_eq : (box13231_14_gram61_run0.bind (run row13231Orientation.signs 32 0x504242b0429092a642a6a296b285508454b3a2b3b25390b292b08490b9408240324053a8a9b74296b9a4a384a5b3b253b04390b2423192b032b0213053a8a9b7)) = box13231_14_gram61_run32 := by decide +kernel

private theorem box13231_14_gram61_run : box13231_14_gram57_right.bind (run row13231Orientation.signs 64 0x504242b0429092a642a6a296b285508454b3a2b3b25390b292b08490b9408240324053a8a9b74296b9a4a384a5b3b253b04390b2423192b032b0213053a8a9b7a8b7b38792a6b285b9a4a384a5b382a0b8403240a2304210a9b7a8b7b387a0b4b9a4a584a384b874a374b074907442b370838473b04390438043704340312130) = box13231_14_gram61_run32 :=
  run_from_eq row13231Orientation.signs 32 32 0x504242b0429092a642a6a296b285508454b3a2b3b25390b292b08490b9408240324053a8a9b74296b9a4a384a5b3b253b04390b2423192b032b0213053a8a9b7a8b7b38792a6b285b9a4a384a5b382a0b8403240a2304210a9b7a8b7b387a0b4b9a4a584a384b874a374b074907442b370838473b04390438043704340312130 box13231_14_gram61_run0_eq (box13231_14_gram61_run32_eq)

def box13231_14_gram61 : Tree 12 := .close 64 0x504242b0429092a642a6a296b285508454b3a2b3b25390b292b08490b9408240324053a8a9b74296b9a4a384a5b3b253b04390b2423192b032b0213053a8a9b7a8b7b38792a6b285b9a4a384a5b382a0b8403240a2304210a9b7a8b7b387a0b4b9a4a584a384b874a374b074907442b370838473b04390438043704340312130
private theorem box13231_14_gram61_checked : box13231_14_gram61.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram61_run (by decide +kernel)

def box13231_14_gram57 : Tree 12 := .split 50 0xa9b7b9a4a9b7b9a4a9b7b9a4a9b7b9a432404210a9b7b9a42130a9b7b9a43240a9b7b9a4a9b7b9a4a9b7a8b7b9a432a0b840b140a230a9b7a0b4b9a4b6a476a46194b0747083b0438043a9b7a5b7b0a76497a084ba74b974a974a3749374917484737043 3 4 (81973658304862) box13231_14_gram58 box13231_14_gram61
private theorem box13231_14_gram57_checked : box13231_14_gram57.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram57_run box13231_14_gram57_left_eq box13231_14_gram57_right_eq box13231_14_gram58_checked box13231_14_gram61_checked

private def box13231_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram56_right.bind (run row13231Orientation.signs 10 0xb9a4a974a9b7a5b7b1a7b0a7ba74b974a0747043))).map Grid.toRows)
private def box13231_14_gram62_run0 : Option (Grid 12) := box13231_14_gram62_run0Rows.map Grid.ofRows
private theorem box13231_14_gram62_run0_eq : (box13231_14_gram56_right.bind (run row13231Orientation.signs 10 0xb9a4a974a9b7a5b7b1a7b0a7ba74b974a0747043)) = box13231_14_gram62_run0 := by decide +kernel

private theorem box13231_14_gram62_run : box13231_14_gram56_right.bind (run row13231Orientation.signs 10 0xb9a4a974a9b7a5b7b1a7b0a7ba74b974a0747043) = box13231_14_gram62_run0 :=
  box13231_14_gram62_run0_eq

private def box13231_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram62_run0 0 0 3 4 (81973658304862) false).map Grid.toRows)
private def box13231_14_gram62_left : Option (Grid 12) := box13231_14_gram62_leftRows.map Grid.ofRows
private theorem box13231_14_gram62_left_eq : splitChild? row13231Orientation.signs box13231_14_gram62_run0 0 0 3 4 (81973658304862) false = box13231_14_gram62_left := by decide +kernel

private def box13231_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram62_run0 0 0 3 4 (81973658304862) true).map Grid.toRows)
private def box13231_14_gram62_right : Option (Grid 12) := box13231_14_gram62_rightRows.map Grid.ofRows
private theorem box13231_14_gram62_right_eq : splitChild? row13231Orientation.signs box13231_14_gram62_run0 0 0 3 4 (81973658304862) true = box13231_14_gram62_right := by decide +kernel

private def box13231_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram62_left.bind (run row13231Orientation.signs 32 0xa352a5323240a2964296a2b3b25392b032b04250b25350439052b250324095a4a5b395b354b342b34253504332404210b3a792a69084a37454b342b38043a2302130a3b4a0b49384b374a374b07490748473b043704340313240))).map Grid.toRows)
private def box13231_14_gram63_run0 : Option (Grid 12) := box13231_14_gram63_run0Rows.map Grid.ofRows
private theorem box13231_14_gram63_run0_eq : (box13231_14_gram62_left.bind (run row13231Orientation.signs 32 0xa352a5323240a2964296a2b3b25392b032b04250b25350439052b250324095a4a5b395b354b342b34253504332404210b3a792a69084a37454b342b38043a2302130a3b4a0b49384b374a374b07490748473b043704340313240)) = box13231_14_gram63_run0 := by decide +kernel

private def box13231_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram63_run0.bind (run row13231Orientation.signs 13 0xa352a5323240a2964296a2b3b25392b032b04250b25350439052))).map Grid.toRows)
private def box13231_14_gram63_run32 : Option (Grid 12) := box13231_14_gram63_run32Rows.map Grid.ofRows
private theorem box13231_14_gram63_run32_eq : (box13231_14_gram63_run0.bind (run row13231Orientation.signs 13 0xa352a5323240a2964296a2b3b25392b032b04250b25350439052)) = box13231_14_gram63_run32 := by decide +kernel

private theorem box13231_14_gram63_run : box13231_14_gram62_left.bind (run row13231Orientation.signs 45 0xa352a5323240a2964296a2b3b25392b032b04250b25350439052b250324095a4a5b395b354b342b34253504332404210b3a792a69084a37454b342b38043a2302130a3b4a0b49384b374a374b07490748473b043704340313240) = box13231_14_gram63_run32 :=
  run_from_eq row13231Orientation.signs 32 13 0xa352a5323240a2964296a2b3b25392b032b04250b25350439052b250324095a4a5b395b354b342b34253504332404210b3a792a69084a37454b342b38043a2302130a3b4a0b49384b374a374b07490748473b043704340313240 box13231_14_gram63_run0_eq (box13231_14_gram63_run32_eq)

def box13231_14_gram63 : Tree 12 := .close 45 0xa352a5323240a2964296a2b3b25392b032b04250b25350439052b250324095a4a5b395b354b342b34253504332404210b3a792a69084a37454b342b38043a2302130a3b4a0b49384b374a374b07490748473b043704340313240
private theorem box13231_14_gram63_checked : box13231_14_gram63.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram63_run (by decide +kernel)

private def box13231_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram62_right.bind (run row13231Orientation.signs 32 0x5432324142902130321021a8a8b792a642a6a29682b5a294814390b292b042b08490b2902130a1b454b3b253b14390523240b28595a4b374a5b354b342b34231b29082402130b38792a6b1745043b8403240a23071304210a0b4a374b074907454b342b38473b043804370434031))).map Grid.toRows)
private def box13231_14_gram64_run0 : Option (Grid 12) := box13231_14_gram64_run0Rows.map Grid.ofRows
private theorem box13231_14_gram64_run0_eq : (box13231_14_gram62_right.bind (run row13231Orientation.signs 32 0x5432324142902130321021a8a8b792a642a6a29682b5a294814390b292b042b08490b2902130a1b454b3b253b14390523240b28595a4b374a5b354b342b34231b29082402130b38792a6b1745043b8403240a23071304210a0b4a374b074907454b342b38473b043804370434031)) = box13231_14_gram64_run0 := by decide +kernel

private def box13231_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram64_run0.bind (run row13231Orientation.signs 23 0x5432324142902130321021a8a8b792a642a6a29682b5a294814390b292b042b08490b2902130a1b454b3b253b143))).map Grid.toRows)
private def box13231_14_gram64_run32 : Option (Grid 12) := box13231_14_gram64_run32Rows.map Grid.ofRows
private theorem box13231_14_gram64_run32_eq : (box13231_14_gram64_run0.bind (run row13231Orientation.signs 23 0x5432324142902130321021a8a8b792a642a6a29682b5a294814390b292b042b08490b2902130a1b454b3b253b143)) = box13231_14_gram64_run32 := by decide +kernel

private theorem box13231_14_gram64_run : box13231_14_gram62_right.bind (run row13231Orientation.signs 55 0x5432324142902130321021a8a8b792a642a6a29682b5a294814390b292b042b08490b2902130a1b454b3b253b14390523240b28595a4b374a5b354b342b34231b29082402130b38792a6b1745043b8403240a23071304210a0b4a374b074907454b342b38473b043804370434031) = box13231_14_gram64_run32 :=
  run_from_eq row13231Orientation.signs 32 23 0x5432324142902130321021a8a8b792a642a6a29682b5a294814390b292b042b08490b2902130a1b454b3b253b14390523240b28595a4b374a5b354b342b34231b29082402130b38792a6b1745043b8403240a23071304210a0b4a374b074907454b342b38473b043804370434031 box13231_14_gram64_run0_eq (box13231_14_gram64_run32_eq)

def box13231_14_gram64 : Tree 12 := .close 55 0x5432324142902130321021a8a8b792a642a6a29682b5a294814390b292b042b08490b2902130a1b454b3b253b14390523240b28595a4b374a5b354b342b34231b29082402130b38792a6b1745043b8403240a23071304210a0b4a374b074907454b342b38473b043804370434031
private theorem box13231_14_gram64_checked : box13231_14_gram64.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram64_run (by decide +kernel)

def box13231_14_gram62 : Tree 12 := .split 10 0xb9a4a974a9b7a5b7b1a7b0a7ba74b974a0747043 3 4 (81973658304862) box13231_14_gram63 box13231_14_gram64
private theorem box13231_14_gram62_checked : box13231_14_gram62.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram62_run box13231_14_gram62_left_eq box13231_14_gram62_right_eq box13231_14_gram63_checked box13231_14_gram64_checked

def box13231_14_gram56 : Tree 12 := .split 7 0x7083804342108473a04190414031 4 7 (-104056390865289) box13231_14_gram57 box13231_14_gram62
private theorem box13231_14_gram56_checked : box13231_14_gram56.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram56_run box13231_14_gram56_left_eq box13231_14_gram56_right_eq box13231_14_gram57_checked box13231_14_gram62_checked

private def box13231_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram55_right.bind (run row13231Orientation.signs 32 0xb0a74031324043107083847380437043a0814231403121304310a3744031b24032408143b0438043423132402130431042104031324043104210937442b38473a04190414031))).map Grid.toRows)
private def box13231_14_gram65_run0 : Option (Grid 12) := box13231_14_gram65_run0Rows.map Grid.ofRows
private theorem box13231_14_gram65_run0_eq : (box13231_14_gram55_right.bind (run row13231Orientation.signs 32 0xb0a74031324043107083847380437043a0814231403121304310a3744031b24032408143b0438043423132402130431042104031324043104210937442b38473a04190414031)) = box13231_14_gram65_run0 := by decide +kernel

private def box13231_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram65_run0.bind (run row13231Orientation.signs 3 0xb0a740313240))).map Grid.toRows)
private def box13231_14_gram65_run32 : Option (Grid 12) := box13231_14_gram65_run32Rows.map Grid.ofRows
private theorem box13231_14_gram65_run32_eq : (box13231_14_gram65_run0.bind (run row13231Orientation.signs 3 0xb0a740313240)) = box13231_14_gram65_run32 := by decide +kernel

private theorem box13231_14_gram65_run : box13231_14_gram55_right.bind (run row13231Orientation.signs 35 0xb0a74031324043107083847380437043a0814231403121304310a3744031b24032408143b0438043423132402130431042104031324043104210937442b38473a04190414031) = box13231_14_gram65_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0xb0a74031324043107083847380437043a0814231403121304310a3744031b24032408143b0438043423132402130431042104031324043104210937442b38473a04190414031 box13231_14_gram65_run0_eq (box13231_14_gram65_run32_eq)

private def box13231_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram65_run32 0 0 4 7 (-104056390865289) false).map Grid.toRows)
private def box13231_14_gram65_left : Option (Grid 12) := box13231_14_gram65_leftRows.map Grid.ofRows
private theorem box13231_14_gram65_left_eq : splitChild? row13231Orientation.signs box13231_14_gram65_run32 0 0 4 7 (-104056390865289) false = box13231_14_gram65_left := by decide +kernel

private def box13231_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram65_run32 0 0 4 7 (-104056390865289) true).map Grid.toRows)
private def box13231_14_gram65_right : Option (Grid 12) := box13231_14_gram65_rightRows.map Grid.ofRows
private theorem box13231_14_gram65_right_eq : splitChild? row13231Orientation.signs box13231_14_gram65_run32 0 0 4 7 (-104056390865289) true = box13231_14_gram65_right := by decide +kernel

private def box13231_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram65_left.bind (run row13231Orientation.signs 32 0x321032baa3b72197b38792a6a296b285b8a49184ba74a974a3749174a2b372b3a98374838473b253814392b032b0b94082407230713053a8a8b7a5b7a3b7b0a7b3874387b285a0b4b8a4a58475847084ba74b874a874a374b0749074b8a370838473807390438043704342314031824021304310))).map Grid.toRows)
private def box13231_14_gram66_run0 : Option (Grid 12) := box13231_14_gram66_run0Rows.map Grid.ofRows
private theorem box13231_14_gram66_run0_eq : (box13231_14_gram65_left.bind (run row13231Orientation.signs 32 0x321032baa3b72197b38792a6a296b285b8a49184ba74a974a3749174a2b372b3a98374838473b253814392b032b0b94082407230713053a8a8b7a5b7a3b7b0a7b3874387b285a0b4b8a4a58475847084ba74b874a874a374b0749074b8a370838473807390438043704342314031824021304310)) = box13231_14_gram66_run0 := by decide +kernel

private def box13231_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram66_run0.bind (run row13231Orientation.signs 26 0x321032baa3b72197b38792a6a296b285b8a49184ba74a974a3749174a2b372b3a98374838473b253814392b032b0b94082407230))).map Grid.toRows)
private def box13231_14_gram66_run32 : Option (Grid 12) := box13231_14_gram66_run32Rows.map Grid.ofRows
private theorem box13231_14_gram66_run32_eq : (box13231_14_gram66_run0.bind (run row13231Orientation.signs 26 0x321032baa3b72197b38792a6a296b285b8a49184ba74a974a3749174a2b372b3a98374838473b253814392b032b0b94082407230)) = box13231_14_gram66_run32 := by decide +kernel

private theorem box13231_14_gram66_run : box13231_14_gram65_left.bind (run row13231Orientation.signs 58 0x321032baa3b72197b38792a6a296b285b8a49184ba74a974a3749174a2b372b3a98374838473b253814392b032b0b94082407230713053a8a8b7a5b7a3b7b0a7b3874387b285a0b4b8a4a58475847084ba74b874a874a374b0749074b8a370838473807390438043704342314031824021304310) = box13231_14_gram66_run32 :=
  run_from_eq row13231Orientation.signs 32 26 0x321032baa3b72197b38792a6a296b285b8a49184ba74a974a3749174a2b372b3a98374838473b253814392b032b0b94082407230713053a8a8b7a5b7a3b7b0a7b3874387b285a0b4b8a4a58475847084ba74b874a874a374b0749074b8a370838473807390438043704342314031824021304310 box13231_14_gram66_run0_eq (box13231_14_gram66_run32_eq)

def box13231_14_gram66 : Tree 12 := .close 58 0x321032baa3b72197b38792a6a296b285b8a49184ba74a974a3749174a2b372b3a98374838473b253814392b032b0b94082407230713053a8a8b7a5b7a3b7b0a7b3874387b285a0b4b8a4a58475847084ba74b874a874a374b0749074b8a370838473807390438043704342314031824021304310
private theorem box13231_14_gram66_checked : box13231_14_gram66.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram66_run (by decide +kernel)

private def box13231_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram65_right.bind (run row13231Orientation.signs 32 0x432032b992a642a6a296a29442b3b25392b0b290b38792a6b9a4a974b0747083b253b8403240a230a9b7a0b4ba74b974a374b074907490438043423121304310))).map Grid.toRows)
private def box13231_14_gram67_run0 : Option (Grid 12) := box13231_14_gram67_run0Rows.map Grid.ofRows
private theorem box13231_14_gram67_run0_eq : (box13231_14_gram65_right.bind (run row13231Orientation.signs 32 0x432032b992a642a6a296a29442b3b25392b0b290b38792a6b9a4a974b0747083b253b8403240a230a9b7a0b4ba74b974a374b074907490438043423121304310)) = box13231_14_gram67_run0 := by decide +kernel

private theorem box13231_14_gram67_run : box13231_14_gram65_right.bind (run row13231Orientation.signs 32 0x432032b992a642a6a296a29442b3b25392b0b290b38792a6b9a4a974b0747083b253b8403240a230a9b7a0b4ba74b974a374b074907490438043423121304310) = box13231_14_gram67_run0 :=
  box13231_14_gram67_run0_eq

def box13231_14_gram67 : Tree 12 := .close 32 0x432032b992a642a6a296a29442b3b25392b0b290b38792a6b9a4a974b0747083b253b8403240a230a9b7a0b4ba74b974a374b074907490438043423121304310
private theorem box13231_14_gram67_checked : box13231_14_gram67.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram67_run (by decide +kernel)

def box13231_14_gram65 : Tree 12 := .split 35 0xb0a74031324043107083847380437043a0814231403121304310a3744031b24032408143b0438043423132402130431042104031324043104210937442b38473a04190414031 4 7 (-104056390865289) box13231_14_gram66 box13231_14_gram67
private theorem box13231_14_gram65_checked : box13231_14_gram65.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram65_run box13231_14_gram65_left_eq box13231_14_gram65_right_eq box13231_14_gram66_checked box13231_14_gram67_checked

def box13231_14_gram55 : Tree 12 := .split 3 0x54b77584ba74 3 4 (92612717514093) box13231_14_gram56 box13231_14_gram65
theorem box13231_14_gram55_checked : box13231_14_gram55.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram55_run box13231_14_gram55_left_eq box13231_14_gram55_right_eq box13231_14_gram56_checked box13231_14_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
