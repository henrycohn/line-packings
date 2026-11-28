module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_10_gram537_run : box36647_10_gram1_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram1_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram1_right

private def box36647_10_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram1_right 0 0 5 6 (98743659251047) false).map Grid.toRows)
private def box36647_10_gram537_left : Option (Grid 11) := box36647_10_gram537_leftRows.map Grid.ofRows
private theorem box36647_10_gram537_left_eq : splitChild? row36647Orientation.signs box36647_10_gram1_right 0 0 5 6 (98743659251047) false = box36647_10_gram537_left := by decide +kernel

private def box36647_10_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram1_right 0 0 5 6 (98743659251047) true).map Grid.toRows)
private def box36647_10_gram537_right : Option (Grid 11) := box36647_10_gram537_rightRows.map Grid.ofRows
private theorem box36647_10_gram537_right_eq : splitChild? row36647Orientation.signs box36647_10_gram1_right 0 0 5 6 (98743659251047) true = box36647_10_gram537_right := by decide +kernel

private def box36647_10_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram537_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_10_gram538_run0 : Option (Grid 11) := box36647_10_gram538_run0Rows.map Grid.ofRows
private theorem box36647_10_gram538_run0_eq : (box36647_10_gram537_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_10_gram538_run0 := by decide +kernel

private theorem box36647_10_gram538_run : box36647_10_gram537_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_10_gram538_run0 :=
  box36647_10_gram538_run0_eq

private def box36647_10_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram538_run0 0 0 4 5 (48642364048420) false).map Grid.toRows)
private def box36647_10_gram538_left : Option (Grid 11) := box36647_10_gram538_leftRows.map Grid.ofRows
private theorem box36647_10_gram538_left_eq : splitChild? row36647Orientation.signs box36647_10_gram538_run0 0 0 4 5 (48642364048420) false = box36647_10_gram538_left := by decide +kernel

private def box36647_10_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram538_run0 0 0 4 5 (48642364048420) true).map Grid.toRows)
private def box36647_10_gram538_right : Option (Grid 11) := box36647_10_gram538_rightRows.map Grid.ofRows
private theorem box36647_10_gram538_right_eq : splitChild? row36647Orientation.signs box36647_10_gram538_run0 0 0 4 5 (48642364048420) true = box36647_10_gram538_right := by decide +kernel

private def box36647_10_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram538_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_10_gram539_run0 : Option (Grid 11) := box36647_10_gram539_run0Rows.map Grid.ofRows
private theorem box36647_10_gram539_run0_eq : (box36647_10_gram538_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_10_gram539_run0 := by decide +kernel

private theorem box36647_10_gram539_run : box36647_10_gram538_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_10_gram539_run0 :=
  box36647_10_gram539_run0_eq

private def box36647_10_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram539_run0 0 0 4 6 (-48642364048421) false).map Grid.toRows)
private def box36647_10_gram539_left : Option (Grid 11) := box36647_10_gram539_leftRows.map Grid.ofRows
private theorem box36647_10_gram539_left_eq : splitChild? row36647Orientation.signs box36647_10_gram539_run0 0 0 4 6 (-48642364048421) false = box36647_10_gram539_left := by decide +kernel

private def box36647_10_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram539_run0 0 0 4 6 (-48642364048421) true).map Grid.toRows)
private def box36647_10_gram539_right : Option (Grid 11) := box36647_10_gram539_rightRows.map Grid.ofRows
private theorem box36647_10_gram539_right_eq : splitChild? row36647Orientation.signs box36647_10_gram539_run0 0 0 4 6 (-48642364048421) true = box36647_10_gram539_right := by decide +kernel

private def box36647_10_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram539_left.bind (run row36647Orientation.signs 4 0x42a621a661949154))).map Grid.toRows)
private def box36647_10_gram540_run0 : Option (Grid 11) := box36647_10_gram540_run0Rows.map Grid.ofRows
private theorem box36647_10_gram540_run0_eq : (box36647_10_gram539_left.bind (run row36647Orientation.signs 4 0x42a621a661949154)) = box36647_10_gram540_run0 := by decide +kernel

private theorem box36647_10_gram540_run : box36647_10_gram539_left.bind (run row36647Orientation.signs 4 0x42a621a661949154) = box36647_10_gram540_run0 :=
  box36647_10_gram540_run0_eq

private def box36647_10_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram540_run0 0 0 5 6 (48642364048420) false).map Grid.toRows)
private def box36647_10_gram540_left : Option (Grid 11) := box36647_10_gram540_leftRows.map Grid.ofRows
private theorem box36647_10_gram540_left_eq : splitChild? row36647Orientation.signs box36647_10_gram540_run0 0 0 5 6 (48642364048420) false = box36647_10_gram540_left := by decide +kernel

private def box36647_10_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram540_run0 0 0 5 6 (48642364048420) true).map Grid.toRows)
private def box36647_10_gram540_right : Option (Grid 11) := box36647_10_gram540_rightRows.map Grid.ofRows
private theorem box36647_10_gram540_right_eq : splitChild? row36647Orientation.signs box36647_10_gram540_run0 0 0 5 6 (48642364048420) true = box36647_10_gram540_right := by decide +kernel

private def box36647_10_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram540_left.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062506254615061604186a5a265a1654065619485649154605465a254615021a26521656194915465a221a661a5a2659564))).map Grid.toRows)
private def box36647_10_gram541_run0 : Option (Grid 11) := box36647_10_gram541_run0Rows.map Grid.ofRows
private theorem box36647_10_gram541_run0_eq : (box36647_10_gram540_left.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062506254615061604186a5a265a1654065619485649154605465a254615021a26521656194915465a221a661a5a2659564)) = box36647_10_gram541_run0 := by decide +kernel

private def box36647_10_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram541_run0.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062506254615061604186a5a265a1654065619485649154605465a254615021a265))).map Grid.toRows)
private def box36647_10_gram541_run8 : Option (Grid 11) := box36647_10_gram541_run8Rows.map Grid.ofRows
private theorem box36647_10_gram541_run8_eq : (box36647_10_gram541_run0.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062506254615061604186a5a265a1654065619485649154605465a254615021a265)) = box36647_10_gram541_run8 := by decide +kernel

private def box36647_10_gram541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram541_run8.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062506254615061604186a5a265a1654065))).map Grid.toRows)
private def box36647_10_gram541_run16 : Option (Grid 11) := box36647_10_gram541_run16Rows.map Grid.ofRows
private theorem box36647_10_gram541_run16_eq : (box36647_10_gram541_run8.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062506254615061604186a5a265a1654065)) = box36647_10_gram541_run16 := by decide +kernel

private def box36647_10_gram541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram541_run16.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062))).map Grid.toRows)
private def box36647_10_gram541_run24 : Option (Grid 11) := box36647_10_gram541_run24Rows.map Grid.ofRows
private theorem box36647_10_gram541_run24_eq : (box36647_10_gram541_run16.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062)) = box36647_10_gram541_run24 := by decide +kernel

private def box36647_10_gram541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram541_run24.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054))).map Grid.toRows)
private def box36647_10_gram541_run32 : Option (Grid 11) := box36647_10_gram541_run32Rows.map Grid.ofRows
private theorem box36647_10_gram541_run32_eq : (box36647_10_gram541_run24.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054)) = box36647_10_gram541_run32 := by decide +kernel

private def box36647_10_gram541_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram541_run32.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a265986495648564))).map Grid.toRows)
private def box36647_10_gram541_run40 : Option (Grid 11) := box36647_10_gram541_run40Rows.map Grid.ofRows
private theorem box36647_10_gram541_run40_eq : (box36647_10_gram541_run32.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a265986495648564)) = box36647_10_gram541_run40 := by decide +kernel

private def box36647_10_gram541_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram541_run40.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a9819041))).map Grid.toRows)
private def box36647_10_gram541_run48 : Option (Grid 11) := box36647_10_gram541_run48Rows.map Grid.ofRows
private theorem box36647_10_gram541_run48_eq : (box36647_10_gram541_run40.bind (run row36647Orientation.signs 8 0x95629570927092a672967654708387927492a9628062506286a160a1a9819041)) = box36647_10_gram541_run48 := by decide +kernel

private def box36647_10_gram541_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram541_run48.bind (run row36647Orientation.signs 8 0x95629570927092a67296765470838792))).map Grid.toRows)
private def box36647_10_gram541_run56 : Option (Grid 11) := box36647_10_gram541_run56Rows.map Grid.ofRows
private theorem box36647_10_gram541_run56_eq : (box36647_10_gram541_run48.bind (run row36647Orientation.signs 8 0x95629570927092a67296765470838792)) = box36647_10_gram541_run56 := by decide +kernel

private theorem box36647_10_gram541_run : box36647_10_gram540_left.bind (run row36647Orientation.signs 64 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062506254615061604186a5a265a1654065619485649154605465a254615021a26521656194915465a221a661a5a2659564) = box36647_10_gram541_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062506254615061604186a5a265a1654065619485649154605465a254615021a26521656194915465a221a661a5a2659564 box36647_10_gram541_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062506254615061604186a5a265a1654065619485649154605465a254615021a265 box36647_10_gram541_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062506254615061604186a5a265a1654065 box36647_10_gram541_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062 box36647_10_gram541_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054 box36647_10_gram541_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a265986495648564 box36647_10_gram541_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x95629570927092a672967654708387927492a9628062506286a160a1a9819041 box36647_10_gram541_run48_eq (box36647_10_gram541_run56_eq)))))))

def box36647_10_gram541 : Tree 11 := .close 64 0x95629570927092a672967654708387927492a9628062506286a160a1a981904142109286918682a5a26598649564856481646054506286a1a165406581646054506260a1506186a58564605465a2a062506254615061604186a5a265a1654065619485649154605465a254615021a26521656194915465a221a661a5a2659564
private theorem box36647_10_gram541_checked : box36647_10_gram541.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram540_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram541_run (by decide +kernel)

private def box36647_10_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram540_right.bind (run row36647Orientation.signs 3 0x21a6a2656152))).map Grid.toRows)
private def box36647_10_gram542_run0 : Option (Grid 11) := box36647_10_gram542_run0Rows.map Grid.ofRows
private theorem box36647_10_gram542_run0_eq : (box36647_10_gram540_right.bind (run row36647Orientation.signs 3 0x21a6a2656152)) = box36647_10_gram542_run0 := by decide +kernel

private theorem box36647_10_gram542_run : box36647_10_gram540_right.bind (run row36647Orientation.signs 3 0x21a6a2656152) = box36647_10_gram542_run0 :=
  box36647_10_gram542_run0_eq

private def box36647_10_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram542_run0 0 0 5 6 (73693011649733) false).map Grid.toRows)
private def box36647_10_gram542_left : Option (Grid 11) := box36647_10_gram542_leftRows.map Grid.ofRows
private theorem box36647_10_gram542_left_eq : splitChild? row36647Orientation.signs box36647_10_gram542_run0 0 0 5 6 (73693011649733) false = box36647_10_gram542_left := by decide +kernel

private def box36647_10_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram542_run0 0 0 5 6 (73693011649733) true).map Grid.toRows)
private def box36647_10_gram542_right : Option (Grid 11) := box36647_10_gram542_rightRows.map Grid.ofRows
private theorem box36647_10_gram542_right_eq : splitChild? row36647Orientation.signs box36647_10_gram542_run0 0 0 5 6 (73693011649733) true = box36647_10_gram542_right := by decide +kernel

private def box36647_10_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram542_left.bind (run row36647Orientation.signs 3 0xa26595646152))).map Grid.toRows)
private def box36647_10_gram543_run0 : Option (Grid 11) := box36647_10_gram543_run0Rows.map Grid.ofRows
private theorem box36647_10_gram543_run0_eq : (box36647_10_gram542_left.bind (run row36647Orientation.signs 3 0xa26595646152)) = box36647_10_gram543_run0 := by decide +kernel

private theorem box36647_10_gram543_run : box36647_10_gram542_left.bind (run row36647Orientation.signs 3 0xa26595646152) = box36647_10_gram543_run0 :=
  box36647_10_gram543_run0_eq

private def box36647_10_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram543_run0 0 0 4 5 (23591716447107) false).map Grid.toRows)
private def box36647_10_gram543_left : Option (Grid 11) := box36647_10_gram543_leftRows.map Grid.ofRows
private theorem box36647_10_gram543_left_eq : splitChild? row36647Orientation.signs box36647_10_gram543_run0 0 0 4 5 (23591716447107) false = box36647_10_gram543_left := by decide +kernel

private def box36647_10_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram543_run0 0 0 4 5 (23591716447107) true).map Grid.toRows)
private def box36647_10_gram543_right : Option (Grid 11) := box36647_10_gram543_rightRows.map Grid.ofRows
private theorem box36647_10_gram543_right_eq : splitChild? row36647Orientation.signs box36647_10_gram543_run0 0 0 4 5 (23591716447107) true = box36647_10_gram543_right := by decide +kernel

private def box36647_10_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram543_left.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062605286a150616320421082a54065856481646054506260525061604186a585644051502186a542652165619485649154))).map Grid.toRows)
private def box36647_10_gram544_run0 : Option (Grid 11) := box36647_10_gram544_run0Rows.map Grid.ofRows
private theorem box36647_10_gram544_run0_eq : (box36647_10_gram543_left.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062605286a150616320421082a54065856481646054506260525061604186a585644051502186a542652165619485649154)) = box36647_10_gram544_run0 := by decide +kernel

private def box36647_10_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram544_run0.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062605286a150616320421082a54065856481646054506260525061604186a58564))).map Grid.toRows)
private def box36647_10_gram544_run8 : Option (Grid 11) := box36647_10_gram544_run8Rows.map Grid.ofRows
private theorem box36647_10_gram544_run8_eq : (box36647_10_gram544_run0.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062605286a150616320421082a54065856481646054506260525061604186a58564)) = box36647_10_gram544_run8 := by decide +kernel

private def box36647_10_gram544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram544_run8.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062605286a150616320421082a540658564))).map Grid.toRows)
private def box36647_10_gram544_run16 : Option (Grid 11) := box36647_10_gram544_run16Rows.map Grid.ofRows
private theorem box36647_10_gram544_run16_eq : (box36647_10_gram544_run8.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062605286a150616320421082a540658564)) = box36647_10_gram544_run16 := by decide +kernel

private def box36647_10_gram544_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram544_run16.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062))).map Grid.toRows)
private def box36647_10_gram544_run24 : Option (Grid 11) := box36647_10_gram544_run24Rows.map Grid.ofRows
private theorem box36647_10_gram544_run24_eq : (box36647_10_gram544_run16.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062)) = box36647_10_gram544_run24 := by decide +kernel

private def box36647_10_gram544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram544_run24.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a163815061312042109286))).map Grid.toRows)
private def box36647_10_gram544_run32 : Option (Grid 11) := box36647_10_gram544_run32Rows.map Grid.ofRows
private theorem box36647_10_gram544_run32_eq : (box36647_10_gram544_run24.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a163815061312042109286)) = box36647_10_gram544_run32 := by decide +kernel

private def box36647_10_gram544_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram544_run32.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a3614210928640659864826472547054605474925062))).map Grid.toRows)
private def box36647_10_gram544_run40 : Option (Grid 11) := box36647_10_gram544_run40Rows.map Grid.ofRows
private theorem box36647_10_gram544_run40_eq : (box36647_10_gram544_run32.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a3614210928640659864826472547054605474925062)) = box36647_10_gram544_run40 := by decide +kernel

private def box36647_10_gram544_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram544_run40.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286))).map Grid.toRows)
private def box36647_10_gram544_run48 : Option (Grid 11) := box36647_10_gram544_run48Rows.map Grid.ofRows
private theorem box36647_10_gram544_run48_eq : (box36647_10_gram544_run40.bind (run row36647Orientation.signs 8 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286)) = box36647_10_gram544_run48 := by decide +kernel

private def box36647_10_gram544_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram544_run48.bind (run row36647Orientation.signs 8 0xa732a38131a03270a75072547054708380738792))).map Grid.toRows)
private def box36647_10_gram544_run56 : Option (Grid 11) := box36647_10_gram544_run56Rows.map Grid.ofRows
private theorem box36647_10_gram544_run56_eq : (box36647_10_gram544_run48.bind (run row36647Orientation.signs 8 0xa732a38131a03270a75072547054708380738792)) = box36647_10_gram544_run56 := by decide +kernel

private def box36647_10_gram544_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram544_run56.bind (run row36647Orientation.signs 2 0xa732a381))).map Grid.toRows)
private def box36647_10_gram544_run64 : Option (Grid 11) := box36647_10_gram544_run64Rows.map Grid.ofRows
private theorem box36647_10_gram544_run64_eq : (box36647_10_gram544_run56.bind (run row36647Orientation.signs 2 0xa732a381)) = box36647_10_gram544_run64 := by decide +kernel

private theorem box36647_10_gram544_run : box36647_10_gram543_left.bind (run row36647Orientation.signs 66 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062605286a150616320421082a54065856481646054506260525061604186a585644051502186a542652165619485649154) = box36647_10_gram544_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062605286a150616320421082a54065856481646054506260525061604186a585644051502186a542652165619485649154 box36647_10_gram544_run0_eq (run_from_eq row36647Orientation.signs 8 50 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062605286a150616320421082a54065856481646054506260525061604186a58564 box36647_10_gram544_run8_eq (run_from_eq row36647Orientation.signs 8 42 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062605286a150616320421082a540658564 box36647_10_gram544_run16_eq (run_from_eq row36647Orientation.signs 8 34 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062 box36647_10_gram544_run24_eq (run_from_eq row36647Orientation.signs 8 26 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a163815061312042109286 box36647_10_gram544_run32_eq (run_from_eq row36647Orientation.signs 8 18 0xa732a38131a03270a750725470547083807387927492a06280625062a381a3614210928640659864826472547054605474925062 box36647_10_gram544_run40_eq (run_from_eq row36647Orientation.signs 8 10 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286 box36647_10_gram544_run48_eq (run_from_eq row36647Orientation.signs 8 2 0xa732a38131a03270a75072547054708380738792 box36647_10_gram544_run56_eq (box36647_10_gram544_run64_eq))))))))

def box36647_10_gram544 : Tree 11 := .close 66 0xa732a38131a03270a750725470547083807387927492a06280625062a381a36142109286406598648264725470546054749250626452605286a16381506131204210928682a54065986485648264816460545062605286a150616320421082a54065856481646054506260525061604186a585644051502186a542652165619485649154
private theorem box36647_10_gram544_checked : box36647_10_gram544.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram543_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram544_run (by decide +kernel)

private def box36647_10_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram543_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_10_gram545_run0 : Option (Grid 11) := box36647_10_gram545_run0Rows.map Grid.ofRows
private theorem box36647_10_gram545_run0_eq : (box36647_10_gram543_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_10_gram545_run0 := by decide +kernel

private theorem box36647_10_gram545_run : box36647_10_gram543_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_10_gram545_run0 :=
  box36647_10_gram545_run0_eq

def box36647_10_gram545 : Tree 11 := .close 2 0x65424251
private theorem box36647_10_gram545_checked : box36647_10_gram545.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram543_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram545_run (by decide +kernel)

def box36647_10_gram543 : Tree 11 := .split 3 0xa26595646152 4 5 (23591716447107) box36647_10_gram544 box36647_10_gram545
private theorem box36647_10_gram543_checked : box36647_10_gram543.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram542_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram543_run box36647_10_gram543_left_eq box36647_10_gram543_right_eq box36647_10_gram544_checked box36647_10_gram545_checked

private def box36647_10_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram542_right.bind (run row36647Orientation.signs 2 0x42656152))).map Grid.toRows)
private def box36647_10_gram546_run0 : Option (Grid 11) := box36647_10_gram546_run0Rows.map Grid.ofRows
private theorem box36647_10_gram546_run0_eq : (box36647_10_gram542_right.bind (run row36647Orientation.signs 2 0x42656152)) = box36647_10_gram546_run0 := by decide +kernel

private theorem box36647_10_gram546_run : box36647_10_gram542_right.bind (run row36647Orientation.signs 2 0x42656152) = box36647_10_gram546_run0 :=
  box36647_10_gram546_run0_eq

private def box36647_10_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram546_run0 0 0 4 5 (23591716447107) false).map Grid.toRows)
private def box36647_10_gram546_left : Option (Grid 11) := box36647_10_gram546_leftRows.map Grid.ofRows
private theorem box36647_10_gram546_left_eq : splitChild? row36647Orientation.signs box36647_10_gram546_run0 0 0 4 5 (23591716447107) false = box36647_10_gram546_left := by decide +kernel

private def box36647_10_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram546_run0 0 0 4 5 (23591716447107) true).map Grid.toRows)
private def box36647_10_gram546_right : Option (Grid 11) := box36647_10_gram546_rightRows.map Grid.ofRows
private theorem box36647_10_gram546_right_eq : splitChild? row36647Orientation.signs box36647_10_gram546_run0 0 0 4 5 (23591716447107) true = box36647_10_gram546_right := by decide +kernel

private def box36647_10_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram546_left.bind (run row36647Orientation.signs 8 0x654242104065605250425061604140515021426521656194915464524251))).map Grid.toRows)
private def box36647_10_gram547_run0 : Option (Grid 11) := box36647_10_gram547_run0Rows.map Grid.ofRows
private theorem box36647_10_gram547_run0_eq : (box36647_10_gram546_left.bind (run row36647Orientation.signs 8 0x654242104065605250425061604140515021426521656194915464524251)) = box36647_10_gram547_run0 := by decide +kernel

private def box36647_10_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram547_run0.bind (run row36647Orientation.signs 7 0x6542421040656052504250616041))).map Grid.toRows)
private def box36647_10_gram547_run8 : Option (Grid 11) := box36647_10_gram547_run8Rows.map Grid.ofRows
private theorem box36647_10_gram547_run8_eq : (box36647_10_gram547_run0.bind (run row36647Orientation.signs 7 0x6542421040656052504250616041)) = box36647_10_gram547_run8 := by decide +kernel

private theorem box36647_10_gram547_run : box36647_10_gram546_left.bind (run row36647Orientation.signs 15 0x654242104065605250425061604140515021426521656194915464524251) = box36647_10_gram547_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x654242104065605250425061604140515021426521656194915464524251 box36647_10_gram547_run0_eq (box36647_10_gram547_run8_eq)

def box36647_10_gram547 : Tree 11 := .close 15 0x654242104065605250425061604140515021426521656194915464524251
private theorem box36647_10_gram547_checked : box36647_10_gram547.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram546_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram547_run (by decide +kernel)

private def box36647_10_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram546_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_10_gram548_run0 : Option (Grid 11) := box36647_10_gram548_run0Rows.map Grid.ofRows
private theorem box36647_10_gram548_run0_eq : (box36647_10_gram546_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_10_gram548_run0 := by decide +kernel

private theorem box36647_10_gram548_run : box36647_10_gram546_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_10_gram548_run0 :=
  box36647_10_gram548_run0_eq

def box36647_10_gram548 : Tree 11 := .close 1 0x4251
private theorem box36647_10_gram548_checked : box36647_10_gram548.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram546_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram548_run (by decide +kernel)

def box36647_10_gram546 : Tree 11 := .split 2 0x42656152 4 5 (23591716447107) box36647_10_gram547 box36647_10_gram548
private theorem box36647_10_gram546_checked : box36647_10_gram546.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram542_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram546_run box36647_10_gram546_left_eq box36647_10_gram546_right_eq box36647_10_gram547_checked box36647_10_gram548_checked

def box36647_10_gram542 : Tree 11 := .split 3 0x21a6a2656152 5 6 (73693011649733) box36647_10_gram543 box36647_10_gram546
private theorem box36647_10_gram542_checked : box36647_10_gram542.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram540_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram542_run box36647_10_gram542_left_eq box36647_10_gram542_right_eq box36647_10_gram543_checked box36647_10_gram546_checked

def box36647_10_gram540 : Tree 11 := .split 4 0x42a621a661949154 5 6 (48642364048420) box36647_10_gram541 box36647_10_gram542
private theorem box36647_10_gram540_checked : box36647_10_gram540.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram539_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram540_run box36647_10_gram540_left_eq box36647_10_gram540_right_eq box36647_10_gram541_checked box36647_10_gram542_checked

private def box36647_10_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram539_right.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962a452654292a64296a2658194a96491549562a462654292a64296a964a46292a64296a964a462a45292a64296a9649864))).map Grid.toRows)
private def box36647_10_gram549_run0 : Option (Grid 11) := box36647_10_gram549_run0Rows.map Grid.ofRows
private theorem box36647_10_gram549_run0_eq : (box36647_10_gram539_right.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962a452654292a64296a2658194a96491549562a462654292a64296a964a46292a64296a964a462a45292a64296a9649864)) = box36647_10_gram549_run0 := by decide +kernel

private def box36647_10_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram549_run0.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962a452654292a64296a2658194a96491549562a462654292a64296a964a46292a6))).map Grid.toRows)
private def box36647_10_gram549_run8 : Option (Grid 11) := box36647_10_gram549_run8Rows.map Grid.ofRows
private theorem box36647_10_gram549_run8_eq : (box36647_10_gram549_run0.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962a452654292a64296a2658194a96491549562a462654292a64296a964a46292a6)) = box36647_10_gram549_run8 := by decide +kernel

private def box36647_10_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram549_run8.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962a452654292a64296a2658194a9649154))).map Grid.toRows)
private def box36647_10_gram549_run16 : Option (Grid 11) := box36647_10_gram549_run16Rows.map Grid.ofRows
private theorem box36647_10_gram549_run16_eq : (box36647_10_gram549_run8.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962a452654292a64296a2658194a9649154)) = box36647_10_gram549_run16 := by decide +kernel

private def box36647_10_gram549_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram549_run16.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962))).map Grid.toRows)
private def box36647_10_gram549_run24 : Option (Grid 11) := box36647_10_gram549_run24Rows.map Grid.ofRows
private theorem box36647_10_gram549_run24_eq : (box36647_10_gram549_run16.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962)) = box36647_10_gram549_run24 := by decide +kernel

private def box36647_10_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram549_run24.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452))).map Grid.toRows)
private def box36647_10_gram549_run32 : Option (Grid 11) := box36647_10_gram549_run32Rows.map Grid.ofRows
private theorem box36647_10_gram549_run32_eq : (box36647_10_gram549_run24.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452)) = box36647_10_gram549_run32 := by decide +kernel

private def box36647_10_gram549_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram549_run32.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a64296))).map Grid.toRows)
private def box36647_10_gram549_run40 : Option (Grid 11) := box36647_10_gram549_run40Rows.map Grid.ofRows
private theorem box36647_10_gram549_run40_eq : (box36647_10_gram549_run32.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a64296)) = box36647_10_gram549_run40 := by decide +kernel

private def box36647_10_gram549_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram549_run40.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a964))).map Grid.toRows)
private def box36647_10_gram549_run48 : Option (Grid 11) := box36647_10_gram549_run48Rows.map Grid.ofRows
private theorem box36647_10_gram549_run48_eq : (box36647_10_gram549_run40.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a964)) = box36647_10_gram549_run48 := by decide +kernel

private def box36647_10_gram549_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram549_run48.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a452))).map Grid.toRows)
private def box36647_10_gram549_run56 : Option (Grid 11) := box36647_10_gram549_run56Rows.map Grid.ofRows
private theorem box36647_10_gram549_run56_eq : (box36647_10_gram549_run48.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a452)) = box36647_10_gram549_run56 := by decide +kernel

private def box36647_10_gram549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram549_run56.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a64296))).map Grid.toRows)
private def box36647_10_gram549_run64 : Option (Grid 11) := box36647_10_gram549_run64Rows.map Grid.ofRows
private theorem box36647_10_gram549_run64_eq : (box36647_10_gram549_run56.bind (run row36647Orientation.signs 8 0x42104296406560545042502192a64296)) = box36647_10_gram549_run64 := by decide +kernel

private theorem box36647_10_gram549_run : box36647_10_gram539_right.bind (run row36647Orientation.signs 72 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962a452654292a64296a2658194a96491549562a462654292a64296a964a46292a64296a964a462a45292a64296a9649864) = box36647_10_gram549_run64 :=
  run_from_eq row36647Orientation.signs 8 64 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962a452654292a64296a2658194a96491549562a462654292a64296a964a46292a64296a964a462a45292a64296a9649864 box36647_10_gram549_run0_eq (run_from_eq row36647Orientation.signs 8 56 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962a452654292a64296a2658194a96491549562a462654292a64296a964a46292a6 box36647_10_gram549_run8_eq (run_from_eq row36647Orientation.signs 8 48 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962a452654292a64296a2658194a9649154 box36647_10_gram549_run16_eq (run_from_eq row36647Orientation.signs 8 40 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962 box36647_10_gram549_run24_eq (run_from_eq row36647Orientation.signs 8 32 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452 box36647_10_gram549_run32_eq (run_from_eq row36647Orientation.signs 8 24 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a64296 box36647_10_gram549_run40_eq (run_from_eq row36647Orientation.signs 8 16 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a964 box36647_10_gram549_run48_eq (run_from_eq row36647Orientation.signs 8 8 0x42104296406560545042502192a642962194a96292a691a64296a964a962a452 box36647_10_gram549_run56_eq (box36647_10_gram549_run64_eq))))))))

def box36647_10_gram549 : Tree 11 := .close 72 0x42104296406560545042502192a642962194a96292a691a64296a964a962a4526152654292a64296a26521946574a96476927492a962a452654292a691a6429661a5a2656574a96476927492a962a452654292a621a64296a2656184a964a962a452654292a64296a2658194a96491549562a462654292a64296a964a46292a64296a964a462a45292a64296a9649864
private theorem box36647_10_gram549_checked : box36647_10_gram549.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram539_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram549_run (by decide +kernel)

def box36647_10_gram539 : Tree 11 := .split 1 0x4251 4 6 (-48642364048421) box36647_10_gram540 box36647_10_gram549
private theorem box36647_10_gram539_checked : box36647_10_gram539.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram538_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram539_run box36647_10_gram539_left_eq box36647_10_gram539_right_eq box36647_10_gram540_checked box36647_10_gram549_checked

private def box36647_10_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram538_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_10_gram550_run0 : Option (Grid 11) := box36647_10_gram550_run0Rows.map Grid.ofRows
private theorem box36647_10_gram550_run0_eq : (box36647_10_gram538_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_10_gram550_run0 := by decide +kernel

private theorem box36647_10_gram550_run : box36647_10_gram538_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_10_gram550_run0 :=
  box36647_10_gram550_run0_eq

private def box36647_10_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram550_run0 0 0 4 6 (-48642364048421) false).map Grid.toRows)
private def box36647_10_gram550_left : Option (Grid 11) := box36647_10_gram550_leftRows.map Grid.ofRows
private theorem box36647_10_gram550_left_eq : splitChild? row36647Orientation.signs box36647_10_gram550_run0 0 0 4 6 (-48642364048421) false = box36647_10_gram550_left := by decide +kernel

private def box36647_10_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram550_run0 0 0 4 6 (-48642364048421) true).map Grid.toRows)
private def box36647_10_gram550_right : Option (Grid 11) := box36647_10_gram550_rightRows.map Grid.ofRows
private theorem box36647_10_gram550_right_eq : splitChild? row36647Orientation.signs box36647_10_gram550_run0 0 0 4 6 (-48642364048421) true = box36647_10_gram550_right := by decide +kernel

private theorem box36647_10_gram551_run : box36647_10_gram550_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram550_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram550_left

private def box36647_10_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram550_left 0 0 5 6 (48642364048420) false).map Grid.toRows)
private def box36647_10_gram551_left : Option (Grid 11) := box36647_10_gram551_leftRows.map Grid.ofRows
private theorem box36647_10_gram551_left_eq : splitChild? row36647Orientation.signs box36647_10_gram550_left 0 0 5 6 (48642364048420) false = box36647_10_gram551_left := by decide +kernel

private def box36647_10_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram550_left 0 0 5 6 (48642364048420) true).map Grid.toRows)
private def box36647_10_gram551_right : Option (Grid 11) := box36647_10_gram551_rightRows.map Grid.ofRows
private theorem box36647_10_gram551_right_eq : splitChild? row36647Orientation.signs box36647_10_gram550_left 0 0 5 6 (48642364048420) true = box36647_10_gram551_right := by decide +kernel

private def box36647_10_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram551_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564))).map Grid.toRows)
private def box36647_10_gram552_run0 : Option (Grid 11) := box36647_10_gram552_run0Rows.map Grid.ofRows
private theorem box36647_10_gram552_run0_eq : (box36647_10_gram551_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564)) = box36647_10_gram552_run0 := by decide +kernel

private theorem box36647_10_gram552_run : box36647_10_gram551_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564) = box36647_10_gram552_run0 :=
  box36647_10_gram552_run0_eq

def box36647_10_gram552 : Tree 11 := .close 5 0x65416194915461a59564
private theorem box36647_10_gram552_checked : box36647_10_gram552.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram551_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram552_run (by decide +kernel)

private def box36647_10_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram551_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_10_gram553_run0 : Option (Grid 11) := box36647_10_gram553_run0Rows.map Grid.ofRows
private theorem box36647_10_gram553_run0_eq : (box36647_10_gram551_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_10_gram553_run0 := by decide +kernel

private theorem box36647_10_gram553_run : box36647_10_gram551_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_10_gram553_run0 :=
  box36647_10_gram553_run0_eq

private def box36647_10_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram553_run0 0 0 4 5 (73693011649733) false).map Grid.toRows)
private def box36647_10_gram553_left : Option (Grid 11) := box36647_10_gram553_leftRows.map Grid.ofRows
private theorem box36647_10_gram553_left_eq : splitChild? row36647Orientation.signs box36647_10_gram553_run0 0 0 4 5 (73693011649733) false = box36647_10_gram553_left := by decide +kernel

private def box36647_10_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram553_run0 0 0 4 5 (73693011649733) true).map Grid.toRows)
private def box36647_10_gram553_right : Option (Grid 11) := box36647_10_gram553_rightRows.map Grid.ofRows
private theorem box36647_10_gram553_right_eq : splitChild? row36647Orientation.signs box36647_10_gram553_run0 0 0 4 5 (73693011649733) true = box36647_10_gram553_right := by decide +kernel

private def box36647_10_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram553_left.bind (run row36647Orientation.signs 8 0x425121a6426561949154645265424251))).map Grid.toRows)
private def box36647_10_gram554_run0 : Option (Grid 11) := box36647_10_gram554_run0Rows.map Grid.ofRows
private theorem box36647_10_gram554_run0_eq : (box36647_10_gram553_left.bind (run row36647Orientation.signs 8 0x425121a6426561949154645265424251)) = box36647_10_gram554_run0 := by decide +kernel

private theorem box36647_10_gram554_run : box36647_10_gram553_left.bind (run row36647Orientation.signs 8 0x425121a6426561949154645265424251) = box36647_10_gram554_run0 :=
  box36647_10_gram554_run0_eq

def box36647_10_gram554 : Tree 11 := .close 8 0x425121a6426561949154645265424251
private theorem box36647_10_gram554_checked : box36647_10_gram554.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram553_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram554_run (by decide +kernel)

private def box36647_10_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram553_right.bind (run row36647Orientation.signs 8 0x546264526542425142a621a661a5a46561949154))).map Grid.toRows)
private def box36647_10_gram555_run0 : Option (Grid 11) := box36647_10_gram555_run0Rows.map Grid.ofRows
private theorem box36647_10_gram555_run0_eq : (box36647_10_gram553_right.bind (run row36647Orientation.signs 8 0x546264526542425142a621a661a5a46561949154)) = box36647_10_gram555_run0 := by decide +kernel

private def box36647_10_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram555_run0.bind (run row36647Orientation.signs 2 0x54626452))).map Grid.toRows)
private def box36647_10_gram555_run8 : Option (Grid 11) := box36647_10_gram555_run8Rows.map Grid.ofRows
private theorem box36647_10_gram555_run8_eq : (box36647_10_gram555_run0.bind (run row36647Orientation.signs 2 0x54626452)) = box36647_10_gram555_run8 := by decide +kernel

private theorem box36647_10_gram555_run : box36647_10_gram553_right.bind (run row36647Orientation.signs 10 0x546264526542425142a621a661a5a46561949154) = box36647_10_gram555_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x546264526542425142a621a661a5a46561949154 box36647_10_gram555_run0_eq (box36647_10_gram555_run8_eq)

def box36647_10_gram555 : Tree 11 := .close 10 0x546264526542425142a621a661a5a46561949154
private theorem box36647_10_gram555_checked : box36647_10_gram555.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram553_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram555_run (by decide +kernel)

def box36647_10_gram553 : Tree 11 := .split 2 0x42a69564 4 5 (73693011649733) box36647_10_gram554 box36647_10_gram555
private theorem box36647_10_gram553_checked : box36647_10_gram553.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram551_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram553_run box36647_10_gram553_left_eq box36647_10_gram553_right_eq box36647_10_gram554_checked box36647_10_gram555_checked

def box36647_10_gram551 : Tree 11 := .split 0 0x0 5 6 (48642364048420) box36647_10_gram552 box36647_10_gram553
private theorem box36647_10_gram551_checked : box36647_10_gram551.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram550_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram551_run box36647_10_gram551_left_eq box36647_10_gram551_right_eq box36647_10_gram552_checked box36647_10_gram553_checked

private def box36647_10_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram550_right.bind (run row36647Orientation.signs 8 0x42514296217471547492425192a621a6429661a5a265a964a462654292a642966184a964))).map Grid.toRows)
private def box36647_10_gram556_run0 : Option (Grid 11) := box36647_10_gram556_run0Rows.map Grid.ofRows
private theorem box36647_10_gram556_run0_eq : (box36647_10_gram550_right.bind (run row36647Orientation.signs 8 0x42514296217471547492425192a621a6429661a5a265a964a462654292a642966184a964)) = box36647_10_gram556_run0 := by decide +kernel

private def box36647_10_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram556_run0.bind (run row36647Orientation.signs 8 0x42514296217471547492425192a621a6429661a5))).map Grid.toRows)
private def box36647_10_gram556_run8 : Option (Grid 11) := box36647_10_gram556_run8Rows.map Grid.ofRows
private theorem box36647_10_gram556_run8_eq : (box36647_10_gram556_run0.bind (run row36647Orientation.signs 8 0x42514296217471547492425192a621a6429661a5)) = box36647_10_gram556_run8 := by decide +kernel

private def box36647_10_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram556_run8.bind (run row36647Orientation.signs 2 0x42514296))).map Grid.toRows)
private def box36647_10_gram556_run16 : Option (Grid 11) := box36647_10_gram556_run16Rows.map Grid.ofRows
private theorem box36647_10_gram556_run16_eq : (box36647_10_gram556_run8.bind (run row36647Orientation.signs 2 0x42514296)) = box36647_10_gram556_run16 := by decide +kernel

private theorem box36647_10_gram556_run : box36647_10_gram550_right.bind (run row36647Orientation.signs 18 0x42514296217471547492425192a621a6429661a5a265a964a462654292a642966184a964) = box36647_10_gram556_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x42514296217471547492425192a621a6429661a5a265a964a462654292a642966184a964 box36647_10_gram556_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x42514296217471547492425192a621a6429661a5 box36647_10_gram556_run8_eq (box36647_10_gram556_run16_eq))

def box36647_10_gram556 : Tree 11 := .close 18 0x42514296217471547492425192a621a6429661a5a265a964a462654292a642966184a964
private theorem box36647_10_gram556_checked : box36647_10_gram556.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram550_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram556_run (by decide +kernel)

def box36647_10_gram550 : Tree 11 := .split 1 0x4251 4 6 (-48642364048421) box36647_10_gram551 box36647_10_gram556
private theorem box36647_10_gram550_checked : box36647_10_gram550.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram538_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram550_run box36647_10_gram550_left_eq box36647_10_gram550_right_eq box36647_10_gram551_checked box36647_10_gram556_checked

def box36647_10_gram538 : Tree 11 := .split 2 0xa2656152 4 5 (48642364048420) box36647_10_gram539 box36647_10_gram550
private theorem box36647_10_gram538_checked : box36647_10_gram538.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram537_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram538_run box36647_10_gram538_left_eq box36647_10_gram538_right_eq box36647_10_gram539_checked box36647_10_gram550_checked

private theorem box36647_10_gram557_run : box36647_10_gram537_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram537_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram537_right

private def box36647_10_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram537_right 0 0 4 5 (48642364048420) false).map Grid.toRows)
private def box36647_10_gram557_left : Option (Grid 11) := box36647_10_gram557_leftRows.map Grid.ofRows
private theorem box36647_10_gram557_left_eq : splitChild? row36647Orientation.signs box36647_10_gram537_right 0 0 4 5 (48642364048420) false = box36647_10_gram557_left := by decide +kernel

private def box36647_10_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram537_right 0 0 4 5 (48642364048420) true).map Grid.toRows)
private def box36647_10_gram557_right : Option (Grid 11) := box36647_10_gram557_rightRows.map Grid.ofRows
private theorem box36647_10_gram557_right_eq : splitChild? row36647Orientation.signs box36647_10_gram537_right 0 0 4 5 (48642364048420) true = box36647_10_gram557_right := by decide +kernel

private def box36647_10_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram557_left.bind (run row36647Orientation.signs 2 0x42964251))).map Grid.toRows)
private def box36647_10_gram558_run0 : Option (Grid 11) := box36647_10_gram558_run0Rows.map Grid.ofRows
private theorem box36647_10_gram558_run0_eq : (box36647_10_gram557_left.bind (run row36647Orientation.signs 2 0x42964251)) = box36647_10_gram558_run0 := by decide +kernel

private theorem box36647_10_gram558_run : box36647_10_gram557_left.bind (run row36647Orientation.signs 2 0x42964251) = box36647_10_gram558_run0 :=
  box36647_10_gram558_run0_eq

private def box36647_10_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram558_run0 0 0 5 6 (148844954453673) false).map Grid.toRows)
private def box36647_10_gram558_left : Option (Grid 11) := box36647_10_gram558_leftRows.map Grid.ofRows
private theorem box36647_10_gram558_left_eq : splitChild? row36647Orientation.signs box36647_10_gram558_run0 0 0 5 6 (148844954453673) false = box36647_10_gram558_left := by decide +kernel

private def box36647_10_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram558_run0 0 0 5 6 (148844954453673) true).map Grid.toRows)
private def box36647_10_gram558_right : Option (Grid 11) := box36647_10_gram558_rightRows.map Grid.ofRows
private theorem box36647_10_gram558_right_eq : splitChild? row36647Orientation.signs box36647_10_gram558_run0 0 0 5 6 (148844954453673) true = box36647_10_gram558_right := by decide +kernel

private def box36647_10_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram558_left.bind (run row36647Orientation.signs 4 0x21a5a26542656452))).map Grid.toRows)
private def box36647_10_gram559_run0 : Option (Grid 11) := box36647_10_gram559_run0Rows.map Grid.ofRows
private theorem box36647_10_gram559_run0_eq : (box36647_10_gram558_left.bind (run row36647Orientation.signs 4 0x21a5a26542656452)) = box36647_10_gram559_run0 := by decide +kernel

private theorem box36647_10_gram559_run : box36647_10_gram558_left.bind (run row36647Orientation.signs 4 0x21a5a26542656452) = box36647_10_gram559_run0 :=
  box36647_10_gram559_run0_eq

private def box36647_10_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram559_run0 0 0 4 5 (23591716447107) false).map Grid.toRows)
private def box36647_10_gram559_left : Option (Grid 11) := box36647_10_gram559_leftRows.map Grid.ofRows
private theorem box36647_10_gram559_left_eq : splitChild? row36647Orientation.signs box36647_10_gram559_run0 0 0 4 5 (23591716447107) false = box36647_10_gram559_left := by decide +kernel

private def box36647_10_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram559_run0 0 0 4 5 (23591716447107) true).map Grid.toRows)
private def box36647_10_gram559_right : Option (Grid 11) := box36647_10_gram559_rightRows.map Grid.ofRows
private theorem box36647_10_gram559_right_eq : splitChild? row36647Orientation.signs box36647_10_gram559_run0 0 0 4 5 (23591716447107) true = box36647_10_gram559_right := by decide +kernel

private def box36647_10_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram559_left.bind (run row36647Orientation.signs 8 0x60525061604161524051502121656194915421546452615265424251))).map Grid.toRows)
private def box36647_10_gram560_run0 : Option (Grid 11) := box36647_10_gram560_run0Rows.map Grid.ofRows
private theorem box36647_10_gram560_run0_eq : (box36647_10_gram559_left.bind (run row36647Orientation.signs 8 0x60525061604161524051502121656194915421546452615265424251)) = box36647_10_gram560_run0 := by decide +kernel

private def box36647_10_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram560_run0.bind (run row36647Orientation.signs 6 0x605250616041615240515021))).map Grid.toRows)
private def box36647_10_gram560_run8 : Option (Grid 11) := box36647_10_gram560_run8Rows.map Grid.ofRows
private theorem box36647_10_gram560_run8_eq : (box36647_10_gram560_run0.bind (run row36647Orientation.signs 6 0x605250616041615240515021)) = box36647_10_gram560_run8 := by decide +kernel

private theorem box36647_10_gram560_run : box36647_10_gram559_left.bind (run row36647Orientation.signs 14 0x60525061604161524051502121656194915421546452615265424251) = box36647_10_gram560_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x60525061604161524051502121656194915421546452615265424251 box36647_10_gram560_run0_eq (box36647_10_gram560_run8_eq)

def box36647_10_gram560 : Tree 11 := .close 14 0x60525061604161524051502121656194915421546452615265424251
private theorem box36647_10_gram560_checked : box36647_10_gram560.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram559_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram560_run (by decide +kernel)

private def box36647_10_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram559_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_10_gram561_run0 : Option (Grid 11) := box36647_10_gram561_run0Rows.map Grid.ofRows
private theorem box36647_10_gram561_run0_eq : (box36647_10_gram559_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_10_gram561_run0 := by decide +kernel

private theorem box36647_10_gram561_run : box36647_10_gram559_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_10_gram561_run0 :=
  box36647_10_gram561_run0_eq

def box36647_10_gram561 : Tree 11 := .close 2 0x65424251
private theorem box36647_10_gram561_checked : box36647_10_gram561.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram559_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram561_run (by decide +kernel)

def box36647_10_gram559 : Tree 11 := .split 4 0x21a5a26542656452 4 5 (23591716447107) box36647_10_gram560 box36647_10_gram561
private theorem box36647_10_gram559_checked : box36647_10_gram559.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram558_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram559_run box36647_10_gram559_left_eq box36647_10_gram559_right_eq box36647_10_gram560_checked box36647_10_gram561_checked

private def box36647_10_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram558_right.bind (run row36647Orientation.signs 4 0x42a6a4656452a265))).map Grid.toRows)
private def box36647_10_gram562_run0 : Option (Grid 11) := box36647_10_gram562_run0Rows.map Grid.ofRows
private theorem box36647_10_gram562_run0_eq : (box36647_10_gram558_right.bind (run row36647Orientation.signs 4 0x42a6a4656452a265)) = box36647_10_gram562_run0 := by decide +kernel

private theorem box36647_10_gram562_run : box36647_10_gram558_right.bind (run row36647Orientation.signs 4 0x42a6a4656452a265) = box36647_10_gram562_run0 :=
  box36647_10_gram562_run0_eq

private def box36647_10_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram562_run0 0 0 4 6 (-68578760948971) false).map Grid.toRows)
private def box36647_10_gram562_left : Option (Grid 11) := box36647_10_gram562_leftRows.map Grid.ofRows
private theorem box36647_10_gram562_left_eq : splitChild? row36647Orientation.signs box36647_10_gram562_run0 0 0 4 6 (-68578760948971) false = box36647_10_gram562_left := by decide +kernel

private def box36647_10_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram562_run0 0 0 4 6 (-68578760948971) true).map Grid.toRows)
private def box36647_10_gram562_right : Option (Grid 11) := box36647_10_gram562_rightRows.map Grid.ofRows
private theorem box36647_10_gram562_right_eq : splitChild? row36647Orientation.signs box36647_10_gram562_run0 0 0 4 6 (-68578760948971) true = box36647_10_gram562_right := by decide +kernel

private def box36647_10_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram562_left.bind (run row36647Orientation.signs 8 0x654242515462654221a542656542426542a6))).map Grid.toRows)
private def box36647_10_gram563_run0 : Option (Grid 11) := box36647_10_gram563_run0Rows.map Grid.ofRows
private theorem box36647_10_gram563_run0_eq : (box36647_10_gram562_left.bind (run row36647Orientation.signs 8 0x654242515462654221a542656542426542a6)) = box36647_10_gram563_run0 := by decide +kernel

private def box36647_10_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram563_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_10_gram563_run8 : Option (Grid 11) := box36647_10_gram563_run8Rows.map Grid.ofRows
private theorem box36647_10_gram563_run8_eq : (box36647_10_gram563_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_10_gram563_run8 := by decide +kernel

private theorem box36647_10_gram563_run : box36647_10_gram562_left.bind (run row36647Orientation.signs 9 0x654242515462654221a542656542426542a6) = box36647_10_gram563_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x654242515462654221a542656542426542a6 box36647_10_gram563_run0_eq (box36647_10_gram563_run8_eq)

def box36647_10_gram563 : Tree 11 := .close 9 0x654242515462654221a542656542426542a6
private theorem box36647_10_gram563_checked : box36647_10_gram563.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram562_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram563_run (by decide +kernel)

private def box36647_10_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram562_right.bind (run row36647Orientation.signs 3 0x654242656542))).map Grid.toRows)
private def box36647_10_gram564_run0 : Option (Grid 11) := box36647_10_gram564_run0Rows.map Grid.ofRows
private theorem box36647_10_gram564_run0_eq : (box36647_10_gram562_right.bind (run row36647Orientation.signs 3 0x654242656542)) = box36647_10_gram564_run0 := by decide +kernel

private theorem box36647_10_gram564_run : box36647_10_gram562_right.bind (run row36647Orientation.signs 3 0x654242656542) = box36647_10_gram564_run0 :=
  box36647_10_gram564_run0_eq

def box36647_10_gram564 : Tree 11 := .close 3 0x654242656542
private theorem box36647_10_gram564_checked : box36647_10_gram564.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram562_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram564_run (by decide +kernel)

def box36647_10_gram562 : Tree 11 := .split 4 0x42a6a4656452a265 4 6 (-68578760948971) box36647_10_gram563 box36647_10_gram564
private theorem box36647_10_gram562_checked : box36647_10_gram562.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram558_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram562_run box36647_10_gram562_left_eq box36647_10_gram562_right_eq box36647_10_gram563_checked box36647_10_gram564_checked

def box36647_10_gram558 : Tree 11 := .split 2 0x42964251 5 6 (148844954453673) box36647_10_gram559 box36647_10_gram562
private theorem box36647_10_gram558_checked : box36647_10_gram558.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram557_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram558_run box36647_10_gram558_left_eq box36647_10_gram558_right_eq box36647_10_gram559_checked box36647_10_gram562_checked

private def box36647_10_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram557_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_10_gram565_run0 : Option (Grid 11) := box36647_10_gram565_run0Rows.map Grid.ofRows
private theorem box36647_10_gram565_run0_eq : (box36647_10_gram557_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_10_gram565_run0 := by decide +kernel

private theorem box36647_10_gram565_run : box36647_10_gram557_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_10_gram565_run0 :=
  box36647_10_gram565_run0_eq

private def box36647_10_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram565_run0 0 0 4 6 (-48642364048421) false).map Grid.toRows)
private def box36647_10_gram565_left : Option (Grid 11) := box36647_10_gram565_leftRows.map Grid.ofRows
private theorem box36647_10_gram565_left_eq : splitChild? row36647Orientation.signs box36647_10_gram565_run0 0 0 4 6 (-48642364048421) false = box36647_10_gram565_left := by decide +kernel

private def box36647_10_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram565_run0 0 0 4 6 (-48642364048421) true).map Grid.toRows)
private def box36647_10_gram565_right : Option (Grid 11) := box36647_10_gram565_rightRows.map Grid.ofRows
private theorem box36647_10_gram565_right_eq : splitChild? row36647Orientation.signs box36647_10_gram565_run0 0 0 4 6 (-48642364048421) true = box36647_10_gram565_right := by decide +kernel

private theorem box36647_10_gram566_run : box36647_10_gram565_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram565_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram565_left

private def box36647_10_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram565_left 0 0 5 6 (148844954453673) false).map Grid.toRows)
private def box36647_10_gram566_left : Option (Grid 11) := box36647_10_gram566_leftRows.map Grid.ofRows
private theorem box36647_10_gram566_left_eq : splitChild? row36647Orientation.signs box36647_10_gram565_left 0 0 5 6 (148844954453673) false = box36647_10_gram566_left := by decide +kernel

private def box36647_10_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram565_left 0 0 5 6 (148844954453673) true).map Grid.toRows)
private def box36647_10_gram566_right : Option (Grid 11) := box36647_10_gram566_rightRows.map Grid.ofRows
private theorem box36647_10_gram566_right_eq : splitChild? row36647Orientation.signs box36647_10_gram565_left 0 0 5 6 (148844954453673) true = box36647_10_gram566_right := by decide +kernel

private def box36647_10_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram566_left.bind (run row36647Orientation.signs 8 0x425121a5a26542656542425142a621a5a465a265))).map Grid.toRows)
private def box36647_10_gram567_run0 : Option (Grid 11) := box36647_10_gram567_run0Rows.map Grid.ofRows
private theorem box36647_10_gram567_run0_eq : (box36647_10_gram566_left.bind (run row36647Orientation.signs 8 0x425121a5a26542656542425142a621a5a465a265)) = box36647_10_gram567_run0 := by decide +kernel

private def box36647_10_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram567_run0.bind (run row36647Orientation.signs 2 0x425121a5))).map Grid.toRows)
private def box36647_10_gram567_run8 : Option (Grid 11) := box36647_10_gram567_run8Rows.map Grid.ofRows
private theorem box36647_10_gram567_run8_eq : (box36647_10_gram567_run0.bind (run row36647Orientation.signs 2 0x425121a5)) = box36647_10_gram567_run8 := by decide +kernel

private theorem box36647_10_gram567_run : box36647_10_gram566_left.bind (run row36647Orientation.signs 10 0x425121a5a26542656542425142a621a5a465a265) = box36647_10_gram567_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x425121a5a26542656542425142a621a5a465a265 box36647_10_gram567_run0_eq (box36647_10_gram567_run8_eq)

def box36647_10_gram567 : Tree 11 := .close 10 0x425121a5a26542656542425142a621a5a465a265
private theorem box36647_10_gram567_checked : box36647_10_gram567.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram566_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram567_run (by decide +kernel)

private def box36647_10_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram566_right.bind (run row36647Orientation.signs 8 0x7642427676946472746242977694746242512150429774625062605242514296927621a5a265506276526052))).map Grid.toRows)
private def box36647_10_gram568_run0 : Option (Grid 11) := box36647_10_gram568_run0Rows.map Grid.ofRows
private theorem box36647_10_gram568_run0_eq : (box36647_10_gram566_right.bind (run row36647Orientation.signs 8 0x7642427676946472746242977694746242512150429774625062605242514296927621a5a265506276526052)) = box36647_10_gram568_run0 := by decide +kernel

private def box36647_10_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram568_run0.bind (run row36647Orientation.signs 8 0x76424276769464727462429776947462425121504297746250626052))).map Grid.toRows)
private def box36647_10_gram568_run8 : Option (Grid 11) := box36647_10_gram568_run8Rows.map Grid.ofRows
private theorem box36647_10_gram568_run8_eq : (box36647_10_gram568_run0.bind (run row36647Orientation.signs 8 0x76424276769464727462429776947462425121504297746250626052)) = box36647_10_gram568_run8 := by decide +kernel

private def box36647_10_gram568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram568_run8.bind (run row36647Orientation.signs 6 0x764242767694647274624297))).map Grid.toRows)
private def box36647_10_gram568_run16 : Option (Grid 11) := box36647_10_gram568_run16Rows.map Grid.ofRows
private theorem box36647_10_gram568_run16_eq : (box36647_10_gram568_run8.bind (run row36647Orientation.signs 6 0x764242767694647274624297)) = box36647_10_gram568_run16 := by decide +kernel

private theorem box36647_10_gram568_run : box36647_10_gram566_right.bind (run row36647Orientation.signs 22 0x7642427676946472746242977694746242512150429774625062605242514296927621a5a265506276526052) = box36647_10_gram568_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x7642427676946472746242977694746242512150429774625062605242514296927621a5a265506276526052 box36647_10_gram568_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x76424276769464727462429776947462425121504297746250626052 box36647_10_gram568_run8_eq (box36647_10_gram568_run16_eq))

def box36647_10_gram568 : Tree 11 := .close 22 0x7642427676946472746242977694746242512150429774625062605242514296927621a5a265506276526052
private theorem box36647_10_gram568_checked : box36647_10_gram568.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram566_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram568_run (by decide +kernel)

def box36647_10_gram566 : Tree 11 := .split 0 0x0 5 6 (148844954453673) box36647_10_gram567 box36647_10_gram568
private theorem box36647_10_gram566_checked : box36647_10_gram566.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram565_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram566_run box36647_10_gram566_left_eq box36647_10_gram566_right_eq box36647_10_gram567_checked box36647_10_gram568_checked

private def box36647_10_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram565_right.bind (run row36647Orientation.signs 8 0x42514297927621a5a265746254627652764265424296))).map Grid.toRows)
private def box36647_10_gram569_run0 : Option (Grid 11) := box36647_10_gram569_run0Rows.map Grid.ofRows
private theorem box36647_10_gram569_run0_eq : (box36647_10_gram565_right.bind (run row36647Orientation.signs 8 0x42514297927621a5a265746254627652764265424296)) = box36647_10_gram569_run0 := by decide +kernel

private def box36647_10_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram569_run0.bind (run row36647Orientation.signs 3 0x425142979276))).map Grid.toRows)
private def box36647_10_gram569_run8 : Option (Grid 11) := box36647_10_gram569_run8Rows.map Grid.ofRows
private theorem box36647_10_gram569_run8_eq : (box36647_10_gram569_run0.bind (run row36647Orientation.signs 3 0x425142979276)) = box36647_10_gram569_run8 := by decide +kernel

private theorem box36647_10_gram569_run : box36647_10_gram565_right.bind (run row36647Orientation.signs 11 0x42514297927621a5a265746254627652764265424296) = box36647_10_gram569_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x42514297927621a5a265746254627652764265424296 box36647_10_gram569_run0_eq (box36647_10_gram569_run8_eq)

def box36647_10_gram569 : Tree 11 := .close 11 0x42514297927621a5a265746254627652764265424296
private theorem box36647_10_gram569_checked : box36647_10_gram569.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram565_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram569_run (by decide +kernel)

def box36647_10_gram565 : Tree 11 := .split 1 0x4251 4 6 (-48642364048421) box36647_10_gram566 box36647_10_gram569
private theorem box36647_10_gram565_checked : box36647_10_gram565.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram557_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram565_run box36647_10_gram565_left_eq box36647_10_gram565_right_eq box36647_10_gram566_checked box36647_10_gram569_checked

def box36647_10_gram557 : Tree 11 := .split 0 0x0 4 5 (48642364048420) box36647_10_gram558 box36647_10_gram565
private theorem box36647_10_gram557_checked : box36647_10_gram557.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram537_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram557_run box36647_10_gram557_left_eq box36647_10_gram557_right_eq box36647_10_gram558_checked box36647_10_gram565_checked

def box36647_10_gram537 : Tree 11 := .split 0 0x0 5 6 (98743659251047) box36647_10_gram538 box36647_10_gram557
theorem box36647_10_gram537_checked : box36647_10_gram537.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram537_run box36647_10_gram537_left_eq box36647_10_gram537_right_eq box36647_10_gram538_checked box36647_10_gram557_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
