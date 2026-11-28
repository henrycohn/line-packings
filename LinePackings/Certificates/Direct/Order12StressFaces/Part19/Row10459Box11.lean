module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box10459_11_start : Option (Grid 12) := box10459_11_startRows.map Grid.ofRows
private theorem box10459_11_start_eq : (some (angleStart row10459Pattern row10459Cuts (207851678114774, 208221114021707))) = box10459_11_start := by decide +kernel

private def box10459_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_start.bind (run row10459Orientation.signs 4 0x2130b3a8a0833270))).map Grid.toRows)
private def box10459_11_gram0_run0 : Option (Grid 12) := box10459_11_gram0_run0Rows.map Grid.ofRows
private theorem box10459_11_gram0_run0_eq : (box10459_11_start.bind (run row10459Orientation.signs 4 0x2130b3a8a0833270)) = box10459_11_gram0_run0 := by decide +kernel

private theorem box10459_11_gram0_run : box10459_11_start.bind (run row10459Orientation.signs 4 0x2130b3a8a0833270) = box10459_11_gram0_run0 :=
  box10459_11_gram0_run0_eq

private def box10459_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram0_run0 0 0 4 7 (-119245044788852) false).map Grid.toRows)
private def box10459_11_gram0_left : Option (Grid 12) := box10459_11_gram0_leftRows.map Grid.ofRows
private theorem box10459_11_gram0_left_eq : splitChild? row10459Orientation.signs box10459_11_gram0_run0 0 0 4 7 (-119245044788852) false = box10459_11_gram0_left := by decide +kernel

private def box10459_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram0_run0 0 0 4 7 (-119245044788852) true).map Grid.toRows)
private def box10459_11_gram0_right : Option (Grid 12) := box10459_11_gram0_rightRows.map Grid.ofRows
private theorem box10459_11_gram0_right_eq : splitChild? row10459Orientation.signs box10459_11_gram0_run0 0 0 4 7 (-119245044788852) true = box10459_11_gram0_right := by decide +kernel

private def box10459_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7))).map Grid.toRows)
private def box10459_11_gram1_run0 : Option (Grid 12) := box10459_11_gram1_run0Rows.map Grid.ofRows
private theorem box10459_11_gram1_run0_eq : (box10459_11_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7)) = box10459_11_gram1_run0 := by decide +kernel

private theorem box10459_11_gram1_run : box10459_11_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7) = box10459_11_gram1_run0 :=
  box10459_11_gram1_run0_eq

def box10459_11_gram1 : Tree 12 := .close 5 0x75a474a554a774a554a7
private theorem box10459_11_gram1_checked : box10459_11_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_11_gram1_run (by decide +kernel)

private def box10459_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram0_right.bind (run row10459Orientation.signs 9 0x403143104031438040314380431040314380))).map Grid.toRows)
private def box10459_11_gram2_run0 : Option (Grid 12) := box10459_11_gram2_run0Rows.map Grid.ofRows
private theorem box10459_11_gram2_run0_eq : (box10459_11_gram0_right.bind (run row10459Orientation.signs 9 0x403143104031438040314380431040314380)) = box10459_11_gram2_run0 := by decide +kernel

private theorem box10459_11_gram2_run : box10459_11_gram0_right.bind (run row10459Orientation.signs 9 0x403143104031438040314380431040314380) = box10459_11_gram2_run0 :=
  box10459_11_gram2_run0_eq

private def box10459_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram2_run0 0 0 3 4 (97285276063198) false).map Grid.toRows)
private def box10459_11_gram2_left : Option (Grid 12) := box10459_11_gram2_leftRows.map Grid.ofRows
private theorem box10459_11_gram2_left_eq : splitChild? row10459Orientation.signs box10459_11_gram2_run0 0 0 3 4 (97285276063198) false = box10459_11_gram2_left := by decide +kernel

private def box10459_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram2_run0 0 0 3 4 (97285276063198) true).map Grid.toRows)
private def box10459_11_gram2_right : Option (Grid 12) := box10459_11_gram2_rightRows.map Grid.ofRows
private theorem box10459_11_gram2_right_eq : splitChild? row10459Orientation.signs box10459_11_gram2_run0 0 0 3 4 (97285276063198) true = box10459_11_gram2_right := by decide +kernel

private def box10459_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram2_left.bind (run row10459Orientation.signs 4 0x4380403143804031))).map Grid.toRows)
private def box10459_11_gram3_run0 : Option (Grid 12) := box10459_11_gram3_run0Rows.map Grid.ofRows
private theorem box10459_11_gram3_run0_eq : (box10459_11_gram2_left.bind (run row10459Orientation.signs 4 0x4380403143804031)) = box10459_11_gram3_run0 := by decide +kernel

private theorem box10459_11_gram3_run : box10459_11_gram2_left.bind (run row10459Orientation.signs 4 0x4380403143804031) = box10459_11_gram3_run0 :=
  box10459_11_gram3_run0_eq

private def box10459_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram3_run0 0 0 4 7 (-81878130348742) false).map Grid.toRows)
private def box10459_11_gram3_left : Option (Grid 12) := box10459_11_gram3_leftRows.map Grid.ofRows
private theorem box10459_11_gram3_left_eq : splitChild? row10459Orientation.signs box10459_11_gram3_run0 0 0 4 7 (-81878130348742) false = box10459_11_gram3_left := by decide +kernel

private def box10459_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram3_run0 0 0 4 7 (-81878130348742) true).map Grid.toRows)
private def box10459_11_gram3_right : Option (Grid 12) := box10459_11_gram3_rightRows.map Grid.ofRows
private theorem box10459_11_gram3_right_eq : splitChild? row10459Orientation.signs box10459_11_gram3_run0 0 0 4 7 (-81878130348742) true = box10459_11_gram3_right := by decide +kernel

private def box10459_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram3_left.bind (run row10459Orientation.signs 4 0xa054705454a74271))).map Grid.toRows)
private def box10459_11_gram4_run0 : Option (Grid 12) := box10459_11_gram4_run0Rows.map Grid.ofRows
private theorem box10459_11_gram4_run0_eq : (box10459_11_gram3_left.bind (run row10459Orientation.signs 4 0xa054705454a74271)) = box10459_11_gram4_run0 := by decide +kernel

private theorem box10459_11_gram4_run : box10459_11_gram3_left.bind (run row10459Orientation.signs 4 0xa054705454a74271) = box10459_11_gram4_run0 :=
  box10459_11_gram4_run0_eq

private def box10459_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram4_run0 0 0 3 4 (73812367589434) false).map Grid.toRows)
private def box10459_11_gram4_left : Option (Grid 12) := box10459_11_gram4_leftRows.map Grid.ofRows
private theorem box10459_11_gram4_left_eq : splitChild? row10459Orientation.signs box10459_11_gram4_run0 0 0 3 4 (73812367589434) false = box10459_11_gram4_left := by decide +kernel

private def box10459_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram4_run0 0 0 3 4 (73812367589434) true).map Grid.toRows)
private def box10459_11_gram4_right : Option (Grid 12) := box10459_11_gram4_rightRows.map Grid.ofRows
private theorem box10459_11_gram4_right_eq : splitChild? row10459Orientation.signs box10459_11_gram4_run0 0 0 3 4 (73812367589434) true = box10459_11_gram4_right := by decide +kernel

private def box10459_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram4_left.bind (run row10459Orientation.signs 32 0xa0437043b052803143804210b4a8b0a82130a8403240421050747083b07387438143a0438043438082302130b3a88031a840324042107083408387438143a043))).map Grid.toRows)
private def box10459_11_gram5_run0 : Option (Grid 12) := box10459_11_gram5_run0Rows.map Grid.ofRows
private theorem box10459_11_gram5_run0_eq : (box10459_11_gram4_left.bind (run row10459Orientation.signs 32 0xa0437043b052803143804210b4a8b0a82130a8403240421050747083b07387438143a0438043438082302130b3a88031a840324042107083408387438143a043)) = box10459_11_gram5_run0 := by decide +kernel

private theorem box10459_11_gram5_run : box10459_11_gram4_left.bind (run row10459Orientation.signs 32 0xa0437043b052803143804210b4a8b0a82130a8403240421050747083b07387438143a0438043438082302130b3a88031a840324042107083408387438143a043) = box10459_11_gram5_run0 :=
  box10459_11_gram5_run0_eq

private def box10459_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram5_run0 0 0 4 7 (-100561587568797) false).map Grid.toRows)
private def box10459_11_gram5_left : Option (Grid 12) := box10459_11_gram5_leftRows.map Grid.ofRows
private theorem box10459_11_gram5_left_eq : splitChild? row10459Orientation.signs box10459_11_gram5_run0 0 0 4 7 (-100561587568797) false = box10459_11_gram5_left := by decide +kernel

private def box10459_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram5_run0 0 0 4 7 (-100561587568797) true).map Grid.toRows)
private def box10459_11_gram5_right : Option (Grid 12) := box10459_11_gram5_rightRows.map Grid.ofRows
private theorem box10459_11_gram5_right_eq : splitChild? row10459Orientation.signs box10459_11_gram5_run0 0 0 4 7 (-100561587568797) true = box10459_11_gram5_right := by decide +kernel

private def box10459_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram5_left.bind (run row10459Orientation.signs 31 0xb084b482b452b05250428241423142802130321054a7b287218782b574a5b785b2a382718540324087307130b3a854a7a3745074a2547083427387434380))).map Grid.toRows)
private def box10459_11_gram6_run0 : Option (Grid 12) := box10459_11_gram6_run0Rows.map Grid.ofRows
private theorem box10459_11_gram6_run0_eq : (box10459_11_gram5_left.bind (run row10459Orientation.signs 31 0xb084b482b452b05250428241423142802130321054a7b287218782b574a5b785b2a382718540324087307130b3a854a7a3745074a2547083427387434380)) = box10459_11_gram6_run0 := by decide +kernel

private theorem box10459_11_gram6_run : box10459_11_gram5_left.bind (run row10459Orientation.signs 31 0xb084b482b452b05250428241423142802130321054a7b287218782b574a5b785b2a382718540324087307130b3a854a7a3745074a2547083427387434380) = box10459_11_gram6_run0 :=
  box10459_11_gram6_run0_eq

def box10459_11_gram6 : Tree 12 := .close 31 0xb084b482b452b05250428241423142802130321054a7b287218782b574a5b785b2a382718540324087307130b3a854a7a3745074a2547083427387434380
private theorem box10459_11_gram6_checked : box10459_11_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box10459_11_gram6_run (by decide +kernel)

private def box10459_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram5_right.bind (run row10459Orientation.signs 18 0xa0b8b052b2712170a840b795b1849574a0745074718370838743a0437043b4a043808740))).map Grid.toRows)
private def box10459_11_gram7_run0 : Option (Grid 12) := box10459_11_gram7_run0Rows.map Grid.ofRows
private theorem box10459_11_gram7_run0_eq : (box10459_11_gram5_right.bind (run row10459Orientation.signs 18 0xa0b8b052b2712170a840b795b1849574a0745074718370838743a0437043b4a043808740)) = box10459_11_gram7_run0 := by decide +kernel

private theorem box10459_11_gram7_run : box10459_11_gram5_right.bind (run row10459Orientation.signs 18 0xa0b8b052b2712170a840b795b1849574a0745074718370838743a0437043b4a043808740) = box10459_11_gram7_run0 :=
  box10459_11_gram7_run0_eq

def box10459_11_gram7 : Tree 12 := .close 18 0xa0b8b052b2712170a840b795b1849574a0745074718370838743a0437043b4a043808740
private theorem box10459_11_gram7_checked : box10459_11_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box10459_11_gram7_run (by decide +kernel)

def box10459_11_gram5 : Tree 12 := .split 32 0xa0437043b052803143804210b4a8b0a82130a8403240421050747083b07387438143a0438043438082302130b3a88031a840324042107083408387438143a043 4 7 (-100561587568797) box10459_11_gram6 box10459_11_gram7
private theorem box10459_11_gram5_checked : box10459_11_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box10459_11_gram5_run box10459_11_gram5_left_eq box10459_11_gram5_right_eq box10459_11_gram6_checked box10459_11_gram7_checked

private def box10459_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram4_right.bind (run row10459Orientation.signs 21 0x3240423132402130423132404210823182302130b3a8a84032404210427387438143a043804370434031))).map Grid.toRows)
private def box10459_11_gram8_run0 : Option (Grid 12) := box10459_11_gram8_run0Rows.map Grid.ofRows
private theorem box10459_11_gram8_run0_eq : (box10459_11_gram4_right.bind (run row10459Orientation.signs 21 0x3240423132402130423132404210823182302130b3a8a84032404210427387438143a043804370434031)) = box10459_11_gram8_run0 := by decide +kernel

private theorem box10459_11_gram8_run : box10459_11_gram4_right.bind (run row10459Orientation.signs 21 0x3240423132402130423132404210823182302130b3a8a84032404210427387438143a043804370434031) = box10459_11_gram8_run0 :=
  box10459_11_gram8_run0_eq

private def box10459_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram8_run0 0 0 4 7 (-100561587568797) false).map Grid.toRows)
private def box10459_11_gram8_left : Option (Grid 12) := box10459_11_gram8_leftRows.map Grid.ofRows
private theorem box10459_11_gram8_left_eq : splitChild? row10459Orientation.signs box10459_11_gram8_run0 0 0 4 7 (-100561587568797) false = box10459_11_gram8_left := by decide +kernel

private def box10459_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram8_run0 0 0 4 7 (-100561587568797) true).map Grid.toRows)
private def box10459_11_gram8_right : Option (Grid 12) := box10459_11_gram8_rightRows.map Grid.ofRows
private theorem box10459_11_gram8_right_eq : splitChild? row10459Orientation.signs box10459_11_gram8_run0 0 0 4 7 (-100561587568797) true = box10459_11_gram8_right := by decide +kernel

private def box10459_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram8_left.bind (run row10459Orientation.signs 32 0xb054b4825042b4328241324142314031432142802130b4a8b3a8b2a8b0a854a7218782b574a5a074b2a387327032a84085408240324054a7a0745074a2544273b07387437043703242312130))).map Grid.toRows)
private def box10459_11_gram9_run0 : Option (Grid 12) := box10459_11_gram9_run0Rows.map Grid.ofRows
private theorem box10459_11_gram9_run0_eq : (box10459_11_gram8_left.bind (run row10459Orientation.signs 32 0xb054b4825042b4328241324142314031432142802130b4a8b3a8b2a8b0a854a7218782b574a5a074b2a387327032a84085408240324054a7a0745074a2544273b07387437043703242312130)) = box10459_11_gram9_run0 := by decide +kernel

private def box10459_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram9_run0.bind (run row10459Orientation.signs 6 0xb054b4825042b43282413241))).map Grid.toRows)
private def box10459_11_gram9_run32 : Option (Grid 12) := box10459_11_gram9_run32Rows.map Grid.ofRows
private theorem box10459_11_gram9_run32_eq : (box10459_11_gram9_run0.bind (run row10459Orientation.signs 6 0xb054b4825042b43282413241)) = box10459_11_gram9_run32 := by decide +kernel

private theorem box10459_11_gram9_run : box10459_11_gram8_left.bind (run row10459Orientation.signs 38 0xb054b4825042b4328241324142314031432142802130b4a8b3a8b2a8b0a854a7218782b574a5a074b2a387327032a84085408240324054a7a0745074a2544273b07387437043703242312130) = box10459_11_gram9_run32 :=
  run_from_eq row10459Orientation.signs 32 6 0xb054b4825042b4328241324142314031432142802130b4a8b3a8b2a8b0a854a7218782b574a5a074b2a387327032a84085408240324054a7a0745074a2544273b07387437043703242312130 box10459_11_gram9_run0_eq (box10459_11_gram9_run32_eq)

def box10459_11_gram9 : Tree 12 := .close 38 0xb054b4825042b4328241324142314031432142802130b4a8b3a8b2a8b0a854a7218782b574a5a074b2a387327032a84085408240324054a7a0745074a2544273b07387437043703242312130
private theorem box10459_11_gram9_checked : box10459_11_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box10459_11_gram9_run (by decide +kernel)

private def box10459_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram8_right.bind (run row10459Orientation.signs 32 0x324042a370324231a280a84032402130a07442a370324231a280a8403240213082b5a07442a370324231a280a84032402130b2a882b5a074a25442a3703282714231a280a840874032402130b2a882b5a074a25442a37032a2803240b2a882b5a25482714231a280a840874032402130b2a882b5a074703282714231a280a84087403240b2a882b5a074a254b2a3b0737032827142318740854032402130b3a85074a2544231a840324054a7a074703242312130))).map Grid.toRows)
private def box10459_11_gram10_run0 : Option (Grid 12) := box10459_11_gram10_run0Rows.map Grid.ofRows
private theorem box10459_11_gram10_run0_eq : (box10459_11_gram8_right.bind (run row10459Orientation.signs 32 0x324042a370324231a280a84032402130a07442a370324231a280a8403240213082b5a07442a370324231a280a84032402130b2a882b5a074a25442a3703282714231a280a840874032402130b2a882b5a074a25442a37032a2803240b2a882b5a25482714231a280a840874032402130b2a882b5a074703282714231a280a84087403240b2a882b5a074a254b2a3b0737032827142318740854032402130b3a85074a2544231a840324054a7a074703242312130)) = box10459_11_gram10_run0 := by decide +kernel

private def box10459_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram10_run0.bind (run row10459Orientation.signs 32 0x324042a370324231a280a84032402130a07442a370324231a280a8403240213082b5a07442a370324231a280a84032402130b2a882b5a074a25442a3703282714231a280a840874032402130b2a882b5a074a25442a37032a2803240b2a882b5a25482714231a280a840874032402130b2a882b5))).map Grid.toRows)
private def box10459_11_gram10_run32 : Option (Grid 12) := box10459_11_gram10_run32Rows.map Grid.ofRows
private theorem box10459_11_gram10_run32_eq : (box10459_11_gram10_run0.bind (run row10459Orientation.signs 32 0x324042a370324231a280a84032402130a07442a370324231a280a8403240213082b5a07442a370324231a280a84032402130b2a882b5a074a25442a3703282714231a280a840874032402130b2a882b5a074a25442a37032a2803240b2a882b5a25482714231a280a840874032402130b2a882b5)) = box10459_11_gram10_run32 := by decide +kernel

private def box10459_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram10_run32.bind (run row10459Orientation.signs 26 0x324042a370324231a280a84032402130a07442a370324231a280a8403240213082b5a07442a370324231a280a84032402130b2a8))).map Grid.toRows)
private def box10459_11_gram10_run64 : Option (Grid 12) := box10459_11_gram10_run64Rows.map Grid.ofRows
private theorem box10459_11_gram10_run64_eq : (box10459_11_gram10_run32.bind (run row10459Orientation.signs 26 0x324042a370324231a280a84032402130a07442a370324231a280a8403240213082b5a07442a370324231a280a84032402130b2a8)) = box10459_11_gram10_run64 := by decide +kernel

private theorem box10459_11_gram10_run : box10459_11_gram8_right.bind (run row10459Orientation.signs 90 0x324042a370324231a280a84032402130a07442a370324231a280a8403240213082b5a07442a370324231a280a84032402130b2a882b5a074a25442a3703282714231a280a840874032402130b2a882b5a074a25442a37032a2803240b2a882b5a25482714231a280a840874032402130b2a882b5a074703282714231a280a84087403240b2a882b5a074a254b2a3b0737032827142318740854032402130b3a85074a2544231a840324054a7a074703242312130) = box10459_11_gram10_run64 :=
  run_from_eq row10459Orientation.signs 32 58 0x324042a370324231a280a84032402130a07442a370324231a280a8403240213082b5a07442a370324231a280a84032402130b2a882b5a074a25442a3703282714231a280a840874032402130b2a882b5a074a25442a37032a2803240b2a882b5a25482714231a280a840874032402130b2a882b5a074703282714231a280a84087403240b2a882b5a074a254b2a3b0737032827142318740854032402130b3a85074a2544231a840324054a7a074703242312130 box10459_11_gram10_run0_eq (run_from_eq row10459Orientation.signs 32 26 0x324042a370324231a280a84032402130a07442a370324231a280a8403240213082b5a07442a370324231a280a84032402130b2a882b5a074a25442a3703282714231a280a840874032402130b2a882b5a074a25442a37032a2803240b2a882b5a25482714231a280a840874032402130b2a882b5 box10459_11_gram10_run32_eq (box10459_11_gram10_run64_eq))

private def box10459_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram10_run64 0 0 3 4 (85548821826316) false).map Grid.toRows)
private def box10459_11_gram10_left : Option (Grid 12) := box10459_11_gram10_leftRows.map Grid.ofRows
private theorem box10459_11_gram10_left_eq : splitChild? row10459Orientation.signs box10459_11_gram10_run64 0 0 3 4 (85548821826316) false = box10459_11_gram10_left := by decide +kernel

private def box10459_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram10_run64 0 0 3 4 (85548821826316) true).map Grid.toRows)
private def box10459_11_gram10_right : Option (Grid 12) := box10459_11_gram10_rightRows.map Grid.ofRows
private theorem box10459_11_gram10_right_eq : splitChild? row10459Orientation.signs box10459_11_gram10_run64 0 0 3 4 (85548821826316) true = box10459_11_gram10_right := by decide +kernel

private def box10459_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram10_left.bind (run row10459Orientation.signs 13 0xb480b420b0a842a3b052a280a840a374a0745074804370434031))).map Grid.toRows)
private def box10459_11_gram11_run0 : Option (Grid 12) := box10459_11_gram11_run0Rows.map Grid.ofRows
private theorem box10459_11_gram11_run0_eq : (box10459_11_gram10_left.bind (run row10459Orientation.signs 13 0xb480b420b0a842a3b052a280a840a374a0745074804370434031)) = box10459_11_gram11_run0 := by decide +kernel

private theorem box10459_11_gram11_run : box10459_11_gram10_left.bind (run row10459Orientation.signs 13 0xb480b420b0a842a3b052a280a840a374a0745074804370434031) = box10459_11_gram11_run0 :=
  box10459_11_gram11_run0_eq

def box10459_11_gram11 : Tree 12 := .close 13 0xb480b420b0a842a3b052a280a840a374a0745074804370434031
private theorem box10459_11_gram11_checked : box10459_11_gram11.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box10459_11_gram11_run (by decide +kernel)

private def box10459_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram10_right.bind (run row10459Orientation.signs 19 0x4382824132414231428082402130321021874273874382438143804342314031874032402130))).map Grid.toRows)
private def box10459_11_gram12_run0 : Option (Grid 12) := box10459_11_gram12_run0Rows.map Grid.ofRows
private theorem box10459_11_gram12_run0_eq : (box10459_11_gram10_right.bind (run row10459Orientation.signs 19 0x4382824132414231428082402130321021874273874382438143804342314031874032402130)) = box10459_11_gram12_run0 := by decide +kernel

private theorem box10459_11_gram12_run : box10459_11_gram10_right.bind (run row10459Orientation.signs 19 0x4382824132414231428082402130321021874273874382438143804342314031874032402130) = box10459_11_gram12_run0 :=
  box10459_11_gram12_run0_eq

def box10459_11_gram12 : Tree 12 := .close 19 0x4382824132414231428082402130321021874273874382438143804342314031874032402130
private theorem box10459_11_gram12_checked : box10459_11_gram12.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box10459_11_gram12_run (by decide +kernel)

def box10459_11_gram10 : Tree 12 := .split 90 0x324042a370324231a280a84032402130a07442a370324231a280a8403240213082b5a07442a370324231a280a84032402130b2a882b5a074a25442a3703282714231a280a840874032402130b2a882b5a074a25442a37032a2803240b2a882b5a25482714231a280a840874032402130b2a882b5a074703282714231a280a84087403240b2a882b5a074a254b2a3b0737032827142318740854032402130b3a85074a2544231a840324054a7a074703242312130 3 4 (85548821826316) box10459_11_gram11 box10459_11_gram12
private theorem box10459_11_gram10_checked : box10459_11_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box10459_11_gram10_run box10459_11_gram10_left_eq box10459_11_gram10_right_eq box10459_11_gram11_checked box10459_11_gram12_checked

def box10459_11_gram8 : Tree 12 := .split 21 0x3240423132402130423132404210823182302130b3a8a84032404210427387438143a043804370434031 4 7 (-100561587568797) box10459_11_gram9 box10459_11_gram10
private theorem box10459_11_gram8_checked : box10459_11_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_11_gram8_run box10459_11_gram8_left_eq box10459_11_gram8_right_eq box10459_11_gram9_checked box10459_11_gram10_checked

def box10459_11_gram4 : Tree 12 := .split 4 0xa054705454a74271 3 4 (73812367589434) box10459_11_gram5 box10459_11_gram8
private theorem box10459_11_gram4_checked : box10459_11_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_11_gram4_run box10459_11_gram4_left_eq box10459_11_gram4_right_eq box10459_11_gram5_checked box10459_11_gram8_checked

private def box10459_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram3_right.bind (run row10459Orientation.signs 20 0xb795b29595a7b095a974749595a790a4a97453745074a04370437495a0547054534095a75497a974))).map Grid.toRows)
private def box10459_11_gram13_run0 : Option (Grid 12) := box10459_11_gram13_run0Rows.map Grid.ofRows
private theorem box10459_11_gram13_run0_eq : (box10459_11_gram3_right.bind (run row10459Orientation.signs 20 0xb795b29595a7b095a974749595a790a4a97453745074a04370437495a0547054534095a75497a974)) = box10459_11_gram13_run0 := by decide +kernel

private theorem box10459_11_gram13_run : box10459_11_gram3_right.bind (run row10459Orientation.signs 20 0xb795b29595a7b095a974749595a790a4a97453745074a04370437495a0547054534095a75497a974) = box10459_11_gram13_run0 :=
  box10459_11_gram13_run0_eq

private def box10459_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram13_run0 0 0 3 4 (73812367589434) false).map Grid.toRows)
private def box10459_11_gram13_left : Option (Grid 12) := box10459_11_gram13_leftRows.map Grid.ofRows
private theorem box10459_11_gram13_left_eq : splitChild? row10459Orientation.signs box10459_11_gram13_run0 0 0 3 4 (73812367589434) false = box10459_11_gram13_left := by decide +kernel

private def box10459_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_11_gram13_run0 0 0 3 4 (73812367589434) true).map Grid.toRows)
private def box10459_11_gram13_right : Option (Grid 12) := box10459_11_gram13_rightRows.map Grid.ofRows
private theorem box10459_11_gram13_right_eq : splitChild? row10459Orientation.signs box10459_11_gram13_run0 0 0 3 4 (73812367589434) true = box10459_11_gram13_right := by decide +kernel

private def box10459_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram13_left.bind (run row10459Orientation.signs 25 0xa430a0b8b0a8a397a07493547043b052b27143802170a84053975374a07450749354b1837083408387438143714380437043))).map Grid.toRows)
private def box10459_11_gram14_run0 : Option (Grid 12) := box10459_11_gram14_run0Rows.map Grid.ofRows
private theorem box10459_11_gram14_run0_eq : (box10459_11_gram13_left.bind (run row10459Orientation.signs 25 0xa430a0b8b0a8a397a07493547043b052b27143802170a84053975374a07450749354b1837083408387438143714380437043)) = box10459_11_gram14_run0 := by decide +kernel

private theorem box10459_11_gram14_run : box10459_11_gram13_left.bind (run row10459Orientation.signs 25 0xa430a0b8b0a8a397a07493547043b052b27143802170a84053975374a07450749354b1837083408387438143714380437043) = box10459_11_gram14_run0 :=
  box10459_11_gram14_run0_eq

def box10459_11_gram14 : Tree 12 := .close 25 0xa430a0b8b0a8a397a07493547043b052b27143802170a84053975374a07450749354b1837083408387438143714380437043
private theorem box10459_11_gram14_checked : box10459_11_gram14.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box10459_11_gram14_run (by decide +kernel)

private def box10459_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram13_right.bind (run row10459Orientation.signs 32 0xb054b052b271b480b4a8b184b052b271b4a0a8402130a0b8b184b052b4a0718387435043b0523270a8408740b0a85397b09590a4a074507493548143a043804370434031))).map Grid.toRows)
private def box10459_11_gram15_run0 : Option (Grid 12) := box10459_11_gram15_run0Rows.map Grid.ofRows
private theorem box10459_11_gram15_run0_eq : (box10459_11_gram13_right.bind (run row10459Orientation.signs 32 0xb054b052b271b480b4a8b184b052b271b4a0a8402130a0b8b184b052b4a0718387435043b0523270a8408740b0a85397b09590a4a074507493548143a043804370434031)) = box10459_11_gram15_run0 := by decide +kernel

private def box10459_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram15_run0.bind (run row10459Orientation.signs 2 0xb054b052))).map Grid.toRows)
private def box10459_11_gram15_run32 : Option (Grid 12) := box10459_11_gram15_run32Rows.map Grid.ofRows
private theorem box10459_11_gram15_run32_eq : (box10459_11_gram15_run0.bind (run row10459Orientation.signs 2 0xb054b052)) = box10459_11_gram15_run32 := by decide +kernel

private theorem box10459_11_gram15_run : box10459_11_gram13_right.bind (run row10459Orientation.signs 34 0xb054b052b271b480b4a8b184b052b271b4a0a8402130a0b8b184b052b4a0718387435043b0523270a8408740b0a85397b09590a4a074507493548143a043804370434031) = box10459_11_gram15_run32 :=
  run_from_eq row10459Orientation.signs 32 2 0xb054b052b271b480b4a8b184b052b271b4a0a8402130a0b8b184b052b4a0718387435043b0523270a8408740b0a85397b09590a4a074507493548143a043804370434031 box10459_11_gram15_run0_eq (box10459_11_gram15_run32_eq)

def box10459_11_gram15 : Tree 12 := .close 34 0xb054b052b271b480b4a8b184b052b271b4a0a8402130a0b8b184b052b4a0718387435043b0523270a8408740b0a85397b09590a4a074507493548143a043804370434031
private theorem box10459_11_gram15_checked : box10459_11_gram15.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box10459_11_gram15_run (by decide +kernel)

def box10459_11_gram13 : Tree 12 := .split 20 0xb795b29595a7b095a974749595a790a4a97453745074a04370437495a0547054534095a75497a974 3 4 (73812367589434) box10459_11_gram14 box10459_11_gram15
private theorem box10459_11_gram13_checked : box10459_11_gram13.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box10459_11_gram13_run box10459_11_gram13_left_eq box10459_11_gram13_right_eq box10459_11_gram14_checked box10459_11_gram15_checked

def box10459_11_gram3 : Tree 12 := .split 4 0x4380403143804031 4 7 (-81878130348742) box10459_11_gram4 box10459_11_gram13
private theorem box10459_11_gram3_checked : box10459_11_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_11_gram3_run box10459_11_gram3_left_eq box10459_11_gram3_right_eq box10459_11_gram4_checked box10459_11_gram13_checked

private def box10459_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram2_right.bind (run row10459Orientation.signs 32 0x4280824082bab2a882b5b2a3a2434231a84085408240324021305497a043804350437432a0418231423140313240823021304310539793a4a1838143423140313240431042104031431042a340314310))).map Grid.toRows)
private def box10459_11_gram16_run0 : Option (Grid 12) := box10459_11_gram16_run0Rows.map Grid.ofRows
private theorem box10459_11_gram16_run0_eq : (box10459_11_gram2_right.bind (run row10459Orientation.signs 32 0x4280824082bab2a882b5b2a3a2434231a84085408240324021305497a043804350437432a0418231423140313240823021304310539793a4a1838143423140313240431042104031431042a340314310)) = box10459_11_gram16_run0 := by decide +kernel

private def box10459_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_11_gram16_run0.bind (run row10459Orientation.signs 8 0x4280824082bab2a882b5b2a3a2434231))).map Grid.toRows)
private def box10459_11_gram16_run32 : Option (Grid 12) := box10459_11_gram16_run32Rows.map Grid.ofRows
private theorem box10459_11_gram16_run32_eq : (box10459_11_gram16_run0.bind (run row10459Orientation.signs 8 0x4280824082bab2a882b5b2a3a2434231)) = box10459_11_gram16_run32 := by decide +kernel

private theorem box10459_11_gram16_run : box10459_11_gram2_right.bind (run row10459Orientation.signs 40 0x4280824082bab2a882b5b2a3a2434231a84085408240324021305497a043804350437432a0418231423140313240823021304310539793a4a1838143423140313240431042104031431042a340314310) = box10459_11_gram16_run32 :=
  run_from_eq row10459Orientation.signs 32 8 0x4280824082bab2a882b5b2a3a2434231a84085408240324021305497a043804350437432a0418231423140313240823021304310539793a4a1838143423140313240431042104031431042a340314310 box10459_11_gram16_run0_eq (box10459_11_gram16_run32_eq)

def box10459_11_gram16 : Tree 12 := .close 40 0x4280824082bab2a882b5b2a3a2434231a84085408240324021305497a043804350437432a0418231423140313240823021304310539793a4a1838143423140313240431042104031431042a340314310
private theorem box10459_11_gram16_checked : box10459_11_gram16.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_11_gram16_run (by decide +kernel)

def box10459_11_gram2 : Tree 12 := .split 9 0x403143104031438040314380431040314380 3 4 (97285276063198) box10459_11_gram3 box10459_11_gram16
private theorem box10459_11_gram2_checked : box10459_11_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_11_gram2_run box10459_11_gram2_left_eq box10459_11_gram2_right_eq box10459_11_gram3_checked box10459_11_gram16_checked

def box10459_11_gram0 : Tree 12 := .split 4 0x2130b3a8a0833270 4 7 (-119245044788852) box10459_11_gram1 box10459_11_gram2
private theorem box10459_11_gram0_checked : box10459_11_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_11_start = true :=
  Tree.checkToFrom_split_eq box10459_11_gram0_run box10459_11_gram0_left_eq box10459_11_gram0_right_eq box10459_11_gram1_checked box10459_11_gram2_checked

def box10459_11 : CoherenceTree 12 := .box box10459_11_gram0

theorem box10459_11_checked : box10459_11.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box10459_11_gram0)
    box10459_11_start_eq box10459_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
