module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box10459_6_start : Option (Grid 12) := box10459_6_startRows.map Grid.ofRows
private theorem box10459_6_start_eq : (some (angleStart row10459Pattern row10459Cuts (206004498580110, 206373934487043))) = box10459_6_start := by decide +kernel

private def box10459_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_start.bind (run row10459Orientation.signs 6 0xb0832130b3a8429692763270))).map Grid.toRows)
private def box10459_6_gram0_run0 : Option (Grid 12) := box10459_6_gram0_run0Rows.map Grid.ofRows
private theorem box10459_6_gram0_run0_eq : (box10459_6_start.bind (run row10459Orientation.signs 6 0xb0832130b3a8429692763270)) = box10459_6_gram0_run0 := by decide +kernel

private theorem box10459_6_gram0_run : box10459_6_start.bind (run row10459Orientation.signs 6 0xb0832130b3a8429692763270) = box10459_6_gram0_run0 :=
  box10459_6_gram0_run0_eq

private def box10459_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_6_gram0_run0 0 0 4 7 (-117535844200226) false).map Grid.toRows)
private def box10459_6_gram0_left : Option (Grid 12) := box10459_6_gram0_leftRows.map Grid.ofRows
private theorem box10459_6_gram0_left_eq : splitChild? row10459Orientation.signs box10459_6_gram0_run0 0 0 4 7 (-117535844200226) false = box10459_6_gram0_left := by decide +kernel

private def box10459_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_6_gram0_run0 0 0 4 7 (-117535844200226) true).map Grid.toRows)
private def box10459_6_gram0_right : Option (Grid 12) := box10459_6_gram0_rightRows.map Grid.ofRows
private theorem box10459_6_gram0_right_eq : splitChild? row10459Orientation.signs box10459_6_gram0_run0 0 0 4 7 (-117535844200226) true = box10459_6_gram0_right := by decide +kernel

private def box10459_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7))).map Grid.toRows)
private def box10459_6_gram1_run0 : Option (Grid 12) := box10459_6_gram1_run0Rows.map Grid.ofRows
private theorem box10459_6_gram1_run0_eq : (box10459_6_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7)) = box10459_6_gram1_run0 := by decide +kernel

private theorem box10459_6_gram1_run : box10459_6_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7) = box10459_6_gram1_run0 :=
  box10459_6_gram1_run0_eq

def box10459_6_gram1 : Tree 12 := .close 4 0x75a454a774a554a7
private theorem box10459_6_gram1_checked : box10459_6_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_6_gram1_run (by decide +kernel)

private def box10459_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram0_right.bind (run row10459Orientation.signs 12 0x74954031431054a740314380431040314380431040314380))).map Grid.toRows)
private def box10459_6_gram2_run0 : Option (Grid 12) := box10459_6_gram2_run0Rows.map Grid.ofRows
private theorem box10459_6_gram2_run0_eq : (box10459_6_gram0_right.bind (run row10459Orientation.signs 12 0x74954031431054a740314380431040314380431040314380)) = box10459_6_gram2_run0 := by decide +kernel

private theorem box10459_6_gram2_run : box10459_6_gram0_right.bind (run row10459Orientation.signs 12 0x74954031431054a740314380431040314380431040314380) = box10459_6_gram2_run0 :=
  box10459_6_gram2_run0_eq

private def box10459_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_6_gram2_run0 0 0 3 4 (92782524585318) false).map Grid.toRows)
private def box10459_6_gram2_left : Option (Grid 12) := box10459_6_gram2_leftRows.map Grid.ofRows
private theorem box10459_6_gram2_left_eq : splitChild? row10459Orientation.signs box10459_6_gram2_run0 0 0 3 4 (92782524585318) false = box10459_6_gram2_left := by decide +kernel

private def box10459_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_6_gram2_run0 0 0 3 4 (92782524585318) true).map Grid.toRows)
private def box10459_6_gram2_right : Option (Grid 12) := box10459_6_gram2_rightRows.map Grid.ofRows
private theorem box10459_6_gram2_right_eq : splitChild? row10459Orientation.signs box10459_6_gram2_run0 0 0 3 4 (92782524585318) true = box10459_6_gram2_right := by decide +kernel

private def box10459_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram2_left.bind (run row10459Orientation.signs 3 0x403143804031))).map Grid.toRows)
private def box10459_6_gram3_run0 : Option (Grid 12) := box10459_6_gram3_run0Rows.map Grid.ofRows
private theorem box10459_6_gram3_run0_eq : (box10459_6_gram2_left.bind (run row10459Orientation.signs 3 0x403143804031)) = box10459_6_gram3_run0 := by decide +kernel

private theorem box10459_6_gram3_run : box10459_6_gram2_left.bind (run row10459Orientation.signs 3 0x403143804031) = box10459_6_gram3_run0 :=
  box10459_6_gram3_run0_eq

private def box10459_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_6_gram3_run0 0 0 4 7 (-79301274180580) false).map Grid.toRows)
private def box10459_6_gram3_left : Option (Grid 12) := box10459_6_gram3_leftRows.map Grid.ofRows
private theorem box10459_6_gram3_left_eq : splitChild? row10459Orientation.signs box10459_6_gram3_run0 0 0 4 7 (-79301274180580) false = box10459_6_gram3_left := by decide +kernel

private def box10459_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_6_gram3_run0 0 0 4 7 (-79301274180580) true).map Grid.toRows)
private def box10459_6_gram3_right : Option (Grid 12) := box10459_6_gram3_rightRows.map Grid.ofRows
private theorem box10459_6_gram3_right_eq : splitChild? row10459Orientation.signs box10459_6_gram3_run0 0 0 4 7 (-79301274180580) true = box10459_6_gram3_right := by decide +kernel

private def box10459_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram3_left.bind (run row10459Orientation.signs 5 0xa054705495a754a7a974))).map Grid.toRows)
private def box10459_6_gram4_run0 : Option (Grid 12) := box10459_6_gram4_run0Rows.map Grid.ofRows
private theorem box10459_6_gram4_run0_eq : (box10459_6_gram3_left.bind (run row10459Orientation.signs 5 0xa054705495a754a7a974)) = box10459_6_gram4_run0 := by decide +kernel

private theorem box10459_6_gram4_run : box10459_6_gram3_left.bind (run row10459Orientation.signs 5 0xa054705495a754a7a974) = box10459_6_gram4_run0 :=
  box10459_6_gram4_run0_eq

private def box10459_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_6_gram4_run0 0 0 3 4 (69739781796523) false).map Grid.toRows)
private def box10459_6_gram4_left : Option (Grid 12) := box10459_6_gram4_leftRows.map Grid.ofRows
private theorem box10459_6_gram4_left_eq : splitChild? row10459Orientation.signs box10459_6_gram4_run0 0 0 3 4 (69739781796523) false = box10459_6_gram4_left := by decide +kernel

private def box10459_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_6_gram4_run0 0 0 3 4 (69739781796523) true).map Grid.toRows)
private def box10459_6_gram4_right : Option (Grid 12) := box10459_6_gram4_rightRows.map Grid.ofRows
private theorem box10459_6_gram4_right_eq : splitChild? row10459Orientation.signs box10459_6_gram4_run0 0 0 3 4 (69739781796523) true = box10459_6_gram4_right := by decide +kernel

private def box10459_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram4_left.bind (run row10459Orientation.signs 32 0x42b0b4a0b2a0b4804270a0b8b4a8b0a872a542a5a25442a3b052b271a2b0ba804270a840b740a0b8b0a8b184a0435043b052b271b4a04380a840b7402130b4a8b0a8a397b184537450749354b4a3718370838743a04370435043b052b27180314380a840b740874032402130b3a8b0a8a397b184537450749354b4a37083874381437143a04380437043438042703240421053744083804370435340))).map Grid.toRows)
private def box10459_6_gram5_run0 : Option (Grid 12) := box10459_6_gram5_run0Rows.map Grid.ofRows
private theorem box10459_6_gram5_run0_eq : (box10459_6_gram4_left.bind (run row10459Orientation.signs 32 0x42b0b4a0b2a0b4804270a0b8b4a8b0a872a542a5a25442a3b052b271a2b0ba804270a840b740a0b8b0a8b184a0435043b052b271b4a04380a840b7402130b4a8b0a8a397b184537450749354b4a3718370838743a04370435043b052b27180314380a840b740874032402130b3a8b0a8a397b184537450749354b4a37083874381437143a04380437043438042703240421053744083804370435340)) = box10459_6_gram5_run0 := by decide +kernel

private def box10459_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram5_run0.bind (run row10459Orientation.signs 32 0x42b0b4a0b2a0b4804270a0b8b4a8b0a872a542a5a25442a3b052b271a2b0ba804270a840b740a0b8b0a8b184a0435043b052b271b4a04380a840b7402130b4a8b0a8a397b184537450749354b4a3718370838743a04370435043b052))).map Grid.toRows)
private def box10459_6_gram5_run32 : Option (Grid 12) := box10459_6_gram5_run32Rows.map Grid.ofRows
private theorem box10459_6_gram5_run32_eq : (box10459_6_gram5_run0.bind (run row10459Orientation.signs 32 0x42b0b4a0b2a0b4804270a0b8b4a8b0a872a542a5a25442a3b052b271a2b0ba804270a840b740a0b8b0a8b184a0435043b052b271b4a04380a840b7402130b4a8b0a8a397b184537450749354b4a3718370838743a04370435043b052)) = box10459_6_gram5_run32 := by decide +kernel

private def box10459_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram5_run32.bind (run row10459Orientation.signs 14 0x42b0b4a0b2a0b4804270a0b8b4a8b0a872a542a5a25442a3b052b271))).map Grid.toRows)
private def box10459_6_gram5_run64 : Option (Grid 12) := box10459_6_gram5_run64Rows.map Grid.ofRows
private theorem box10459_6_gram5_run64_eq : (box10459_6_gram5_run32.bind (run row10459Orientation.signs 14 0x42b0b4a0b2a0b4804270a0b8b4a8b0a872a542a5a25442a3b052b271)) = box10459_6_gram5_run64 := by decide +kernel

private theorem box10459_6_gram5_run : box10459_6_gram4_left.bind (run row10459Orientation.signs 78 0x42b0b4a0b2a0b4804270a0b8b4a8b0a872a542a5a25442a3b052b271a2b0ba804270a840b740a0b8b0a8b184a0435043b052b271b4a04380a840b7402130b4a8b0a8a397b184537450749354b4a3718370838743a04370435043b052b27180314380a840b740874032402130b3a8b0a8a397b184537450749354b4a37083874381437143a04380437043438042703240421053744083804370435340) = box10459_6_gram5_run64 :=
  run_from_eq row10459Orientation.signs 32 46 0x42b0b4a0b2a0b4804270a0b8b4a8b0a872a542a5a25442a3b052b271a2b0ba804270a840b740a0b8b0a8b184a0435043b052b271b4a04380a840b7402130b4a8b0a8a397b184537450749354b4a3718370838743a04370435043b052b27180314380a840b740874032402130b3a8b0a8a397b184537450749354b4a37083874381437143a04380437043438042703240421053744083804370435340 box10459_6_gram5_run0_eq (run_from_eq row10459Orientation.signs 32 14 0x42b0b4a0b2a0b4804270a0b8b4a8b0a872a542a5a25442a3b052b271a2b0ba804270a840b740a0b8b0a8b184a0435043b052b271b4a04380a840b7402130b4a8b0a8a397b184537450749354b4a3718370838743a04370435043b052 box10459_6_gram5_run32_eq (box10459_6_gram5_run64_eq))

def box10459_6_gram5 : Tree 12 := .close 78 0x42b0b4a0b2a0b4804270a0b8b4a8b0a872a542a5a25442a3b052b271a2b0ba804270a840b740a0b8b0a8b184a0435043b052b271b4a04380a840b7402130b4a8b0a8a397b184537450749354b4a3718370838743a04370435043b052b27180314380a840b740874032402130b3a8b0a8a397b184537450749354b4a37083874381437143a04380437043438042703240421053744083804370435340
private theorem box10459_6_gram5_checked : box10459_6_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box10459_6_gram5_run (by decide +kernel)

private def box10459_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram4_right.bind (run row10459Orientation.signs 13 0x32404210b05253405043b0845374b4a3a1838143a04380434031))).map Grid.toRows)
private def box10459_6_gram6_run0 : Option (Grid 12) := box10459_6_gram6_run0Rows.map Grid.ofRows
private theorem box10459_6_gram6_run0_eq : (box10459_6_gram4_right.bind (run row10459Orientation.signs 13 0x32404210b05253405043b0845374b4a3a1838143a04380434031)) = box10459_6_gram6_run0 := by decide +kernel

private theorem box10459_6_gram6_run : box10459_6_gram4_right.bind (run row10459Orientation.signs 13 0x32404210b05253405043b0845374b4a3a1838143a04380434031) = box10459_6_gram6_run0 :=
  box10459_6_gram6_run0_eq

private def box10459_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_6_gram6_run0 0 0 4 7 (-98418559190403) false).map Grid.toRows)
private def box10459_6_gram6_left : Option (Grid 12) := box10459_6_gram6_leftRows.map Grid.ofRows
private theorem box10459_6_gram6_left_eq : splitChild? row10459Orientation.signs box10459_6_gram6_run0 0 0 4 7 (-98418559190403) false = box10459_6_gram6_left := by decide +kernel

private def box10459_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_6_gram6_run0 0 0 4 7 (-98418559190403) true).map Grid.toRows)
private def box10459_6_gram6_right : Option (Grid 12) := box10459_6_gram6_rightRows.map Grid.ofRows
private theorem box10459_6_gram6_right_eq : splitChild? row10459Orientation.signs box10459_6_gram6_run0 0 0 4 7 (-98418559190403) true = box10459_6_gram6_right := by decide +kernel

private def box10459_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram6_left.bind (run row10459Orientation.signs 28 0x408242718231423121303210218782b5b2a3874085403240213054a774a55074a25482547032423185403240421054a74273874370432130))).map Grid.toRows)
private def box10459_6_gram7_run0 : Option (Grid 12) := box10459_6_gram7_run0Rows.map Grid.ofRows
private theorem box10459_6_gram7_run0_eq : (box10459_6_gram6_left.bind (run row10459Orientation.signs 28 0x408242718231423121303210218782b5b2a3874085403240213054a774a55074a25482547032423185403240421054a74273874370432130)) = box10459_6_gram7_run0 := by decide +kernel

private theorem box10459_6_gram7_run : box10459_6_gram6_left.bind (run row10459Orientation.signs 28 0x408242718231423121303210218782b5b2a3874085403240213054a774a55074a25482547032423185403240421054a74273874370432130) = box10459_6_gram7_run0 :=
  box10459_6_gram7_run0_eq

def box10459_6_gram7 : Tree 12 := .close 28 0x408242718231423121303210218782b5b2a3874085403240213054a774a55074a25482547032423185403240421054a74273874370432130
private theorem box10459_6_gram7_checked : box10459_6_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box10459_6_gram7_run (by decide +kernel)

private def box10459_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram6_right.bind (run row10459Orientation.signs 32 0xb0a5b0525042b27142a0b1a0ba80a840213080baa0b8b052b271a2b0a280a84032402130a0b882b5b184b2a3b052b2714271b4a032402130b4a8b3a8b0a8a397b795b184a17450749354a254825471838743b0524271b4a0a840874085403240b0a895a754a7a9745374a07450747143704342712130))).map Grid.toRows)
private def box10459_6_gram8_run0 : Option (Grid 12) := box10459_6_gram8_run0Rows.map Grid.ofRows
private theorem box10459_6_gram8_run0_eq : (box10459_6_gram6_right.bind (run row10459Orientation.signs 32 0xb0a5b0525042b27142a0b1a0ba80a840213080baa0b8b052b271a2b0a280a84032402130a0b882b5b184b2a3b052b2714271b4a032402130b4a8b3a8b0a8a397b795b184a17450749354a254825471838743b0524271b4a0a840874085403240b0a895a754a7a9745374a07450747143704342712130)) = box10459_6_gram8_run0 := by decide +kernel

private def box10459_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram8_run0.bind (run row10459Orientation.signs 27 0xb0a5b0525042b27142a0b1a0ba80a840213080baa0b8b052b271a2b0a280a84032402130a0b882b5b184b2a3b052b2714271b4a03240))).map Grid.toRows)
private def box10459_6_gram8_run32 : Option (Grid 12) := box10459_6_gram8_run32Rows.map Grid.ofRows
private theorem box10459_6_gram8_run32_eq : (box10459_6_gram8_run0.bind (run row10459Orientation.signs 27 0xb0a5b0525042b27142a0b1a0ba80a840213080baa0b8b052b271a2b0a280a84032402130a0b882b5b184b2a3b052b2714271b4a03240)) = box10459_6_gram8_run32 := by decide +kernel

private theorem box10459_6_gram8_run : box10459_6_gram6_right.bind (run row10459Orientation.signs 59 0xb0a5b0525042b27142a0b1a0ba80a840213080baa0b8b052b271a2b0a280a84032402130a0b882b5b184b2a3b052b2714271b4a032402130b4a8b3a8b0a8a397b795b184a17450749354a254825471838743b0524271b4a0a840874085403240b0a895a754a7a9745374a07450747143704342712130) = box10459_6_gram8_run32 :=
  run_from_eq row10459Orientation.signs 32 27 0xb0a5b0525042b27142a0b1a0ba80a840213080baa0b8b052b271a2b0a280a84032402130a0b882b5b184b2a3b052b2714271b4a032402130b4a8b3a8b0a8a397b795b184a17450749354a254825471838743b0524271b4a0a840874085403240b0a895a754a7a9745374a07450747143704342712130 box10459_6_gram8_run0_eq (box10459_6_gram8_run32_eq)

def box10459_6_gram8 : Tree 12 := .close 59 0xb0a5b0525042b27142a0b1a0ba80a840213080baa0b8b052b271a2b0a280a84032402130a0b882b5b184b2a3b052b2714271b4a032402130b4a8b3a8b0a8a397b795b184a17450749354a254825471838743b0524271b4a0a840874085403240b0a895a754a7a9745374a07450747143704342712130
private theorem box10459_6_gram8_checked : box10459_6_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box10459_6_gram8_run (by decide +kernel)

def box10459_6_gram6 : Tree 12 := .split 13 0x32404210b05253405043b0845374b4a3a1838143a04380434031 4 7 (-98418559190403) box10459_6_gram7 box10459_6_gram8
private theorem box10459_6_gram6_checked : box10459_6_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_6_gram6_run box10459_6_gram6_left_eq box10459_6_gram6_right_eq box10459_6_gram7_checked box10459_6_gram8_checked

def box10459_6_gram4 : Tree 12 := .split 5 0xa054705495a754a7a974 3 4 (69739781796523) box10459_6_gram5 box10459_6_gram6
private theorem box10459_6_gram4_checked : box10459_6_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_6_gram4_run box10459_6_gram4_left_eq box10459_6_gram4_right_eq box10459_6_gram5_checked box10459_6_gram6_checked

private def box10459_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram3_right.bind (run row10459Orientation.signs 18 0xb795749553748740b3a895a7a397a9749354704395a77495a9745374a054705453405497))).map Grid.toRows)
private def box10459_6_gram9_run0 : Option (Grid 12) := box10459_6_gram9_run0Rows.map Grid.ofRows
private theorem box10459_6_gram9_run0_eq : (box10459_6_gram3_right.bind (run row10459Orientation.signs 18 0xb795749553748740b3a895a7a397a9749354704395a77495a9745374a054705453405497)) = box10459_6_gram9_run0 := by decide +kernel

private theorem box10459_6_gram9_run : box10459_6_gram3_right.bind (run row10459Orientation.signs 18 0xb795749553748740b3a895a7a397a9749354704395a77495a9745374a054705453405497) = box10459_6_gram9_run0 :=
  box10459_6_gram9_run0_eq

private def box10459_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_6_gram9_run0 0 0 3 4 (69739781796523) false).map Grid.toRows)
private def box10459_6_gram9_left : Option (Grid 12) := box10459_6_gram9_leftRows.map Grid.ofRows
private theorem box10459_6_gram9_left_eq : splitChild? row10459Orientation.signs box10459_6_gram9_run0 0 0 3 4 (69739781796523) false = box10459_6_gram9_left := by decide +kernel

private def box10459_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_6_gram9_run0 0 0 3 4 (69739781796523) true).map Grid.toRows)
private def box10459_6_gram9_right : Option (Grid 12) := box10459_6_gram9_rightRows.map Grid.ofRows
private theorem box10459_6_gram9_right_eq : splitChild? row10459Orientation.signs box10459_6_gram9_run0 0 0 3 4 (69739781796523) true = box10459_6_gram9_right := by decide +kernel

private def box10459_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram9_left.bind (run row10459Orientation.signs 16 0xb052b2712170b0a8b184b084a0745074718370834083b45387438143a0437043))).map Grid.toRows)
private def box10459_6_gram10_run0 : Option (Grid 12) := box10459_6_gram10_run0Rows.map Grid.ofRows
private theorem box10459_6_gram10_run0_eq : (box10459_6_gram9_left.bind (run row10459Orientation.signs 16 0xb052b2712170b0a8b184b084a0745074718370834083b45387438143a0437043)) = box10459_6_gram10_run0 := by decide +kernel

private theorem box10459_6_gram10_run : box10459_6_gram9_left.bind (run row10459Orientation.signs 16 0xb052b2712170b0a8b184b084a0745074718370834083b45387438143a0437043) = box10459_6_gram10_run0 :=
  box10459_6_gram10_run0_eq

def box10459_6_gram10 : Tree 12 := .close 16 0xb052b2712170b0a8b184b084a0745074718370834083b45387438143a0437043
private theorem box10459_6_gram10_checked : box10459_6_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box10459_6_gram10_run (by decide +kernel)

private def box10459_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram9_right.bind (run row10459Orientation.signs 22 0xa840a83080baa0b8b052b2712170a840a397b184b084a074507493547183b45387438143a043804370434031))).map Grid.toRows)
private def box10459_6_gram11_run0 : Option (Grid 12) := box10459_6_gram11_run0Rows.map Grid.ofRows
private theorem box10459_6_gram11_run0_eq : (box10459_6_gram9_right.bind (run row10459Orientation.signs 22 0xa840a83080baa0b8b052b2712170a840a397b184b084a074507493547183b45387438143a043804370434031)) = box10459_6_gram11_run0 := by decide +kernel

private theorem box10459_6_gram11_run : box10459_6_gram9_right.bind (run row10459Orientation.signs 22 0xa840a83080baa0b8b052b2712170a840a397b184b084a074507493547183b45387438143a043804370434031) = box10459_6_gram11_run0 :=
  box10459_6_gram11_run0_eq

def box10459_6_gram11 : Tree 12 := .close 22 0xa840a83080baa0b8b052b2712170a840a397b184b084a074507493547183b45387438143a043804370434031
private theorem box10459_6_gram11_checked : box10459_6_gram11.checkToFrom row10459Orientation.signs (fun _ => false) box10459_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box10459_6_gram11_run (by decide +kernel)

def box10459_6_gram9 : Tree 12 := .split 18 0xb795749553748740b3a895a7a397a9749354704395a77495a9745374a054705453405497 3 4 (69739781796523) box10459_6_gram10 box10459_6_gram11
private theorem box10459_6_gram9_checked : box10459_6_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box10459_6_gram9_run box10459_6_gram9_left_eq box10459_6_gram9_right_eq box10459_6_gram10_checked box10459_6_gram11_checked

def box10459_6_gram3 : Tree 12 := .split 3 0x403143804031 4 7 (-79301274180580) box10459_6_gram4 box10459_6_gram9
private theorem box10459_6_gram3_checked : box10459_6_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_6_gram3_run box10459_6_gram3_left_eq box10459_6_gram3_right_eq box10459_6_gram4_checked box10459_6_gram9_checked

private def box10459_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram2_right.bind (run row10459Orientation.signs 32 0xb09690a4b084a0438043a0b26072b432b97142314031b72142a0b940b2403240b1402130b4204310b4a8b3a8b1a8b0a890a4a974a2b3b2a342a3a243a04380437043b05242314031a2b0a8403240a14021304310b3a8b0a8b2a3b183a2438143a04380435043b05242314031a840324021304310539793a4b2a3a243a04380435043a041423140313240213043104210539793a4a183814340313270431042a3704340314310))).map Grid.toRows)
private def box10459_6_gram12_run0 : Option (Grid 12) := box10459_6_gram12_run0Rows.map Grid.ofRows
private theorem box10459_6_gram12_run0_eq : (box10459_6_gram2_right.bind (run row10459Orientation.signs 32 0xb09690a4b084a0438043a0b26072b432b97142314031b72142a0b940b2403240b1402130b4204310b4a8b3a8b1a8b0a890a4a974a2b3b2a342a3a243a04380437043b05242314031a2b0a8403240a14021304310b3a8b0a8b2a3b183a2438143a04380435043b05242314031a840324021304310539793a4b2a3a243a04380435043a041423140313240213043104210539793a4a183814340313270431042a3704340314310)) = box10459_6_gram12_run0 := by decide +kernel

private def box10459_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram12_run0.bind (run row10459Orientation.signs 32 0xb09690a4b084a0438043a0b26072b432b97142314031b72142a0b940b2403240b1402130b4204310b4a8b3a8b1a8b0a890a4a974a2b3b2a342a3a243a04380437043b05242314031a2b0a8403240a14021304310b3a8b0a8b2a3b183a2438143a04380435043))).map Grid.toRows)
private def box10459_6_gram12_run32 : Option (Grid 12) := box10459_6_gram12_run32Rows.map Grid.ofRows
private theorem box10459_6_gram12_run32_eq : (box10459_6_gram12_run0.bind (run row10459Orientation.signs 32 0xb09690a4b084a0438043a0b26072b432b97142314031b72142a0b940b2403240b1402130b4204310b4a8b3a8b1a8b0a890a4a974a2b3b2a342a3a243a04380437043b05242314031a2b0a8403240a14021304310b3a8b0a8b2a3b183a2438143a04380435043)) = box10459_6_gram12_run32 := by decide +kernel

private def box10459_6_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_6_gram12_run32.bind (run row10459Orientation.signs 19 0xb09690a4b084a0438043a0b26072b432b97142314031b72142a0b940b2403240b1402130b420))).map Grid.toRows)
private def box10459_6_gram12_run64 : Option (Grid 12) := box10459_6_gram12_run64Rows.map Grid.ofRows
private theorem box10459_6_gram12_run64_eq : (box10459_6_gram12_run32.bind (run row10459Orientation.signs 19 0xb09690a4b084a0438043a0b26072b432b97142314031b72142a0b940b2403240b1402130b420)) = box10459_6_gram12_run64 := by decide +kernel

private theorem box10459_6_gram12_run : box10459_6_gram2_right.bind (run row10459Orientation.signs 83 0xb09690a4b084a0438043a0b26072b432b97142314031b72142a0b940b2403240b1402130b4204310b4a8b3a8b1a8b0a890a4a974a2b3b2a342a3a243a04380437043b05242314031a2b0a8403240a14021304310b3a8b0a8b2a3b183a2438143a04380435043b05242314031a840324021304310539793a4b2a3a243a04380435043a041423140313240213043104210539793a4a183814340313270431042a3704340314310) = box10459_6_gram12_run64 :=
  run_from_eq row10459Orientation.signs 32 51 0xb09690a4b084a0438043a0b26072b432b97142314031b72142a0b940b2403240b1402130b4204310b4a8b3a8b1a8b0a890a4a974a2b3b2a342a3a243a04380437043b05242314031a2b0a8403240a14021304310b3a8b0a8b2a3b183a2438143a04380435043b05242314031a840324021304310539793a4b2a3a243a04380435043a041423140313240213043104210539793a4a183814340313270431042a3704340314310 box10459_6_gram12_run0_eq (run_from_eq row10459Orientation.signs 32 19 0xb09690a4b084a0438043a0b26072b432b97142314031b72142a0b940b2403240b1402130b4204310b4a8b3a8b1a8b0a890a4a974a2b3b2a342a3a243a04380437043b05242314031a2b0a8403240a14021304310b3a8b0a8b2a3b183a2438143a04380435043 box10459_6_gram12_run32_eq (box10459_6_gram12_run64_eq))

def box10459_6_gram12 : Tree 12 := .close 83 0xb09690a4b084a0438043a0b26072b432b97142314031b72142a0b940b2403240b1402130b4204310b4a8b3a8b1a8b0a890a4a974a2b3b2a342a3a243a04380437043b05242314031a2b0a8403240a14021304310b3a8b0a8b2a3b183a2438143a04380435043b05242314031a840324021304310539793a4b2a3a243a04380435043a041423140313240213043104210539793a4a183814340313270431042a3704340314310
private theorem box10459_6_gram12_checked : box10459_6_gram12.checkToFrom row10459Orientation.signs (fun _ => false) box10459_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_6_gram12_run (by decide +kernel)

def box10459_6_gram2 : Tree 12 := .split 12 0x74954031431054a740314380431040314380431040314380 3 4 (92782524585318) box10459_6_gram3 box10459_6_gram12
private theorem box10459_6_gram2_checked : box10459_6_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_6_gram2_run box10459_6_gram2_left_eq box10459_6_gram2_right_eq box10459_6_gram3_checked box10459_6_gram12_checked

def box10459_6_gram0 : Tree 12 := .split 6 0xb0832130b3a8429692763270 4 7 (-117535844200226) box10459_6_gram1 box10459_6_gram2
private theorem box10459_6_gram0_checked : box10459_6_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_6_start = true :=
  Tree.checkToFrom_split_eq box10459_6_gram0_run box10459_6_gram0_left_eq box10459_6_gram0_right_eq box10459_6_gram1_checked box10459_6_gram2_checked

def box10459_6 : CoherenceTree 12 := .box box10459_6_gram0

theorem box10459_6_checked : box10459_6.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box10459_6_gram0)
    box10459_6_start_eq box10459_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
