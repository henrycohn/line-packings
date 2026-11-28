module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box13283_13_start : Option (Grid 12) := box13283_13_startRows.map Grid.ofRows
private theorem box13283_13_start_eq : (some (angleStart row13283Pattern row13283Cuts (208590549928640, 208959985835573))) = box13283_13_start := by decide +kernel

private def box13283_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_start.bind (run row13283Orientation.signs 8 0x213032102130321064b9428521303210))).map Grid.toRows)
private def box13283_13_gram0_run0 : Option (Grid 12) := box13283_13_gram0_run0Rows.map Grid.ofRows
private theorem box13283_13_gram0_run0_eq : (box13283_13_start.bind (run row13283Orientation.signs 8 0x213032102130321064b9428521303210)) = box13283_13_gram0_run0 := by decide +kernel

private theorem box13283_13_gram0_run : box13283_13_start.bind (run row13283Orientation.signs 8 0x213032102130321064b9428521303210) = box13283_13_gram0_run0 :=
  box13283_13_gram0_run0_eq

private def box13283_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram0_run0 0 0 4 5 (118321138968950) false).map Grid.toRows)
private def box13283_13_gram0_left : Option (Grid 12) := box13283_13_gram0_leftRows.map Grid.ofRows
private theorem box13283_13_gram0_left_eq : splitChild? row13283Orientation.signs box13283_13_gram0_run0 0 0 4 5 (118321138968950) false = box13283_13_gram0_left := by decide +kernel

private def box13283_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram0_run0 0 0 4 5 (118321138968950) true).map Grid.toRows)
private def box13283_13_gram0_right : Option (Grid 12) := box13283_13_gram0_rightRows.map Grid.ofRows
private theorem box13283_13_gram0_right_eq : splitChild? row13283Orientation.signs box13283_13_gram0_run0 0 0 4 5 (118321138968950) true = box13283_13_gram0_right := by decide +kernel

private theorem box13283_13_gram1_run : box13283_13_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_13_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_13_gram0_left

private def box13283_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram0_left 0 0 4 6 (-115210183657350) false).map Grid.toRows)
private def box13283_13_gram1_left : Option (Grid 12) := box13283_13_gram1_leftRows.map Grid.ofRows
private theorem box13283_13_gram1_left_eq : splitChild? row13283Orientation.signs box13283_13_gram0_left 0 0 4 6 (-115210183657350) false = box13283_13_gram1_left := by decide +kernel

private def box13283_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram0_left 0 0 4 6 (-115210183657350) true).map Grid.toRows)
private def box13283_13_gram1_right : Option (Grid 12) := box13283_13_gram1_rightRows.map Grid.ofRows
private theorem box13283_13_gram1_right_eq : splitChild? row13283Orientation.signs box13283_13_gram0_left 0 0 4 6 (-115210183657350) true = box13283_13_gram1_right := by decide +kernel

private def box13283_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_13_gram2_run0 : Option (Grid 12) := box13283_13_gram2_run0Rows.map Grid.ofRows
private theorem box13283_13_gram2_run0_eq : (box13283_13_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_13_gram2_run0 := by decide +kernel

private theorem box13283_13_gram2_run : box13283_13_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_13_gram2_run0 :=
  box13283_13_gram2_run0_eq

private def box13283_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram2_run0 0 0 4 5 (73001715535639) false).map Grid.toRows)
private def box13283_13_gram2_left : Option (Grid 12) := box13283_13_gram2_leftRows.map Grid.ofRows
private theorem box13283_13_gram2_left_eq : splitChild? row13283Orientation.signs box13283_13_gram2_run0 0 0 4 5 (73001715535639) false = box13283_13_gram2_left := by decide +kernel

private def box13283_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram2_run0 0 0 4 5 (73001715535639) true).map Grid.toRows)
private def box13283_13_gram2_right : Option (Grid 12) := box13283_13_gram2_rightRows.map Grid.ofRows
private theorem box13283_13_gram2_right_eq : splitChild? row13283Orientation.signs box13283_13_gram2_run0 0 0 4 5 (73001715535639) true = box13283_13_gram2_right := by decide +kernel

private theorem box13283_13_gram3_run : box13283_13_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_13_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_13_gram2_left

private def box13283_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram2_left 0 0 4 6 (-158974129434861) false).map Grid.toRows)
private def box13283_13_gram3_left : Option (Grid 12) := box13283_13_gram3_leftRows.map Grid.ofRows
private theorem box13283_13_gram3_left_eq : splitChild? row13283Orientation.signs box13283_13_gram2_left 0 0 4 6 (-158974129434861) false = box13283_13_gram3_left := by decide +kernel

private def box13283_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram2_left 0 0 4 6 (-158974129434861) true).map Grid.toRows)
private def box13283_13_gram3_right : Option (Grid 12) := box13283_13_gram3_rightRows.map Grid.ofRows
private theorem box13283_13_gram3_right_eq : splitChild? row13283Orientation.signs box13283_13_gram2_left 0 0 4 6 (-158974129434861) true = box13283_13_gram3_right := by decide +kernel

private def box13283_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram3_left.bind (run row13283Orientation.signs 28 0x9562924142802130321091b64285826561b4869461942194328484924371403191ba43b7b1a774b695a64265a9b495a4ba94ba64a9648654))).map Grid.toRows)
private def box13283_13_gram4_run0 : Option (Grid 12) := box13283_13_gram4_run0Rows.map Grid.ofRows
private theorem box13283_13_gram4_run0_eq : (box13283_13_gram3_left.bind (run row13283Orientation.signs 28 0x9562924142802130321091b64285826561b4869461942194328484924371403191ba43b7b1a774b695a64265a9b495a4ba94ba64a9648654)) = box13283_13_gram4_run0 := by decide +kernel

private theorem box13283_13_gram4_run : box13283_13_gram3_left.bind (run row13283Orientation.signs 28 0x9562924142802130321091b64285826561b4869461942194328484924371403191ba43b7b1a774b695a64265a9b495a4ba94ba64a9648654) = box13283_13_gram4_run0 :=
  box13283_13_gram4_run0_eq

def box13283_13_gram4 : Tree 12 := .close 28 0x9562924142802130321091b64285826561b4869461942194328484924371403191ba43b7b1a774b695a64265a9b495a4ba94ba64a9648654
private theorem box13283_13_gram4_checked : box13283_13_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_13_gram4_run (by decide +kernel)

private theorem box13283_13_gram5_run : box13283_13_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_13_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_13_gram3_right

private def box13283_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram3_right 0 0 4 5 (50342003818983) false).map Grid.toRows)
private def box13283_13_gram5_left : Option (Grid 12) := box13283_13_gram5_leftRows.map Grid.ofRows
private theorem box13283_13_gram5_left_eq : splitChild? row13283Orientation.signs box13283_13_gram3_right 0 0 4 5 (50342003818983) false = box13283_13_gram5_left := by decide +kernel

private def box13283_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram3_right 0 0 4 5 (50342003818983) true).map Grid.toRows)
private def box13283_13_gram5_right : Option (Grid 12) := box13283_13_gram5_rightRows.map Grid.ofRows
private theorem box13283_13_gram5_right_eq : splitChild? row13283Orientation.signs box13283_13_gram3_right 0 0 4 5 (50342003818983) true = box13283_13_gram5_right := by decide +kernel

private theorem box13283_13_gram6_run : box13283_13_gram5_left.bind (run row13283Orientation.signs 0 0x0) = box13283_13_gram5_left :=
  run_from_zero row13283Orientation.signs 0 box13283_13_gram5_left

private def box13283_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram5_left 0 0 4 6 (-137092156546106) false).map Grid.toRows)
private def box13283_13_gram6_left : Option (Grid 12) := box13283_13_gram6_leftRows.map Grid.ofRows
private theorem box13283_13_gram6_left_eq : splitChild? row13283Orientation.signs box13283_13_gram5_left 0 0 4 6 (-137092156546106) false = box13283_13_gram6_left := by decide +kernel

private def box13283_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram5_left 0 0 4 6 (-137092156546106) true).map Grid.toRows)
private def box13283_13_gram6_right : Option (Grid 12) := box13283_13_gram6_rightRows.map Grid.ofRows
private theorem box13283_13_gram6_right_eq : splitChild? row13283Orientation.signs box13283_13_gram5_left 0 0 4 6 (-137092156546106) true = box13283_13_gram6_right := by decide +kernel

private def box13283_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram6_left.bind (run row13283Orientation.signs 25 0x7043438284324310321042a621a6a29484924082428061b461948492408291bab1a774b642a6ba968496a2964265ba94a964))).map Grid.toRows)
private def box13283_13_gram7_run0 : Option (Grid 12) := box13283_13_gram7_run0Rows.map Grid.ofRows
private theorem box13283_13_gram7_run0_eq : (box13283_13_gram6_left.bind (run row13283Orientation.signs 25 0x7043438284324310321042a621a6a29484924082428061b461948492408291bab1a774b642a6ba968496a2964265ba94a964)) = box13283_13_gram7_run0 := by decide +kernel

private theorem box13283_13_gram7_run : box13283_13_gram6_left.bind (run row13283Orientation.signs 25 0x7043438284324310321042a621a6a29484924082428061b461948492408291bab1a774b642a6ba968496a2964265ba94a964) = box13283_13_gram7_run0 :=
  box13283_13_gram7_run0_eq

def box13283_13_gram7 : Tree 12 := .close 25 0x7043438284324310321042a621a6a29484924082428061b461948492408291bab1a774b642a6ba968496a2964265ba94a964
private theorem box13283_13_gram7_checked : box13283_13_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box13283_13_gram7_run (by decide +kernel)

private def box13283_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram6_right.bind (run row13283Orientation.signs 1 0x8496))).map Grid.toRows)
private def box13283_13_gram8_run0 : Option (Grid 12) := box13283_13_gram8_run0Rows.map Grid.ofRows
private theorem box13283_13_gram8_run0_eq : (box13283_13_gram6_right.bind (run row13283Orientation.signs 1 0x8496)) = box13283_13_gram8_run0 := by decide +kernel

private theorem box13283_13_gram8_run : box13283_13_gram6_right.bind (run row13283Orientation.signs 1 0x8496) = box13283_13_gram8_run0 :=
  box13283_13_gram8_run0_eq

private def box13283_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram8_run0 0 0 4 5 (39012147960655) false).map Grid.toRows)
private def box13283_13_gram8_left : Option (Grid 12) := box13283_13_gram8_leftRows.map Grid.ofRows
private theorem box13283_13_gram8_left_eq : splitChild? row13283Orientation.signs box13283_13_gram8_run0 0 0 4 5 (39012147960655) false = box13283_13_gram8_left := by decide +kernel

private def box13283_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram8_run0 0 0 4 5 (39012147960655) true).map Grid.toRows)
private def box13283_13_gram8_right : Option (Grid 12) := box13283_13_gram8_rightRows.map Grid.ofRows
private theorem box13283_13_gram8_right_eq : splitChild? row13283Orientation.signs box13283_13_gram8_run0 0 0 4 5 (39012147960655) true = box13283_13_gram8_right := by decide +kernel

private def box13283_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram8_left.bind (run row13283Orientation.signs 8 0x80658694865460525042428084204265))).map Grid.toRows)
private def box13283_13_gram9_run0 : Option (Grid 12) := box13283_13_gram9_run0Rows.map Grid.ofRows
private theorem box13283_13_gram9_run0_eq : (box13283_13_gram8_left.bind (run row13283Orientation.signs 8 0x80658694865460525042428084204265)) = box13283_13_gram9_run0 := by decide +kernel

private theorem box13283_13_gram9_run : box13283_13_gram8_left.bind (run row13283Orientation.signs 8 0x80658694865460525042428084204265) = box13283_13_gram9_run0 :=
  box13283_13_gram9_run0_eq

def box13283_13_gram9 : Tree 12 := .close 8 0x80658694865460525042428084204265
private theorem box13283_13_gram9_checked : box13283_13_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box13283_13_gram9_run (by decide +kernel)

private def box13283_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram8_right.bind (run row13283Orientation.signs 7 0x6498849686948654842042654285))).map Grid.toRows)
private def box13283_13_gram10_run0 : Option (Grid 12) := box13283_13_gram10_run0Rows.map Grid.ofRows
private theorem box13283_13_gram10_run0_eq : (box13283_13_gram8_right.bind (run row13283Orientation.signs 7 0x6498849686948654842042654285)) = box13283_13_gram10_run0 := by decide +kernel

private theorem box13283_13_gram10_run : box13283_13_gram8_right.bind (run row13283Orientation.signs 7 0x6498849686948654842042654285) = box13283_13_gram10_run0 :=
  box13283_13_gram10_run0_eq

def box13283_13_gram10 : Tree 12 := .close 7 0x6498849686948654842042654285
private theorem box13283_13_gram10_checked : box13283_13_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box13283_13_gram10_run (by decide +kernel)

def box13283_13_gram8 : Tree 12 := .split 1 0x8496 4 5 (39012147960655) box13283_13_gram9 box13283_13_gram10
private theorem box13283_13_gram8_checked : box13283_13_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box13283_13_gram8_run box13283_13_gram8_left_eq box13283_13_gram8_right_eq box13283_13_gram9_checked box13283_13_gram10_checked

def box13283_13_gram6 : Tree 12 := .split 0 0x0 4 6 (-137092156546106) box13283_13_gram7 box13283_13_gram8
private theorem box13283_13_gram6_checked : box13283_13_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box13283_13_gram6_run box13283_13_gram6_left_eq box13283_13_gram6_right_eq box13283_13_gram7_checked box13283_13_gram8_checked

private def box13283_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654))).map Grid.toRows)
private def box13283_13_gram11_run0 : Option (Grid 12) := box13283_13_gram11_run0Rows.map Grid.ofRows
private theorem box13283_13_gram11_run0_eq : (box13283_13_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654)) = box13283_13_gram11_run0 := by decide +kernel

private theorem box13283_13_gram11_run : box13283_13_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654) = box13283_13_gram11_run0 :=
  box13283_13_gram11_run0_eq

private def box13283_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram11_run0 0 0 4 6 (-137092156546106) false).map Grid.toRows)
private def box13283_13_gram11_left : Option (Grid 12) := box13283_13_gram11_leftRows.map Grid.ofRows
private theorem box13283_13_gram11_left_eq : splitChild? row13283Orientation.signs box13283_13_gram11_run0 0 0 4 6 (-137092156546106) false = box13283_13_gram11_left := by decide +kernel

private def box13283_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram11_run0 0 0 4 6 (-137092156546106) true).map Grid.toRows)
private def box13283_13_gram11_right : Option (Grid 12) := box13283_13_gram11_rightRows.map Grid.ofRows
private theorem box13283_13_gram11_right_eq : splitChild? row13283Orientation.signs box13283_13_gram11_run0 0 0 4 6 (-137092156546106) true = box13283_13_gram11_right := by decide +kernel

private def box13283_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram11_left.bind (run row13283Orientation.signs 19 0x421021a661b46194a2544082428091bab1a7ba96a5968496a2958265426595a4ba94a9648654))).map Grid.toRows)
private def box13283_13_gram12_run0 : Option (Grid 12) := box13283_13_gram12_run0Rows.map Grid.ofRows
private theorem box13283_13_gram12_run0_eq : (box13283_13_gram11_left.bind (run row13283Orientation.signs 19 0x421021a661b46194a2544082428091bab1a7ba96a5968496a2958265426595a4ba94a9648654)) = box13283_13_gram12_run0 := by decide +kernel

private theorem box13283_13_gram12_run : box13283_13_gram11_left.bind (run row13283Orientation.signs 19 0x421021a661b46194a2544082428091bab1a7ba96a5968496a2958265426595a4ba94a9648654) = box13283_13_gram12_run0 :=
  box13283_13_gram12_run0_eq

def box13283_13_gram12 : Tree 12 := .close 19 0x421021a661b46194a2544082428091bab1a7ba96a5968496a2958265426595a4ba94a9648654
private theorem box13283_13_gram12_checked : box13283_13_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box13283_13_gram12_run (by decide +kernel)

private def box13283_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram11_right.bind (run row13283Orientation.signs 17 0x91529542914251424280213092a642a6a2943284849240314280431040828496a964))).map Grid.toRows)
private def box13283_13_gram13_run0 : Option (Grid 12) := box13283_13_gram13_run0Rows.map Grid.ofRows
private theorem box13283_13_gram13_run0_eq : (box13283_13_gram11_right.bind (run row13283Orientation.signs 17 0x91529542914251424280213092a642a6a2943284849240314280431040828496a964)) = box13283_13_gram13_run0 := by decide +kernel

private theorem box13283_13_gram13_run : box13283_13_gram11_right.bind (run row13283Orientation.signs 17 0x91529542914251424280213092a642a6a2943284849240314280431040828496a964) = box13283_13_gram13_run0 :=
  box13283_13_gram13_run0_eq

def box13283_13_gram13 : Tree 12 := .close 17 0x91529542914251424280213092a642a6a2943284849240314280431040828496a964
private theorem box13283_13_gram13_checked : box13283_13_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box13283_13_gram13_run (by decide +kernel)

def box13283_13_gram11 : Tree 12 := .split 3 0x428542658654 4 6 (-137092156546106) box13283_13_gram12 box13283_13_gram13
private theorem box13283_13_gram11_checked : box13283_13_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_13_gram11_run box13283_13_gram11_left_eq box13283_13_gram11_right_eq box13283_13_gram12_checked box13283_13_gram13_checked

def box13283_13_gram5 : Tree 12 := .split 0 0x0 4 5 (50342003818983) box13283_13_gram6 box13283_13_gram11
private theorem box13283_13_gram5_checked : box13283_13_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_13_gram5_run box13283_13_gram5_left_eq box13283_13_gram5_right_eq box13283_13_gram6_checked box13283_13_gram11_checked

def box13283_13_gram3 : Tree 12 := .split 0 0x0 4 6 (-158974129434861) box13283_13_gram4 box13283_13_gram5
private theorem box13283_13_gram3_checked : box13283_13_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_13_gram3_run box13283_13_gram3_left_eq box13283_13_gram3_right_eq box13283_13_gram4_checked box13283_13_gram5_checked

private def box13283_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram2_right.bind (run row13283Orientation.signs 13 0x32102194328491848492428043104082849664a5428542658654))).map Grid.toRows)
private def box13283_13_gram14_run0 : Option (Grid 12) := box13283_13_gram14_run0Rows.map Grid.ofRows
private theorem box13283_13_gram14_run0_eq : (box13283_13_gram2_right.bind (run row13283Orientation.signs 13 0x32102194328491848492428043104082849664a5428542658654)) = box13283_13_gram14_run0 := by decide +kernel

private theorem box13283_13_gram14_run : box13283_13_gram2_right.bind (run row13283Orientation.signs 13 0x32102194328491848492428043104082849664a5428542658654) = box13283_13_gram14_run0 :=
  box13283_13_gram14_run0_eq

def box13283_13_gram14 : Tree 12 := .close 13 0x32102194328491848492428043104082849664a5428542658654
private theorem box13283_13_gram14_checked : box13283_13_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box13283_13_gram14_run (by decide +kernel)

def box13283_13_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (73001715535639) box13283_13_gram3 box13283_13_gram14
private theorem box13283_13_gram2_checked : box13283_13_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_13_gram2_run box13283_13_gram2_left_eq box13283_13_gram2_right_eq box13283_13_gram3_checked box13283_13_gram14_checked

private theorem box13283_13_gram15_run : box13283_13_gram1_right.bind (run row13283Orientation.signs 0 0x0) = box13283_13_gram1_right :=
  run_from_zero row13283Orientation.signs 0 box13283_13_gram1_right

private def box13283_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram1_right 0 0 4 5 (73001715535639) false).map Grid.toRows)
private def box13283_13_gram15_left : Option (Grid 12) := box13283_13_gram15_leftRows.map Grid.ofRows
private theorem box13283_13_gram15_left_eq : splitChild? row13283Orientation.signs box13283_13_gram1_right 0 0 4 5 (73001715535639) false = box13283_13_gram15_left := by decide +kernel

private def box13283_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram1_right 0 0 4 5 (73001715535639) true).map Grid.toRows)
private def box13283_13_gram15_right : Option (Grid 12) := box13283_13_gram15_rightRows.map Grid.ofRows
private theorem box13283_13_gram15_right_eq : splitChild? row13283Orientation.signs box13283_13_gram1_right 0 0 4 5 (73001715535639) true = box13283_13_gram15_right := by decide +kernel

private theorem box13283_13_gram16_run : box13283_13_gram15_left.bind (run row13283Orientation.signs 0 0x0) = box13283_13_gram15_left :=
  run_from_zero row13283Orientation.signs 0 box13283_13_gram15_left

private def box13283_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram15_left 0 0 4 6 (-71446237879839) false).map Grid.toRows)
private def box13283_13_gram16_left : Option (Grid 12) := box13283_13_gram16_leftRows.map Grid.ofRows
private theorem box13283_13_gram16_left_eq : splitChild? row13283Orientation.signs box13283_13_gram15_left 0 0 4 6 (-71446237879839) false = box13283_13_gram16_left := by decide +kernel

private def box13283_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram15_left 0 0 4 6 (-71446237879839) true).map Grid.toRows)
private def box13283_13_gram16_right : Option (Grid 12) := box13283_13_gram16_rightRows.map Grid.ofRows
private theorem box13283_13_gram16_right_eq : splitChild? row13283Orientation.signs box13283_13_gram15_left 0 0 4 6 (-71446237879839) true = box13283_13_gram16_right := by decide +kernel

private def box13283_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram16_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_13_gram17_run0 : Option (Grid 12) := box13283_13_gram17_run0Rows.map Grid.ofRows
private theorem box13283_13_gram17_run0_eq : (box13283_13_gram16_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_13_gram17_run0 := by decide +kernel

private theorem box13283_13_gram17_run : box13283_13_gram16_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_13_gram17_run0 :=
  box13283_13_gram17_run0_eq

private def box13283_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram17_run0 0 0 4 5 (50342003818983) false).map Grid.toRows)
private def box13283_13_gram17_left : Option (Grid 12) := box13283_13_gram17_leftRows.map Grid.ofRows
private theorem box13283_13_gram17_left_eq : splitChild? row13283Orientation.signs box13283_13_gram17_run0 0 0 4 5 (50342003818983) false = box13283_13_gram17_left := by decide +kernel

private def box13283_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram17_run0 0 0 4 5 (50342003818983) true).map Grid.toRows)
private def box13283_13_gram17_right : Option (Grid 12) := box13283_13_gram17_rightRows.map Grid.ofRows
private theorem box13283_13_gram17_right_eq : splitChild? row13283Orientation.signs box13283_13_gram17_run0 0 0 4 5 (50342003818983) true = box13283_13_gram17_right := by decide +kernel

private def box13283_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram17_left.bind (run row13283Orientation.signs 1 0x95a4))).map Grid.toRows)
private def box13283_13_gram18_run0 : Option (Grid 12) := box13283_13_gram18_run0Rows.map Grid.ofRows
private theorem box13283_13_gram18_run0_eq : (box13283_13_gram17_left.bind (run row13283Orientation.signs 1 0x95a4)) = box13283_13_gram18_run0 := by decide +kernel

private theorem box13283_13_gram18_run : box13283_13_gram17_left.bind (run row13283Orientation.signs 1 0x95a4) = box13283_13_gram18_run0 :=
  box13283_13_gram18_run0_eq

private def box13283_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram18_run0 0 0 4 6 (-93328210768595) false).map Grid.toRows)
private def box13283_13_gram18_left : Option (Grid 12) := box13283_13_gram18_leftRows.map Grid.ofRows
private theorem box13283_13_gram18_left_eq : splitChild? row13283Orientation.signs box13283_13_gram18_run0 0 0 4 6 (-93328210768595) false = box13283_13_gram18_left := by decide +kernel

private def box13283_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram18_run0 0 0 4 6 (-93328210768595) true).map Grid.toRows)
private def box13283_13_gram18_right : Option (Grid 12) := box13283_13_gram18_rightRows.map Grid.ofRows
private theorem box13283_13_gram18_right_eq : splitChild? row13283Orientation.signs box13283_13_gram18_run0 0 0 4 6 (-93328210768595) true = box13283_13_gram18_right := by decide +kernel

private def box13283_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram18_left.bind (run row13283Orientation.signs 20 0x61945164403191a643a56194504291a6a59695a46194403191a6a5966194615451424265a9649564))).map Grid.toRows)
private def box13283_13_gram19_run0 : Option (Grid 12) := box13283_13_gram19_run0Rows.map Grid.ofRows
private theorem box13283_13_gram19_run0_eq : (box13283_13_gram18_left.bind (run row13283Orientation.signs 20 0x61945164403191a643a56194504291a6a59695a46194403191a6a5966194615451424265a9649564)) = box13283_13_gram19_run0 := by decide +kernel

private theorem box13283_13_gram19_run : box13283_13_gram18_left.bind (run row13283Orientation.signs 20 0x61945164403191a643a56194504291a6a59695a46194403191a6a5966194615451424265a9649564) = box13283_13_gram19_run0 :=
  box13283_13_gram19_run0_eq

private def box13283_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram19_run0 0 0 4 5 (39012147960655) false).map Grid.toRows)
private def box13283_13_gram19_left : Option (Grid 12) := box13283_13_gram19_leftRows.map Grid.ofRows
private theorem box13283_13_gram19_left_eq : splitChild? row13283Orientation.signs box13283_13_gram19_run0 0 0 4 5 (39012147960655) false = box13283_13_gram19_left := by decide +kernel

private def box13283_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram19_run0 0 0 4 5 (39012147960655) true).map Grid.toRows)
private def box13283_13_gram19_right : Option (Grid 12) := box13283_13_gram19_rightRows.map Grid.ofRows
private theorem box13283_13_gram19_right_eq : splitChild? row13283Orientation.signs box13283_13_gram19_run0 0 0 4 5 (39012147960655) true = box13283_13_gram19_right := by decide +kernel

private def box13283_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram19_left.bind (run row13283Orientation.signs 15 0x542050989065906260524052504290414031432121303210426521544052))).map Grid.toRows)
private def box13283_13_gram20_run0 : Option (Grid 12) := box13283_13_gram20_run0Rows.map Grid.ofRows
private theorem box13283_13_gram20_run0_eq : (box13283_13_gram19_left.bind (run row13283Orientation.signs 15 0x542050989065906260524052504290414031432121303210426521544052)) = box13283_13_gram20_run0 := by decide +kernel

private theorem box13283_13_gram20_run : box13283_13_gram19_left.bind (run row13283Orientation.signs 15 0x542050989065906260524052504290414031432121303210426521544052) = box13283_13_gram20_run0 :=
  box13283_13_gram20_run0_eq

def box13283_13_gram20 : Tree 12 := .close 15 0x542050989065906260524052504290414031432121303210426521544052
private theorem box13283_13_gram20_checked : box13283_13_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box13283_13_gram20_run (by decide +kernel)

private def box13283_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram19_right.bind (run row13283Orientation.signs 32 0x5120509890a6a085608521659065806595a451a4a1946194a85486546154a05490626052405251425042a0414031432184502130321091a6a896a5964265216595a4956451648654615451425042))).map Grid.toRows)
private def box13283_13_gram21_run0 : Option (Grid 12) := box13283_13_gram21_run0Rows.map Grid.ofRows
private theorem box13283_13_gram21_run0_eq : (box13283_13_gram19_right.bind (run row13283Orientation.signs 32 0x5120509890a6a085608521659065806595a451a4a1946194a85486546154a05490626052405251425042a0414031432184502130321091a6a896a5964265216595a4956451648654615451425042)) = box13283_13_gram21_run0 := by decide +kernel

private def box13283_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram21_run0.bind (run row13283Orientation.signs 7 0x5120509890a6a085608521659065))).map Grid.toRows)
private def box13283_13_gram21_run32 : Option (Grid 12) := box13283_13_gram21_run32Rows.map Grid.ofRows
private theorem box13283_13_gram21_run32_eq : (box13283_13_gram21_run0.bind (run row13283Orientation.signs 7 0x5120509890a6a085608521659065)) = box13283_13_gram21_run32 := by decide +kernel

private theorem box13283_13_gram21_run : box13283_13_gram19_right.bind (run row13283Orientation.signs 39 0x5120509890a6a085608521659065806595a451a4a1946194a85486546154a05490626052405251425042a0414031432184502130321091a6a896a5964265216595a4956451648654615451425042) = box13283_13_gram21_run32 :=
  run_from_eq row13283Orientation.signs 32 7 0x5120509890a6a085608521659065806595a451a4a1946194a85486546154a05490626052405251425042a0414031432184502130321091a6a896a5964265216595a4956451648654615451425042 box13283_13_gram21_run0_eq (box13283_13_gram21_run32_eq)

def box13283_13_gram21 : Tree 12 := .close 39 0x5120509890a6a085608521659065806595a451a4a1946194a85486546154a05490626052405251425042a0414031432184502130321091a6a896a5964265216595a4956451648654615451425042
private theorem box13283_13_gram21_checked : box13283_13_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box13283_13_gram21_run (by decide +kernel)

def box13283_13_gram19 : Tree 12 := .split 20 0x61945164403191a643a56194504291a6a59695a46194403191a6a5966194615451424265a9649564 4 5 (39012147960655) box13283_13_gram20 box13283_13_gram21
private theorem box13283_13_gram19_checked : box13283_13_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box13283_13_gram19_run box13283_13_gram19_left_eq box13283_13_gram19_right_eq box13283_13_gram20_checked box13283_13_gram21_checked

private def box13283_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram18_right.bind (run row13283Orientation.signs 16 0x5420509890656054906260525042904140314310915440525142504242659564))).map Grid.toRows)
private def box13283_13_gram22_run0 : Option (Grid 12) := box13283_13_gram22_run0Rows.map Grid.ofRows
private theorem box13283_13_gram22_run0_eq : (box13283_13_gram18_right.bind (run row13283Orientation.signs 16 0x5420509890656054906260525042904140314310915440525142504242659564)) = box13283_13_gram22_run0 := by decide +kernel

private theorem box13283_13_gram22_run : box13283_13_gram18_right.bind (run row13283Orientation.signs 16 0x5420509890656054906260525042904140314310915440525142504242659564) = box13283_13_gram22_run0 :=
  box13283_13_gram22_run0_eq

def box13283_13_gram22 : Tree 12 := .close 16 0x5420509890656054906260525042904140314310915440525142504242659564
private theorem box13283_13_gram22_checked : box13283_13_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box13283_13_gram22_run (by decide +kernel)

def box13283_13_gram18 : Tree 12 := .split 1 0x95a4 4 6 (-93328210768595) box13283_13_gram19 box13283_13_gram22
private theorem box13283_13_gram18_checked : box13283_13_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box13283_13_gram18_run box13283_13_gram18_left_eq box13283_13_gram18_right_eq box13283_13_gram19_checked box13283_13_gram22_checked

private def box13283_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram17_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4))).map Grid.toRows)
private def box13283_13_gram23_run0 : Option (Grid 12) := box13283_13_gram23_run0Rows.map Grid.ofRows
private theorem box13283_13_gram23_run0_eq : (box13283_13_gram17_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4)) = box13283_13_gram23_run0 := by decide +kernel

private theorem box13283_13_gram23_run : box13283_13_gram17_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4) = box13283_13_gram23_run0 :=
  box13283_13_gram23_run0_eq

private def box13283_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram23_run0 0 0 4 6 (-93328210768595) false).map Grid.toRows)
private def box13283_13_gram23_left : Option (Grid 12) := box13283_13_gram23_leftRows.map Grid.ofRows
private theorem box13283_13_gram23_left_eq : splitChild? row13283Orientation.signs box13283_13_gram23_run0 0 0 4 6 (-93328210768595) false = box13283_13_gram23_left := by decide +kernel

private def box13283_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram23_run0 0 0 4 6 (-93328210768595) true).map Grid.toRows)
private def box13283_13_gram23_right : Option (Grid 12) := box13283_13_gram23_rightRows.map Grid.ofRows
private theorem box13283_13_gram23_right_eq : splitChild? row13283Orientation.signs box13283_13_gram23_run0 0 0 4 6 (-93328210768595) true = box13283_13_gram23_right := by decide +kernel

private def box13283_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram23_left.bind (run row13283Orientation.signs 6 0x619491b4b15451424265a964))).map Grid.toRows)
private def box13283_13_gram24_run0 : Option (Grid 12) := box13283_13_gram24_run0Rows.map Grid.ofRows
private theorem box13283_13_gram24_run0_eq : (box13283_13_gram23_left.bind (run row13283Orientation.signs 6 0x619491b4b15451424265a964)) = box13283_13_gram24_run0 := by decide +kernel

private theorem box13283_13_gram24_run : box13283_13_gram23_left.bind (run row13283Orientation.signs 6 0x619491b4b15451424265a964) = box13283_13_gram24_run0 :=
  box13283_13_gram24_run0_eq

private def box13283_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram24_run0 0 0 4 5 (61671859677311) false).map Grid.toRows)
private def box13283_13_gram24_left : Option (Grid 12) := box13283_13_gram24_leftRows.map Grid.ofRows
private theorem box13283_13_gram24_left_eq : splitChild? row13283Orientation.signs box13283_13_gram24_run0 0 0 4 5 (61671859677311) false = box13283_13_gram24_left := by decide +kernel

private def box13283_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram24_run0 0 0 4 5 (61671859677311) true).map Grid.toRows)
private def box13283_13_gram24_right : Option (Grid 12) := box13283_13_gram24_rightRows.map Grid.ofRows
private theorem box13283_13_gram24_right_eq : splitChild? row13283Orientation.signs box13283_13_gram24_run0 0 0 4 5 (61671859677311) true = box13283_13_gram24_right := by decide +kernel

private def box13283_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram24_left.bind (run row13283Orientation.signs 32 0x609490849064806460544082506260524052504284324321428086508450213032105098849660852165906580656194956486546154906260525142504290414031432121308420321091a6426595a4615421545142))).map Grid.toRows)
private def box13283_13_gram25_run0 : Option (Grid 12) := box13283_13_gram25_run0Rows.map Grid.ofRows
private theorem box13283_13_gram25_run0_eq : (box13283_13_gram24_left.bind (run row13283Orientation.signs 32 0x609490849064806460544082506260524052504284324321428086508450213032105098849660852165906580656194956486546154906260525142504290414031432121308420321091a6426595a4615421545142)) = box13283_13_gram25_run0 := by decide +kernel

private def box13283_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram25_run0.bind (run row13283Orientation.signs 11 0x60949084906480646054408250626052405250428432))).map Grid.toRows)
private def box13283_13_gram25_run32 : Option (Grid 12) := box13283_13_gram25_run32Rows.map Grid.ofRows
private theorem box13283_13_gram25_run32_eq : (box13283_13_gram25_run0.bind (run row13283Orientation.signs 11 0x60949084906480646054408250626052405250428432)) = box13283_13_gram25_run32 := by decide +kernel

private theorem box13283_13_gram25_run : box13283_13_gram24_left.bind (run row13283Orientation.signs 43 0x609490849064806460544082506260524052504284324321428086508450213032105098849660852165906580656194956486546154906260525142504290414031432121308420321091a6426595a4615421545142) = box13283_13_gram25_run32 :=
  run_from_eq row13283Orientation.signs 32 11 0x609490849064806460544082506260524052504284324321428086508450213032105098849660852165906580656194956486546154906260525142504290414031432121308420321091a6426595a4615421545142 box13283_13_gram25_run0_eq (box13283_13_gram25_run32_eq)

def box13283_13_gram25 : Tree 12 := .close 43 0x609490849064806460544082506260524052504284324321428086508450213032105098849660852165906580656194956486546154906260525142504290414031432121308420321091a6426595a4615421545142
private theorem box13283_13_gram25_checked : box13283_13_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box13283_13_gram25_run (by decide +kernel)

private def box13283_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram24_right.bind (run row13283Orientation.signs 22 0x21808260813021308120321060858265806586948654215460525042403142808420849643a5426551a48654))).map Grid.toRows)
private def box13283_13_gram26_run0 : Option (Grid 12) := box13283_13_gram26_run0Rows.map Grid.ofRows
private theorem box13283_13_gram26_run0_eq : (box13283_13_gram24_right.bind (run row13283Orientation.signs 22 0x21808260813021308120321060858265806586948654215460525042403142808420849643a5426551a48654)) = box13283_13_gram26_run0 := by decide +kernel

private theorem box13283_13_gram26_run : box13283_13_gram24_right.bind (run row13283Orientation.signs 22 0x21808260813021308120321060858265806586948654215460525042403142808420849643a5426551a48654) = box13283_13_gram26_run0 :=
  box13283_13_gram26_run0_eq

def box13283_13_gram26 : Tree 12 := .close 22 0x21808260813021308120321060858265806586948654215460525042403142808420849643a5426551a48654
private theorem box13283_13_gram26_checked : box13283_13_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box13283_13_gram26_run (by decide +kernel)

def box13283_13_gram24 : Tree 12 := .split 6 0x619491b4b15451424265a964 4 5 (61671859677311) box13283_13_gram25 box13283_13_gram26
private theorem box13283_13_gram24_checked : box13283_13_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box13283_13_gram24_run box13283_13_gram24_left_eq box13283_13_gram24_right_eq box13283_13_gram25_checked box13283_13_gram26_checked

private def box13283_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram23_right.bind (run row13283Orientation.signs 32 0x40a6a09640964086908560858465906586948654a0546054908393829062605250428432a032425140314321402121303210216561525142213032109564215451428465426595a461a4a964))).map Grid.toRows)
private def box13283_13_gram27_run0 : Option (Grid 12) := box13283_13_gram27_run0Rows.map Grid.ofRows
private theorem box13283_13_gram27_run0_eq : (box13283_13_gram23_right.bind (run row13283Orientation.signs 32 0x40a6a09640964086908560858465906586948654a0546054908393829062605250428432a032425140314321402121303210216561525142213032109564215451428465426595a461a4a964)) = box13283_13_gram27_run0 := by decide +kernel

private def box13283_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram27_run0.bind (run row13283Orientation.signs 6 0x40a6a0964096408690856085))).map Grid.toRows)
private def box13283_13_gram27_run32 : Option (Grid 12) := box13283_13_gram27_run32Rows.map Grid.ofRows
private theorem box13283_13_gram27_run32_eq : (box13283_13_gram27_run0.bind (run row13283Orientation.signs 6 0x40a6a0964096408690856085)) = box13283_13_gram27_run32 := by decide +kernel

private theorem box13283_13_gram27_run : box13283_13_gram23_right.bind (run row13283Orientation.signs 38 0x40a6a09640964086908560858465906586948654a0546054908393829062605250428432a032425140314321402121303210216561525142213032109564215451428465426595a461a4a964) = box13283_13_gram27_run32 :=
  run_from_eq row13283Orientation.signs 32 6 0x40a6a09640964086908560858465906586948654a0546054908393829062605250428432a032425140314321402121303210216561525142213032109564215451428465426595a461a4a964 box13283_13_gram27_run0_eq (box13283_13_gram27_run32_eq)

def box13283_13_gram27 : Tree 12 := .close 38 0x40a6a09640964086908560858465906586948654a0546054908393829062605250428432a032425140314321402121303210216561525142213032109564215451428465426595a461a4a964
private theorem box13283_13_gram27_checked : box13283_13_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box13283_13_gram27_run (by decide +kernel)

def box13283_13_gram23 : Tree 12 := .split 4 0x403143a5428551a4 4 6 (-93328210768595) box13283_13_gram24 box13283_13_gram27
private theorem box13283_13_gram23_checked : box13283_13_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box13283_13_gram23_run box13283_13_gram23_left_eq box13283_13_gram23_right_eq box13283_13_gram24_checked box13283_13_gram27_checked

def box13283_13_gram17 : Tree 12 := .split 1 0xa964 4 5 (50342003818983) box13283_13_gram18 box13283_13_gram23
private theorem box13283_13_gram17_checked : box13283_13_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box13283_13_gram17_run box13283_13_gram17_left_eq box13283_13_gram17_right_eq box13283_13_gram18_checked box13283_13_gram23_checked

private def box13283_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram16_right.bind (run row13283Orientation.signs 4 0x64a9a96464a9a964))).map Grid.toRows)
private def box13283_13_gram28_run0 : Option (Grid 12) := box13283_13_gram28_run0Rows.map Grid.ofRows
private theorem box13283_13_gram28_run0_eq : (box13283_13_gram16_right.bind (run row13283Orientation.signs 4 0x64a9a96464a9a964)) = box13283_13_gram28_run0 := by decide +kernel

private theorem box13283_13_gram28_run : box13283_13_gram16_right.bind (run row13283Orientation.signs 4 0x64a9a96464a9a964) = box13283_13_gram28_run0 :=
  box13283_13_gram28_run0_eq

def box13283_13_gram28 : Tree 12 := .close 4 0x64a9a96464a9a964
private theorem box13283_13_gram28_checked : box13283_13_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box13283_13_gram28_run (by decide +kernel)

def box13283_13_gram16 : Tree 12 := .split 0 0x0 4 6 (-71446237879839) box13283_13_gram17 box13283_13_gram28
private theorem box13283_13_gram16_checked : box13283_13_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box13283_13_gram16_run box13283_13_gram16_left_eq box13283_13_gram16_right_eq box13283_13_gram17_checked box13283_13_gram28_checked

private def box13283_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram15_right.bind (run row13283Orientation.signs 3 0x43a5428551a4))).map Grid.toRows)
private def box13283_13_gram29_run0 : Option (Grid 12) := box13283_13_gram29_run0Rows.map Grid.ofRows
private theorem box13283_13_gram29_run0_eq : (box13283_13_gram15_right.bind (run row13283Orientation.signs 3 0x43a5428551a4)) = box13283_13_gram29_run0 := by decide +kernel

private theorem box13283_13_gram29_run : box13283_13_gram15_right.bind (run row13283Orientation.signs 3 0x43a5428551a4) = box13283_13_gram29_run0 :=
  box13283_13_gram29_run0_eq

private def box13283_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram29_run0 0 0 4 6 (-71446237879839) false).map Grid.toRows)
private def box13283_13_gram29_left : Option (Grid 12) := box13283_13_gram29_leftRows.map Grid.ofRows
private theorem box13283_13_gram29_left_eq : splitChild? row13283Orientation.signs box13283_13_gram29_run0 0 0 4 6 (-71446237879839) false = box13283_13_gram29_left := by decide +kernel

private def box13283_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram29_run0 0 0 4 6 (-71446237879839) true).map Grid.toRows)
private def box13283_13_gram29_right : Option (Grid 12) := box13283_13_gram29_rightRows.map Grid.ofRows
private theorem box13283_13_gram29_right_eq : splitChild? row13283Orientation.signs box13283_13_gram29_run0 0 0 4 6 (-71446237879839) true = box13283_13_gram29_right := by decide +kernel

private def box13283_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram29_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_13_gram30_run0 : Option (Grid 12) := box13283_13_gram30_run0Rows.map Grid.ofRows
private theorem box13283_13_gram30_run0_eq : (box13283_13_gram29_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_13_gram30_run0 := by decide +kernel

private theorem box13283_13_gram30_run : box13283_13_gram29_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_13_gram30_run0 :=
  box13283_13_gram30_run0_eq

private def box13283_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram30_run0 0 0 4 5 (95661427252294) false).map Grid.toRows)
private def box13283_13_gram30_left : Option (Grid 12) := box13283_13_gram30_leftRows.map Grid.ofRows
private theorem box13283_13_gram30_left_eq : splitChild? row13283Orientation.signs box13283_13_gram30_run0 0 0 4 5 (95661427252294) false = box13283_13_gram30_left := by decide +kernel

private def box13283_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram30_run0 0 0 4 5 (95661427252294) true).map Grid.toRows)
private def box13283_13_gram30_right : Option (Grid 12) := box13283_13_gram30_rightRows.map Grid.ofRows
private theorem box13283_13_gram30_right_eq : splitChild? row13283Orientation.signs box13283_13_gram30_run0 0 0 4 5 (95661427252294) true = box13283_13_gram30_right := by decide +kernel

private theorem box13283_13_gram31_run : box13283_13_gram30_left.bind (run row13283Orientation.signs 0 0x0) = box13283_13_gram30_left :=
  run_from_zero row13283Orientation.signs 0 box13283_13_gram30_left

private def box13283_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram30_left 0 0 4 6 (-93328210768595) false).map Grid.toRows)
private def box13283_13_gram31_left : Option (Grid 12) := box13283_13_gram31_leftRows.map Grid.ofRows
private theorem box13283_13_gram31_left_eq : splitChild? row13283Orientation.signs box13283_13_gram30_left 0 0 4 6 (-93328210768595) false = box13283_13_gram31_left := by decide +kernel

private def box13283_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram30_left 0 0 4 6 (-93328210768595) true).map Grid.toRows)
private def box13283_13_gram31_right : Option (Grid 12) := box13283_13_gram31_rightRows.map Grid.ofRows
private theorem box13283_13_gram31_right_eq : splitChild? row13283Orientation.signs box13283_13_gram30_left 0 0 4 6 (-93328210768595) true = box13283_13_gram31_right := by decide +kernel

private def box13283_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram31_left.bind (run row13283Orientation.signs 2 0x84968654))).map Grid.toRows)
private def box13283_13_gram32_run0 : Option (Grid 12) := box13283_13_gram32_run0Rows.map Grid.ofRows
private theorem box13283_13_gram32_run0_eq : (box13283_13_gram31_left.bind (run row13283Orientation.signs 2 0x84968654)) = box13283_13_gram32_run0 := by decide +kernel

private theorem box13283_13_gram32_run : box13283_13_gram31_left.bind (run row13283Orientation.signs 2 0x84968654) = box13283_13_gram32_run0 :=
  box13283_13_gram32_run0_eq

private def box13283_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram32_run0 0 0 4 5 (84331571393966) false).map Grid.toRows)
private def box13283_13_gram32_left : Option (Grid 12) := box13283_13_gram32_leftRows.map Grid.ofRows
private theorem box13283_13_gram32_left_eq : splitChild? row13283Orientation.signs box13283_13_gram32_run0 0 0 4 5 (84331571393966) false = box13283_13_gram32_left := by decide +kernel

private def box13283_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_13_gram32_run0 0 0 4 5 (84331571393966) true).map Grid.toRows)
private def box13283_13_gram32_right : Option (Grid 12) := box13283_13_gram32_rightRows.map Grid.ofRows
private theorem box13283_13_gram32_right_eq : splitChild? row13283Orientation.signs box13283_13_gram32_run0 0 0 4 5 (84331571393966) true = box13283_13_gram32_right := by decide +kernel

private def box13283_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram32_left.bind (run row13283Orientation.signs 21 0x51626152514242512130321021b661943284b15491b261525142432121303210b254b154215451424265))).map Grid.toRows)
private def box13283_13_gram33_run0 : Option (Grid 12) := box13283_13_gram33_run0Rows.map Grid.ofRows
private theorem box13283_13_gram33_run0_eq : (box13283_13_gram32_left.bind (run row13283Orientation.signs 21 0x51626152514242512130321021b661943284b15491b261525142432121303210b254b154215451424265)) = box13283_13_gram33_run0 := by decide +kernel

private theorem box13283_13_gram33_run : box13283_13_gram32_left.bind (run row13283Orientation.signs 21 0x51626152514242512130321021b661943284b15491b261525142432121303210b254b154215451424265) = box13283_13_gram33_run0 :=
  box13283_13_gram33_run0_eq

def box13283_13_gram33 : Tree 12 := .close 21 0x51626152514242512130321021b661943284b15491b261525142432121303210b254b154215451424265
private theorem box13283_13_gram33_checked : box13283_13_gram33.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box13283_13_gram33_run (by decide +kernel)

private def box13283_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram32_right.bind (run row13283Orientation.signs 12 0x842042102154408251424031849643a54285426551a48654))).map Grid.toRows)
private def box13283_13_gram34_run0 : Option (Grid 12) := box13283_13_gram34_run0Rows.map Grid.ofRows
private theorem box13283_13_gram34_run0_eq : (box13283_13_gram32_right.bind (run row13283Orientation.signs 12 0x842042102154408251424031849643a54285426551a48654)) = box13283_13_gram34_run0 := by decide +kernel

private theorem box13283_13_gram34_run : box13283_13_gram32_right.bind (run row13283Orientation.signs 12 0x842042102154408251424031849643a54285426551a48654) = box13283_13_gram34_run0 :=
  box13283_13_gram34_run0_eq

def box13283_13_gram34 : Tree 12 := .close 12 0x842042102154408251424031849643a54285426551a48654
private theorem box13283_13_gram34_checked : box13283_13_gram34.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box13283_13_gram34_run (by decide +kernel)

def box13283_13_gram32 : Tree 12 := .split 2 0x84968654 4 5 (84331571393966) box13283_13_gram33 box13283_13_gram34
private theorem box13283_13_gram32_checked : box13283_13_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box13283_13_gram32_run box13283_13_gram32_left_eq box13283_13_gram32_right_eq box13283_13_gram33_checked box13283_13_gram34_checked

private def box13283_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram31_right.bind (run row13283Orientation.signs 18 0x8694865484324251432121303210849621658654615251422130321021545142426561a4))).map Grid.toRows)
private def box13283_13_gram35_run0 : Option (Grid 12) := box13283_13_gram35_run0Rows.map Grid.ofRows
private theorem box13283_13_gram35_run0_eq : (box13283_13_gram31_right.bind (run row13283Orientation.signs 18 0x8694865484324251432121303210849621658654615251422130321021545142426561a4)) = box13283_13_gram35_run0 := by decide +kernel

private theorem box13283_13_gram35_run : box13283_13_gram31_right.bind (run row13283Orientation.signs 18 0x8694865484324251432121303210849621658654615251422130321021545142426561a4) = box13283_13_gram35_run0 :=
  box13283_13_gram35_run0_eq

def box13283_13_gram35 : Tree 12 := .close 18 0x8694865484324251432121303210849621658654615251422130321021545142426561a4
private theorem box13283_13_gram35_checked : box13283_13_gram35.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box13283_13_gram35_run (by decide +kernel)

def box13283_13_gram31 : Tree 12 := .split 0 0x0 4 6 (-93328210768595) box13283_13_gram32 box13283_13_gram35
private theorem box13283_13_gram31_checked : box13283_13_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box13283_13_gram31_run box13283_13_gram31_left_eq box13283_13_gram31_right_eq box13283_13_gram32_checked box13283_13_gram35_checked

private def box13283_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram30_right.bind (run row13283Orientation.signs 17 0x312032842154432142802130321084a5215451424031a89643a54285426551a48654))).map Grid.toRows)
private def box13283_13_gram36_run0 : Option (Grid 12) := box13283_13_gram36_run0Rows.map Grid.ofRows
private theorem box13283_13_gram36_run0_eq : (box13283_13_gram30_right.bind (run row13283Orientation.signs 17 0x312032842154432142802130321084a5215451424031a89643a54285426551a48654)) = box13283_13_gram36_run0 := by decide +kernel

private theorem box13283_13_gram36_run : box13283_13_gram30_right.bind (run row13283Orientation.signs 17 0x312032842154432142802130321084a5215451424031a89643a54285426551a48654) = box13283_13_gram36_run0 :=
  box13283_13_gram36_run0_eq

def box13283_13_gram36 : Tree 12 := .close 17 0x312032842154432142802130321084a5215451424031a89643a54285426551a48654
private theorem box13283_13_gram36_checked : box13283_13_gram36.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box13283_13_gram36_run (by decide +kernel)

def box13283_13_gram30 : Tree 12 := .split 1 0xa964 4 5 (95661427252294) box13283_13_gram31 box13283_13_gram36
private theorem box13283_13_gram30_checked : box13283_13_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box13283_13_gram30_run box13283_13_gram30_left_eq box13283_13_gram30_right_eq box13283_13_gram31_checked box13283_13_gram36_checked

private def box13283_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram29_right.bind (run row13283Orientation.signs 4 0x64a9a96464a9a964))).map Grid.toRows)
private def box13283_13_gram37_run0 : Option (Grid 12) := box13283_13_gram37_run0Rows.map Grid.ofRows
private theorem box13283_13_gram37_run0_eq : (box13283_13_gram29_right.bind (run row13283Orientation.signs 4 0x64a9a96464a9a964)) = box13283_13_gram37_run0 := by decide +kernel

private theorem box13283_13_gram37_run : box13283_13_gram29_right.bind (run row13283Orientation.signs 4 0x64a9a96464a9a964) = box13283_13_gram37_run0 :=
  box13283_13_gram37_run0_eq

def box13283_13_gram37 : Tree 12 := .close 4 0x64a9a96464a9a964
private theorem box13283_13_gram37_checked : box13283_13_gram37.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box13283_13_gram37_run (by decide +kernel)

def box13283_13_gram29 : Tree 12 := .split 3 0x43a5428551a4 4 6 (-71446237879839) box13283_13_gram30 box13283_13_gram37
private theorem box13283_13_gram29_checked : box13283_13_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box13283_13_gram29_run box13283_13_gram29_left_eq box13283_13_gram29_right_eq box13283_13_gram30_checked box13283_13_gram37_checked

def box13283_13_gram15 : Tree 12 := .split 0 0x0 4 5 (73001715535639) box13283_13_gram16 box13283_13_gram29
private theorem box13283_13_gram15_checked : box13283_13_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_13_gram15_run box13283_13_gram15_left_eq box13283_13_gram15_right_eq box13283_13_gram16_checked box13283_13_gram29_checked

def box13283_13_gram1 : Tree 12 := .split 0 0x0 4 6 (-115210183657350) box13283_13_gram2 box13283_13_gram15
private theorem box13283_13_gram1_checked : box13283_13_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_13_gram1_run box13283_13_gram1_left_eq box13283_13_gram1_right_eq box13283_13_gram2_checked box13283_13_gram15_checked

private def box13283_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_13_gram0_right.bind (run row13283Orientation.signs 16 0x823121308120321081a52154514254a842a8a298a896428551a4a954a8548654))).map Grid.toRows)
private def box13283_13_gram38_run0 : Option (Grid 12) := box13283_13_gram38_run0Rows.map Grid.ofRows
private theorem box13283_13_gram38_run0_eq : (box13283_13_gram0_right.bind (run row13283Orientation.signs 16 0x823121308120321081a52154514254a842a8a298a896428551a4a954a8548654)) = box13283_13_gram38_run0 := by decide +kernel

private theorem box13283_13_gram38_run : box13283_13_gram0_right.bind (run row13283Orientation.signs 16 0x823121308120321081a52154514254a842a8a298a896428551a4a954a8548654) = box13283_13_gram38_run0 :=
  box13283_13_gram38_run0_eq

def box13283_13_gram38 : Tree 12 := .close 16 0x823121308120321081a52154514254a842a8a298a896428551a4a954a8548654
private theorem box13283_13_gram38_checked : box13283_13_gram38.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_13_gram38_run (by decide +kernel)

def box13283_13_gram0 : Tree 12 := .split 8 0x213032102130321064b9428521303210 4 5 (118321138968950) box13283_13_gram1 box13283_13_gram38
private theorem box13283_13_gram0_checked : box13283_13_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_13_start = true :=
  Tree.checkToFrom_split_eq box13283_13_gram0_run box13283_13_gram0_left_eq box13283_13_gram0_right_eq box13283_13_gram1_checked box13283_13_gram38_checked

def box13283_13 : CoherenceTree 12 := .box box13283_13_gram0

theorem box13283_13_checked : box13283_13.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box13283_13_gram0)
    box13283_13_start_eq box13283_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
