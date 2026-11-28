module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11175 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11175_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11175Pattern row11175Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11175_15_start : Option (Grid 12) := box11175_15_startRows.map Grid.ofRows
private theorem box11175_15_start_eq : (some (angleStart row11175Pattern row11175Cuts (209329421742506, 209698857649439))) = box11175_15_start := by decide +kernel

private def box11175_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_start.bind (run row11175Orientation.signs 7 0x82b5b28554ba74a982b5b2857261))).map Grid.toRows)
private def box11175_15_gram0_run0 : Option (Grid 12) := box11175_15_gram0_run0Rows.map Grid.ofRows
private theorem box11175_15_gram0_run0_eq : (box11175_15_start.bind (run row11175Orientation.signs 7 0x82b5b28554ba74a982b5b2857261)) = box11175_15_gram0_run0 := by decide +kernel

private theorem box11175_15_gram0_run : box11175_15_start.bind (run row11175Orientation.signs 7 0x82b5b28554ba74a982b5b2857261) = box11175_15_gram0_run0 :=
  box11175_15_gram0_run0_eq

private def box11175_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram0_run0 0 0 3 6 (110871211789763) false).map Grid.toRows)
private def box11175_15_gram0_left : Option (Grid 12) := box11175_15_gram0_leftRows.map Grid.ofRows
private theorem box11175_15_gram0_left_eq : splitChild? row11175Orientation.signs box11175_15_gram0_run0 0 0 3 6 (110871211789763) false = box11175_15_gram0_left := by decide +kernel

private def box11175_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram0_run0 0 0 3 6 (110871211789763) true).map Grid.toRows)
private def box11175_15_gram0_right : Option (Grid 12) := box11175_15_gram0_rightRows.map Grid.ofRows
private theorem box11175_15_gram0_right_eq : splitChild? row11175Orientation.signs box11175_15_gram0_run0 0 0 3 6 (110871211789763) true = box11175_15_gram0_right := by decide +kernel

private theorem box11175_15_gram1_run : box11175_15_gram0_left.bind (run row11175Orientation.signs 0 0x0) = box11175_15_gram0_left :=
  run_from_zero row11175Orientation.signs 0 box11175_15_gram0_left

private def box11175_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram0_left 0 0 3 4 (106033937051302) false).map Grid.toRows)
private def box11175_15_gram1_left : Option (Grid 12) := box11175_15_gram1_leftRows.map Grid.ofRows
private theorem box11175_15_gram1_left_eq : splitChild? row11175Orientation.signs box11175_15_gram0_left 0 0 3 4 (106033937051302) false = box11175_15_gram1_left := by decide +kernel

private def box11175_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram0_left 0 0 3 4 (106033937051302) true).map Grid.toRows)
private def box11175_15_gram1_right : Option (Grid 12) := box11175_15_gram1_rightRows.map Grid.ofRows
private theorem box11175_15_gram1_right_eq : splitChild? row11175Orientation.signs box11175_15_gram0_left 0 0 3 4 (106033937051302) true = box11175_15_gram1_right := by decide +kernel

private def box11175_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram1_left.bind (run row11175Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11175_15_gram2_run0 : Option (Grid 12) := box11175_15_gram2_run0Rows.map Grid.ofRows
private theorem box11175_15_gram2_run0_eq : (box11175_15_gram1_left.bind (run row11175Orientation.signs 1 0x3210)) = box11175_15_gram2_run0 := by decide +kernel

private theorem box11175_15_gram2_run : box11175_15_gram1_left.bind (run row11175Orientation.signs 1 0x3210) = box11175_15_gram2_run0 :=
  box11175_15_gram2_run0_eq

private def box11175_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram2_run0 0 0 3 6 (70373791871682) false).map Grid.toRows)
private def box11175_15_gram2_left : Option (Grid 12) := box11175_15_gram2_leftRows.map Grid.ofRows
private theorem box11175_15_gram2_left_eq : splitChild? row11175Orientation.signs box11175_15_gram2_run0 0 0 3 6 (70373791871682) false = box11175_15_gram2_left := by decide +kernel

private def box11175_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram2_run0 0 0 3 6 (70373791871682) true).map Grid.toRows)
private def box11175_15_gram2_right : Option (Grid 12) := box11175_15_gram2_rightRows.map Grid.ofRows
private theorem box11175_15_gram2_right_eq : splitChild? row11175Orientation.signs box11175_15_gram2_run0 0 0 3 6 (70373791871682) true = box11175_15_gram2_right := by decide +kernel

private theorem box11175_15_gram3_run : box11175_15_gram2_left.bind (run row11175Orientation.signs 0 0x0) = box11175_15_gram2_left :=
  run_from_zero row11175Orientation.signs 0 box11175_15_gram2_left

private def box11175_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram2_left 0 0 3 4 (67955154502452) false).map Grid.toRows)
private def box11175_15_gram3_left : Option (Grid 12) := box11175_15_gram3_leftRows.map Grid.ofRows
private theorem box11175_15_gram3_left_eq : splitChild? row11175Orientation.signs box11175_15_gram2_left 0 0 3 4 (67955154502452) false = box11175_15_gram3_left := by decide +kernel

private def box11175_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram2_left 0 0 3 4 (67955154502452) true).map Grid.toRows)
private def box11175_15_gram3_right : Option (Grid 12) := box11175_15_gram3_rightRows.map Grid.ofRows
private theorem box11175_15_gram3_right_eq : splitChild? row11175Orientation.signs box11175_15_gram2_left 0 0 3 4 (67955154502452) true = box11175_15_gram3_right := by decide +kernel

private theorem box11175_15_gram4_run : box11175_15_gram3_left.bind (run row11175Orientation.signs 0 0x0) = box11175_15_gram3_left :=
  run_from_zero row11175Orientation.signs 0 box11175_15_gram3_left

private def box11175_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram3_left 0 0 3 6 (50125081912642) false).map Grid.toRows)
private def box11175_15_gram4_left : Option (Grid 12) := box11175_15_gram4_leftRows.map Grid.ofRows
private theorem box11175_15_gram4_left_eq : splitChild? row11175Orientation.signs box11175_15_gram3_left 0 0 3 6 (50125081912642) false = box11175_15_gram4_left := by decide +kernel

private def box11175_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram3_left 0 0 3 6 (50125081912642) true).map Grid.toRows)
private def box11175_15_gram4_right : Option (Grid 12) := box11175_15_gram4_rightRows.map Grid.ofRows
private theorem box11175_15_gram4_right_eq : splitChild? row11175Orientation.signs box11175_15_gram3_left 0 0 3 6 (50125081912642) true = box11175_15_gram4_right := by decide +kernel

private def box11175_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram4_left.bind (run row11175Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11175_15_gram5_run0 : Option (Grid 12) := box11175_15_gram5_run0Rows.map Grid.ofRows
private theorem box11175_15_gram5_run0_eq : (box11175_15_gram4_left.bind (run row11175Orientation.signs 1 0x9364)) = box11175_15_gram5_run0 := by decide +kernel

private theorem box11175_15_gram5_run : box11175_15_gram4_left.bind (run row11175Orientation.signs 1 0x9364) = box11175_15_gram5_run0 :=
  box11175_15_gram5_run0_eq

private def box11175_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram5_run0 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11175_15_gram5_left : Option (Grid 12) := box11175_15_gram5_leftRows.map Grid.ofRows
private theorem box11175_15_gram5_left_eq : splitChild? row11175Orientation.signs box11175_15_gram5_run0 0 0 3 4 (48915763228027) false = box11175_15_gram5_left := by decide +kernel

private def box11175_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram5_run0 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11175_15_gram5_right : Option (Grid 12) := box11175_15_gram5_rightRows.map Grid.ofRows
private theorem box11175_15_gram5_right_eq : splitChild? row11175Orientation.signs box11175_15_gram5_run0 0 0 3 4 (48915763228027) true = box11175_15_gram5_right := by decide +kernel

private def box11175_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram5_left.bind (run row11175Orientation.signs 24 0x3284426382b5b285328482b5b285824382b5b28584934263824390439341903132608493914360319364614360434031))).map Grid.toRows)
private def box11175_15_gram6_run0 : Option (Grid 12) := box11175_15_gram6_run0Rows.map Grid.ofRows
private theorem box11175_15_gram6_run0_eq : (box11175_15_gram5_left.bind (run row11175Orientation.signs 24 0x3284426382b5b285328482b5b285824382b5b28584934263824390439341903132608493914360319364614360434031)) = box11175_15_gram6_run0 := by decide +kernel

private theorem box11175_15_gram6_run : box11175_15_gram5_left.bind (run row11175Orientation.signs 24 0x3284426382b5b285328482b5b285824382b5b28584934263824390439341903132608493914360319364614360434031) = box11175_15_gram6_run0 :=
  box11175_15_gram6_run0_eq

private def box11175_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram6_run0 0 0 3 6 (40000726933122) false).map Grid.toRows)
private def box11175_15_gram6_left : Option (Grid 12) := box11175_15_gram6_leftRows.map Grid.ofRows
private theorem box11175_15_gram6_left_eq : splitChild? row11175Orientation.signs box11175_15_gram6_run0 0 0 3 6 (40000726933122) false = box11175_15_gram6_left := by decide +kernel

private def box11175_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram6_run0 0 0 3 6 (40000726933122) true).map Grid.toRows)
private def box11175_15_gram6_right : Option (Grid 12) := box11175_15_gram6_rightRows.map Grid.ofRows
private theorem box11175_15_gram6_right_eq : splitChild? row11175Orientation.signs box11175_15_gram6_run0 0 0 3 6 (40000726933122) true = box11175_15_gram6_right := by decide +kernel

private def box11175_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram6_left.bind (run row11175Orientation.signs 15 0x8432326184902130321082b5b28532844263216340638243326160312130))).map Grid.toRows)
private def box11175_15_gram7_run0 : Option (Grid 12) := box11175_15_gram7_run0Rows.map Grid.ofRows
private theorem box11175_15_gram7_run0_eq : (box11175_15_gram6_left.bind (run row11175Orientation.signs 15 0x8432326184902130321082b5b28532844263216340638243326160312130)) = box11175_15_gram7_run0 := by decide +kernel

private theorem box11175_15_gram7_run : box11175_15_gram6_left.bind (run row11175Orientation.signs 15 0x8432326184902130321082b5b28532844263216340638243326160312130) = box11175_15_gram7_run0 :=
  box11175_15_gram7_run0_eq

def box11175_15_gram7 : Tree 12 := .close 15 0x8432326184902130321082b5b28532844263216340638243326160312130
private theorem box11175_15_gram7_checked : box11175_15_gram7.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box11175_15_gram7_run (by decide +kernel)

private def box11175_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram6_right.bind (run row11175Orientation.signs 21 0x843232612130321082b5b285328484934263216382433260213082b5b285328493648243604360313260))).map Grid.toRows)
private def box11175_15_gram8_run0 : Option (Grid 12) := box11175_15_gram8_run0Rows.map Grid.ofRows
private theorem box11175_15_gram8_run0_eq : (box11175_15_gram6_right.bind (run row11175Orientation.signs 21 0x843232612130321082b5b285328484934263216382433260213082b5b285328493648243604360313260)) = box11175_15_gram8_run0 := by decide +kernel

private theorem box11175_15_gram8_run : box11175_15_gram6_right.bind (run row11175Orientation.signs 21 0x843232612130321082b5b285328484934263216382433260213082b5b285328493648243604360313260) = box11175_15_gram8_run0 :=
  box11175_15_gram8_run0_eq

def box11175_15_gram8 : Tree 12 := .close 21 0x843232612130321082b5b285328484934263216382433260213082b5b285328493648243604360313260
private theorem box11175_15_gram8_checked : box11175_15_gram8.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram8_run (by decide +kernel)

def box11175_15_gram6 : Tree 12 := .split 24 0x3284426382b5b285328482b5b285824382b5b28584934263824390439341903132608493914360319364614360434031 3 6 (40000726933122) box11175_15_gram7 box11175_15_gram8
private theorem box11175_15_gram6_checked : box11175_15_gram6.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram6_run box11175_15_gram6_left_eq box11175_15_gram6_right_eq box11175_15_gram7_checked box11175_15_gram8_checked

private def box11175_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram5_right.bind (run row11175Orientation.signs 14 0x8432324082b5b2858493426382438490324093648493904390414031))).map Grid.toRows)
private def box11175_15_gram9_run0 : Option (Grid 12) := box11175_15_gram9_run0Rows.map Grid.ofRows
private theorem box11175_15_gram9_run0_eq : (box11175_15_gram5_right.bind (run row11175Orientation.signs 14 0x8432324082b5b2858493426382438490324093648493904390414031)) = box11175_15_gram9_run0 := by decide +kernel

private theorem box11175_15_gram9_run : box11175_15_gram5_right.bind (run row11175Orientation.signs 14 0x8432324082b5b2858493426382438490324093648493904390414031) = box11175_15_gram9_run0 :=
  box11175_15_gram9_run0_eq

def box11175_15_gram9 : Tree 12 := .close 14 0x8432324082b5b2858493426382438490324093648493904390414031
private theorem box11175_15_gram9_checked : box11175_15_gram9.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram9_run (by decide +kernel)

def box11175_15_gram5 : Tree 12 := .split 1 0x9364 3 4 (48915763228027) box11175_15_gram6 box11175_15_gram9
private theorem box11175_15_gram5_checked : box11175_15_gram5.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram5_run box11175_15_gram5_left_eq box11175_15_gram5_right_eq box11175_15_gram6_checked box11175_15_gram9_checked

private def box11175_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram4_right.bind (run row11175Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11175_15_gram10_run0 : Option (Grid 12) := box11175_15_gram10_run0Rows.map Grid.ofRows
private theorem box11175_15_gram10_run0_eq : (box11175_15_gram4_right.bind (run row11175Orientation.signs 1 0x9364)) = box11175_15_gram10_run0 := by decide +kernel

private theorem box11175_15_gram10_run : box11175_15_gram4_right.bind (run row11175Orientation.signs 1 0x9364) = box11175_15_gram10_run0 :=
  box11175_15_gram10_run0_eq

private def box11175_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram10_run0 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11175_15_gram10_left : Option (Grid 12) := box11175_15_gram10_leftRows.map Grid.ofRows
private theorem box11175_15_gram10_left_eq : splitChild? row11175Orientation.signs box11175_15_gram10_run0 0 0 3 4 (48915763228027) false = box11175_15_gram10_left := by decide +kernel

private def box11175_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram10_run0 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11175_15_gram10_right : Option (Grid 12) := box11175_15_gram10_rightRows.map Grid.ofRows
private theorem box11175_15_gram10_right_eq : splitChild? row11175Orientation.signs box11175_15_gram10_run0 0 0 3 4 (48915763228027) true = box11175_15_gram10_right := by decide +kernel

private def box11175_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram10_left.bind (run row11175Orientation.signs 4 0x8493936481434031))).map Grid.toRows)
private def box11175_15_gram11_run0 : Option (Grid 12) := box11175_15_gram11_run0Rows.map Grid.ofRows
private theorem box11175_15_gram11_run0_eq : (box11175_15_gram10_left.bind (run row11175Orientation.signs 4 0x8493936481434031)) = box11175_15_gram11_run0 := by decide +kernel

private theorem box11175_15_gram11_run : box11175_15_gram10_left.bind (run row11175Orientation.signs 4 0x8493936481434031) = box11175_15_gram11_run0 :=
  box11175_15_gram11_run0_eq

private def box11175_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram11_run0 0 0 3 6 (60249436892162) false).map Grid.toRows)
private def box11175_15_gram11_left : Option (Grid 12) := box11175_15_gram11_leftRows.map Grid.ofRows
private theorem box11175_15_gram11_left_eq : splitChild? row11175Orientation.signs box11175_15_gram11_run0 0 0 3 6 (60249436892162) false = box11175_15_gram11_left := by decide +kernel

private def box11175_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram11_run0 0 0 3 6 (60249436892162) true).map Grid.toRows)
private def box11175_15_gram11_right : Option (Grid 12) := box11175_15_gram11_rightRows.map Grid.ofRows
private theorem box11175_15_gram11_right_eq : splitChild? row11175Orientation.signs box11175_15_gram11_run0 0 0 3 6 (60249436892162) true = box11175_15_gram11_right := by decide +kernel

private def box11175_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram11_left.bind (run row11175Orientation.signs 32 0xa7b9b7a9b9a7b721b285b18372638243b342b14232612130b2853284b48342638243b482b182b342213082b5b2853284b48382b5b28542638243326082b5b28584938193426382436031326082b5b2859364614360436031))).map Grid.toRows)
private def box11175_15_gram12_run0 : Option (Grid 12) := box11175_15_gram12_run0Rows.map Grid.ofRows
private theorem box11175_15_gram12_run0_eq : (box11175_15_gram11_left.bind (run row11175Orientation.signs 32 0xa7b9b7a9b9a7b721b285b18372638243b342b14232612130b2853284b48342638243b482b182b342213082b5b2853284b48382b5b28542638243326082b5b28584938193426382436031326082b5b2859364614360436031)) = box11175_15_gram12_run0 := by decide +kernel

private def box11175_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram12_run0.bind (run row11175Orientation.signs 12 0xa7b9b7a9b9a7b721b285b18372638243b342b14232612130))).map Grid.toRows)
private def box11175_15_gram12_run32 : Option (Grid 12) := box11175_15_gram12_run32Rows.map Grid.ofRows
private theorem box11175_15_gram12_run32_eq : (box11175_15_gram12_run0.bind (run row11175Orientation.signs 12 0xa7b9b7a9b9a7b721b285b18372638243b342b14232612130)) = box11175_15_gram12_run32 := by decide +kernel

private theorem box11175_15_gram12_run : box11175_15_gram11_left.bind (run row11175Orientation.signs 44 0xa7b9b7a9b9a7b721b285b18372638243b342b14232612130b2853284b48342638243b482b182b342213082b5b2853284b48382b5b28542638243326082b5b28584938193426382436031326082b5b2859364614360436031) = box11175_15_gram12_run32 :=
  run_from_eq row11175Orientation.signs 32 12 0xa7b9b7a9b9a7b721b285b18372638243b342b14232612130b2853284b48342638243b482b182b342213082b5b2853284b48382b5b28542638243326082b5b28584938193426382436031326082b5b2859364614360436031 box11175_15_gram12_run0_eq (box11175_15_gram12_run32_eq)

def box11175_15_gram12 : Tree 12 := .close 44 0xa7b9b7a9b9a7b721b285b18372638243b342b14232612130b2853284b48342638243b482b182b342213082b5b2853284b48382b5b28542638243326082b5b28584938193426382436031326082b5b2859364614360436031
private theorem box11175_15_gram12_checked : box11175_15_gram12.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box11175_15_gram12_run (by decide +kernel)

private def box11175_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram11_right.bind (run row11175Orientation.signs 13 0x82b5b28542638243326070639031603161948493914393646043))).map Grid.toRows)
private def box11175_15_gram13_run0 : Option (Grid 12) := box11175_15_gram13_run0Rows.map Grid.ofRows
private theorem box11175_15_gram13_run0_eq : (box11175_15_gram11_right.bind (run row11175Orientation.signs 13 0x82b5b28542638243326070639031603161948493914393646043)) = box11175_15_gram13_run0 := by decide +kernel

private theorem box11175_15_gram13_run : box11175_15_gram11_right.bind (run row11175Orientation.signs 13 0x82b5b28542638243326070639031603161948493914393646043) = box11175_15_gram13_run0 :=
  box11175_15_gram13_run0_eq

private def box11175_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram13_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11175_15_gram13_left : Option (Grid 12) := box11175_15_gram13_leftRows.map Grid.ofRows
private theorem box11175_15_gram13_left_eq : splitChild? row11175Orientation.signs box11175_15_gram13_run0 0 0 3 4 (39396067590814) false = box11175_15_gram13_left := by decide +kernel

private def box11175_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram13_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11175_15_gram13_right : Option (Grid 12) := box11175_15_gram13_rightRows.map Grid.ofRows
private theorem box11175_15_gram13_right_eq : splitChild? row11175Orientation.signs box11175_15_gram13_run0 0 0 3 4 (39396067590814) true = box11175_15_gram13_right := by decide +kernel

private def box11175_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram13_left.bind (run row11175Orientation.signs 21 0x42baa2b9b285a274a964726342638243b4823260a27682b5b285a6748493746372634263604340317430))).map Grid.toRows)
private def box11175_15_gram14_run0 : Option (Grid 12) := box11175_15_gram14_run0Rows.map Grid.ofRows
private theorem box11175_15_gram14_run0_eq : (box11175_15_gram13_left.bind (run row11175Orientation.signs 21 0x42baa2b9b285a274a964726342638243b4823260a27682b5b285a6748493746372634263604340317430)) = box11175_15_gram14_run0 := by decide +kernel

private theorem box11175_15_gram14_run : box11175_15_gram13_left.bind (run row11175Orientation.signs 21 0x42baa2b9b285a274a964726342638243b4823260a27682b5b285a6748493746372634263604340317430) = box11175_15_gram14_run0 :=
  box11175_15_gram14_run0_eq

def box11175_15_gram14 : Tree 12 := .close 21 0x42baa2b9b285a274a964726342638243b4823260a27682b5b285a6748493746372634263604340317430
private theorem box11175_15_gram14_checked : box11175_15_gram14.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box11175_15_gram14_run (by decide +kernel)

private def box11175_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram13_right.bind (run row11175Orientation.signs 30 0xb29792b672b6b685b285b7a4b6a4a6749764b48374637263864392438243b48265328490824032407430b39882b5b285936442638243904380434031))).map Grid.toRows)
private def box11175_15_gram15_run0 : Option (Grid 12) := box11175_15_gram15_run0Rows.map Grid.ofRows
private theorem box11175_15_gram15_run0_eq : (box11175_15_gram13_right.bind (run row11175Orientation.signs 30 0xb29792b672b6b685b285b7a4b6a4a6749764b48374637263864392438243b48265328490824032407430b39882b5b285936442638243904380434031)) = box11175_15_gram15_run0 := by decide +kernel

private theorem box11175_15_gram15_run : box11175_15_gram13_right.bind (run row11175Orientation.signs 30 0xb29792b672b6b685b285b7a4b6a4a6749764b48374637263864392438243b48265328490824032407430b39882b5b285936442638243904380434031) = box11175_15_gram15_run0 :=
  box11175_15_gram15_run0_eq

def box11175_15_gram15 : Tree 12 := .close 30 0xb29792b672b6b685b285b7a4b6a4a6749764b48374637263864392438243b48265328490824032407430b39882b5b285936442638243904380434031
private theorem box11175_15_gram15_checked : box11175_15_gram15.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram15_run (by decide +kernel)

def box11175_15_gram13 : Tree 12 := .split 13 0x82b5b28542638243326070639031603161948493914393646043 3 4 (39396067590814) box11175_15_gram14 box11175_15_gram15
private theorem box11175_15_gram13_checked : box11175_15_gram13.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box11175_15_gram13_run box11175_15_gram13_left_eq box11175_15_gram13_right_eq box11175_15_gram14_checked box11175_15_gram15_checked

def box11175_15_gram11 : Tree 12 := .split 4 0x8493936481434031 3 6 (60249436892162) box11175_15_gram12 box11175_15_gram13
private theorem box11175_15_gram11_checked : box11175_15_gram11.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram11_run box11175_15_gram11_left_eq box11175_15_gram11_right_eq box11175_15_gram12_checked box11175_15_gram13_checked

private def box11175_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram10_right.bind (run row11175Orientation.signs 17 0x8432428082b5b2858243804382b5b285849382438490324093648493904390414031))).map Grid.toRows)
private def box11175_15_gram16_run0 : Option (Grid 12) := box11175_15_gram16_run0Rows.map Grid.ofRows
private theorem box11175_15_gram16_run0_eq : (box11175_15_gram10_right.bind (run row11175Orientation.signs 17 0x8432428082b5b2858243804382b5b285849382438490324093648493904390414031)) = box11175_15_gram16_run0 := by decide +kernel

private theorem box11175_15_gram16_run : box11175_15_gram10_right.bind (run row11175Orientation.signs 17 0x8432428082b5b2858243804382b5b285849382438490324093648493904390414031) = box11175_15_gram16_run0 :=
  box11175_15_gram16_run0_eq

def box11175_15_gram16 : Tree 12 := .close 17 0x8432428082b5b2858243804382b5b285849382438490324093648493904390414031
private theorem box11175_15_gram16_checked : box11175_15_gram16.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram16_run (by decide +kernel)

def box11175_15_gram10 : Tree 12 := .split 1 0x9364 3 4 (48915763228027) box11175_15_gram11 box11175_15_gram16
private theorem box11175_15_gram10_checked : box11175_15_gram10.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box11175_15_gram10_run box11175_15_gram10_left_eq box11175_15_gram10_right_eq box11175_15_gram11_checked box11175_15_gram16_checked

def box11175_15_gram4 : Tree 12 := .split 0 0x0 3 6 (50125081912642) box11175_15_gram5 box11175_15_gram10
private theorem box11175_15_gram4_checked : box11175_15_gram4.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram4_run box11175_15_gram4_left_eq box11175_15_gram4_right_eq box11175_15_gram5_checked box11175_15_gram10_checked

private def box11175_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram3_right.bind (run row11175Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11175_15_gram17_run0 : Option (Grid 12) := box11175_15_gram17_run0Rows.map Grid.ofRows
private theorem box11175_15_gram17_run0_eq : (box11175_15_gram3_right.bind (run row11175Orientation.signs 2 0x32404031)) = box11175_15_gram17_run0 := by decide +kernel

private theorem box11175_15_gram17_run : box11175_15_gram3_right.bind (run row11175Orientation.signs 2 0x32404031) = box11175_15_gram17_run0 :=
  box11175_15_gram17_run0_eq

private def box11175_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram17_run0 0 0 3 6 (50125081912642) false).map Grid.toRows)
private def box11175_15_gram17_left : Option (Grid 12) := box11175_15_gram17_leftRows.map Grid.ofRows
private theorem box11175_15_gram17_left_eq : splitChild? row11175Orientation.signs box11175_15_gram17_run0 0 0 3 6 (50125081912642) false = box11175_15_gram17_left := by decide +kernel

private def box11175_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram17_run0 0 0 3 6 (50125081912642) true).map Grid.toRows)
private def box11175_15_gram17_right : Option (Grid 12) := box11175_15_gram17_rightRows.map Grid.ofRows
private theorem box11175_15_gram17_right_eq : splitChild? row11175Orientation.signs box11175_15_gram17_run0 0 0 3 6 (50125081912642) true = box11175_15_gram17_right := by decide +kernel

private def box11175_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram17_left.bind (run row11175Orientation.signs 11 0x849682b5b285865282b5b28582b5b285826593646532))).map Grid.toRows)
private def box11175_15_gram18_run0 : Option (Grid 12) := box11175_15_gram18_run0Rows.map Grid.ofRows
private theorem box11175_15_gram18_run0_eq : (box11175_15_gram17_left.bind (run row11175Orientation.signs 11 0x849682b5b285865282b5b28582b5b285826593646532)) = box11175_15_gram18_run0 := by decide +kernel

private theorem box11175_15_gram18_run : box11175_15_gram17_left.bind (run row11175Orientation.signs 11 0x849682b5b285865282b5b28582b5b285826593646532) = box11175_15_gram18_run0 :=
  box11175_15_gram18_run0_eq

private def box11175_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram18_run0 0 0 3 4 (86994545776877) false).map Grid.toRows)
private def box11175_15_gram18_left : Option (Grid 12) := box11175_15_gram18_leftRows.map Grid.ofRows
private theorem box11175_15_gram18_left_eq : splitChild? row11175Orientation.signs box11175_15_gram18_run0 0 0 3 4 (86994545776877) false = box11175_15_gram18_left := by decide +kernel

private def box11175_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram18_run0 0 0 3 4 (86994545776877) true).map Grid.toRows)
private def box11175_15_gram18_right : Option (Grid 12) := box11175_15_gram18_rightRows.map Grid.ofRows
private theorem box11175_15_gram18_right_eq : splitChild? row11175Orientation.signs box11175_15_gram18_run0 0 0 3 4 (86994545776877) true = box11175_15_gram18_right := by decide +kernel

private def box11175_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram18_left.bind (run row11175Orientation.signs 17 0x842082b5b2854263824380438490324082b5b2854263824390438043904140313240))).map Grid.toRows)
private def box11175_15_gram19_run0 : Option (Grid 12) := box11175_15_gram19_run0Rows.map Grid.ofRows
private theorem box11175_15_gram19_run0_eq : (box11175_15_gram18_left.bind (run row11175Orientation.signs 17 0x842082b5b2854263824380438490324082b5b2854263824390438043904140313240)) = box11175_15_gram19_run0 := by decide +kernel

private theorem box11175_15_gram19_run : box11175_15_gram18_left.bind (run row11175Orientation.signs 17 0x842082b5b2854263824380438490324082b5b2854263824390438043904140313240) = box11175_15_gram19_run0 :=
  box11175_15_gram19_run0_eq

def box11175_15_gram19 : Tree 12 := .close 17 0x842082b5b2854263824380438490324082b5b2854263824390438043904140313240
private theorem box11175_15_gram19_checked : box11175_15_gram19.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box11175_15_gram19_run (by decide +kernel)

private def box11175_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram18_right.bind (run row11175Orientation.signs 12 0x863282b5b285826386526532324082b5b285824340313240))).map Grid.toRows)
private def box11175_15_gram20_run0 : Option (Grid 12) := box11175_15_gram20_run0Rows.map Grid.ofRows
private theorem box11175_15_gram20_run0_eq : (box11175_15_gram18_right.bind (run row11175Orientation.signs 12 0x863282b5b285826386526532324082b5b285824340313240)) = box11175_15_gram20_run0 := by decide +kernel

private theorem box11175_15_gram20_run : box11175_15_gram18_right.bind (run row11175Orientation.signs 12 0x863282b5b285826386526532324082b5b285824340313240) = box11175_15_gram20_run0 :=
  box11175_15_gram20_run0_eq

def box11175_15_gram20 : Tree 12 := .close 12 0x863282b5b285826386526532324082b5b285824340313240
private theorem box11175_15_gram20_checked : box11175_15_gram20.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram20_run (by decide +kernel)

def box11175_15_gram18 : Tree 12 := .split 11 0x849682b5b285865282b5b28582b5b285826593646532 3 4 (86994545776877) box11175_15_gram19 box11175_15_gram20
private theorem box11175_15_gram18_checked : box11175_15_gram18.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram18_run box11175_15_gram18_left_eq box11175_15_gram18_right_eq box11175_15_gram19_checked box11175_15_gram20_checked

private def box11175_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram17_right.bind (run row11175Orientation.signs 10 0x8496865282b5b28582b5b28582b5b28582656532))).map Grid.toRows)
private def box11175_15_gram21_run0 : Option (Grid 12) := box11175_15_gram21_run0Rows.map Grid.ofRows
private theorem box11175_15_gram21_run0_eq : (box11175_15_gram17_right.bind (run row11175Orientation.signs 10 0x8496865282b5b28582b5b28582b5b28582656532)) = box11175_15_gram21_run0 := by decide +kernel

private theorem box11175_15_gram21_run : box11175_15_gram17_right.bind (run row11175Orientation.signs 10 0x8496865282b5b28582b5b28582b5b28582656532) = box11175_15_gram21_run0 :=
  box11175_15_gram21_run0_eq

private def box11175_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram21_run0 0 0 3 4 (86994545776877) false).map Grid.toRows)
private def box11175_15_gram21_left : Option (Grid 12) := box11175_15_gram21_leftRows.map Grid.ofRows
private theorem box11175_15_gram21_left_eq : splitChild? row11175Orientation.signs box11175_15_gram21_run0 0 0 3 4 (86994545776877) false = box11175_15_gram21_left := by decide +kernel

private def box11175_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram21_run0 0 0 3 4 (86994545776877) true).map Grid.toRows)
private def box11175_15_gram21_right : Option (Grid 12) := box11175_15_gram21_rightRows.map Grid.ofRows
private theorem box11175_15_gram21_right_eq : splitChild? row11175Orientation.signs box11175_15_gram21_run0 0 0 3 4 (86994545776877) true = box11175_15_gram21_right := by decide +kernel

private def box11175_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram21_left.bind (run row11175Orientation.signs 14 0x80628652863265326031324082b5b285426382438043604340313240))).map Grid.toRows)
private def box11175_15_gram22_run0 : Option (Grid 12) := box11175_15_gram22_run0Rows.map Grid.ofRows
private theorem box11175_15_gram22_run0_eq : (box11175_15_gram21_left.bind (run row11175Orientation.signs 14 0x80628652863265326031324082b5b285426382438043604340313240)) = box11175_15_gram22_run0 := by decide +kernel

private theorem box11175_15_gram22_run : box11175_15_gram21_left.bind (run row11175Orientation.signs 14 0x80628652863265326031324082b5b285426382438043604340313240) = box11175_15_gram22_run0 :=
  box11175_15_gram22_run0_eq

def box11175_15_gram22 : Tree 12 := .close 14 0x80628652863265326031324082b5b285426382438043604340313240
private theorem box11175_15_gram22_checked : box11175_15_gram22.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box11175_15_gram22_run (by decide +kernel)

private def box11175_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram21_right.bind (run row11175Orientation.signs 12 0x8652863265328240324082b5b28542638243804340313240))).map Grid.toRows)
private def box11175_15_gram23_run0 : Option (Grid 12) := box11175_15_gram23_run0Rows.map Grid.ofRows
private theorem box11175_15_gram23_run0_eq : (box11175_15_gram21_right.bind (run row11175Orientation.signs 12 0x8652863265328240324082b5b28542638243804340313240)) = box11175_15_gram23_run0 := by decide +kernel

private theorem box11175_15_gram23_run : box11175_15_gram21_right.bind (run row11175Orientation.signs 12 0x8652863265328240324082b5b28542638243804340313240) = box11175_15_gram23_run0 :=
  box11175_15_gram23_run0_eq

def box11175_15_gram23 : Tree 12 := .close 12 0x8652863265328240324082b5b28542638243804340313240
private theorem box11175_15_gram23_checked : box11175_15_gram23.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram23_run (by decide +kernel)

def box11175_15_gram21 : Tree 12 := .split 10 0x8496865282b5b28582b5b28582b5b28582656532 3 4 (86994545776877) box11175_15_gram22 box11175_15_gram23
private theorem box11175_15_gram21_checked : box11175_15_gram21.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box11175_15_gram21_run box11175_15_gram21_left_eq box11175_15_gram21_right_eq box11175_15_gram22_checked box11175_15_gram23_checked

def box11175_15_gram17 : Tree 12 := .split 2 0x32404031 3 6 (50125081912642) box11175_15_gram18 box11175_15_gram21
private theorem box11175_15_gram17_checked : box11175_15_gram17.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box11175_15_gram17_run box11175_15_gram17_left_eq box11175_15_gram17_right_eq box11175_15_gram18_checked box11175_15_gram21_checked

def box11175_15_gram3 : Tree 12 := .split 0 0x0 3 4 (67955154502452) box11175_15_gram4 box11175_15_gram17
private theorem box11175_15_gram3_checked : box11175_15_gram3.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram3_run box11175_15_gram3_left_eq box11175_15_gram3_right_eq box11175_15_gram4_checked box11175_15_gram17_checked

private theorem box11175_15_gram24_run : box11175_15_gram2_right.bind (run row11175Orientation.signs 0 0x0) = box11175_15_gram2_right :=
  run_from_zero row11175Orientation.signs 0 box11175_15_gram2_right

private def box11175_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram2_right 0 0 3 4 (67955154502452) false).map Grid.toRows)
private def box11175_15_gram24_left : Option (Grid 12) := box11175_15_gram24_leftRows.map Grid.ofRows
private theorem box11175_15_gram24_left_eq : splitChild? row11175Orientation.signs box11175_15_gram2_right 0 0 3 4 (67955154502452) false = box11175_15_gram24_left := by decide +kernel

private def box11175_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram2_right 0 0 3 4 (67955154502452) true).map Grid.toRows)
private def box11175_15_gram24_right : Option (Grid 12) := box11175_15_gram24_rightRows.map Grid.ofRows
private theorem box11175_15_gram24_right_eq : splitChild? row11175Orientation.signs box11175_15_gram2_right 0 0 3 4 (67955154502452) true = box11175_15_gram24_right := by decide +kernel

private theorem box11175_15_gram25_run : box11175_15_gram24_left.bind (run row11175Orientation.signs 0 0x0) = box11175_15_gram24_left :=
  run_from_zero row11175Orientation.signs 0 box11175_15_gram24_left

private def box11175_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram24_left 0 0 3 6 (90622501830722) false).map Grid.toRows)
private def box11175_15_gram25_left : Option (Grid 12) := box11175_15_gram25_leftRows.map Grid.ofRows
private theorem box11175_15_gram25_left_eq : splitChild? row11175Orientation.signs box11175_15_gram24_left 0 0 3 6 (90622501830722) false = box11175_15_gram25_left := by decide +kernel

private def box11175_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram24_left 0 0 3 6 (90622501830722) true).map Grid.toRows)
private def box11175_15_gram25_right : Option (Grid 12) := box11175_15_gram25_rightRows.map Grid.ofRows
private theorem box11175_15_gram25_right_eq : splitChild? row11175Orientation.signs box11175_15_gram24_left 0 0 3 6 (90622501830722) true = box11175_15_gram25_right := by decide +kernel

private def box11175_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram25_left.bind (run row11175Orientation.signs 1 0x5463))).map Grid.toRows)
private def box11175_15_gram26_run0 : Option (Grid 12) := box11175_15_gram26_run0Rows.map Grid.ofRows
private theorem box11175_15_gram26_run0_eq : (box11175_15_gram25_left.bind (run row11175Orientation.signs 1 0x5463)) = box11175_15_gram26_run0 := by decide +kernel

private theorem box11175_15_gram26_run : box11175_15_gram25_left.bind (run row11175Orientation.signs 1 0x5463) = box11175_15_gram26_run0 :=
  box11175_15_gram26_run0_eq

private def box11175_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram26_run0 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11175_15_gram26_left : Option (Grid 12) := box11175_15_gram26_leftRows.map Grid.ofRows
private theorem box11175_15_gram26_left_eq : splitChild? row11175Orientation.signs box11175_15_gram26_run0 0 0 3 4 (48915763228027) false = box11175_15_gram26_left := by decide +kernel

private def box11175_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram26_run0 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11175_15_gram26_right : Option (Grid 12) := box11175_15_gram26_rightRows.map Grid.ofRows
private theorem box11175_15_gram26_right_eq : splitChild? row11175Orientation.signs box11175_15_gram26_run0 0 0 3 4 (48915763228027) true = box11175_15_gram26_right := by decide +kernel

private def box11175_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram26_left.bind (run row11175Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box11175_15_gram27_run0 : Option (Grid 12) := box11175_15_gram27_run0Rows.map Grid.ofRows
private theorem box11175_15_gram27_run0_eq : (box11175_15_gram26_left.bind (run row11175Orientation.signs 2 0xa0414031)) = box11175_15_gram27_run0 := by decide +kernel

private theorem box11175_15_gram27_run : box11175_15_gram26_left.bind (run row11175Orientation.signs 2 0xa0414031) = box11175_15_gram27_run0 :=
  box11175_15_gram27_run0_eq

private def box11175_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram27_run0 0 0 3 6 (80498146851202) false).map Grid.toRows)
private def box11175_15_gram27_left : Option (Grid 12) := box11175_15_gram27_leftRows.map Grid.ofRows
private theorem box11175_15_gram27_left_eq : splitChild? row11175Orientation.signs box11175_15_gram27_run0 0 0 3 6 (80498146851202) false = box11175_15_gram27_left := by decide +kernel

private def box11175_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram27_run0 0 0 3 6 (80498146851202) true).map Grid.toRows)
private def box11175_15_gram27_right : Option (Grid 12) := box11175_15_gram27_rightRows.map Grid.ofRows
private theorem box11175_15_gram27_right_eq : splitChild? row11175Orientation.signs box11175_15_gram27_run0 0 0 3 6 (80498146851202) true = box11175_15_gram27_right := by decide +kernel

private def box11175_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram27_left.bind (run row11175Orientation.signs 6 0x726332609364706360436031))).map Grid.toRows)
private def box11175_15_gram28_run0 : Option (Grid 12) := box11175_15_gram28_run0Rows.map Grid.ofRows
private theorem box11175_15_gram28_run0_eq : (box11175_15_gram27_left.bind (run row11175Orientation.signs 6 0x726332609364706360436031)) = box11175_15_gram28_run0 := by decide +kernel

private theorem box11175_15_gram28_run : box11175_15_gram27_left.bind (run row11175Orientation.signs 6 0x726332609364706360436031) = box11175_15_gram28_run0 :=
  box11175_15_gram28_run0_eq

private def box11175_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram28_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11175_15_gram28_left : Option (Grid 12) := box11175_15_gram28_leftRows.map Grid.ofRows
private theorem box11175_15_gram28_left_eq : splitChild? row11175Orientation.signs box11175_15_gram28_run0 0 0 3 4 (39396067590814) false = box11175_15_gram28_left := by decide +kernel

private def box11175_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram28_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11175_15_gram28_right : Option (Grid 12) := box11175_15_gram28_rightRows.map Grid.ofRows
private theorem box11175_15_gram28_right_eq : splitChild? row11175Orientation.signs box11175_15_gram28_run0 0 0 3 4 (39396067590814) true = box11175_15_gram28_right := by decide +kernel

private def box11175_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram28_left.bind (run row11175Orientation.signs 27 0x42baa2b9b285a2747263426392438243b482326082b5b285a96484934263824360313260a276a6749364849374636143604340317430))).map Grid.toRows)
private def box11175_15_gram29_run0 : Option (Grid 12) := box11175_15_gram29_run0Rows.map Grid.ofRows
private theorem box11175_15_gram29_run0_eq : (box11175_15_gram28_left.bind (run row11175Orientation.signs 27 0x42baa2b9b285a2747263426392438243b482326082b5b285a96484934263824360313260a276a6749364849374636143604340317430)) = box11175_15_gram29_run0 := by decide +kernel

private theorem box11175_15_gram29_run : box11175_15_gram28_left.bind (run row11175Orientation.signs 27 0x42baa2b9b285a2747263426392438243b482326082b5b285a96484934263824360313260a276a6749364849374636143604340317430) = box11175_15_gram29_run0 :=
  box11175_15_gram29_run0_eq

def box11175_15_gram29 : Tree 12 := .close 27 0x42baa2b9b285a2747263426392438243b482326082b5b285a96484934263824360313260a276a6749364849374636143604340317430
private theorem box11175_15_gram29_checked : box11175_15_gram29.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box11175_15_gram29_run (by decide +kernel)

private def box11175_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram28_right.bind (run row11175Orientation.signs 19 0x84323240842042baa2b9a29782b5b28572639243824380438490a2403240a097904390414031))).map Grid.toRows)
private def box11175_15_gram30_run0 : Option (Grid 12) := box11175_15_gram30_run0Rows.map Grid.ofRows
private theorem box11175_15_gram30_run0_eq : (box11175_15_gram28_right.bind (run row11175Orientation.signs 19 0x84323240842042baa2b9a29782b5b28572639243824380438490a2403240a097904390414031)) = box11175_15_gram30_run0 := by decide +kernel

private theorem box11175_15_gram30_run : box11175_15_gram28_right.bind (run row11175Orientation.signs 19 0x84323240842042baa2b9a29782b5b28572639243824380438490a2403240a097904390414031) = box11175_15_gram30_run0 :=
  box11175_15_gram30_run0_eq

def box11175_15_gram30 : Tree 12 := .close 19 0x84323240842042baa2b9a29782b5b28572639243824380438490a2403240a097904390414031
private theorem box11175_15_gram30_checked : box11175_15_gram30.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram30_run (by decide +kernel)

def box11175_15_gram28 : Tree 12 := .split 6 0x726332609364706360436031 3 4 (39396067590814) box11175_15_gram29 box11175_15_gram30
private theorem box11175_15_gram28_checked : box11175_15_gram28.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram28_run box11175_15_gram28_left_eq box11175_15_gram28_right_eq box11175_15_gram29_checked box11175_15_gram30_checked

private def box11175_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram27_right.bind (run row11175Orientation.signs 3 0x93647163a643))).map Grid.toRows)
private def box11175_15_gram31_run0 : Option (Grid 12) := box11175_15_gram31_run0Rows.map Grid.ofRows
private theorem box11175_15_gram31_run0_eq : (box11175_15_gram27_right.bind (run row11175Orientation.signs 3 0x93647163a643)) = box11175_15_gram31_run0 := by decide +kernel

private theorem box11175_15_gram31_run : box11175_15_gram27_right.bind (run row11175Orientation.signs 3 0x93647163a643) = box11175_15_gram31_run0 :=
  box11175_15_gram31_run0_eq

private def box11175_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram31_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11175_15_gram31_left : Option (Grid 12) := box11175_15_gram31_leftRows.map Grid.ofRows
private theorem box11175_15_gram31_left_eq : splitChild? row11175Orientation.signs box11175_15_gram31_run0 0 0 3 4 (39396067590814) false = box11175_15_gram31_left := by decide +kernel

private def box11175_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram31_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11175_15_gram31_right : Option (Grid 12) := box11175_15_gram31_rightRows.map Grid.ofRows
private theorem box11175_15_gram31_right_eq : splitChild? row11175Orientation.signs box11175_15_gram31_run0 0 0 3 4 (39396067590814) true = box11175_15_gram31_right := by decide +kernel

private def box11175_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram31_left.bind (run row11175Orientation.signs 19 0x82b5b285b1838243a96484938193603132402140b398a6749364746381436143604374314031))).map Grid.toRows)
private def box11175_15_gram32_run0 : Option (Grid 12) := box11175_15_gram32_run0Rows.map Grid.ofRows
private theorem box11175_15_gram32_run0_eq : (box11175_15_gram31_left.bind (run row11175Orientation.signs 19 0x82b5b285b1838243a96484938193603132402140b398a6749364746381436143604374314031)) = box11175_15_gram32_run0 := by decide +kernel

private theorem box11175_15_gram32_run : box11175_15_gram31_left.bind (run row11175Orientation.signs 19 0x82b5b285b1838243a96484938193603132402140b398a6749364746381436143604374314031) = box11175_15_gram32_run0 :=
  box11175_15_gram32_run0_eq

private def box11175_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram32_run0 0 0 3 6 (85560324340962) false).map Grid.toRows)
private def box11175_15_gram32_left : Option (Grid 12) := box11175_15_gram32_leftRows.map Grid.ofRows
private theorem box11175_15_gram32_left_eq : splitChild? row11175Orientation.signs box11175_15_gram32_run0 0 0 3 6 (85560324340962) false = box11175_15_gram32_left := by decide +kernel

private def box11175_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram32_run0 0 0 3 6 (85560324340962) true).map Grid.toRows)
private def box11175_15_gram32_right : Option (Grid 12) := box11175_15_gram32_rightRows.map Grid.ofRows
private theorem box11175_15_gram32_right_eq : splitChild? row11175Orientation.signs box11175_15_gram32_run0 0 0 3 6 (85560324340962) true = box11175_15_gram32_right := by decide +kernel

private def box11175_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram32_left.bind (run row11175Orientation.signs 18 0xb852b2717261217072b9b7a982b5b2859764746372637163706392438243614360433260))).map Grid.toRows)
private def box11175_15_gram33_run0 : Option (Grid 12) := box11175_15_gram33_run0Rows.map Grid.ofRows
private theorem box11175_15_gram33_run0_eq : (box11175_15_gram32_left.bind (run row11175Orientation.signs 18 0xb852b2717261217072b9b7a982b5b2859764746372637163706392438243614360433260)) = box11175_15_gram33_run0 := by decide +kernel

private theorem box11175_15_gram33_run : box11175_15_gram32_left.bind (run row11175Orientation.signs 18 0xb852b2717261217072b9b7a982b5b2859764746372637163706392438243614360433260) = box11175_15_gram33_run0 :=
  box11175_15_gram33_run0_eq

def box11175_15_gram33 : Tree 12 := .close 18 0xb852b2717261217072b9b7a982b5b2859764746372637163706392438243614360433260
private theorem box11175_15_gram33_checked : box11175_15_gram33.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box11175_15_gram33_run (by decide +kernel)

private def box11175_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram32_right.bind (run row11175Orientation.signs 10 0x73bab7a9b3a9a397a376a964976493647463a643))).map Grid.toRows)
private def box11175_15_gram34_run0 : Option (Grid 12) := box11175_15_gram34_run0Rows.map Grid.ofRows
private theorem box11175_15_gram34_run0_eq : (box11175_15_gram32_right.bind (run row11175Orientation.signs 10 0x73bab7a9b3a9a397a376a964976493647463a643)) = box11175_15_gram34_run0 := by decide +kernel

private theorem box11175_15_gram34_run : box11175_15_gram32_right.bind (run row11175Orientation.signs 10 0x73bab7a9b3a9a397a376a964976493647463a643) = box11175_15_gram34_run0 :=
  box11175_15_gram34_run0_eq

def box11175_15_gram34 : Tree 12 := .close 10 0x73bab7a9b3a9a397a376a964976493647463a643
private theorem box11175_15_gram34_checked : box11175_15_gram34.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram34_run (by decide +kernel)

def box11175_15_gram32 : Tree 12 := .split 19 0x82b5b285b1838243a96484938193603132402140b398a6749364746381436143604374314031 3 6 (85560324340962) box11175_15_gram33 box11175_15_gram34
private theorem box11175_15_gram32_checked : box11175_15_gram32.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram32_run box11175_15_gram32_left_eq box11175_15_gram32_right_eq box11175_15_gram33_checked box11175_15_gram34_checked

private def box11175_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram31_right.bind (run row11175Orientation.signs 23 0x84323240842042baa2b982b5b285a27474637263426392438243804332407430a276849372637063604340313240))).map Grid.toRows)
private def box11175_15_gram35_run0 : Option (Grid 12) := box11175_15_gram35_run0Rows.map Grid.ofRows
private theorem box11175_15_gram35_run0_eq : (box11175_15_gram31_right.bind (run row11175Orientation.signs 23 0x84323240842042baa2b982b5b285a27474637263426392438243804332407430a276849372637063604340313240)) = box11175_15_gram35_run0 := by decide +kernel

private theorem box11175_15_gram35_run : box11175_15_gram31_right.bind (run row11175Orientation.signs 23 0x84323240842042baa2b982b5b285a27474637263426392438243804332407430a276849372637063604340313240) = box11175_15_gram35_run0 :=
  box11175_15_gram35_run0_eq

def box11175_15_gram35 : Tree 12 := .close 23 0x84323240842042baa2b982b5b285a27474637263426392438243804332407430a276849372637063604340313240
private theorem box11175_15_gram35_checked : box11175_15_gram35.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram35_run (by decide +kernel)

def box11175_15_gram31 : Tree 12 := .split 3 0x93647163a643 3 4 (39396067590814) box11175_15_gram32 box11175_15_gram35
private theorem box11175_15_gram31_checked : box11175_15_gram31.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box11175_15_gram31_run box11175_15_gram31_left_eq box11175_15_gram31_right_eq box11175_15_gram32_checked box11175_15_gram35_checked

def box11175_15_gram27 : Tree 12 := .split 2 0xa0414031 3 6 (80498146851202) box11175_15_gram28 box11175_15_gram31
private theorem box11175_15_gram27_checked : box11175_15_gram27.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram27_run box11175_15_gram27_left_eq box11175_15_gram27_right_eq box11175_15_gram28_checked box11175_15_gram31_checked

private def box11175_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram26_right.bind (run row11175Orientation.signs 21 0x42baa2b9b285a2439243b4525432a29782b5b28542638243a27684937263324054209364a64350434031))).map Grid.toRows)
private def box11175_15_gram36_run0 : Option (Grid 12) := box11175_15_gram36_run0Rows.map Grid.ofRows
private theorem box11175_15_gram36_run0_eq : (box11175_15_gram26_right.bind (run row11175Orientation.signs 21 0x42baa2b9b285a2439243b4525432a29782b5b28542638243a27684937263324054209364a64350434031)) = box11175_15_gram36_run0 := by decide +kernel

private theorem box11175_15_gram36_run : box11175_15_gram26_right.bind (run row11175Orientation.signs 21 0x42baa2b9b285a2439243b4525432a29782b5b28542638243a27684937263324054209364a64350434031) = box11175_15_gram36_run0 :=
  box11175_15_gram36_run0_eq

def box11175_15_gram36 : Tree 12 := .close 21 0x42baa2b9b285a2439243b4525432a29782b5b28542638243a27684937263324054209364a64350434031
private theorem box11175_15_gram36_checked : box11175_15_gram36.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram36_run (by decide +kernel)

def box11175_15_gram26 : Tree 12 := .split 1 0x5463 3 4 (48915763228027) box11175_15_gram27 box11175_15_gram36
private theorem box11175_15_gram26_checked : box11175_15_gram26.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram26_run box11175_15_gram26_left_eq box11175_15_gram26_right_eq box11175_15_gram27_checked box11175_15_gram36_checked

private def box11175_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram25_right.bind (run row11175Orientation.signs 2 0x5463a643))).map Grid.toRows)
private def box11175_15_gram37_run0 : Option (Grid 12) := box11175_15_gram37_run0Rows.map Grid.ofRows
private theorem box11175_15_gram37_run0_eq : (box11175_15_gram25_right.bind (run row11175Orientation.signs 2 0x5463a643)) = box11175_15_gram37_run0 := by decide +kernel

private theorem box11175_15_gram37_run : box11175_15_gram25_right.bind (run row11175Orientation.signs 2 0x5463a643) = box11175_15_gram37_run0 :=
  box11175_15_gram37_run0_eq

private def box11175_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram37_run0 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11175_15_gram37_left : Option (Grid 12) := box11175_15_gram37_leftRows.map Grid.ofRows
private theorem box11175_15_gram37_left_eq : splitChild? row11175Orientation.signs box11175_15_gram37_run0 0 0 3 4 (48915763228027) false = box11175_15_gram37_left := by decide +kernel

private def box11175_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram37_run0 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11175_15_gram37_right : Option (Grid 12) := box11175_15_gram37_rightRows.map Grid.ofRows
private theorem box11175_15_gram37_right_eq : splitChild? row11175Orientation.signs box11175_15_gram37_run0 0 0 3 4 (48915763228027) true = box11175_15_gram37_right := by decide +kernel

private def box11175_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram37_left.bind (run row11175Orientation.signs 3 0xa04190414031))).map Grid.toRows)
private def box11175_15_gram38_run0 : Option (Grid 12) := box11175_15_gram38_run0Rows.map Grid.ofRows
private theorem box11175_15_gram38_run0_eq : (box11175_15_gram37_left.bind (run row11175Orientation.signs 3 0xa04190414031)) = box11175_15_gram38_run0 := by decide +kernel

private theorem box11175_15_gram38_run : box11175_15_gram37_left.bind (run row11175Orientation.signs 3 0xa04190414031) = box11175_15_gram38_run0 :=
  box11175_15_gram38_run0_eq

private def box11175_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram38_run0 0 0 3 6 (100746856810242) false).map Grid.toRows)
private def box11175_15_gram38_left : Option (Grid 12) := box11175_15_gram38_leftRows.map Grid.ofRows
private theorem box11175_15_gram38_left_eq : splitChild? row11175Orientation.signs box11175_15_gram38_run0 0 0 3 6 (100746856810242) false = box11175_15_gram38_left := by decide +kernel

private def box11175_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram38_run0 0 0 3 6 (100746856810242) true).map Grid.toRows)
private def box11175_15_gram38_right : Option (Grid 12) := box11175_15_gram38_rightRows.map Grid.ofRows
private theorem box11175_15_gram38_right_eq : splitChild? row11175Orientation.signs box11175_15_gram38_run0 0 0 3 6 (100746856810242) true = box11175_15_gram38_right := by decide +kernel

private def box11175_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram38_left.bind (run row11175Orientation.signs 5 0xa0979043936470636043))).map Grid.toRows)
private def box11175_15_gram39_run0 : Option (Grid 12) := box11175_15_gram39_run0Rows.map Grid.ofRows
private theorem box11175_15_gram39_run0_eq : (box11175_15_gram38_left.bind (run row11175Orientation.signs 5 0xa0979043936470636043)) = box11175_15_gram39_run0 := by decide +kernel

private theorem box11175_15_gram39_run : box11175_15_gram38_left.bind (run row11175Orientation.signs 5 0xa0979043936470636043) = box11175_15_gram39_run0 :=
  box11175_15_gram39_run0_eq

private def box11175_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram39_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11175_15_gram39_left : Option (Grid 12) := box11175_15_gram39_leftRows.map Grid.ofRows
private theorem box11175_15_gram39_left_eq : splitChild? row11175Orientation.signs box11175_15_gram39_run0 0 0 3 4 (39396067590814) false = box11175_15_gram39_left := by decide +kernel

private def box11175_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram39_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11175_15_gram39_right : Option (Grid 12) := box11175_15_gram39_rightRows.map Grid.ofRows
private theorem box11175_15_gram39_right_eq : splitChild? row11175Orientation.signs box11175_15_gram39_run0 0 0 3 4 (39396067590814) true = box11175_15_gram39_right := by decide +kernel

private def box11175_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram39_left.bind (run row11175Orientation.signs 22 0xa170a0b970b9b7a9b0a4a964b493b0939043b3a9b398a397a097a376a6749764936474637063904360434031))).map Grid.toRows)
private def box11175_15_gram40_run0 : Option (Grid 12) := box11175_15_gram40_run0Rows.map Grid.ofRows
private theorem box11175_15_gram40_run0_eq : (box11175_15_gram39_left.bind (run row11175Orientation.signs 22 0xa170a0b970b9b7a9b0a4a964b493b0939043b3a9b398a397a097a376a6749764936474637063904360434031)) = box11175_15_gram40_run0 := by decide +kernel

private theorem box11175_15_gram40_run : box11175_15_gram39_left.bind (run row11175Orientation.signs 22 0xa170a0b970b9b7a9b0a4a964b493b0939043b3a9b398a397a097a376a6749764936474637063904360434031) = box11175_15_gram40_run0 :=
  box11175_15_gram40_run0_eq

def box11175_15_gram40 : Tree 12 := .close 22 0xa170a0b970b9b7a9b0a4a964b493b0939043b3a9b398a397a097a376a6749764936474637063904360434031
private theorem box11175_15_gram40_checked : box11175_15_gram40.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box11175_15_gram40_run (by decide +kernel)

private def box11175_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram39_right.bind (run row11175Orientation.signs 14 0xb0a9b0a4b490a0b9b098b097a097b0a4976474637063904360434031))).map Grid.toRows)
private def box11175_15_gram41_run0 : Option (Grid 12) := box11175_15_gram41_run0Rows.map Grid.ofRows
private theorem box11175_15_gram41_run0_eq : (box11175_15_gram39_right.bind (run row11175Orientation.signs 14 0xb0a9b0a4b490a0b9b098b097a097b0a4976474637063904360434031)) = box11175_15_gram41_run0 := by decide +kernel

private theorem box11175_15_gram41_run : box11175_15_gram39_right.bind (run row11175Orientation.signs 14 0xb0a9b0a4b490a0b9b098b097a097b0a4976474637063904360434031) = box11175_15_gram41_run0 :=
  box11175_15_gram41_run0_eq

def box11175_15_gram41 : Tree 12 := .close 14 0xb0a9b0a4b490a0b9b098b097a097b0a4976474637063904360434031
private theorem box11175_15_gram41_checked : box11175_15_gram41.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram41_run (by decide +kernel)

def box11175_15_gram39 : Tree 12 := .split 5 0xa0979043936470636043 3 4 (39396067590814) box11175_15_gram40 box11175_15_gram41
private theorem box11175_15_gram39_checked : box11175_15_gram39.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram39_run box11175_15_gram39_left_eq box11175_15_gram39_right_eq box11175_15_gram40_checked box11175_15_gram41_checked

private def box11175_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram38_right.bind (run row11175Orientation.signs 5 0xa0979043936470636043))).map Grid.toRows)
private def box11175_15_gram42_run0 : Option (Grid 12) := box11175_15_gram42_run0Rows.map Grid.ofRows
private theorem box11175_15_gram42_run0_eq : (box11175_15_gram38_right.bind (run row11175Orientation.signs 5 0xa0979043936470636043)) = box11175_15_gram42_run0 := by decide +kernel

private theorem box11175_15_gram42_run : box11175_15_gram38_right.bind (run row11175Orientation.signs 5 0xa0979043936470636043) = box11175_15_gram42_run0 :=
  box11175_15_gram42_run0_eq

private def box11175_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram42_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11175_15_gram42_left : Option (Grid 12) := box11175_15_gram42_leftRows.map Grid.ofRows
private theorem box11175_15_gram42_left_eq : splitChild? row11175Orientation.signs box11175_15_gram42_run0 0 0 3 4 (39396067590814) false = box11175_15_gram42_left := by decide +kernel

private def box11175_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram42_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11175_15_gram42_right : Option (Grid 12) := box11175_15_gram42_rightRows.map Grid.ofRows
private theorem box11175_15_gram42_right_eq : splitChild? row11175Orientation.signs box11175_15_gram42_run0 0 0 3 4 (39396067590814) true = box11175_15_gram42_right := by decide +kernel

private def box11175_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram42_left.bind (run row11175Orientation.signs 16 0x70b9b7a9b0a4a964b093a6439043a3b9b3a9b398a397a3769764936474634031))).map Grid.toRows)
private def box11175_15_gram43_run0 : Option (Grid 12) := box11175_15_gram43_run0Rows.map Grid.ofRows
private theorem box11175_15_gram43_run0_eq : (box11175_15_gram42_left.bind (run row11175Orientation.signs 16 0x70b9b7a9b0a4a964b093a6439043a3b9b3a9b398a397a3769764936474634031)) = box11175_15_gram43_run0 := by decide +kernel

private theorem box11175_15_gram43_run : box11175_15_gram42_left.bind (run row11175Orientation.signs 16 0x70b9b7a9b0a4a964b093a6439043a3b9b3a9b398a397a3769764936474634031) = box11175_15_gram43_run0 :=
  box11175_15_gram43_run0_eq

def box11175_15_gram43 : Tree 12 := .close 16 0x70b9b7a9b0a4a964b093a6439043a3b9b3a9b398a397a3769764936474634031
private theorem box11175_15_gram43_checked : box11175_15_gram43.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box11175_15_gram43_run (by decide +kernel)

private def box11175_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram42_right.bind (run row11175Orientation.signs 21 0xb0a9b0a4a964b493a0b9b3a9b398b098b097a097a376b0a4a6749764936474637063a643904360434031))).map Grid.toRows)
private def box11175_15_gram44_run0 : Option (Grid 12) := box11175_15_gram44_run0Rows.map Grid.ofRows
private theorem box11175_15_gram44_run0_eq : (box11175_15_gram42_right.bind (run row11175Orientation.signs 21 0xb0a9b0a4a964b493a0b9b3a9b398b098b097a097a376b0a4a6749764936474637063a643904360434031)) = box11175_15_gram44_run0 := by decide +kernel

private theorem box11175_15_gram44_run : box11175_15_gram42_right.bind (run row11175Orientation.signs 21 0xb0a9b0a4a964b493a0b9b3a9b398b098b097a097a376b0a4a6749764936474637063a643904360434031) = box11175_15_gram44_run0 :=
  box11175_15_gram44_run0_eq

def box11175_15_gram44 : Tree 12 := .close 21 0xb0a9b0a4a964b493a0b9b3a9b398b098b097a097a376b0a4a6749764936474637063a643904360434031
private theorem box11175_15_gram44_checked : box11175_15_gram44.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram44_run (by decide +kernel)

def box11175_15_gram42 : Tree 12 := .split 5 0xa0979043936470636043 3 4 (39396067590814) box11175_15_gram43 box11175_15_gram44
private theorem box11175_15_gram42_checked : box11175_15_gram42.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box11175_15_gram42_run box11175_15_gram42_left_eq box11175_15_gram42_right_eq box11175_15_gram43_checked box11175_15_gram44_checked

def box11175_15_gram38 : Tree 12 := .split 3 0xa04190414031 3 6 (100746856810242) box11175_15_gram39 box11175_15_gram42
private theorem box11175_15_gram38_checked : box11175_15_gram38.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram38_run box11175_15_gram38_left_eq box11175_15_gram38_right_eq box11175_15_gram39_checked box11175_15_gram42_checked

private def box11175_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram37_right.bind (run row11175Orientation.signs 16 0xa7b9b7a9b792b285926482547263426392435432324054209364846350434031))).map Grid.toRows)
private def box11175_15_gram45_run0 : Option (Grid 12) := box11175_15_gram45_run0Rows.map Grid.ofRows
private theorem box11175_15_gram45_run0_eq : (box11175_15_gram37_right.bind (run row11175Orientation.signs 16 0xa7b9b7a9b792b285926482547263426392435432324054209364846350434031)) = box11175_15_gram45_run0 := by decide +kernel

private theorem box11175_15_gram45_run : box11175_15_gram37_right.bind (run row11175Orientation.signs 16 0xa7b9b7a9b792b285926482547263426392435432324054209364846350434031) = box11175_15_gram45_run0 :=
  box11175_15_gram45_run0_eq

def box11175_15_gram45 : Tree 12 := .close 16 0xa7b9b7a9b792b285926482547263426392435432324054209364846350434031
private theorem box11175_15_gram45_checked : box11175_15_gram45.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram45_run (by decide +kernel)

def box11175_15_gram37 : Tree 12 := .split 2 0x5463a643 3 4 (48915763228027) box11175_15_gram38 box11175_15_gram45
private theorem box11175_15_gram37_checked : box11175_15_gram37.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box11175_15_gram37_run box11175_15_gram37_left_eq box11175_15_gram37_right_eq box11175_15_gram38_checked box11175_15_gram45_checked

def box11175_15_gram25 : Tree 12 := .split 0 0x0 3 6 (90622501830722) box11175_15_gram26 box11175_15_gram37
private theorem box11175_15_gram25_checked : box11175_15_gram25.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram25_run box11175_15_gram25_left_eq box11175_15_gram25_right_eq box11175_15_gram26_checked box11175_15_gram37_checked

private def box11175_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram24_right.bind (run row11175Orientation.signs 20 0x82b5b285324082b5b28582656532654354325420a2767263426392435043324093645463a6434031))).map Grid.toRows)
private def box11175_15_gram46_run0 : Option (Grid 12) := box11175_15_gram46_run0Rows.map Grid.ofRows
private theorem box11175_15_gram46_run0_eq : (box11175_15_gram24_right.bind (run row11175Orientation.signs 20 0x82b5b285324082b5b28582656532654354325420a2767263426392435043324093645463a6434031)) = box11175_15_gram46_run0 := by decide +kernel

private theorem box11175_15_gram46_run : box11175_15_gram24_right.bind (run row11175Orientation.signs 20 0x82b5b285324082b5b28582656532654354325420a2767263426392435043324093645463a6434031) = box11175_15_gram46_run0 :=
  box11175_15_gram46_run0_eq

private def box11175_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram46_run0 0 0 3 6 (90622501830722) false).map Grid.toRows)
private def box11175_15_gram46_left : Option (Grid 12) := box11175_15_gram46_leftRows.map Grid.ofRows
private theorem box11175_15_gram46_left_eq : splitChild? row11175Orientation.signs box11175_15_gram46_run0 0 0 3 6 (90622501830722) false = box11175_15_gram46_left := by decide +kernel

private def box11175_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram46_run0 0 0 3 6 (90622501830722) true).map Grid.toRows)
private def box11175_15_gram46_right : Option (Grid 12) := box11175_15_gram46_rightRows.map Grid.ofRows
private theorem box11175_15_gram46_right_eq : splitChild? row11175Orientation.signs box11175_15_gram46_run0 0 0 3 6 (90622501830722) true = box11175_15_gram46_right := by decide +kernel

private def box11175_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram46_left.bind (run row11175Orientation.signs 27 0x80434382436280428432324042baa2b9849682b5b28582658463865286326532324042baa2b9a29782b5b28582659264726342636532))).map Grid.toRows)
private def box11175_15_gram47_run0 : Option (Grid 12) := box11175_15_gram47_run0Rows.map Grid.ofRows
private theorem box11175_15_gram47_run0_eq : (box11175_15_gram46_left.bind (run row11175Orientation.signs 27 0x80434382436280428432324042baa2b9849682b5b28582658463865286326532324042baa2b9a29782b5b28582659264726342636532)) = box11175_15_gram47_run0 := by decide +kernel

private theorem box11175_15_gram47_run : box11175_15_gram46_left.bind (run row11175Orientation.signs 27 0x80434382436280428432324042baa2b9849682b5b28582658463865286326532324042baa2b9a29782b5b28582659264726342636532) = box11175_15_gram47_run0 :=
  box11175_15_gram47_run0_eq

def box11175_15_gram47 : Tree 12 := .close 27 0x80434382436280428432324042baa2b9849682b5b28582658463865286326532324042baa2b9a29782b5b28582659264726342636532
private theorem box11175_15_gram47_checked : box11175_15_gram47.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box11175_15_gram47_run (by decide +kernel)

private def box11175_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram46_right.bind (run row11175Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11175_15_gram48_run0 : Option (Grid 12) := box11175_15_gram48_run0Rows.map Grid.ofRows
private theorem box11175_15_gram48_run0_eq : (box11175_15_gram46_right.bind (run row11175Orientation.signs 2 0x43203264)) = box11175_15_gram48_run0 := by decide +kernel

private theorem box11175_15_gram48_run : box11175_15_gram46_right.bind (run row11175Orientation.signs 2 0x43203264) = box11175_15_gram48_run0 :=
  box11175_15_gram48_run0_eq

def box11175_15_gram48 : Tree 12 := .close 2 0x43203264
private theorem box11175_15_gram48_checked : box11175_15_gram48.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram48_run (by decide +kernel)

def box11175_15_gram46 : Tree 12 := .split 20 0x82b5b285324082b5b28582656532654354325420a2767263426392435043324093645463a6434031 3 6 (90622501830722) box11175_15_gram47 box11175_15_gram48
private theorem box11175_15_gram46_checked : box11175_15_gram46.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box11175_15_gram46_run box11175_15_gram46_left_eq box11175_15_gram46_right_eq box11175_15_gram47_checked box11175_15_gram48_checked

def box11175_15_gram24 : Tree 12 := .split 0 0x0 3 4 (67955154502452) box11175_15_gram25 box11175_15_gram46
private theorem box11175_15_gram24_checked : box11175_15_gram24.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11175_15_gram24_run box11175_15_gram24_left_eq box11175_15_gram24_right_eq box11175_15_gram25_checked box11175_15_gram46_checked

def box11175_15_gram2 : Tree 12 := .split 1 0x3210 3 6 (70373791871682) box11175_15_gram3 box11175_15_gram24
private theorem box11175_15_gram2_checked : box11175_15_gram2.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram2_run box11175_15_gram2_left_eq box11175_15_gram2_right_eq box11175_15_gram3_checked box11175_15_gram24_checked

private def box11175_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram1_right.bind (run row11175Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11175_15_gram49_run0 : Option (Grid 12) := box11175_15_gram49_run0Rows.map Grid.ofRows
private theorem box11175_15_gram49_run0_eq : (box11175_15_gram1_right.bind (run row11175Orientation.signs 1 0x3041)) = box11175_15_gram49_run0 := by decide +kernel

private theorem box11175_15_gram49_run : box11175_15_gram1_right.bind (run row11175Orientation.signs 1 0x3041) = box11175_15_gram49_run0 :=
  box11175_15_gram49_run0_eq

def box11175_15_gram49 : Tree 12 := .close 1 0x3041
private theorem box11175_15_gram49_checked : box11175_15_gram49.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram49_run (by decide +kernel)

def box11175_15_gram1 : Tree 12 := .split 0 0x0 3 4 (106033937051302) box11175_15_gram2 box11175_15_gram49
private theorem box11175_15_gram1_checked : box11175_15_gram1.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram1_run box11175_15_gram1_left_eq box11175_15_gram1_right_eq box11175_15_gram2_checked box11175_15_gram49_checked

private def box11175_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram0_right.bind (run row11175Orientation.signs 7 0x3210213084966083a64332618631))).map Grid.toRows)
private def box11175_15_gram50_run0 : Option (Grid 12) := box11175_15_gram50_run0Rows.map Grid.ofRows
private theorem box11175_15_gram50_run0_eq : (box11175_15_gram0_right.bind (run row11175Orientation.signs 7 0x3210213084966083a64332618631)) = box11175_15_gram50_run0 := by decide +kernel

private theorem box11175_15_gram50_run : box11175_15_gram0_right.bind (run row11175Orientation.signs 7 0x3210213084966083a64332618631) = box11175_15_gram50_run0 :=
  box11175_15_gram50_run0_eq

private def box11175_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram50_run0 0 0 3 4 (74816659957732) false).map Grid.toRows)
private def box11175_15_gram50_left : Option (Grid 12) := box11175_15_gram50_leftRows.map Grid.ofRows
private theorem box11175_15_gram50_left_eq : splitChild? row11175Orientation.signs box11175_15_gram50_run0 0 0 3 4 (74816659957732) false = box11175_15_gram50_left := by decide +kernel

private def box11175_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram50_run0 0 0 3 4 (74816659957732) true).map Grid.toRows)
private def box11175_15_gram50_right : Option (Grid 12) := box11175_15_gram50_rightRows.map Grid.ofRows
private theorem box11175_15_gram50_right_eq : splitChild? row11175Orientation.signs box11175_15_gram50_run0 0 0 3 4 (74816659957732) true = box11175_15_gram50_right := by decide +kernel

private def box11175_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram50_left.bind (run row11175Orientation.signs 3 0x908363949364))).map Grid.toRows)
private def box11175_15_gram51_run0 : Option (Grid 12) := box11175_15_gram51_run0Rows.map Grid.ofRows
private theorem box11175_15_gram51_run0_eq : (box11175_15_gram50_left.bind (run row11175Orientation.signs 3 0x908363949364)) = box11175_15_gram51_run0 := by decide +kernel

private theorem box11175_15_gram51_run : box11175_15_gram50_left.bind (run row11175Orientation.signs 3 0x908363949364) = box11175_15_gram51_run0 :=
  box11175_15_gram51_run0_eq

private def box11175_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram51_run0 0 0 3 6 (134116864728998) false).map Grid.toRows)
private def box11175_15_gram51_left : Option (Grid 12) := box11175_15_gram51_leftRows.map Grid.ofRows
private theorem box11175_15_gram51_left_eq : splitChild? row11175Orientation.signs box11175_15_gram51_run0 0 0 3 6 (134116864728998) false = box11175_15_gram51_left := by decide +kernel

private def box11175_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram51_run0 0 0 3 6 (134116864728998) true).map Grid.toRows)
private def box11175_15_gram51_right : Option (Grid 12) := box11175_15_gram51_rightRows.map Grid.ofRows
private theorem box11175_15_gram51_right_eq : splitChild? row11175Orientation.signs box11175_15_gram51_run0 0 0 3 6 (134116864728998) true = box11175_15_gram51_right := by decide +kernel

private def box11175_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram51_left.bind (run row11175Orientation.signs 3 0xa073a3767063))).map Grid.toRows)
private def box11175_15_gram52_run0 : Option (Grid 12) := box11175_15_gram52_run0Rows.map Grid.ofRows
private theorem box11175_15_gram52_run0_eq : (box11175_15_gram51_left.bind (run row11175Orientation.signs 3 0xa073a3767063)) = box11175_15_gram52_run0 := by decide +kernel

private theorem box11175_15_gram52_run : box11175_15_gram51_left.bind (run row11175Orientation.signs 3 0xa073a3767063) = box11175_15_gram52_run0 :=
  box11175_15_gram52_run0_eq

private def box11175_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram52_run0 0 0 3 4 (52346515955667) false).map Grid.toRows)
private def box11175_15_gram52_left : Option (Grid 12) := box11175_15_gram52_leftRows.map Grid.ofRows
private theorem box11175_15_gram52_left_eq : splitChild? row11175Orientation.signs box11175_15_gram52_run0 0 0 3 4 (52346515955667) false = box11175_15_gram52_left := by decide +kernel

private def box11175_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram52_run0 0 0 3 4 (52346515955667) true).map Grid.toRows)
private def box11175_15_gram52_right : Option (Grid 12) := box11175_15_gram52_rightRows.map Grid.ofRows
private theorem box11175_15_gram52_right_eq : splitChild? row11175Orientation.signs box11175_15_gram52_run0 0 0 3 4 (52346515955667) true = box11175_15_gram52_right := by decide +kernel

private def box11175_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram52_left.bind (run row11175Orientation.signs 11 0x3210b083924390432130b3a9b398a397936432644031))).map Grid.toRows)
private def box11175_15_gram53_run0 : Option (Grid 12) := box11175_15_gram53_run0Rows.map Grid.ofRows
private theorem box11175_15_gram53_run0_eq : (box11175_15_gram52_left.bind (run row11175Orientation.signs 11 0x3210b083924390432130b3a9b398a397936432644031)) = box11175_15_gram53_run0 := by decide +kernel

private theorem box11175_15_gram53_run : box11175_15_gram52_left.bind (run row11175Orientation.signs 11 0x3210b083924390432130b3a9b398a397936432644031) = box11175_15_gram53_run0 :=
  box11175_15_gram53_run0_eq

private def box11175_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram53_run0 0 0 3 6 (122494038259380) false).map Grid.toRows)
private def box11175_15_gram53_left : Option (Grid 12) := box11175_15_gram53_leftRows.map Grid.ofRows
private theorem box11175_15_gram53_left_eq : splitChild? row11175Orientation.signs box11175_15_gram53_run0 0 0 3 6 (122494038259380) false = box11175_15_gram53_left := by decide +kernel

private def box11175_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram53_run0 0 0 3 6 (122494038259380) true).map Grid.toRows)
private def box11175_15_gram53_right : Option (Grid 12) := box11175_15_gram53_rightRows.map Grid.ofRows
private theorem box11175_15_gram53_right_eq : splitChild? row11175Orientation.signs box11175_15_gram53_run0 0 0 3 6 (122494038259380) true = box11175_15_gram53_right := by decide +kernel

private def box11175_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram53_left.bind (run row11175Orientation.signs 9 0xb790b0a4a097907272638163706360436031))).map Grid.toRows)
private def box11175_15_gram54_run0 : Option (Grid 12) := box11175_15_gram54_run0Rows.map Grid.ofRows
private theorem box11175_15_gram54_run0_eq : (box11175_15_gram53_left.bind (run row11175Orientation.signs 9 0xb790b0a4a097907272638163706360436031)) = box11175_15_gram54_run0 := by decide +kernel

private theorem box11175_15_gram54_run : box11175_15_gram53_left.bind (run row11175Orientation.signs 9 0xb790b0a4a097907272638163706360436031) = box11175_15_gram54_run0 :=
  box11175_15_gram54_run0_eq

private def box11175_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram54_run0 0 0 3 4 (41111443954634) false).map Grid.toRows)
private def box11175_15_gram54_left : Option (Grid 12) := box11175_15_gram54_leftRows.map Grid.ofRows
private theorem box11175_15_gram54_left_eq : splitChild? row11175Orientation.signs box11175_15_gram54_run0 0 0 3 4 (41111443954634) false = box11175_15_gram54_left := by decide +kernel

private def box11175_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_15_gram54_run0 0 0 3 4 (41111443954634) true).map Grid.toRows)
private def box11175_15_gram54_right : Option (Grid 12) := box11175_15_gram54_rightRows.map Grid.ofRows
private theorem box11175_15_gram54_right_eq : splitChild? row11175Orientation.signs box11175_15_gram54_run0 0 0 3 4 (41111443954634) true = box11175_15_gram54_right := by decide +kernel

private def box11175_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram54_left.bind (run row11175Orientation.signs 15 0x70b9b7a9b0a4a964b083a6439043a3b9b3a9a39797649364746374324031))).map Grid.toRows)
private def box11175_15_gram55_run0 : Option (Grid 12) := box11175_15_gram55_run0Rows.map Grid.ofRows
private theorem box11175_15_gram55_run0_eq : (box11175_15_gram54_left.bind (run row11175Orientation.signs 15 0x70b9b7a9b0a4a964b083a6439043a3b9b3a9a39797649364746374324031)) = box11175_15_gram55_run0 := by decide +kernel

private theorem box11175_15_gram55_run : box11175_15_gram54_left.bind (run row11175Orientation.signs 15 0x70b9b7a9b0a4a964b083a6439043a3b9b3a9a39797649364746374324031) = box11175_15_gram55_run0 :=
  box11175_15_gram55_run0_eq

def box11175_15_gram55 : Tree 12 := .close 15 0x70b9b7a9b0a4a964b083a6439043a3b9b3a9a39797649364746374324031
private theorem box11175_15_gram55_checked : box11175_15_gram55.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box11175_15_gram55_run (by decide +kernel)

private def box11175_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram54_right.bind (run row11175Orientation.signs 32 0x21b7b197b28597648254b1837463726342637163216391436143743254326132b790324042302130b3a9b098a397b097b0a49364326484637063904360434031))).map Grid.toRows)
private def box11175_15_gram56_run0 : Option (Grid 12) := box11175_15_gram56_run0Rows.map Grid.ofRows
private theorem box11175_15_gram56_run0_eq : (box11175_15_gram54_right.bind (run row11175Orientation.signs 32 0x21b7b197b28597648254b1837463726342637163216391436143743254326132b790324042302130b3a9b098a397b097b0a49364326484637063904360434031)) = box11175_15_gram56_run0 := by decide +kernel

private theorem box11175_15_gram56_run : box11175_15_gram54_right.bind (run row11175Orientation.signs 32 0x21b7b197b28597648254b1837463726342637163216391436143743254326132b790324042302130b3a9b098a397b097b0a49364326484637063904360434031) = box11175_15_gram56_run0 :=
  box11175_15_gram56_run0_eq

def box11175_15_gram56 : Tree 12 := .close 32 0x21b7b197b28597648254b1837463726342637163216391436143743254326132b790324042302130b3a9b098a397b097b0a49364326484637063904360434031
private theorem box11175_15_gram56_checked : box11175_15_gram56.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram56_run (by decide +kernel)

def box11175_15_gram54 : Tree 12 := .split 9 0xb790b0a4a097907272638163706360436031 3 4 (41111443954634) box11175_15_gram55 box11175_15_gram56
private theorem box11175_15_gram54_checked : box11175_15_gram54.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram54_run box11175_15_gram54_left_eq box11175_15_gram54_right_eq box11175_15_gram55_checked box11175_15_gram56_checked

private def box11175_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram53_right.bind (run row11175Orientation.signs 21 0x947697ba74637432b7903210b0a47263b063b643904390622130b3a9a397a09793643264608370636031))).map Grid.toRows)
private def box11175_15_gram57_run0 : Option (Grid 12) := box11175_15_gram57_run0Rows.map Grid.ofRows
private theorem box11175_15_gram57_run0_eq : (box11175_15_gram53_right.bind (run row11175Orientation.signs 21 0x947697ba74637432b7903210b0a47263b063b643904390622130b3a9a397a09793643264608370636031)) = box11175_15_gram57_run0 := by decide +kernel

private theorem box11175_15_gram57_run : box11175_15_gram53_right.bind (run row11175Orientation.signs 21 0x947697ba74637432b7903210b0a47263b063b643904390622130b3a9a397a09793643264608370636031) = box11175_15_gram57_run0 :=
  box11175_15_gram57_run0_eq

def box11175_15_gram57 : Tree 12 := .close 21 0x947697ba74637432b7903210b0a47263b063b643904390622130b3a9a397a09793643264608370636031
private theorem box11175_15_gram57_checked : box11175_15_gram57.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram57_run (by decide +kernel)

def box11175_15_gram53 : Tree 12 := .split 11 0x3210b083924390432130b3a9b398a397936432644031 3 6 (122494038259380) box11175_15_gram54 box11175_15_gram57
private theorem box11175_15_gram53_checked : box11175_15_gram53.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram53_run box11175_15_gram53_left_eq box11175_15_gram53_right_eq box11175_15_gram54_checked box11175_15_gram57_checked

private def box11175_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram52_right.bind (run row11175Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11175_15_gram58_run0 : Option (Grid 12) := box11175_15_gram58_run0Rows.map Grid.ofRows
private theorem box11175_15_gram58_run0_eq : (box11175_15_gram52_right.bind (run row11175Orientation.signs 3 0x432032644031)) = box11175_15_gram58_run0 := by decide +kernel

private theorem box11175_15_gram58_run : box11175_15_gram52_right.bind (run row11175Orientation.signs 3 0x432032644031) = box11175_15_gram58_run0 :=
  box11175_15_gram58_run0_eq

def box11175_15_gram58 : Tree 12 := .close 3 0x432032644031
private theorem box11175_15_gram58_checked : box11175_15_gram58.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram58_run (by decide +kernel)

def box11175_15_gram52 : Tree 12 := .split 3 0xa073a3767063 3 4 (52346515955667) box11175_15_gram53 box11175_15_gram58
private theorem box11175_15_gram52_checked : box11175_15_gram52.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram52_run box11175_15_gram52_left_eq box11175_15_gram52_right_eq box11175_15_gram53_checked box11175_15_gram58_checked

private def box11175_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram51_right.bind (run row11175Orientation.signs 32 0x21b7b176b685b28586946194918465327132b6718241b7216521213032105198b6a78496b2858694619491843264b7839583b1837263824182314321873021303210b3a9a3978496a3768694936432646583846391638163216370636031))).map Grid.toRows)
private def box11175_15_gram59_run0 : Option (Grid 12) := box11175_15_gram59_run0Rows.map Grid.ofRows
private theorem box11175_15_gram59_run0_eq : (box11175_15_gram51_right.bind (run row11175Orientation.signs 32 0x21b7b176b685b28586946194918465327132b6718241b7216521213032105198b6a78496b2858694619491843264b7839583b1837263824182314321873021303210b3a9a3978496a3768694936432646583846391638163216370636031)) = box11175_15_gram59_run0 := by decide +kernel

private def box11175_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram59_run0.bind (run row11175Orientation.signs 15 0x21b7b176b685b28586946194918465327132b6718241b721652121303210))).map Grid.toRows)
private def box11175_15_gram59_run32 : Option (Grid 12) := box11175_15_gram59_run32Rows.map Grid.ofRows
private theorem box11175_15_gram59_run32_eq : (box11175_15_gram59_run0.bind (run row11175Orientation.signs 15 0x21b7b176b685b28586946194918465327132b6718241b721652121303210)) = box11175_15_gram59_run32 := by decide +kernel

private theorem box11175_15_gram59_run : box11175_15_gram51_right.bind (run row11175Orientation.signs 47 0x21b7b176b685b28586946194918465327132b6718241b7216521213032105198b6a78496b2858694619491843264b7839583b1837263824182314321873021303210b3a9a3978496a3768694936432646583846391638163216370636031) = box11175_15_gram59_run32 :=
  run_from_eq row11175Orientation.signs 32 15 0x21b7b176b685b28586946194918465327132b6718241b7216521213032105198b6a78496b2858694619491843264b7839583b1837263824182314321873021303210b3a9a3978496a3768694936432646583846391638163216370636031 box11175_15_gram59_run0_eq (box11175_15_gram59_run32_eq)

def box11175_15_gram59 : Tree 12 := .close 47 0x21b7b176b685b28586946194918465327132b6718241b7216521213032105198b6a78496b2858694619491843264b7839583b1837263824182314321873021303210b3a9a3978496a3768694936432646583846391638163216370636031
private theorem box11175_15_gram59_checked : box11175_15_gram59.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram59_run (by decide +kernel)

def box11175_15_gram51 : Tree 12 := .split 3 0x908363949364 3 6 (134116864728998) box11175_15_gram52 box11175_15_gram59
private theorem box11175_15_gram51_checked : box11175_15_gram51.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box11175_15_gram51_run box11175_15_gram51_left_eq box11175_15_gram51_right_eq box11175_15_gram52_checked box11175_15_gram59_checked

private def box11175_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_15_gram50_right.bind (run row11175Orientation.signs 4 0x6498849686948463))).map Grid.toRows)
private def box11175_15_gram60_run0 : Option (Grid 12) := box11175_15_gram60_run0Rows.map Grid.ofRows
private theorem box11175_15_gram60_run0_eq : (box11175_15_gram50_right.bind (run row11175Orientation.signs 4 0x6498849686948463)) = box11175_15_gram60_run0 := by decide +kernel

private theorem box11175_15_gram60_run : box11175_15_gram50_right.bind (run row11175Orientation.signs 4 0x6498849686948463) = box11175_15_gram60_run0 :=
  box11175_15_gram60_run0_eq

def box11175_15_gram60 : Tree 12 := .close 4 0x6498849686948463
private theorem box11175_15_gram60_checked : box11175_15_gram60.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box11175_15_gram60_run (by decide +kernel)

def box11175_15_gram50 : Tree 12 := .split 7 0x3210213084966083a64332618631 3 4 (74816659957732) box11175_15_gram51 box11175_15_gram60
private theorem box11175_15_gram50_checked : box11175_15_gram50.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11175_15_gram50_run box11175_15_gram50_left_eq box11175_15_gram50_right_eq box11175_15_gram51_checked box11175_15_gram60_checked

def box11175_15_gram0 : Tree 12 := .split 7 0x82b5b28554ba74a982b5b2857261 3 6 (110871211789763) box11175_15_gram1 box11175_15_gram50
private theorem box11175_15_gram0_checked : box11175_15_gram0.checkToFrom row11175Orientation.signs (fun _ => false) box11175_15_start = true :=
  Tree.checkToFrom_split_eq box11175_15_gram0_run box11175_15_gram0_left_eq box11175_15_gram0_right_eq box11175_15_gram1_checked box11175_15_gram50_checked

def box11175_15 : CoherenceTree 12 := .box box11175_15_gram0

theorem box11175_15_checked : box11175_15.withAngles row11175Pattern row11175Orientation.signs row11175Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11175Pattern) (s := row11175Orientation.signs) (cuts := row11175Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11175_15_gram0)
    box11175_15_start_eq box11175_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
