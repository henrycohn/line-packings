module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Box14.Bounds

/-! # Gram checks for row 11175 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11175_14_gram1_run : box11175_14_gram0_left.bind (run row11175Orientation.signs 0 0x0) = box11175_14_gram0_left :=
  run_from_zero row11175Orientation.signs 0 box11175_14_gram0_left

private def box11175_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram0_left 0 0 3 4 (105567968823889) false).map Grid.toRows)
private def box11175_14_gram1_left : Option (Grid 12) := box11175_14_gram1_leftRows.map Grid.ofRows
private theorem box11175_14_gram1_left_eq : splitChild? row11175Orientation.signs box11175_14_gram0_left 0 0 3 4 (105567968823889) false = box11175_14_gram1_left := by decide +kernel

private def box11175_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram0_left 0 0 3 4 (105567968823889) true).map Grid.toRows)
private def box11175_14_gram1_right : Option (Grid 12) := box11175_14_gram1_rightRows.map Grid.ofRows
private theorem box11175_14_gram1_right_eq : splitChild? row11175Orientation.signs box11175_14_gram0_left 0 0 3 4 (105567968823889) true = box11175_14_gram1_right := by decide +kernel

private def box11175_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram1_left.bind (run row11175Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11175_14_gram2_run0 : Option (Grid 12) := box11175_14_gram2_run0Rows.map Grid.ofRows
private theorem box11175_14_gram2_run0_eq : (box11175_14_gram1_left.bind (run row11175Orientation.signs 1 0x3210)) = box11175_14_gram2_run0 := by decide +kernel

private theorem box11175_14_gram2_run : box11175_14_gram1_left.bind (run row11175Orientation.signs 1 0x3210) = box11175_14_gram2_run0 :=
  box11175_14_gram2_run0_eq

private def box11175_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram2_run0 0 0 3 6 (69970582511763) false).map Grid.toRows)
private def box11175_14_gram2_left : Option (Grid 12) := box11175_14_gram2_leftRows.map Grid.ofRows
private theorem box11175_14_gram2_left_eq : splitChild? row11175Orientation.signs box11175_14_gram2_run0 0 0 3 6 (69970582511763) false = box11175_14_gram2_left := by decide +kernel

private def box11175_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram2_run0 0 0 3 6 (69970582511763) true).map Grid.toRows)
private def box11175_14_gram2_right : Option (Grid 12) := box11175_14_gram2_rightRows.map Grid.ofRows
private theorem box11175_14_gram2_right_eq : splitChild? row11175Orientation.signs box11175_14_gram2_run0 0 0 3 6 (69970582511763) true = box11175_14_gram2_right := by decide +kernel

private theorem box11175_14_gram3_run : box11175_14_gram2_left.bind (run row11175Orientation.signs 0 0x0) = box11175_14_gram2_left :=
  run_from_zero row11175Orientation.signs 0 box11175_14_gram2_left

private def box11175_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram2_left 0 0 3 4 (67173165541299) false).map Grid.toRows)
private def box11175_14_gram3_left : Option (Grid 12) := box11175_14_gram3_leftRows.map Grid.ofRows
private theorem box11175_14_gram3_left_eq : splitChild? row11175Orientation.signs box11175_14_gram2_left 0 0 3 4 (67173165541299) false = box11175_14_gram3_left := by decide +kernel

private def box11175_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram2_left 0 0 3 4 (67173165541299) true).map Grid.toRows)
private def box11175_14_gram3_right : Option (Grid 12) := box11175_14_gram3_rightRows.map Grid.ofRows
private theorem box11175_14_gram3_right_eq : splitChild? row11175Orientation.signs box11175_14_gram2_left 0 0 3 4 (67173165541299) true = box11175_14_gram3_right := by decide +kernel

private theorem box11175_14_gram4_run : box11175_14_gram3_left.bind (run row11175Orientation.signs 0 0x0) = box11175_14_gram3_left :=
  run_from_zero row11175Orientation.signs 0 box11175_14_gram3_left

private def box11175_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram3_left 0 0 3 6 (49374472385236) false).map Grid.toRows)
private def box11175_14_gram4_left : Option (Grid 12) := box11175_14_gram4_leftRows.map Grid.ofRows
private theorem box11175_14_gram4_left_eq : splitChild? row11175Orientation.signs box11175_14_gram3_left 0 0 3 6 (49374472385236) false = box11175_14_gram4_left := by decide +kernel

private def box11175_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram3_left 0 0 3 6 (49374472385236) true).map Grid.toRows)
private def box11175_14_gram4_right : Option (Grid 12) := box11175_14_gram4_rightRows.map Grid.ofRows
private theorem box11175_14_gram4_right_eq : splitChild? row11175Orientation.signs box11175_14_gram3_left 0 0 3 6 (49374472385236) true = box11175_14_gram4_right := by decide +kernel

private def box11175_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram4_left.bind (run row11175Orientation.signs 2 0x93646031))).map Grid.toRows)
private def box11175_14_gram5_run0 : Option (Grid 12) := box11175_14_gram5_run0Rows.map Grid.ofRows
private theorem box11175_14_gram5_run0_eq : (box11175_14_gram4_left.bind (run row11175Orientation.signs 2 0x93646031)) = box11175_14_gram5_run0 := by decide +kernel

private theorem box11175_14_gram5_run : box11175_14_gram4_left.bind (run row11175Orientation.signs 2 0x93646031) = box11175_14_gram5_run0 :=
  box11175_14_gram5_run0_eq

private def box11175_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram5_run0 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11175_14_gram5_left : Option (Grid 12) := box11175_14_gram5_leftRows.map Grid.ofRows
private theorem box11175_14_gram5_left_eq : splitChild? row11175Orientation.signs box11175_14_gram5_run0 0 0 3 4 (47975763900004) false = box11175_14_gram5_left := by decide +kernel

private def box11175_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram5_run0 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11175_14_gram5_right : Option (Grid 12) := box11175_14_gram5_rightRows.map Grid.ofRows
private theorem box11175_14_gram5_right_eq : splitChild? row11175Orientation.signs box11175_14_gram5_run0 0 0 3 4 (47975763900004) true = box11175_14_gram5_right := by decide +kernel

private def box11175_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram5_left.bind (run row11175Orientation.signs 32 0x843232612130321082b5b28532844263216382433261213082b5b285328482b5b2858243326082b5b28584934263824360313260936484936143604393414031))).map Grid.toRows)
private def box11175_14_gram6_run0 : Option (Grid 12) := box11175_14_gram6_run0Rows.map Grid.ofRows
private theorem box11175_14_gram6_run0_eq : (box11175_14_gram5_left.bind (run row11175Orientation.signs 32 0x843232612130321082b5b28532844263216382433261213082b5b285328482b5b2858243326082b5b28584934263824360313260936484936143604393414031)) = box11175_14_gram6_run0 := by decide +kernel

private theorem box11175_14_gram6_run : box11175_14_gram5_left.bind (run row11175Orientation.signs 32 0x843232612130321082b5b28532844263216382433261213082b5b285328482b5b2858243326082b5b28584934263824360313260936484936143604393414031) = box11175_14_gram6_run0 :=
  box11175_14_gram6_run0_eq

def box11175_14_gram6 : Tree 12 := .close 32 0x843232612130321082b5b28532844263216382433261213082b5b285328482b5b2858243326082b5b28584934263824360313260936484936143604393414031
private theorem box11175_14_gram6_checked : box11175_14_gram6.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box11175_14_gram6_run (by decide +kernel)

private def box11175_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram5_right.bind (run row11175Orientation.signs 14 0x84323240842082b5b285426382438043849032408493904390414031))).map Grid.toRows)
private def box11175_14_gram7_run0 : Option (Grid 12) := box11175_14_gram7_run0Rows.map Grid.ofRows
private theorem box11175_14_gram7_run0_eq : (box11175_14_gram5_right.bind (run row11175Orientation.signs 14 0x84323240842082b5b285426382438043849032408493904390414031)) = box11175_14_gram7_run0 := by decide +kernel

private theorem box11175_14_gram7_run : box11175_14_gram5_right.bind (run row11175Orientation.signs 14 0x84323240842082b5b285426382438043849032408493904390414031) = box11175_14_gram7_run0 :=
  box11175_14_gram7_run0_eq

def box11175_14_gram7 : Tree 12 := .close 14 0x84323240842082b5b285426382438043849032408493904390414031
private theorem box11175_14_gram7_checked : box11175_14_gram7.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram7_run (by decide +kernel)

def box11175_14_gram5 : Tree 12 := .split 2 0x93646031 3 4 (47975763900004) box11175_14_gram6 box11175_14_gram7
private theorem box11175_14_gram5_checked : box11175_14_gram5.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram5_run box11175_14_gram5_left_eq box11175_14_gram5_right_eq box11175_14_gram6_checked box11175_14_gram7_checked

private def box11175_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram4_right.bind (run row11175Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11175_14_gram8_run0 : Option (Grid 12) := box11175_14_gram8_run0Rows.map Grid.ofRows
private theorem box11175_14_gram8_run0_eq : (box11175_14_gram4_right.bind (run row11175Orientation.signs 1 0x9364)) = box11175_14_gram8_run0 := by decide +kernel

private theorem box11175_14_gram8_run : box11175_14_gram4_right.bind (run row11175Orientation.signs 1 0x9364) = box11175_14_gram8_run0 :=
  box11175_14_gram8_run0_eq

private def box11175_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram8_run0 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11175_14_gram8_left : Option (Grid 12) := box11175_14_gram8_leftRows.map Grid.ofRows
private theorem box11175_14_gram8_left_eq : splitChild? row11175Orientation.signs box11175_14_gram8_run0 0 0 3 4 (47975763900004) false = box11175_14_gram8_left := by decide +kernel

private def box11175_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram8_run0 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11175_14_gram8_right : Option (Grid 12) := box11175_14_gram8_rightRows.map Grid.ofRows
private theorem box11175_14_gram8_right_eq : splitChild? row11175Orientation.signs box11175_14_gram8_run0 0 0 3 4 (47975763900004) true = box11175_14_gram8_right := by decide +kernel

private def box11175_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram8_left.bind (run row11175Orientation.signs 14 0x82b5b28582436031326061948493914360319364b483814360434031))).map Grid.toRows)
private def box11175_14_gram9_run0 : Option (Grid 12) := box11175_14_gram9_run0Rows.map Grid.ofRows
private theorem box11175_14_gram9_run0_eq : (box11175_14_gram8_left.bind (run row11175Orientation.signs 14 0x82b5b28582436031326061948493914360319364b483814360434031)) = box11175_14_gram9_run0 := by decide +kernel

private theorem box11175_14_gram9_run : box11175_14_gram8_left.bind (run row11175Orientation.signs 14 0x82b5b28582436031326061948493914360319364b483814360434031) = box11175_14_gram9_run0 :=
  box11175_14_gram9_run0_eq

private def box11175_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram9_run0 0 0 3 6 (59672527448499) false).map Grid.toRows)
private def box11175_14_gram9_left : Option (Grid 12) := box11175_14_gram9_leftRows.map Grid.ofRows
private theorem box11175_14_gram9_left_eq : splitChild? row11175Orientation.signs box11175_14_gram9_run0 0 0 3 6 (59672527448499) false = box11175_14_gram9_left := by decide +kernel

private def box11175_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram9_run0 0 0 3 6 (59672527448499) true).map Grid.toRows)
private def box11175_14_gram9_right : Option (Grid 12) := box11175_14_gram9_rightRows.map Grid.ofRows
private theorem box11175_14_gram9_right_eq : splitChild? row11175Orientation.signs box11175_14_gram9_run0 0 0 3 6 (59672527448499) true = box11175_14_gram9_right := by decide +kernel

private def box11175_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram9_left.bind (run row11175Orientation.signs 32 0xb276b285b7a4b6a4a674b483746372638243b482b652b3426532743272613261b721213074ba82b5b2853284b483b18342638243b482b3423261b721213082b5b2853284b183726342638243b182b342326082b5b285849381934263824360313260214082b5b28593644263716382436143604360313260))).map Grid.toRows)
private def box11175_14_gram10_run0 : Option (Grid 12) := box11175_14_gram10_run0Rows.map Grid.ofRows
private theorem box11175_14_gram10_run0_eq : (box11175_14_gram9_left.bind (run row11175Orientation.signs 32 0xb276b285b7a4b6a4a674b483746372638243b482b652b3426532743272613261b721213074ba82b5b2853284b483b18342638243b482b3423261b721213082b5b2853284b183726342638243b182b342326082b5b285849381934263824360313260214082b5b28593644263716382436143604360313260)) = box11175_14_gram10_run0 := by decide +kernel

private def box11175_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram10_run0.bind (run row11175Orientation.signs 28 0xb276b285b7a4b6a4a674b483746372638243b482b652b3426532743272613261b721213074ba82b5b2853284b483b18342638243b482b342))).map Grid.toRows)
private def box11175_14_gram10_run32 : Option (Grid 12) := box11175_14_gram10_run32Rows.map Grid.ofRows
private theorem box11175_14_gram10_run32_eq : (box11175_14_gram10_run0.bind (run row11175Orientation.signs 28 0xb276b285b7a4b6a4a674b483746372638243b482b652b3426532743272613261b721213074ba82b5b2853284b483b18342638243b482b342)) = box11175_14_gram10_run32 := by decide +kernel

private theorem box11175_14_gram10_run : box11175_14_gram9_left.bind (run row11175Orientation.signs 60 0xb276b285b7a4b6a4a674b483746372638243b482b652b3426532743272613261b721213074ba82b5b2853284b483b18342638243b482b3423261b721213082b5b2853284b183726342638243b182b342326082b5b285849381934263824360313260214082b5b28593644263716382436143604360313260) = box11175_14_gram10_run32 :=
  run_from_eq row11175Orientation.signs 32 28 0xb276b285b7a4b6a4a674b483746372638243b482b652b3426532743272613261b721213074ba82b5b2853284b483b18342638243b482b3423261b721213082b5b2853284b183726342638243b182b342326082b5b285849381934263824360313260214082b5b28593644263716382436143604360313260 box11175_14_gram10_run0_eq (box11175_14_gram10_run32_eq)

def box11175_14_gram10 : Tree 12 := .close 60 0xb276b285b7a4b6a4a674b483746372638243b482b652b3426532743272613261b721213074ba82b5b2853284b483b18342638243b482b3423261b721213082b5b2853284b183726342638243b182b342326082b5b285849381934263824360313260214082b5b28593644263716382436143604360313260
private theorem box11175_14_gram10_checked : box11175_14_gram10.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box11175_14_gram10_run (by decide +kernel)

private def box11175_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram9_right.bind (run row11175Orientation.signs 28 0x82b5b2853284426382b5b285328482b5b2858243326082b5b28570638243603182b5b285619484934263824391433260b398936460436031))).map Grid.toRows)
private def box11175_14_gram11_run0 : Option (Grid 12) := box11175_14_gram11_run0Rows.map Grid.ofRows
private theorem box11175_14_gram11_run0_eq : (box11175_14_gram9_right.bind (run row11175Orientation.signs 28 0x82b5b2853284426382b5b285328482b5b2858243326082b5b28570638243603182b5b285619484934263824391433260b398936460436031)) = box11175_14_gram11_run0 := by decide +kernel

private theorem box11175_14_gram11_run : box11175_14_gram9_right.bind (run row11175Orientation.signs 28 0x82b5b2853284426382b5b285328482b5b2858243326082b5b28570638243603182b5b285619484934263824391433260b398936460436031) = box11175_14_gram11_run0 :=
  box11175_14_gram11_run0_eq

private def box11175_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram11_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11175_14_gram11_left : Option (Grid 12) := box11175_14_gram11_leftRows.map Grid.ofRows
private theorem box11175_14_gram11_left_eq : splitChild? row11175Orientation.signs box11175_14_gram11_run0 0 0 3 4 (38377063079357) false = box11175_14_gram11_left := by decide +kernel

private def box11175_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram11_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11175_14_gram11_right : Option (Grid 12) := box11175_14_gram11_rightRows.map Grid.ofRows
private theorem box11175_14_gram11_right_eq : splitChild? row11175Orientation.signs box11175_14_gram11_run0 0 0 3 4 (38377063079357) true = box11175_14_gram11_right := by decide +kernel

private def box11175_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram11_left.bind (run row11175Orientation.signs 21 0xb852b2717261213072b9b7a9b7a4b1a4328497648493b483b183746342637163924381436143b4827430))).map Grid.toRows)
private def box11175_14_gram12_run0 : Option (Grid 12) := box11175_14_gram12_run0Rows.map Grid.ofRows
private theorem box11175_14_gram12_run0_eq : (box11175_14_gram11_left.bind (run row11175Orientation.signs 21 0xb852b2717261213072b9b7a9b7a4b1a4328497648493b483b183746342637163924381436143b4827430)) = box11175_14_gram12_run0 := by decide +kernel

private theorem box11175_14_gram12_run : box11175_14_gram11_left.bind (run row11175Orientation.signs 21 0xb852b2717261213072b9b7a9b7a4b1a4328497648493b483b183746342637163924381436143b4827430) = box11175_14_gram12_run0 :=
  box11175_14_gram12_run0_eq

def box11175_14_gram12 : Tree 12 := .close 21 0xb852b2717261213072b9b7a9b7a4b1a4328497648493b483b183746342637163924381436143b4827430
private theorem box11175_14_gram12_checked : box11175_14_gram12.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box11175_14_gram12_run (by decide +kernel)

private def box11175_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram11_right.bind (run row11175Orientation.signs 8 0x8432324082b5b2858493426382434031))).map Grid.toRows)
private def box11175_14_gram13_run0 : Option (Grid 12) := box11175_14_gram13_run0Rows.map Grid.ofRows
private theorem box11175_14_gram13_run0_eq : (box11175_14_gram11_right.bind (run row11175Orientation.signs 8 0x8432324082b5b2858493426382434031)) = box11175_14_gram13_run0 := by decide +kernel

private theorem box11175_14_gram13_run : box11175_14_gram11_right.bind (run row11175Orientation.signs 8 0x8432324082b5b2858493426382434031) = box11175_14_gram13_run0 :=
  box11175_14_gram13_run0_eq

def box11175_14_gram13 : Tree 12 := .close 8 0x8432324082b5b2858493426382434031
private theorem box11175_14_gram13_checked : box11175_14_gram13.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram13_run (by decide +kernel)

def box11175_14_gram11 : Tree 12 := .split 28 0x82b5b2853284426382b5b285328482b5b2858243326082b5b28570638243603182b5b285619484934263824391433260b398936460436031 3 4 (38377063079357) box11175_14_gram12 box11175_14_gram13
private theorem box11175_14_gram11_checked : box11175_14_gram11.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box11175_14_gram11_run box11175_14_gram11_left_eq box11175_14_gram11_right_eq box11175_14_gram12_checked box11175_14_gram13_checked

def box11175_14_gram9 : Tree 12 := .split 14 0x82b5b28582436031326061948493914360319364b483814360434031 3 6 (59672527448499) box11175_14_gram10 box11175_14_gram11
private theorem box11175_14_gram9_checked : box11175_14_gram9.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram9_run box11175_14_gram9_left_eq box11175_14_gram9_right_eq box11175_14_gram10_checked box11175_14_gram11_checked

private def box11175_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram8_right.bind (run row11175Orientation.signs 23 0x42baa2b9a297b2859264428382438490a27682b5b28572639243824390438490324093648493a643904390414031))).map Grid.toRows)
private def box11175_14_gram14_run0 : Option (Grid 12) := box11175_14_gram14_run0Rows.map Grid.ofRows
private theorem box11175_14_gram14_run0_eq : (box11175_14_gram8_right.bind (run row11175Orientation.signs 23 0x42baa2b9a297b2859264428382438490a27682b5b28572639243824390438490324093648493a643904390414031)) = box11175_14_gram14_run0 := by decide +kernel

private theorem box11175_14_gram14_run : box11175_14_gram8_right.bind (run row11175Orientation.signs 23 0x42baa2b9a297b2859264428382438490a27682b5b28572639243824390438490324093648493a643904390414031) = box11175_14_gram14_run0 :=
  box11175_14_gram14_run0_eq

def box11175_14_gram14 : Tree 12 := .close 23 0x42baa2b9a297b2859264428382438490a27682b5b28572639243824390438490324093648493a643904390414031
private theorem box11175_14_gram14_checked : box11175_14_gram14.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram14_run (by decide +kernel)

def box11175_14_gram8 : Tree 12 := .split 1 0x9364 3 4 (47975763900004) box11175_14_gram9 box11175_14_gram14
private theorem box11175_14_gram8_checked : box11175_14_gram8.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box11175_14_gram8_run box11175_14_gram8_left_eq box11175_14_gram8_right_eq box11175_14_gram9_checked box11175_14_gram14_checked

def box11175_14_gram4 : Tree 12 := .split 0 0x0 3 6 (49374472385236) box11175_14_gram5 box11175_14_gram8
private theorem box11175_14_gram4_checked : box11175_14_gram4.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram4_run box11175_14_gram4_left_eq box11175_14_gram4_right_eq box11175_14_gram5_checked box11175_14_gram8_checked

private def box11175_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram3_right.bind (run row11175Orientation.signs 10 0x8496865282b5b28582b5b2858265653232404031))).map Grid.toRows)
private def box11175_14_gram15_run0 : Option (Grid 12) := box11175_14_gram15_run0Rows.map Grid.ofRows
private theorem box11175_14_gram15_run0_eq : (box11175_14_gram3_right.bind (run row11175Orientation.signs 10 0x8496865282b5b28582b5b2858265653232404031)) = box11175_14_gram15_run0 := by decide +kernel

private theorem box11175_14_gram15_run : box11175_14_gram3_right.bind (run row11175Orientation.signs 10 0x8496865282b5b28582b5b2858265653232404031) = box11175_14_gram15_run0 :=
  box11175_14_gram15_run0_eq

private def box11175_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram15_run0 0 0 3 6 (49374472385236) false).map Grid.toRows)
private def box11175_14_gram15_left : Option (Grid 12) := box11175_14_gram15_leftRows.map Grid.ofRows
private theorem box11175_14_gram15_left_eq : splitChild? row11175Orientation.signs box11175_14_gram15_run0 0 0 3 6 (49374472385236) false = box11175_14_gram15_left := by decide +kernel

private def box11175_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram15_run0 0 0 3 6 (49374472385236) true).map Grid.toRows)
private def box11175_14_gram15_right : Option (Grid 12) := box11175_14_gram15_rightRows.map Grid.ofRows
private theorem box11175_14_gram15_right_eq : splitChild? row11175Orientation.signs box11175_14_gram15_run0 0 0 3 6 (49374472385236) true = box11175_14_gram15_right := by decide +kernel

private def box11175_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram15_left.bind (run row11175Orientation.signs 32 0x849682b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858240849682b5b28586528240849682b5b2859364865265328240))).map Grid.toRows)
private def box11175_14_gram16_run0 : Option (Grid 12) := box11175_14_gram16_run0Rows.map Grid.ofRows
private theorem box11175_14_gram16_run0_eq : (box11175_14_gram15_left.bind (run row11175Orientation.signs 32 0x849682b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858240849682b5b28586528240849682b5b2859364865265328240)) = box11175_14_gram16_run0 := by decide +kernel

private def box11175_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram16_run0.bind (run row11175Orientation.signs 20 0x849682b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263))).map Grid.toRows)
private def box11175_14_gram16_run32 : Option (Grid 12) := box11175_14_gram16_run32Rows.map Grid.ofRows
private theorem box11175_14_gram16_run32_eq : (box11175_14_gram16_run0.bind (run row11175Orientation.signs 20 0x849682b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263)) = box11175_14_gram16_run32 := by decide +kernel

private theorem box11175_14_gram16_run : box11175_14_gram15_left.bind (run row11175Orientation.signs 52 0x849682b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858240849682b5b28586528240849682b5b2859364865265328240) = box11175_14_gram16_run32 :=
  run_from_eq row11175Orientation.signs 32 20 0x849682b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858240849682b5b28586528240849682b5b2859364865265328240 box11175_14_gram16_run0_eq (box11175_14_gram16_run32_eq)

private def box11175_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram16_run32 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11175_14_gram16_left : Option (Grid 12) := box11175_14_gram16_leftRows.map Grid.ofRows
private theorem box11175_14_gram16_left_eq : splitChild? row11175Orientation.signs box11175_14_gram16_run32 0 0 3 4 (86370567182594) false = box11175_14_gram16_left := by decide +kernel

private def box11175_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram16_run32 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11175_14_gram16_right : Option (Grid 12) := box11175_14_gram16_rightRows.map Grid.ofRows
private theorem box11175_14_gram16_right_eq : splitChild? row11175Orientation.signs box11175_14_gram16_run32 0 0 3 4 (86370567182594) true = box11175_14_gram16_right := by decide +kernel

private def box11175_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram16_left.bind (run row11175Orientation.signs 11 0x84328490324082b5b285426382439043904140313240))).map Grid.toRows)
private def box11175_14_gram17_run0 : Option (Grid 12) := box11175_14_gram17_run0Rows.map Grid.ofRows
private theorem box11175_14_gram17_run0_eq : (box11175_14_gram16_left.bind (run row11175Orientation.signs 11 0x84328490324082b5b285426382439043904140313240)) = box11175_14_gram17_run0 := by decide +kernel

private theorem box11175_14_gram17_run : box11175_14_gram16_left.bind (run row11175Orientation.signs 11 0x84328490324082b5b285426382439043904140313240) = box11175_14_gram17_run0 :=
  box11175_14_gram17_run0_eq

def box11175_14_gram17 : Tree 12 := .close 11 0x84328490324082b5b285426382439043904140313240
private theorem box11175_14_gram17_checked : box11175_14_gram17.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box11175_14_gram17_run (by decide +kernel)

private def box11175_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram16_right.bind (run row11175Orientation.signs 16 0x7163614363828652653282403240849682b5b285826380438652653240313240))).map Grid.toRows)
private def box11175_14_gram18_run0 : Option (Grid 12) := box11175_14_gram18_run0Rows.map Grid.ofRows
private theorem box11175_14_gram18_run0_eq : (box11175_14_gram16_right.bind (run row11175Orientation.signs 16 0x7163614363828652653282403240849682b5b285826380438652653240313240)) = box11175_14_gram18_run0 := by decide +kernel

private theorem box11175_14_gram18_run : box11175_14_gram16_right.bind (run row11175Orientation.signs 16 0x7163614363828652653282403240849682b5b285826380438652653240313240) = box11175_14_gram18_run0 :=
  box11175_14_gram18_run0_eq

def box11175_14_gram18 : Tree 12 := .close 16 0x7163614363828652653282403240849682b5b285826380438652653240313240
private theorem box11175_14_gram18_checked : box11175_14_gram18.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram18_run (by decide +kernel)

def box11175_14_gram16 : Tree 12 := .split 52 0x849682b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b2858240849682b5b28586528240849682b5b2859364865265328240 3 4 (86370567182594) box11175_14_gram17 box11175_14_gram18
private theorem box11175_14_gram16_checked : box11175_14_gram16.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram16_run box11175_14_gram16_left_eq box11175_14_gram16_right_eq box11175_14_gram17_checked box11175_14_gram18_checked

private def box11175_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram15_right.bind (run row11175Orientation.signs 21 0x849682b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b28582656532))).map Grid.toRows)
private def box11175_14_gram19_run0 : Option (Grid 12) := box11175_14_gram19_run0Rows.map Grid.ofRows
private theorem box11175_14_gram19_run0_eq : (box11175_14_gram15_right.bind (run row11175Orientation.signs 21 0x849682b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b28582656532)) = box11175_14_gram19_run0 := by decide +kernel

private theorem box11175_14_gram19_run : box11175_14_gram15_right.bind (run row11175Orientation.signs 21 0x849682b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b28582656532) = box11175_14_gram19_run0 :=
  box11175_14_gram19_run0_eq

private def box11175_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram19_run0 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11175_14_gram19_left : Option (Grid 12) := box11175_14_gram19_leftRows.map Grid.ofRows
private theorem box11175_14_gram19_left_eq : splitChild? row11175Orientation.signs box11175_14_gram19_run0 0 0 3 4 (86370567182594) false = box11175_14_gram19_left := by decide +kernel

private def box11175_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram19_run0 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11175_14_gram19_right : Option (Grid 12) := box11175_14_gram19_rightRows.map Grid.ofRows
private theorem box11175_14_gram19_right_eq : splitChild? row11175Orientation.signs box11175_14_gram19_run0 0 0 3 4 (86370567182594) true = box11175_14_gram19_right := by decide +kernel

private def box11175_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram19_left.bind (run row11175Orientation.signs 6 0x826363828652863265323240))).map Grid.toRows)
private def box11175_14_gram20_run0 : Option (Grid 12) := box11175_14_gram20_run0Rows.map Grid.ofRows
private theorem box11175_14_gram20_run0_eq : (box11175_14_gram19_left.bind (run row11175Orientation.signs 6 0x826363828652863265323240)) = box11175_14_gram20_run0 := by decide +kernel

private theorem box11175_14_gram20_run : box11175_14_gram19_left.bind (run row11175Orientation.signs 6 0x826363828652863265323240) = box11175_14_gram20_run0 :=
  box11175_14_gram20_run0_eq

def box11175_14_gram20 : Tree 12 := .close 6 0x826363828652863265323240
private theorem box11175_14_gram20_checked : box11175_14_gram20.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box11175_14_gram20_run (by decide +kernel)

private def box11175_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram19_right.bind (run row11175Orientation.signs 4 0x8643863284323240))).map Grid.toRows)
private def box11175_14_gram21_run0 : Option (Grid 12) := box11175_14_gram21_run0Rows.map Grid.ofRows
private theorem box11175_14_gram21_run0_eq : (box11175_14_gram19_right.bind (run row11175Orientation.signs 4 0x8643863284323240)) = box11175_14_gram21_run0 := by decide +kernel

private theorem box11175_14_gram21_run : box11175_14_gram19_right.bind (run row11175Orientation.signs 4 0x8643863284323240) = box11175_14_gram21_run0 :=
  box11175_14_gram21_run0_eq

def box11175_14_gram21 : Tree 12 := .close 4 0x8643863284323240
private theorem box11175_14_gram21_checked : box11175_14_gram21.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram21_run (by decide +kernel)

def box11175_14_gram19 : Tree 12 := .split 21 0x849682b5b2858263865282b5b2858263865282b5b2858263865282b5b2858263865282b5b28582656532 3 4 (86370567182594) box11175_14_gram20 box11175_14_gram21
private theorem box11175_14_gram19_checked : box11175_14_gram19.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box11175_14_gram19_run box11175_14_gram19_left_eq box11175_14_gram19_right_eq box11175_14_gram20_checked box11175_14_gram21_checked

def box11175_14_gram15 : Tree 12 := .split 10 0x8496865282b5b28582b5b2858265653232404031 3 6 (49374472385236) box11175_14_gram16 box11175_14_gram19
private theorem box11175_14_gram15_checked : box11175_14_gram15.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box11175_14_gram15_run box11175_14_gram15_left_eq box11175_14_gram15_right_eq box11175_14_gram16_checked box11175_14_gram19_checked

def box11175_14_gram3 : Tree 12 := .split 0 0x0 3 4 (67173165541299) box11175_14_gram4 box11175_14_gram15
private theorem box11175_14_gram3_checked : box11175_14_gram3.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram3_run box11175_14_gram3_left_eq box11175_14_gram3_right_eq box11175_14_gram4_checked box11175_14_gram15_checked

private theorem box11175_14_gram22_run : box11175_14_gram2_right.bind (run row11175Orientation.signs 0 0x0) = box11175_14_gram2_right :=
  run_from_zero row11175Orientation.signs 0 box11175_14_gram2_right

private def box11175_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram2_right 0 0 3 4 (67173165541299) false).map Grid.toRows)
private def box11175_14_gram22_left : Option (Grid 12) := box11175_14_gram22_leftRows.map Grid.ofRows
private theorem box11175_14_gram22_left_eq : splitChild? row11175Orientation.signs box11175_14_gram2_right 0 0 3 4 (67173165541299) false = box11175_14_gram22_left := by decide +kernel

private def box11175_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram2_right 0 0 3 4 (67173165541299) true).map Grid.toRows)
private def box11175_14_gram22_right : Option (Grid 12) := box11175_14_gram22_rightRows.map Grid.ofRows
private theorem box11175_14_gram22_right_eq : splitChild? row11175Orientation.signs box11175_14_gram2_right 0 0 3 4 (67173165541299) true = box11175_14_gram22_right := by decide +kernel

private theorem box11175_14_gram23_run : box11175_14_gram22_left.bind (run row11175Orientation.signs 0 0x0) = box11175_14_gram22_left :=
  run_from_zero row11175Orientation.signs 0 box11175_14_gram22_left

private def box11175_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram22_left 0 0 3 6 (90566692638290) false).map Grid.toRows)
private def box11175_14_gram23_left : Option (Grid 12) := box11175_14_gram23_leftRows.map Grid.ofRows
private theorem box11175_14_gram23_left_eq : splitChild? row11175Orientation.signs box11175_14_gram22_left 0 0 3 6 (90566692638290) false = box11175_14_gram23_left := by decide +kernel

private def box11175_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram22_left 0 0 3 6 (90566692638290) true).map Grid.toRows)
private def box11175_14_gram23_right : Option (Grid 12) := box11175_14_gram23_rightRows.map Grid.ofRows
private theorem box11175_14_gram23_right_eq : splitChild? row11175Orientation.signs box11175_14_gram22_left 0 0 3 6 (90566692638290) true = box11175_14_gram23_right := by decide +kernel

private def box11175_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram23_left.bind (run row11175Orientation.signs 1 0x5463))).map Grid.toRows)
private def box11175_14_gram24_run0 : Option (Grid 12) := box11175_14_gram24_run0Rows.map Grid.ofRows
private theorem box11175_14_gram24_run0_eq : (box11175_14_gram23_left.bind (run row11175Orientation.signs 1 0x5463)) = box11175_14_gram24_run0 := by decide +kernel

private theorem box11175_14_gram24_run : box11175_14_gram23_left.bind (run row11175Orientation.signs 1 0x5463) = box11175_14_gram24_run0 :=
  box11175_14_gram24_run0_eq

private def box11175_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram24_run0 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11175_14_gram24_left : Option (Grid 12) := box11175_14_gram24_leftRows.map Grid.ofRows
private theorem box11175_14_gram24_left_eq : splitChild? row11175Orientation.signs box11175_14_gram24_run0 0 0 3 4 (47975763900004) false = box11175_14_gram24_left := by decide +kernel

private def box11175_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram24_run0 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11175_14_gram24_right : Option (Grid 12) := box11175_14_gram24_rightRows.map Grid.ofRows
private theorem box11175_14_gram24_right_eq : splitChild? row11175Orientation.signs box11175_14_gram24_run0 0 0 3 4 (47975763900004) true = box11175_14_gram24_right := by decide +kernel

private def box11175_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram24_left.bind (run row11175Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box11175_14_gram25_run0 : Option (Grid 12) := box11175_14_gram25_run0Rows.map Grid.ofRows
private theorem box11175_14_gram25_run0_eq : (box11175_14_gram24_left.bind (run row11175Orientation.signs 2 0xa0414031)) = box11175_14_gram25_run0 := by decide +kernel

private theorem box11175_14_gram25_run : box11175_14_gram24_left.bind (run row11175Orientation.signs 2 0xa0414031) = box11175_14_gram25_run0 :=
  box11175_14_gram25_run0_eq

private def box11175_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram25_run0 0 0 3 6 (80268637575026) false).map Grid.toRows)
private def box11175_14_gram25_left : Option (Grid 12) := box11175_14_gram25_leftRows.map Grid.ofRows
private theorem box11175_14_gram25_left_eq : splitChild? row11175Orientation.signs box11175_14_gram25_run0 0 0 3 6 (80268637575026) false = box11175_14_gram25_left := by decide +kernel

private def box11175_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram25_run0 0 0 3 6 (80268637575026) true).map Grid.toRows)
private def box11175_14_gram25_right : Option (Grid 12) := box11175_14_gram25_rightRows.map Grid.ofRows
private theorem box11175_14_gram25_right_eq : splitChild? row11175Orientation.signs box11175_14_gram25_run0 0 0 3 6 (80268637575026) true = box11175_14_gram25_right := by decide +kernel

private def box11175_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram25_left.bind (run row11175Orientation.signs 9 0x849372637063603132609364614360436031))).map Grid.toRows)
private def box11175_14_gram26_run0 : Option (Grid 12) := box11175_14_gram26_run0Rows.map Grid.ofRows
private theorem box11175_14_gram26_run0_eq : (box11175_14_gram25_left.bind (run row11175Orientation.signs 9 0x849372637063603132609364614360436031)) = box11175_14_gram26_run0 := by decide +kernel

private theorem box11175_14_gram26_run : box11175_14_gram25_left.bind (run row11175Orientation.signs 9 0x849372637063603132609364614360436031) = box11175_14_gram26_run0 :=
  box11175_14_gram26_run0_eq

private def box11175_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram26_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11175_14_gram26_left : Option (Grid 12) := box11175_14_gram26_leftRows.map Grid.ofRows
private theorem box11175_14_gram26_left_eq : splitChild? row11175Orientation.signs box11175_14_gram26_run0 0 0 3 4 (38377063079357) false = box11175_14_gram26_left := by decide +kernel

private def box11175_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram26_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11175_14_gram26_right : Option (Grid 12) := box11175_14_gram26_rightRows.map Grid.ofRows
private theorem box11175_14_gram26_right_eq : splitChild? row11175Orientation.signs box11175_14_gram26_run0 0 0 3 4 (38377063079357) true = box11175_14_gram26_right := by decide +kernel

private def box11175_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram26_left.bind (run row11175Orientation.signs 24 0x42baa2b9b285a2747263a24392438243b482326082b5b2854263824360313260a276a674849374636143604340317430))).map Grid.toRows)
private def box11175_14_gram27_run0 : Option (Grid 12) := box11175_14_gram27_run0Rows.map Grid.ofRows
private theorem box11175_14_gram27_run0_eq : (box11175_14_gram26_left.bind (run row11175Orientation.signs 24 0x42baa2b9b285a2747263a24392438243b482326082b5b2854263824360313260a276a674849374636143604340317430)) = box11175_14_gram27_run0 := by decide +kernel

private theorem box11175_14_gram27_run : box11175_14_gram26_left.bind (run row11175Orientation.signs 24 0x42baa2b9b285a2747263a24392438243b482326082b5b2854263824360313260a276a674849374636143604340317430) = box11175_14_gram27_run0 :=
  box11175_14_gram27_run0_eq

def box11175_14_gram27 : Tree 12 := .close 24 0x42baa2b9b285a2747263a24392438243b482326082b5b2854263824360313260a276a674849374636143604340317430
private theorem box11175_14_gram27_checked : box11175_14_gram27.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box11175_14_gram27_run (by decide +kernel)

private def box11175_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram26_right.bind (run row11175Orientation.signs 20 0xa5b8a8b5a5636532a890a34032406520a097a6749764746370639043804360435043904140317430))).map Grid.toRows)
private def box11175_14_gram28_run0 : Option (Grid 12) := box11175_14_gram28_run0Rows.map Grid.ofRows
private theorem box11175_14_gram28_run0_eq : (box11175_14_gram26_right.bind (run row11175Orientation.signs 20 0xa5b8a8b5a5636532a890a34032406520a097a6749764746370639043804360435043904140317430)) = box11175_14_gram28_run0 := by decide +kernel

private theorem box11175_14_gram28_run : box11175_14_gram26_right.bind (run row11175Orientation.signs 20 0xa5b8a8b5a5636532a890a34032406520a097a6749764746370639043804360435043904140317430) = box11175_14_gram28_run0 :=
  box11175_14_gram28_run0_eq

def box11175_14_gram28 : Tree 12 := .close 20 0xa5b8a8b5a5636532a890a34032406520a097a6749764746370639043804360435043904140317430
private theorem box11175_14_gram28_checked : box11175_14_gram28.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram28_run (by decide +kernel)

def box11175_14_gram26 : Tree 12 := .split 9 0x849372637063603132609364614360436031 3 4 (38377063079357) box11175_14_gram27 box11175_14_gram28
private theorem box11175_14_gram26_checked : box11175_14_gram26.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram26_run box11175_14_gram26_left_eq box11175_14_gram26_right_eq box11175_14_gram27_checked box11175_14_gram28_checked

private def box11175_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram25_right.bind (run row11175Orientation.signs 3 0x93647163a643))).map Grid.toRows)
private def box11175_14_gram29_run0 : Option (Grid 12) := box11175_14_gram29_run0Rows.map Grid.ofRows
private theorem box11175_14_gram29_run0_eq : (box11175_14_gram25_right.bind (run row11175Orientation.signs 3 0x93647163a643)) = box11175_14_gram29_run0 := by decide +kernel

private theorem box11175_14_gram29_run : box11175_14_gram25_right.bind (run row11175Orientation.signs 3 0x93647163a643) = box11175_14_gram29_run0 :=
  box11175_14_gram29_run0_eq

private def box11175_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram29_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11175_14_gram29_left : Option (Grid 12) := box11175_14_gram29_leftRows.map Grid.ofRows
private theorem box11175_14_gram29_left_eq : splitChild? row11175Orientation.signs box11175_14_gram29_run0 0 0 3 4 (38377063079357) false = box11175_14_gram29_left := by decide +kernel

private def box11175_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram29_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11175_14_gram29_right : Option (Grid 12) := box11175_14_gram29_rightRows.map Grid.ofRows
private theorem box11175_14_gram29_right_eq : splitChild? row11175Orientation.signs box11175_14_gram29_run0 0 0 3 4 (38377063079357) true = box11175_14_gram29_right := by decide +kernel

private def box11175_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram29_left.bind (run row11175Orientation.signs 32 0xb7212170213072b9b7a9b285b7a4b1a47263b48282b5b285716370638243326082b5b285a964a1648493b483b183824360313240b398a674976493648493746381436143604374314031))).map Grid.toRows)
private def box11175_14_gram30_run0 : Option (Grid 12) := box11175_14_gram30_run0Rows.map Grid.ofRows
private theorem box11175_14_gram30_run0_eq : (box11175_14_gram29_left.bind (run row11175Orientation.signs 32 0xb7212170213072b9b7a9b285b7a4b1a47263b48282b5b285716370638243326082b5b285a964a1648493b483b183824360313240b398a674976493648493746381436143604374314031)) = box11175_14_gram30_run0 := by decide +kernel

private def box11175_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram30_run0.bind (run row11175Orientation.signs 5 0xb7212170213072b9b7a9))).map Grid.toRows)
private def box11175_14_gram30_run32 : Option (Grid 12) := box11175_14_gram30_run32Rows.map Grid.ofRows
private theorem box11175_14_gram30_run32_eq : (box11175_14_gram30_run0.bind (run row11175Orientation.signs 5 0xb7212170213072b9b7a9)) = box11175_14_gram30_run32 := by decide +kernel

private theorem box11175_14_gram30_run : box11175_14_gram29_left.bind (run row11175Orientation.signs 37 0xb7212170213072b9b7a9b285b7a4b1a47263b48282b5b285716370638243326082b5b285a964a1648493b483b183824360313240b398a674976493648493746381436143604374314031) = box11175_14_gram30_run32 :=
  run_from_eq row11175Orientation.signs 32 5 0xb7212170213072b9b7a9b285b7a4b1a47263b48282b5b285716370638243326082b5b285a964a1648493b483b183824360313240b398a674976493648493746381436143604374314031 box11175_14_gram30_run0_eq (box11175_14_gram30_run32_eq)

def box11175_14_gram30 : Tree 12 := .close 37 0xb7212170213072b9b7a9b285b7a4b1a47263b48282b5b285716370638243326082b5b285a964a1648493b483b183824360313240b398a674976493648493746381436143604374314031
private theorem box11175_14_gram30_checked : box11175_14_gram30.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box11175_14_gram30_run (by decide +kernel)

private def box11175_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram29_right.bind (run row11175Orientation.signs 18 0x84323240842042baa2b982b5b285824380438490a2403240a09770639043604390414031))).map Grid.toRows)
private def box11175_14_gram31_run0 : Option (Grid 12) := box11175_14_gram31_run0Rows.map Grid.ofRows
private theorem box11175_14_gram31_run0_eq : (box11175_14_gram29_right.bind (run row11175Orientation.signs 18 0x84323240842042baa2b982b5b285824380438490a2403240a09770639043604390414031)) = box11175_14_gram31_run0 := by decide +kernel

private theorem box11175_14_gram31_run : box11175_14_gram29_right.bind (run row11175Orientation.signs 18 0x84323240842042baa2b982b5b285824380438490a2403240a09770639043604390414031) = box11175_14_gram31_run0 :=
  box11175_14_gram31_run0_eq

def box11175_14_gram31 : Tree 12 := .close 18 0x84323240842042baa2b982b5b285824380438490a2403240a09770639043604390414031
private theorem box11175_14_gram31_checked : box11175_14_gram31.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram31_run (by decide +kernel)

def box11175_14_gram29 : Tree 12 := .split 3 0x93647163a643 3 4 (38377063079357) box11175_14_gram30 box11175_14_gram31
private theorem box11175_14_gram29_checked : box11175_14_gram29.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box11175_14_gram29_run box11175_14_gram29_left_eq box11175_14_gram29_right_eq box11175_14_gram30_checked box11175_14_gram31_checked

def box11175_14_gram25 : Tree 12 := .split 2 0xa0414031 3 6 (80268637575026) box11175_14_gram26 box11175_14_gram29
private theorem box11175_14_gram25_checked : box11175_14_gram25.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram25_run box11175_14_gram25_left_eq box11175_14_gram25_right_eq box11175_14_gram26_checked box11175_14_gram29_checked

private def box11175_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram24_right.bind (run row11175Orientation.signs 25 0x854284325432324042baa2b9a29782b5b28592438243a27682b5b28582547263426384535432324054209364a64350434031))).map Grid.toRows)
private def box11175_14_gram32_run0 : Option (Grid 12) := box11175_14_gram32_run0Rows.map Grid.ofRows
private theorem box11175_14_gram32_run0_eq : (box11175_14_gram24_right.bind (run row11175Orientation.signs 25 0x854284325432324042baa2b9a29782b5b28592438243a27682b5b28582547263426384535432324054209364a64350434031)) = box11175_14_gram32_run0 := by decide +kernel

private theorem box11175_14_gram32_run : box11175_14_gram24_right.bind (run row11175Orientation.signs 25 0x854284325432324042baa2b9a29782b5b28592438243a27682b5b28582547263426384535432324054209364a64350434031) = box11175_14_gram32_run0 :=
  box11175_14_gram32_run0_eq

def box11175_14_gram32 : Tree 12 := .close 25 0x854284325432324042baa2b9a29782b5b28592438243a27682b5b28582547263426384535432324054209364a64350434031
private theorem box11175_14_gram32_checked : box11175_14_gram32.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram32_run (by decide +kernel)

def box11175_14_gram24 : Tree 12 := .split 1 0x5463 3 4 (47975763900004) box11175_14_gram25 box11175_14_gram32
private theorem box11175_14_gram24_checked : box11175_14_gram24.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram24_run box11175_14_gram24_left_eq box11175_14_gram24_right_eq box11175_14_gram25_checked box11175_14_gram32_checked

private def box11175_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram23_right.bind (run row11175Orientation.signs 2 0x5463a643))).map Grid.toRows)
private def box11175_14_gram33_run0 : Option (Grid 12) := box11175_14_gram33_run0Rows.map Grid.ofRows
private theorem box11175_14_gram33_run0_eq : (box11175_14_gram23_right.bind (run row11175Orientation.signs 2 0x5463a643)) = box11175_14_gram33_run0 := by decide +kernel

private theorem box11175_14_gram33_run : box11175_14_gram23_right.bind (run row11175Orientation.signs 2 0x5463a643) = box11175_14_gram33_run0 :=
  box11175_14_gram33_run0_eq

private def box11175_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram33_run0 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11175_14_gram33_left : Option (Grid 12) := box11175_14_gram33_leftRows.map Grid.ofRows
private theorem box11175_14_gram33_left_eq : splitChild? row11175Orientation.signs box11175_14_gram33_run0 0 0 3 4 (47975763900004) false = box11175_14_gram33_left := by decide +kernel

private def box11175_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram33_run0 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11175_14_gram33_right : Option (Grid 12) := box11175_14_gram33_rightRows.map Grid.ofRows
private theorem box11175_14_gram33_right_eq : splitChild? row11175Orientation.signs box11175_14_gram33_run0 0 0 3 4 (47975763900004) true = box11175_14_gram33_right := by decide +kernel

private def box11175_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram33_left.bind (run row11175Orientation.signs 3 0xa04190414031))).map Grid.toRows)
private def box11175_14_gram34_run0 : Option (Grid 12) := box11175_14_gram34_run0Rows.map Grid.ofRows
private theorem box11175_14_gram34_run0_eq : (box11175_14_gram33_left.bind (run row11175Orientation.signs 3 0xa04190414031)) = box11175_14_gram34_run0 := by decide +kernel

private theorem box11175_14_gram34_run : box11175_14_gram33_left.bind (run row11175Orientation.signs 3 0xa04190414031) = box11175_14_gram34_run0 :=
  box11175_14_gram34_run0_eq

private def box11175_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram34_run0 0 0 3 6 (100864747701553) false).map Grid.toRows)
private def box11175_14_gram34_left : Option (Grid 12) := box11175_14_gram34_leftRows.map Grid.ofRows
private theorem box11175_14_gram34_left_eq : splitChild? row11175Orientation.signs box11175_14_gram34_run0 0 0 3 6 (100864747701553) false = box11175_14_gram34_left := by decide +kernel

private def box11175_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram34_run0 0 0 3 6 (100864747701553) true).map Grid.toRows)
private def box11175_14_gram34_right : Option (Grid 12) := box11175_14_gram34_rightRows.map Grid.ofRows
private theorem box11175_14_gram34_right_eq : splitChild? row11175Orientation.signs box11175_14_gram34_run0 0 0 3 6 (100864747701553) true = box11175_14_gram34_right := by decide +kernel

private def box11175_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram34_left.bind (run row11175Orientation.signs 5 0xa0979043936470636043))).map Grid.toRows)
private def box11175_14_gram35_run0 : Option (Grid 12) := box11175_14_gram35_run0Rows.map Grid.ofRows
private theorem box11175_14_gram35_run0_eq : (box11175_14_gram34_left.bind (run row11175Orientation.signs 5 0xa0979043936470636043)) = box11175_14_gram35_run0 := by decide +kernel

private theorem box11175_14_gram35_run : box11175_14_gram34_left.bind (run row11175Orientation.signs 5 0xa0979043936470636043) = box11175_14_gram35_run0 :=
  box11175_14_gram35_run0_eq

private def box11175_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram35_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11175_14_gram35_left : Option (Grid 12) := box11175_14_gram35_leftRows.map Grid.ofRows
private theorem box11175_14_gram35_left_eq : splitChild? row11175Orientation.signs box11175_14_gram35_run0 0 0 3 4 (38377063079357) false = box11175_14_gram35_left := by decide +kernel

private def box11175_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram35_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11175_14_gram35_right : Option (Grid 12) := box11175_14_gram35_rightRows.map Grid.ofRows
private theorem box11175_14_gram35_right_eq : splitChild? row11175Orientation.signs box11175_14_gram35_run0 0 0 3 4 (38377063079357) true = box11175_14_gram35_right := by decide +kernel

private def box11175_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram35_left.bind (run row11175Orientation.signs 21 0xa170a0b970b9b7a9b0a4a964b493b0939043b3a9b398a397a097a376a674976493647463706360434031))).map Grid.toRows)
private def box11175_14_gram36_run0 : Option (Grid 12) := box11175_14_gram36_run0Rows.map Grid.ofRows
private theorem box11175_14_gram36_run0_eq : (box11175_14_gram35_left.bind (run row11175Orientation.signs 21 0xa170a0b970b9b7a9b0a4a964b493b0939043b3a9b398a397a097a376a674976493647463706360434031)) = box11175_14_gram36_run0 := by decide +kernel

private theorem box11175_14_gram36_run : box11175_14_gram35_left.bind (run row11175Orientation.signs 21 0xa170a0b970b9b7a9b0a4a964b493b0939043b3a9b398a397a097a376a674976493647463706360434031) = box11175_14_gram36_run0 :=
  box11175_14_gram36_run0_eq

def box11175_14_gram36 : Tree 12 := .close 21 0xa170a0b970b9b7a9b0a4a964b493b0939043b3a9b398a397a097a376a674976493647463706360434031
private theorem box11175_14_gram36_checked : box11175_14_gram36.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box11175_14_gram36_run (by decide +kernel)

private def box11175_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram35_right.bind (run row11175Orientation.signs 22 0x40b550b4b0a450435432b4a0b49032405420a0b9b098b097a097b0a497647463546370639043604350434031))).map Grid.toRows)
private def box11175_14_gram37_run0 : Option (Grid 12) := box11175_14_gram37_run0Rows.map Grid.ofRows
private theorem box11175_14_gram37_run0_eq : (box11175_14_gram35_right.bind (run row11175Orientation.signs 22 0x40b550b4b0a450435432b4a0b49032405420a0b9b098b097a097b0a497647463546370639043604350434031)) = box11175_14_gram37_run0 := by decide +kernel

private theorem box11175_14_gram37_run : box11175_14_gram35_right.bind (run row11175Orientation.signs 22 0x40b550b4b0a450435432b4a0b49032405420a0b9b098b097a097b0a497647463546370639043604350434031) = box11175_14_gram37_run0 :=
  box11175_14_gram37_run0_eq

def box11175_14_gram37 : Tree 12 := .close 22 0x40b550b4b0a450435432b4a0b49032405420a0b9b098b097a097b0a497647463546370639043604350434031
private theorem box11175_14_gram37_checked : box11175_14_gram37.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram37_run (by decide +kernel)

def box11175_14_gram35 : Tree 12 := .split 5 0xa0979043936470636043 3 4 (38377063079357) box11175_14_gram36 box11175_14_gram37
private theorem box11175_14_gram35_checked : box11175_14_gram35.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram35_run box11175_14_gram35_left_eq box11175_14_gram35_right_eq box11175_14_gram36_checked box11175_14_gram37_checked

private def box11175_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram34_right.bind (run row11175Orientation.signs 6 0xa0979043b398936470636043))).map Grid.toRows)
private def box11175_14_gram38_run0 : Option (Grid 12) := box11175_14_gram38_run0Rows.map Grid.ofRows
private theorem box11175_14_gram38_run0_eq : (box11175_14_gram34_right.bind (run row11175Orientation.signs 6 0xa0979043b398936470636043)) = box11175_14_gram38_run0 := by decide +kernel

private theorem box11175_14_gram38_run : box11175_14_gram34_right.bind (run row11175Orientation.signs 6 0xa0979043b398936470636043) = box11175_14_gram38_run0 :=
  box11175_14_gram38_run0_eq

private def box11175_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram38_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11175_14_gram38_left : Option (Grid 12) := box11175_14_gram38_leftRows.map Grid.ofRows
private theorem box11175_14_gram38_left_eq : splitChild? row11175Orientation.signs box11175_14_gram38_run0 0 0 3 4 (38377063079357) false = box11175_14_gram38_left := by decide +kernel

private def box11175_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram38_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11175_14_gram38_right : Option (Grid 12) := box11175_14_gram38_rightRows.map Grid.ofRows
private theorem box11175_14_gram38_right_eq : splitChild? row11175Orientation.signs box11175_14_gram38_run0 0 0 3 4 (38377063079357) true = box11175_14_gram38_right := by decide +kernel

private def box11175_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram38_left.bind (run row11175Orientation.signs 15 0x70b9b7a9b0a4a964b493b093a6439043a3b9b3a9a397a376976493647463))).map Grid.toRows)
private def box11175_14_gram39_run0 : Option (Grid 12) := box11175_14_gram39_run0Rows.map Grid.ofRows
private theorem box11175_14_gram39_run0_eq : (box11175_14_gram38_left.bind (run row11175Orientation.signs 15 0x70b9b7a9b0a4a964b493b093a6439043a3b9b3a9a397a376976493647463)) = box11175_14_gram39_run0 := by decide +kernel

private theorem box11175_14_gram39_run : box11175_14_gram38_left.bind (run row11175Orientation.signs 15 0x70b9b7a9b0a4a964b493b093a6439043a3b9b3a9a397a376976493647463) = box11175_14_gram39_run0 :=
  box11175_14_gram39_run0_eq

def box11175_14_gram39 : Tree 12 := .close 15 0x70b9b7a9b0a4a964b493b093a6439043a3b9b3a9a397a376976493647463
private theorem box11175_14_gram39_checked : box11175_14_gram39.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box11175_14_gram39_run (by decide +kernel)

private def box11175_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram38_right.bind (run row11175Orientation.signs 21 0x40b550b4b0a45432b4a0b49032405420a0b9b098b097a097b0a497647463546370639043604350434031))).map Grid.toRows)
private def box11175_14_gram40_run0 : Option (Grid 12) := box11175_14_gram40_run0Rows.map Grid.ofRows
private theorem box11175_14_gram40_run0_eq : (box11175_14_gram38_right.bind (run row11175Orientation.signs 21 0x40b550b4b0a45432b4a0b49032405420a0b9b098b097a097b0a497647463546370639043604350434031)) = box11175_14_gram40_run0 := by decide +kernel

private theorem box11175_14_gram40_run : box11175_14_gram38_right.bind (run row11175Orientation.signs 21 0x40b550b4b0a45432b4a0b49032405420a0b9b098b097a097b0a497647463546370639043604350434031) = box11175_14_gram40_run0 :=
  box11175_14_gram40_run0_eq

def box11175_14_gram40 : Tree 12 := .close 21 0x40b550b4b0a45432b4a0b49032405420a0b9b098b097a097b0a497647463546370639043604350434031
private theorem box11175_14_gram40_checked : box11175_14_gram40.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram40_run (by decide +kernel)

def box11175_14_gram38 : Tree 12 := .split 6 0xa0979043b398936470636043 3 4 (38377063079357) box11175_14_gram39 box11175_14_gram40
private theorem box11175_14_gram38_checked : box11175_14_gram38.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box11175_14_gram38_run box11175_14_gram38_left_eq box11175_14_gram38_right_eq box11175_14_gram39_checked box11175_14_gram40_checked

def box11175_14_gram34 : Tree 12 := .split 3 0xa04190414031 3 6 (100864747701553) box11175_14_gram35 box11175_14_gram38
private theorem box11175_14_gram34_checked : box11175_14_gram34.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram34_run box11175_14_gram34_left_eq box11175_14_gram34_right_eq box11175_14_gram35_checked box11175_14_gram38_checked

private def box11175_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram33_right.bind (run row11175Orientation.signs 15 0xa7b9b7a9b792b28592648254726342639243543232405420936450434031))).map Grid.toRows)
private def box11175_14_gram41_run0 : Option (Grid 12) := box11175_14_gram41_run0Rows.map Grid.ofRows
private theorem box11175_14_gram41_run0_eq : (box11175_14_gram33_right.bind (run row11175Orientation.signs 15 0xa7b9b7a9b792b28592648254726342639243543232405420936450434031)) = box11175_14_gram41_run0 := by decide +kernel

private theorem box11175_14_gram41_run : box11175_14_gram33_right.bind (run row11175Orientation.signs 15 0xa7b9b7a9b792b28592648254726342639243543232405420936450434031) = box11175_14_gram41_run0 :=
  box11175_14_gram41_run0_eq

def box11175_14_gram41 : Tree 12 := .close 15 0xa7b9b7a9b792b28592648254726342639243543232405420936450434031
private theorem box11175_14_gram41_checked : box11175_14_gram41.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram41_run (by decide +kernel)

def box11175_14_gram33 : Tree 12 := .split 2 0x5463a643 3 4 (47975763900004) box11175_14_gram34 box11175_14_gram41
private theorem box11175_14_gram33_checked : box11175_14_gram33.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box11175_14_gram33_run box11175_14_gram33_left_eq box11175_14_gram33_right_eq box11175_14_gram34_checked box11175_14_gram41_checked

def box11175_14_gram23 : Tree 12 := .split 0 0x0 3 6 (90566692638290) box11175_14_gram24 box11175_14_gram33
private theorem box11175_14_gram23_checked : box11175_14_gram23.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram23_run box11175_14_gram23_left_eq box11175_14_gram23_right_eq box11175_14_gram24_checked box11175_14_gram33_checked

private def box11175_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram22_right.bind (run row11175Orientation.signs 27 0x849682b5b285865282b5b28582656532324042636543543232405420a27682b5b28572634263924350438240324093645463a6434031))).map Grid.toRows)
private def box11175_14_gram42_run0 : Option (Grid 12) := box11175_14_gram42_run0Rows.map Grid.ofRows
private theorem box11175_14_gram42_run0_eq : (box11175_14_gram22_right.bind (run row11175Orientation.signs 27 0x849682b5b285865282b5b28582656532324042636543543232405420a27682b5b28572634263924350438240324093645463a6434031)) = box11175_14_gram42_run0 := by decide +kernel

private theorem box11175_14_gram42_run : box11175_14_gram22_right.bind (run row11175Orientation.signs 27 0x849682b5b285865282b5b28582656532324042636543543232405420a27682b5b28572634263924350438240324093645463a6434031) = box11175_14_gram42_run0 :=
  box11175_14_gram42_run0_eq

private def box11175_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram42_run0 0 0 3 6 (90566692638290) false).map Grid.toRows)
private def box11175_14_gram42_left : Option (Grid 12) := box11175_14_gram42_leftRows.map Grid.ofRows
private theorem box11175_14_gram42_left_eq : splitChild? row11175Orientation.signs box11175_14_gram42_run0 0 0 3 6 (90566692638290) false = box11175_14_gram42_left := by decide +kernel

private def box11175_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_14_gram42_run0 0 0 3 6 (90566692638290) true).map Grid.toRows)
private def box11175_14_gram42_right : Option (Grid 12) := box11175_14_gram42_rightRows.map Grid.ofRows
private theorem box11175_14_gram42_right_eq : splitChild? row11175Orientation.signs box11175_14_gram42_run0 0 0 3 6 (90566692638290) true = box11175_14_gram42_right := by decide +kernel

private def box11175_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram42_left.bind (run row11175Orientation.signs 21 0x4283846343628452863254328240324042baa2b9a297849682b5b2858265926484637263426386526532))).map Grid.toRows)
private def box11175_14_gram43_run0 : Option (Grid 12) := box11175_14_gram43_run0Rows.map Grid.ofRows
private theorem box11175_14_gram43_run0_eq : (box11175_14_gram42_left.bind (run row11175Orientation.signs 21 0x4283846343628452863254328240324042baa2b9a297849682b5b2858265926484637263426386526532)) = box11175_14_gram43_run0 := by decide +kernel

private theorem box11175_14_gram43_run : box11175_14_gram42_left.bind (run row11175Orientation.signs 21 0x4283846343628452863254328240324042baa2b9a297849682b5b2858265926484637263426386526532) = box11175_14_gram43_run0 :=
  box11175_14_gram43_run0_eq

def box11175_14_gram43 : Tree 12 := .close 21 0x4283846343628452863254328240324042baa2b9a297849682b5b2858265926484637263426386526532
private theorem box11175_14_gram43_checked : box11175_14_gram43.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box11175_14_gram43_run (by decide +kernel)

private def box11175_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram42_right.bind (run row11175Orientation.signs 8 0x42baa2b9a297b2859264426382434362))).map Grid.toRows)
private def box11175_14_gram44_run0 : Option (Grid 12) := box11175_14_gram44_run0Rows.map Grid.ofRows
private theorem box11175_14_gram44_run0_eq : (box11175_14_gram42_right.bind (run row11175Orientation.signs 8 0x42baa2b9a297b2859264426382434362)) = box11175_14_gram44_run0 := by decide +kernel

private theorem box11175_14_gram44_run : box11175_14_gram42_right.bind (run row11175Orientation.signs 8 0x42baa2b9a297b2859264426382434362) = box11175_14_gram44_run0 :=
  box11175_14_gram44_run0_eq

def box11175_14_gram44 : Tree 12 := .close 8 0x42baa2b9a297b2859264426382434362
private theorem box11175_14_gram44_checked : box11175_14_gram44.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram44_run (by decide +kernel)

def box11175_14_gram42 : Tree 12 := .split 27 0x849682b5b285865282b5b28582656532324042636543543232405420a27682b5b28572634263924350438240324093645463a6434031 3 6 (90566692638290) box11175_14_gram43 box11175_14_gram44
private theorem box11175_14_gram42_checked : box11175_14_gram42.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box11175_14_gram42_run box11175_14_gram42_left_eq box11175_14_gram42_right_eq box11175_14_gram43_checked box11175_14_gram44_checked

def box11175_14_gram22 : Tree 12 := .split 0 0x0 3 4 (67173165541299) box11175_14_gram23 box11175_14_gram42
private theorem box11175_14_gram22_checked : box11175_14_gram22.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11175_14_gram22_run box11175_14_gram22_left_eq box11175_14_gram22_right_eq box11175_14_gram23_checked box11175_14_gram42_checked

def box11175_14_gram2 : Tree 12 := .split 1 0x3210 3 6 (69970582511763) box11175_14_gram3 box11175_14_gram22
private theorem box11175_14_gram2_checked : box11175_14_gram2.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram2_run box11175_14_gram2_left_eq box11175_14_gram2_right_eq box11175_14_gram3_checked box11175_14_gram22_checked

private def box11175_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_14_gram1_right.bind (run row11175Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11175_14_gram45_run0 : Option (Grid 12) := box11175_14_gram45_run0Rows.map Grid.ofRows
private theorem box11175_14_gram45_run0_eq : (box11175_14_gram1_right.bind (run row11175Orientation.signs 1 0x3041)) = box11175_14_gram45_run0 := by decide +kernel

private theorem box11175_14_gram45_run : box11175_14_gram1_right.bind (run row11175Orientation.signs 1 0x3041) = box11175_14_gram45_run0 :=
  box11175_14_gram45_run0_eq

def box11175_14_gram45 : Tree 12 := .close 1 0x3041
private theorem box11175_14_gram45_checked : box11175_14_gram45.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box11175_14_gram45_run (by decide +kernel)

def box11175_14_gram1 : Tree 12 := .split 0 0x0 3 4 (105567968823889) box11175_14_gram2 box11175_14_gram45
theorem box11175_14_gram1_checked : box11175_14_gram1.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11175_14_gram1_run box11175_14_gram1_left_eq box11175_14_gram1_right_eq box11175_14_gram2_checked box11175_14_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
