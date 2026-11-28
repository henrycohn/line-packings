module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.Bounds

/-! # Gram checks for row 23072 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23072_14_gram2_run : box23072_14_gram1_left.bind (run row23072Orientation.signs 0 0x0) = box23072_14_gram1_left :=
  run_from_zero row23072Orientation.signs 0 box23072_14_gram1_left

private def box23072_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram1_left 0 0 0 5 (166362283954900) false).map Grid.toRows)
private def box23072_14_gram2_left : Option (Grid 12) := box23072_14_gram2_leftRows.map Grid.ofRows
private theorem box23072_14_gram2_left_eq : splitChild? row23072Orientation.signs box23072_14_gram1_left 0 0 0 5 (166362283954900) false = box23072_14_gram2_left := by decide +kernel

private def box23072_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram1_left 0 0 0 5 (166362283954900) true).map Grid.toRows)
private def box23072_14_gram2_right : Option (Grid 12) := box23072_14_gram2_rightRows.map Grid.ofRows
private theorem box23072_14_gram2_right_eq : splitChild? row23072Orientation.signs box23072_14_gram1_left 0 0 0 5 (166362283954900) true = box23072_14_gram2_right := by decide +kernel

private def box23072_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram2_left.bind (run row23072Orientation.signs 18 0x502121502130321021533251532150212150213053203210215350212130532032102150))).map Grid.toRows)
private def box23072_14_gram3_run0 : Option (Grid 12) := box23072_14_gram3_run0Rows.map Grid.ofRows
private theorem box23072_14_gram3_run0_eq : (box23072_14_gram2_left.bind (run row23072Orientation.signs 18 0x502121502130321021533251532150212150213053203210215350212130532032102150)) = box23072_14_gram3_run0 := by decide +kernel

private theorem box23072_14_gram3_run : box23072_14_gram2_left.bind (run row23072Orientation.signs 18 0x502121502130321021533251532150212150213053203210215350212130532032102150) = box23072_14_gram3_run0 :=
  box23072_14_gram3_run0_eq

def box23072_14_gram3 : Tree 12 := .close 18 0x502121502130321021533251532150212150213053203210215350212130532032102150
private theorem box23072_14_gram3_checked : box23072_14_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram3_run (by decide +kernel)

private def box23072_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram2_right.bind (run row23072Orientation.signs 1 0x2153))).map Grid.toRows)
private def box23072_14_gram4_run0 : Option (Grid 12) := box23072_14_gram4_run0Rows.map Grid.ofRows
private theorem box23072_14_gram4_run0_eq : (box23072_14_gram2_right.bind (run row23072Orientation.signs 1 0x2153)) = box23072_14_gram4_run0 := by decide +kernel

private theorem box23072_14_gram4_run : box23072_14_gram2_right.bind (run row23072Orientation.signs 1 0x2153) = box23072_14_gram4_run0 :=
  box23072_14_gram4_run0_eq

private def box23072_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram4_run0 0 0 1 11 (50403822783731) false).map Grid.toRows)
private def box23072_14_gram4_left : Option (Grid 12) := box23072_14_gram4_leftRows.map Grid.ofRows
private theorem box23072_14_gram4_left_eq : splitChild? row23072Orientation.signs box23072_14_gram4_run0 0 0 1 11 (50403822783731) false = box23072_14_gram4_left := by decide +kernel

private def box23072_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram4_run0 0 0 1 11 (50403822783731) true).map Grid.toRows)
private def box23072_14_gram4_right : Option (Grid 12) := box23072_14_gram4_rightRows.map Grid.ofRows
private theorem box23072_14_gram4_right_eq : splitChild? row23072Orientation.signs box23072_14_gram4_run0 0 0 1 11 (50403822783731) true = box23072_14_gram4_right := by decide +kernel

private def box23072_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram4_left.bind (run row23072Orientation.signs 32 0xa641a6b06490a1b8a164a06461b2b152b052605240b1b4a1b261b251a051b02150212130321081ba21b5a16465b261b2b261b25161b02130321021b66152b052b271b25121307120321021b6a1b565a2b271b25121307120321021b6a2b5a5b1b251705121307120321021b6b251705121307120321021b661a4a1b871b561b5a8b2b251b05121303210))).map Grid.toRows)
private def box23072_14_gram5_run0 : Option (Grid 12) := box23072_14_gram5_run0Rows.map Grid.ofRows
private theorem box23072_14_gram5_run0_eq : (box23072_14_gram4_left.bind (run row23072Orientation.signs 32 0xa641a6b06490a1b8a164a06461b2b152b052605240b1b4a1b261b251a051b02150212130321081ba21b5a16465b261b2b261b25161b02130321021b66152b052b271b25121307120321021b6a1b565a2b271b25121307120321021b6a2b5a5b1b251705121307120321021b6b251705121307120321021b661a4a1b871b561b5a8b2b251b05121303210)) = box23072_14_gram5_run0 := by decide +kernel

private def box23072_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram5_run0.bind (run row23072Orientation.signs 32 0xa641a6b06490a1b8a164a06461b2b152b052605240b1b4a1b261b251a051b02150212130321081ba21b5a16465b261b2b261b25161b02130321021b66152b052b271b251213071203210))).map Grid.toRows)
private def box23072_14_gram5_run32 : Option (Grid 12) := box23072_14_gram5_run32Rows.map Grid.ofRows
private theorem box23072_14_gram5_run32_eq : (box23072_14_gram5_run0.bind (run row23072Orientation.signs 32 0xa641a6b06490a1b8a164a06461b2b152b052605240b1b4a1b261b251a051b02150212130321081ba21b5a16465b261b2b261b25161b02130321021b66152b052b271b251213071203210)) = box23072_14_gram5_run32 := by decide +kernel

private def box23072_14_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram5_run32.bind (run row23072Orientation.signs 5 0xa641a6b06490a1b8a164))).map Grid.toRows)
private def box23072_14_gram5_run64 : Option (Grid 12) := box23072_14_gram5_run64Rows.map Grid.ofRows
private theorem box23072_14_gram5_run64_eq : (box23072_14_gram5_run32.bind (run row23072Orientation.signs 5 0xa641a6b06490a1b8a164)) = box23072_14_gram5_run64 := by decide +kernel

private theorem box23072_14_gram5_run : box23072_14_gram4_left.bind (run row23072Orientation.signs 69 0xa641a6b06490a1b8a164a06461b2b152b052605240b1b4a1b261b251a051b02150212130321081ba21b5a16465b261b2b261b25161b02130321021b66152b052b271b25121307120321021b6a1b565a2b271b25121307120321021b6a2b5a5b1b251705121307120321021b6b251705121307120321021b661a4a1b871b561b5a8b2b251b05121303210) = box23072_14_gram5_run64 :=
  run_from_eq row23072Orientation.signs 32 37 0xa641a6b06490a1b8a164a06461b2b152b052605240b1b4a1b261b251a051b02150212130321081ba21b5a16465b261b2b261b25161b02130321021b66152b052b271b25121307120321021b6a1b565a2b271b25121307120321021b6a2b5a5b1b251705121307120321021b6b251705121307120321021b661a4a1b871b561b5a8b2b251b05121303210 box23072_14_gram5_run0_eq (run_from_eq row23072Orientation.signs 32 5 0xa641a6b06490a1b8a164a06461b2b152b052605240b1b4a1b261b251a051b02150212130321081ba21b5a16465b261b2b261b25161b02130321021b66152b052b271b251213071203210 box23072_14_gram5_run32_eq (box23072_14_gram5_run64_eq))

def box23072_14_gram5 : Tree 12 := .close 69 0xa641a6b06490a1b8a164a06461b2b152b052605240b1b4a1b261b251a051b02150212130321081ba21b5a16465b261b2b261b25161b02130321021b66152b052b271b25121307120321021b6a1b565a2b271b25121307120321021b6a2b5a5b1b251705121307120321021b6b251705121307120321021b661a4a1b871b561b5a8b2b251b05121303210
private theorem box23072_14_gram5_checked : box23072_14_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram5_run (by decide +kernel)

private def box23072_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram4_right.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_14_gram6_run0 : Option (Grid 12) := box23072_14_gram6_run0Rows.map Grid.ofRows
private theorem box23072_14_gram6_run0_eq : (box23072_14_gram4_right.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_14_gram6_run0 := by decide +kernel

private theorem box23072_14_gram6_run : box23072_14_gram4_right.bind (run row23072Orientation.signs 1 0x61b5) = box23072_14_gram6_run0 :=
  box23072_14_gram6_run0_eq

private def box23072_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram6_run0 0 0 0 5 (187845852848703) false).map Grid.toRows)
private def box23072_14_gram6_left : Option (Grid 12) := box23072_14_gram6_leftRows.map Grid.ofRows
private theorem box23072_14_gram6_left_eq : splitChild? row23072Orientation.signs box23072_14_gram6_run0 0 0 0 5 (187845852848703) false = box23072_14_gram6_left := by decide +kernel

private def box23072_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram6_run0 0 0 0 5 (187845852848703) true).map Grid.toRows)
private def box23072_14_gram6_right : Option (Grid 12) := box23072_14_gram6_rightRows.map Grid.ofRows
private theorem box23072_14_gram6_right_eq : splitChild? row23072Orientation.signs box23072_14_gram6_run0 0 0 0 5 (187845852848703) true = box23072_14_gram6_right := by decide +kernel

private def box23072_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram6_left.bind (run row23072Orientation.signs 7 0x2130321021303210b05121505310))).map Grid.toRows)
private def box23072_14_gram7_run0 : Option (Grid 12) := box23072_14_gram7_run0Rows.map Grid.ofRows
private theorem box23072_14_gram7_run0_eq : (box23072_14_gram6_left.bind (run row23072Orientation.signs 7 0x2130321021303210b05121505310)) = box23072_14_gram7_run0 := by decide +kernel

private theorem box23072_14_gram7_run : box23072_14_gram6_left.bind (run row23072Orientation.signs 7 0x2130321021303210b05121505310) = box23072_14_gram7_run0 :=
  box23072_14_gram7_run0_eq

private def box23072_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram7_run0 0 0 1 11 (61216553046242) false).map Grid.toRows)
private def box23072_14_gram7_left : Option (Grid 12) := box23072_14_gram7_leftRows.map Grid.ofRows
private theorem box23072_14_gram7_left_eq : splitChild? row23072Orientation.signs box23072_14_gram7_run0 0 0 1 11 (61216553046242) false = box23072_14_gram7_left := by decide +kernel

private def box23072_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram7_run0 0 0 1 11 (61216553046242) true).map Grid.toRows)
private def box23072_14_gram7_right : Option (Grid 12) := box23072_14_gram7_rightRows.map Grid.ofRows
private theorem box23072_14_gram7_right_eq : splitChild? row23072Orientation.signs box23072_14_gram7_run0 0 0 1 11 (61216553046242) true = box23072_14_gram7_right := by decide +kernel

private def box23072_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram7_left.bind (run row23072Orientation.signs 32 0xb094b06440b1b481b4906490b96084ba605284b140b1b4a18461b490b960651084ba61a4a1646052a8b1405161b0649061a465a2605286b1a5b154b1a2b1405165b061b0b490b960a1b8a1b5a8b2a53254b1a2b1b251b051a3b0b310))).map Grid.toRows)
private def box23072_14_gram8_run0 : Option (Grid 12) := box23072_14_gram8_run0Rows.map Grid.ofRows
private theorem box23072_14_gram8_run0_eq : (box23072_14_gram7_left.bind (run row23072Orientation.signs 32 0xb094b06440b1b481b4906490b96084ba605284b140b1b4a18461b490b960651084ba61a4a1646052a8b1405161b0649061a465a2605286b1a5b154b1a2b1405165b061b0b490b960a1b8a1b5a8b2a53254b1a2b1b251b051a3b0b310)) = box23072_14_gram8_run0 := by decide +kernel

private def box23072_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram8_run0.bind (run row23072Orientation.signs 14 0xb094b06440b1b481b4906490b96084ba605284b140b1b4a18461b490))).map Grid.toRows)
private def box23072_14_gram8_run32 : Option (Grid 12) := box23072_14_gram8_run32Rows.map Grid.ofRows
private theorem box23072_14_gram8_run32_eq : (box23072_14_gram8_run0.bind (run row23072Orientation.signs 14 0xb094b06440b1b481b4906490b96084ba605284b140b1b4a18461b490)) = box23072_14_gram8_run32 := by decide +kernel

private theorem box23072_14_gram8_run : box23072_14_gram7_left.bind (run row23072Orientation.signs 46 0xb094b06440b1b481b4906490b96084ba605284b140b1b4a18461b490b960651084ba61a4a1646052a8b1405161b0649061a465a2605286b1a5b154b1a2b1405165b061b0b490b960a1b8a1b5a8b2a53254b1a2b1b251b051a3b0b310) = box23072_14_gram8_run32 :=
  run_from_eq row23072Orientation.signs 32 14 0xb094b06440b1b481b4906490b96084ba605284b140b1b4a18461b490b960651084ba61a4a1646052a8b1405161b0649061a465a2605286b1a5b154b1a2b1405165b061b0b490b960a1b8a1b5a8b2a53254b1a2b1b251b051a3b0b310 box23072_14_gram8_run0_eq (box23072_14_gram8_run32_eq)

def box23072_14_gram8 : Tree 12 := .close 46 0xb094b06440b1b481b4906490b96084ba605284b140b1b4a18461b490b960651084ba61a4a1646052a8b1405161b0649061a465a2605286b1a5b154b1a2b1405165b061b0b490b960a1b8a1b5a8b2a53254b1a2b1b251b051a3b0b310
private theorem box23072_14_gram8_checked : box23072_14_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram8_run (by decide +kernel)

private def box23072_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram7_right.bind (run row23072Orientation.signs 32 0xb481b490b94084bab06440b1b481b4906490b96084ba605240b1b481b490651084ba61a484b140b1b4a1846184baa1b8a164a8b1a861b4906490b960a16440516490a1b4605286b154b165b061b0b490b960b460605265b0b051))).map Grid.toRows)
private def box23072_14_gram9_run0 : Option (Grid 12) := box23072_14_gram9_run0Rows.map Grid.ofRows
private theorem box23072_14_gram9_run0_eq : (box23072_14_gram7_right.bind (run row23072Orientation.signs 32 0xb481b490b94084bab06440b1b481b4906490b96084ba605240b1b481b490651084ba61a484b140b1b4a1846184baa1b8a164a8b1a861b4906490b960a16440516490a1b4605286b154b165b061b0b490b960b460605265b0b051)) = box23072_14_gram9_run0 := by decide +kernel

private def box23072_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram9_run0.bind (run row23072Orientation.signs 13 0xb481b490b94084bab06440b1b481b4906490b96084ba605240b1))).map Grid.toRows)
private def box23072_14_gram9_run32 : Option (Grid 12) := box23072_14_gram9_run32Rows.map Grid.ofRows
private theorem box23072_14_gram9_run32_eq : (box23072_14_gram9_run0.bind (run row23072Orientation.signs 13 0xb481b490b94084bab06440b1b481b4906490b96084ba605240b1)) = box23072_14_gram9_run32 := by decide +kernel

private theorem box23072_14_gram9_run : box23072_14_gram7_right.bind (run row23072Orientation.signs 45 0xb481b490b94084bab06440b1b481b4906490b96084ba605240b1b481b490651084ba61a484b140b1b4a1846184baa1b8a164a8b1a861b4906490b960a16440516490a1b4605286b154b165b061b0b490b960b460605265b0b051) = box23072_14_gram9_run32 :=
  run_from_eq row23072Orientation.signs 32 13 0xb481b490b94084bab06440b1b481b4906490b96084ba605240b1b481b490651084ba61a484b140b1b4a1846184baa1b8a164a8b1a861b4906490b960a16440516490a1b4605286b154b165b061b0b490b960b460605265b0b051 box23072_14_gram9_run0_eq (box23072_14_gram9_run32_eq)

def box23072_14_gram9 : Tree 12 := .close 45 0xb481b490b94084bab06440b1b481b4906490b96084ba605240b1b481b490651084ba61a484b140b1b4a1846184baa1b8a164a8b1a861b4906490b960a16440516490a1b4605286b154b165b061b0b490b960b460605265b0b051
private theorem box23072_14_gram9_checked : box23072_14_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram9_run (by decide +kernel)

def box23072_14_gram7 : Tree 12 := .split 7 0x2130321021303210b05121505310 1 11 (61216553046242) box23072_14_gram8 box23072_14_gram9
private theorem box23072_14_gram7_checked : box23072_14_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram7_run box23072_14_gram7_left_eq box23072_14_gram7_right_eq box23072_14_gram8_checked box23072_14_gram9_checked

private def box23072_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram6_right.bind (run row23072Orientation.signs 6 0xb960b9402153b05121505310))).map Grid.toRows)
private def box23072_14_gram10_run0 : Option (Grid 12) := box23072_14_gram10_run0Rows.map Grid.ofRows
private theorem box23072_14_gram10_run0_eq : (box23072_14_gram6_right.bind (run row23072Orientation.signs 6 0xb960b9402153b05121505310)) = box23072_14_gram10_run0 := by decide +kernel

private theorem box23072_14_gram10_run : box23072_14_gram6_right.bind (run row23072Orientation.signs 6 0xb960b9402153b05121505310) = box23072_14_gram10_run0 :=
  box23072_14_gram10_run0_eq

private def box23072_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram10_run0 0 0 1 11 (61216553046242) false).map Grid.toRows)
private def box23072_14_gram10_left : Option (Grid 12) := box23072_14_gram10_leftRows.map Grid.ofRows
private theorem box23072_14_gram10_left_eq : splitChild? row23072Orientation.signs box23072_14_gram10_run0 0 0 1 11 (61216553046242) false = box23072_14_gram10_left := by decide +kernel

private def box23072_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram10_run0 0 0 1 11 (61216553046242) true).map Grid.toRows)
private def box23072_14_gram10_right : Option (Grid 12) := box23072_14_gram10_rightRows.map Grid.ofRows
private theorem box23072_14_gram10_right_eq : splitChild? row23072Orientation.signs box23072_14_gram10_run0 0 0 1 11 (61216553046242) true = box23072_14_gram10_right := by decide +kernel

private def box23072_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram10_left.bind (run row23072Orientation.signs 32 0x90649043605265b164b140b16581b4814381b0614351864184ba81ba43b8a1b8a1b461a4a6b186b184b154b1b4a18461b490649084ba81ba61a4a16440b1b4a1a1b861a4a194a8b191b061b0b490b960b310a1b8a194a8b2b251b05191b0))).map Grid.toRows)
private def box23072_14_gram11_run0 : Option (Grid 12) := box23072_14_gram11_run0Rows.map Grid.ofRows
private theorem box23072_14_gram11_run0_eq : (box23072_14_gram10_left.bind (run row23072Orientation.signs 32 0x90649043605265b164b140b16581b4814381b0614351864184ba81ba43b8a1b8a1b461a4a6b186b184b154b1b4a18461b490649084ba81ba61a4a16440b1b4a1a1b861a4a194a8b191b061b0b490b960b310a1b8a194a8b2b251b05191b0)) = box23072_14_gram11_run0 := by decide +kernel

private def box23072_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram11_run0.bind (run row23072Orientation.signs 15 0x90649043605265b164b140b16581b4814381b0614351864184ba81ba43b8))).map Grid.toRows)
private def box23072_14_gram11_run32 : Option (Grid 12) := box23072_14_gram11_run32Rows.map Grid.ofRows
private theorem box23072_14_gram11_run32_eq : (box23072_14_gram11_run0.bind (run row23072Orientation.signs 15 0x90649043605265b164b140b16581b4814381b0614351864184ba81ba43b8)) = box23072_14_gram11_run32 := by decide +kernel

private theorem box23072_14_gram11_run : box23072_14_gram10_left.bind (run row23072Orientation.signs 47 0x90649043605265b164b140b16581b4814381b0614351864184ba81ba43b8a1b8a1b461a4a6b186b184b154b1b4a18461b490649084ba81ba61a4a16440b1b4a1a1b861a4a194a8b191b061b0b490b960b310a1b8a194a8b2b251b05191b0) = box23072_14_gram11_run32 :=
  run_from_eq row23072Orientation.signs 32 15 0x90649043605265b164b140b16581b4814381b0614351864184ba81ba43b8a1b8a1b461a4a6b186b184b154b1b4a18461b490649084ba81ba61a4a16440b1b4a1a1b861a4a194a8b191b061b0b490b960b310a1b8a194a8b2b251b05191b0 box23072_14_gram11_run0_eq (box23072_14_gram11_run32_eq)

def box23072_14_gram11 : Tree 12 := .close 47 0x90649043605265b164b140b16581b4814381b0614351864184ba81ba43b8a1b8a1b461a4a6b186b184b154b1b4a18461b490649084ba81ba61a4a16440b1b4a1a1b861a4a194a8b191b061b0b490b960b310a1b8a194a8b2b251b05191b0
private theorem box23072_14_gram11_checked : box23072_14_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram11_run (by decide +kernel)

private def box23072_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram10_right.bind (run row23072Orientation.signs 3 0xa19491b0b051))).map Grid.toRows)
private def box23072_14_gram12_run0 : Option (Grid 12) := box23072_14_gram12_run0Rows.map Grid.ofRows
private theorem box23072_14_gram12_run0_eq : (box23072_14_gram10_right.bind (run row23072Orientation.signs 3 0xa19491b0b051)) = box23072_14_gram12_run0 := by decide +kernel

private theorem box23072_14_gram12_run : box23072_14_gram10_right.bind (run row23072Orientation.signs 3 0xa19491b0b051) = box23072_14_gram12_run0 :=
  box23072_14_gram12_run0_eq

private def box23072_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram12_run0 0 0 0 5 (198587637295604) false).map Grid.toRows)
private def box23072_14_gram12_left : Option (Grid 12) := box23072_14_gram12_leftRows.map Grid.ofRows
private theorem box23072_14_gram12_left_eq : splitChild? row23072Orientation.signs box23072_14_gram12_run0 0 0 0 5 (198587637295604) false = box23072_14_gram12_left := by decide +kernel

private def box23072_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram12_run0 0 0 0 5 (198587637295604) true).map Grid.toRows)
private def box23072_14_gram12_right : Option (Grid 12) := box23072_14_gram12_rightRows.map Grid.ofRows
private theorem box23072_14_gram12_right_eq : splitChild? row23072Orientation.signs box23072_14_gram12_run0 0 0 0 5 (198587637295604) true = box23072_14_gram12_right := by decide +kernel

private def box23072_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram12_left.bind (run row23072Orientation.signs 32 0xb094b064605240b1b481654164b061b0b490649084ba605254b140b1b4a18461b490b960651084ba61a4a164605286b140b165b061b0b4a0b4906490b960a1b861a46052a8b1a0b165b0a1b8a8b2b251b0512150))).map Grid.toRows)
private def box23072_14_gram13_run0 : Option (Grid 12) := box23072_14_gram13_run0Rows.map Grid.ofRows
private theorem box23072_14_gram13_run0_eq : (box23072_14_gram12_left.bind (run row23072Orientation.signs 32 0xb094b064605240b1b481654164b061b0b490649084ba605254b140b1b4a18461b490b960651084ba61a4a164605286b140b165b061b0b4a0b4906490b960a1b861a46052a8b1a0b165b0a1b8a8b2b251b0512150)) = box23072_14_gram13_run0 := by decide +kernel

private def box23072_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram13_run0.bind (run row23072Orientation.signs 10 0xb094b064605240b1b481654164b061b0b4906490))).map Grid.toRows)
private def box23072_14_gram13_run32 : Option (Grid 12) := box23072_14_gram13_run32Rows.map Grid.ofRows
private theorem box23072_14_gram13_run32_eq : (box23072_14_gram13_run0.bind (run row23072Orientation.signs 10 0xb094b064605240b1b481654164b061b0b4906490)) = box23072_14_gram13_run32 := by decide +kernel

private theorem box23072_14_gram13_run : box23072_14_gram12_left.bind (run row23072Orientation.signs 42 0xb094b064605240b1b481654164b061b0b490649084ba605254b140b1b4a18461b490b960651084ba61a4a164605286b140b165b061b0b4a0b4906490b960a1b861a46052a8b1a0b165b0a1b8a8b2b251b0512150) = box23072_14_gram13_run32 :=
  run_from_eq row23072Orientation.signs 32 10 0xb094b064605240b1b481654164b061b0b490649084ba605254b140b1b4a18461b490b960651084ba61a4a164605286b140b165b061b0b4a0b4906490b960a1b861a46052a8b1a0b165b0a1b8a8b2b251b0512150 box23072_14_gram13_run0_eq (box23072_14_gram13_run32_eq)

def box23072_14_gram13 : Tree 12 := .close 42 0xb094b064605240b1b481654164b061b0b490649084ba605254b140b1b4a18461b490b960651084ba61a4a164605286b140b165b061b0b4a0b4906490b960a1b861a46052a8b1a0b165b0a1b8a8b2b251b0512150
private theorem box23072_14_gram13_checked : box23072_14_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram13_run (by decide +kernel)

private def box23072_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram12_right.bind (run row23072Orientation.signs 19 0x853181baa1b4b4a1b490a16440b1b4a061a4a0b161b0b490b960a1b8a8b2b251b05121505310))).map Grid.toRows)
private def box23072_14_gram14_run0 : Option (Grid 12) := box23072_14_gram14_run0Rows.map Grid.ofRows
private theorem box23072_14_gram14_run0_eq : (box23072_14_gram12_right.bind (run row23072Orientation.signs 19 0x853181baa1b4b4a1b490a16440b1b4a061a4a0b161b0b490b960a1b8a8b2b251b05121505310)) = box23072_14_gram14_run0 := by decide +kernel

private theorem box23072_14_gram14_run : box23072_14_gram12_right.bind (run row23072Orientation.signs 19 0x853181baa1b4b4a1b490a16440b1b4a061a4a0b161b0b490b960a1b8a8b2b251b05121505310) = box23072_14_gram14_run0 :=
  box23072_14_gram14_run0_eq

def box23072_14_gram14 : Tree 12 := .close 19 0x853181baa1b4b4a1b490a16440b1b4a061a4a0b161b0b490b960a1b8a8b2b251b05121505310
private theorem box23072_14_gram14_checked : box23072_14_gram14.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram14_run (by decide +kernel)

def box23072_14_gram12 : Tree 12 := .split 3 0xa19491b0b051 0 5 (198587637295604) box23072_14_gram13 box23072_14_gram14
private theorem box23072_14_gram12_checked : box23072_14_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram12_run box23072_14_gram12_left_eq box23072_14_gram12_right_eq box23072_14_gram13_checked box23072_14_gram14_checked

def box23072_14_gram10 : Tree 12 := .split 6 0xb960b9402153b05121505310 1 11 (61216553046242) box23072_14_gram11 box23072_14_gram12
private theorem box23072_14_gram10_checked : box23072_14_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram10_run box23072_14_gram10_left_eq box23072_14_gram10_right_eq box23072_14_gram11_checked box23072_14_gram12_checked

def box23072_14_gram6 : Tree 12 := .split 1 0x61b5 0 5 (187845852848703) box23072_14_gram7 box23072_14_gram10
private theorem box23072_14_gram6_checked : box23072_14_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram6_run box23072_14_gram6_left_eq box23072_14_gram6_right_eq box23072_14_gram7_checked box23072_14_gram10_checked

def box23072_14_gram4 : Tree 12 := .split 1 0x2153 1 11 (50403822783731) box23072_14_gram5 box23072_14_gram6
private theorem box23072_14_gram4_checked : box23072_14_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram4_run box23072_14_gram4_left_eq box23072_14_gram4_right_eq box23072_14_gram5_checked box23072_14_gram6_checked

def box23072_14_gram2 : Tree 12 := .split 0 0x0 0 5 (166362283954900) box23072_14_gram3 box23072_14_gram4
theorem box23072_14_gram2_checked : box23072_14_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram2_run box23072_14_gram2_left_eq box23072_14_gram2_right_eq box23072_14_gram3_checked box23072_14_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
