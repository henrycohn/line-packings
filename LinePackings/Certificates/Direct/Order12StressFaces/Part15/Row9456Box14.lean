module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box9456_14_start : Option (Grid 12) := box9456_14_startRows.map Grid.ofRows
private theorem box9456_14_start_eq : (some (angleStart row9456Pattern row9456Cuts (209329421742506, 209698857649439))) = box9456_14_start := by decide +kernel

private def box9456_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_start.bind (run row9456Orientation.signs 5 0x96746574908390425042))).map Grid.toRows)
private def box9456_14_gram0_run0 : Option (Grid 12) := box9456_14_gram0_run0Rows.map Grid.ofRows
private theorem box9456_14_gram0_run0_eq : (box9456_14_start.bind (run row9456Orientation.signs 5 0x96746574908390425042)) = box9456_14_gram0_run0 := by decide +kernel

private theorem box9456_14_gram0_run : box9456_14_start.bind (run row9456Orientation.signs 5 0x96746574908390425042) = box9456_14_gram0_run0 :=
  box9456_14_gram0_run0_eq

private def box9456_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram0_run0 0 0 5 6 (111970914325878) false).map Grid.toRows)
private def box9456_14_gram0_left : Option (Grid 12) := box9456_14_gram0_leftRows.map Grid.ofRows
private theorem box9456_14_gram0_left_eq : splitChild? row9456Orientation.signs box9456_14_gram0_run0 0 0 5 6 (111970914325878) false = box9456_14_gram0_left := by decide +kernel

private def box9456_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram0_run0 0 0 5 6 (111970914325878) true).map Grid.toRows)
private def box9456_14_gram0_right : Option (Grid 12) := box9456_14_gram0_rightRows.map Grid.ofRows
private theorem box9456_14_gram0_right_eq : splitChild? row9456Orientation.signs box9456_14_gram0_run0 0 0 5 6 (111970914325878) true = box9456_14_gram0_right := by decide +kernel

private def box9456_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram0_left.bind (run row9456Orientation.signs 8 0x76b94031438043104031438040314380))).map Grid.toRows)
private def box9456_14_gram1_run0 : Option (Grid 12) := box9456_14_gram1_run0Rows.map Grid.ofRows
private theorem box9456_14_gram1_run0_eq : (box9456_14_gram0_left.bind (run row9456Orientation.signs 8 0x76b94031438043104031438040314380)) = box9456_14_gram1_run0 := by decide +kernel

private theorem box9456_14_gram1_run : box9456_14_gram0_left.bind (run row9456Orientation.signs 8 0x76b94031438043104031438040314380) = box9456_14_gram1_run0 :=
  box9456_14_gram1_run0_eq

private def box9456_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram1_run0 0 0 6 9 (-121322047620607) false).map Grid.toRows)
private def box9456_14_gram1_left : Option (Grid 12) := box9456_14_gram1_leftRows.map Grid.ofRows
private theorem box9456_14_gram1_left_eq : splitChild? row9456Orientation.signs box9456_14_gram1_run0 0 0 6 9 (-121322047620607) false = box9456_14_gram1_left := by decide +kernel

private def box9456_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram1_run0 0 0 6 9 (-121322047620607) true).map Grid.toRows)
private def box9456_14_gram1_right : Option (Grid 12) := box9456_14_gram1_rightRows.map Grid.ofRows
private theorem box9456_14_gram1_right_eq : splitChild? row9456Orientation.signs box9456_14_gram1_run0 0 0 6 9 (-121322047620607) true = box9456_14_gram1_right := by decide +kernel

private def box9456_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7))).map Grid.toRows)
private def box9456_14_gram2_run0 : Option (Grid 12) := box9456_14_gram2_run0Rows.map Grid.ofRows
private theorem box9456_14_gram2_run0_eq : (box9456_14_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7)) = box9456_14_gram2_run0 := by decide +kernel

private theorem box9456_14_gram2_run : box9456_14_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7) = box9456_14_gram2_run0 :=
  box9456_14_gram2_run0_eq

def box9456_14_gram2 : Tree 12 := .close 5 0x97b676b996b776b996b7
private theorem box9456_14_gram2_checked : box9456_14_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box9456_14_gram2_run (by decide +kernel)

private def box9456_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram1_right.bind (run row9456Orientation.signs 10 0x8143431040314380214040314310403143804310))).map Grid.toRows)
private def box9456_14_gram3_run0 : Option (Grid 12) := box9456_14_gram3_run0Rows.map Grid.ofRows
private theorem box9456_14_gram3_run0_eq : (box9456_14_gram1_right.bind (run row9456Orientation.signs 10 0x8143431040314380214040314310403143804310)) = box9456_14_gram3_run0 := by decide +kernel

private theorem box9456_14_gram3_run : box9456_14_gram1_right.bind (run row9456Orientation.signs 10 0x8143431040314380214040314310403143804310) = box9456_14_gram3_run0 :=
  box9456_14_gram3_run0_eq

private def box9456_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram3_run0 0 0 5 6 (70923643139740) false).map Grid.toRows)
private def box9456_14_gram3_left : Option (Grid 12) := box9456_14_gram3_leftRows.map Grid.ofRows
private theorem box9456_14_gram3_left_eq : splitChild? row9456Orientation.signs box9456_14_gram3_run0 0 0 5 6 (70923643139740) false = box9456_14_gram3_left := by decide +kernel

private def box9456_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram3_run0 0 0 5 6 (70923643139740) true).map Grid.toRows)
private def box9456_14_gram3_right : Option (Grid 12) := box9456_14_gram3_rightRows.map Grid.ofRows
private theorem box9456_14_gram3_right_eq : splitChild? row9456Orientation.signs box9456_14_gram3_run0 0 0 5 6 (70923643139740) true = box9456_14_gram3_right := by decide +kernel

private def box9456_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram3_left.bind (run row9456Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box9456_14_gram4_run0 : Option (Grid 12) := box9456_14_gram4_run0Rows.map Grid.ofRows
private theorem box9456_14_gram4_run0_eq : (box9456_14_gram3_left.bind (run row9456Orientation.signs 2 0xa652a265)) = box9456_14_gram4_run0 := by decide +kernel

private theorem box9456_14_gram4_run : box9456_14_gram3_left.bind (run row9456Orientation.signs 2 0xa652a265) = box9456_14_gram4_run0 :=
  box9456_14_gram4_run0_eq

def box9456_14_gram4 : Tree 12 := .close 2 0xa652a265
private theorem box9456_14_gram4_checked : box9456_14_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box9456_14_gram4_run (by decide +kernel)

private def box9456_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram3_right.bind (run row9456Orientation.signs 1 0xa265))).map Grid.toRows)
private def box9456_14_gram5_run0 : Option (Grid 12) := box9456_14_gram5_run0Rows.map Grid.ofRows
private theorem box9456_14_gram5_run0_eq : (box9456_14_gram3_right.bind (run row9456Orientation.signs 1 0xa265)) = box9456_14_gram5_run0 := by decide +kernel

private theorem box9456_14_gram5_run : box9456_14_gram3_right.bind (run row9456Orientation.signs 1 0xa265) = box9456_14_gram5_run0 :=
  box9456_14_gram5_run0_eq

private def box9456_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram5_run0 0 0 6 9 (-89702118311492) false).map Grid.toRows)
private def box9456_14_gram5_left : Option (Grid 12) := box9456_14_gram5_leftRows.map Grid.ofRows
private theorem box9456_14_gram5_left_eq : splitChild? row9456Orientation.signs box9456_14_gram5_run0 0 0 6 9 (-89702118311492) false = box9456_14_gram5_left := by decide +kernel

private def box9456_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram5_run0 0 0 6 9 (-89702118311492) true).map Grid.toRows)
private def box9456_14_gram5_right : Option (Grid 12) := box9456_14_gram5_rightRows.map Grid.ofRows
private theorem box9456_14_gram5_right_eq : splitChild? row9456Orientation.signs box9456_14_gram5_run0 0 0 6 9 (-89702118311492) true = box9456_14_gram5_right := by decide +kernel

private def box9456_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram5_left.bind (run row9456Orientation.signs 11 0x938787648671879393878764879386719387879376b9))).map Grid.toRows)
private def box9456_14_gram6_run0 : Option (Grid 12) := box9456_14_gram6_run0Rows.map Grid.ofRows
private theorem box9456_14_gram6_run0_eq : (box9456_14_gram5_left.bind (run row9456Orientation.signs 11 0x938787648671879393878764879386719387879376b9)) = box9456_14_gram6_run0 := by decide +kernel

private theorem box9456_14_gram6_run : box9456_14_gram5_left.bind (run row9456Orientation.signs 11 0x938787648671879393878764879386719387879376b9) = box9456_14_gram6_run0 :=
  box9456_14_gram6_run0_eq

private def box9456_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram6_run0 0 0 5 6 (91447278732809) false).map Grid.toRows)
private def box9456_14_gram6_left : Option (Grid 12) := box9456_14_gram6_leftRows.map Grid.ofRows
private theorem box9456_14_gram6_left_eq : splitChild? row9456Orientation.signs box9456_14_gram6_run0 0 0 5 6 (91447278732809) false = box9456_14_gram6_left := by decide +kernel

private def box9456_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram6_run0 0 0 5 6 (91447278732809) true).map Grid.toRows)
private def box9456_14_gram6_right : Option (Grid 12) := box9456_14_gram6_rightRows.map Grid.ofRows
private theorem box9456_14_gram6_right_eq : splitChild? row9456Orientation.signs box9456_14_gram6_run0 0 0 5 6 (91447278732809) true = box9456_14_gram6_right := by decide +kernel

private def box9456_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram6_left.bind (run row9456Orientation.signs 1 0x8793))).map Grid.toRows)
private def box9456_14_gram7_run0 : Option (Grid 12) := box9456_14_gram7_run0Rows.map Grid.ofRows
private theorem box9456_14_gram7_run0_eq : (box9456_14_gram6_left.bind (run row9456Orientation.signs 1 0x8793)) = box9456_14_gram7_run0 := by decide +kernel

private theorem box9456_14_gram7_run : box9456_14_gram6_left.bind (run row9456Orientation.signs 1 0x8793) = box9456_14_gram7_run0 :=
  box9456_14_gram7_run0_eq

private def box9456_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram7_run0 0 0 6 9 (-105512082966050) false).map Grid.toRows)
private def box9456_14_gram7_left : Option (Grid 12) := box9456_14_gram7_leftRows.map Grid.ofRows
private theorem box9456_14_gram7_left_eq : splitChild? row9456Orientation.signs box9456_14_gram7_run0 0 0 6 9 (-105512082966050) false = box9456_14_gram7_left := by decide +kernel

private def box9456_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram7_run0 0 0 6 9 (-105512082966050) true).map Grid.toRows)
private def box9456_14_gram7_right : Option (Grid 12) := box9456_14_gram7_rightRows.map Grid.ofRows
private theorem box9456_14_gram7_right_eq : splitChild? row9456Orientation.signs box9456_14_gram7_run0 0 0 6 9 (-105512082966050) true = box9456_14_gram7_right := by decide +kernel

private def box9456_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram7_left.bind (run row9456Orientation.signs 23 0x967376b963b9639896b763b78697b3979387876487939873867176b996b793878764867176b974b9b49681969176))).map Grid.toRows)
private def box9456_14_gram8_run0 : Option (Grid 12) := box9456_14_gram8_run0Rows.map Grid.ofRows
private theorem box9456_14_gram8_run0_eq : (box9456_14_gram7_left.bind (run row9456Orientation.signs 23 0x967376b963b9639896b763b78697b3979387876487939873867176b996b793878764867176b974b9b49681969176)) = box9456_14_gram8_run0 := by decide +kernel

private theorem box9456_14_gram8_run : box9456_14_gram7_left.bind (run row9456Orientation.signs 23 0x967376b963b9639896b763b78697b3979387876487939873867176b996b793878764867176b974b9b49681969176) = box9456_14_gram8_run0 :=
  box9456_14_gram8_run0_eq

def box9456_14_gram8 : Tree 12 := .close 23 0x967376b963b9639896b763b78697b3979387876487939873867176b996b793878764867176b974b9b49681969176
private theorem box9456_14_gram8_checked : box9456_14_gram8.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box9456_14_gram8_run (by decide +kernel)

private def box9456_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram7_right.bind (run row9456Orientation.signs 32 0x4280824082a642768674879372838673726340314310321063b943b9639893b7b39782a6937621848293987386734031321063b943b9b398639893b7b39782a693762184876498738673926363b9b3986398b397938782a68176869487648793987363206098b8979387869487648793987393878694b86487649873867181748764867176b974b9b4968196917686949164))).map Grid.toRows)
private def box9456_14_gram9_run0 : Option (Grid 12) := box9456_14_gram9_run0Rows.map Grid.ofRows
private theorem box9456_14_gram9_run0_eq : (box9456_14_gram7_right.bind (run row9456Orientation.signs 32 0x4280824082a642768674879372838673726340314310321063b943b9639893b7b39782a6937621848293987386734031321063b943b9b398639893b7b39782a693762184876498738673926363b9b3986398b397938782a68176869487648793987363206098b8979387869487648793987393878694b86487649873867181748764867176b974b9b4968196917686949164)) = box9456_14_gram9_run0 := by decide +kernel

private def box9456_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram9_run0.bind (run row9456Orientation.signs 32 0x4280824082a642768674879372838673726340314310321063b943b9639893b7b39782a6937621848293987386734031321063b943b9b398639893b7b39782a693762184876498738673926363b9b3986398))).map Grid.toRows)
private def box9456_14_gram9_run32 : Option (Grid 12) := box9456_14_gram9_run32Rows.map Grid.ofRows
private theorem box9456_14_gram9_run32_eq : (box9456_14_gram9_run0.bind (run row9456Orientation.signs 32 0x4280824082a642768674879372838673726340314310321063b943b9639893b7b39782a6937621848293987386734031321063b943b9b398639893b7b39782a693762184876498738673926363b9b3986398)) = box9456_14_gram9_run32 := by decide +kernel

private def box9456_14_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram9_run32.bind (run row9456Orientation.signs 9 0x4280824082a6427686748793728386737263))).map Grid.toRows)
private def box9456_14_gram9_run64 : Option (Grid 12) := box9456_14_gram9_run64Rows.map Grid.ofRows
private theorem box9456_14_gram9_run64_eq : (box9456_14_gram9_run32.bind (run row9456Orientation.signs 9 0x4280824082a6427686748793728386737263)) = box9456_14_gram9_run64 := by decide +kernel

private theorem box9456_14_gram9_run : box9456_14_gram7_right.bind (run row9456Orientation.signs 73 0x4280824082a642768674879372838673726340314310321063b943b9639893b7b39782a6937621848293987386734031321063b943b9b398639893b7b39782a693762184876498738673926363b9b3986398b397938782a68176869487648793987363206098b8979387869487648793987393878694b86487649873867181748764867176b974b9b4968196917686949164) = box9456_14_gram9_run64 :=
  run_from_eq row9456Orientation.signs 32 41 0x4280824082a642768674879372838673726340314310321063b943b9639893b7b39782a6937621848293987386734031321063b943b9b398639893b7b39782a693762184876498738673926363b9b3986398b397938782a68176869487648793987363206098b8979387869487648793987393878694b86487649873867181748764867176b974b9b4968196917686949164 box9456_14_gram9_run0_eq (run_from_eq row9456Orientation.signs 32 9 0x4280824082a642768674879372838673726340314310321063b943b9639893b7b39782a6937621848293987386734031321063b943b9b398639893b7b39782a693762184876498738673926363b9b3986398 box9456_14_gram9_run32_eq (box9456_14_gram9_run64_eq))

def box9456_14_gram9 : Tree 12 := .close 73 0x4280824082a642768674879372838673726340314310321063b943b9639893b7b39782a6937621848293987386734031321063b943b9b398639893b7b39782a693762184876498738673926363b9b3986398b397938782a68176869487648793987363206098b8979387869487648793987393878694b86487649873867181748764867176b974b9b4968196917686949164
private theorem box9456_14_gram9_checked : box9456_14_gram9.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box9456_14_gram9_run (by decide +kernel)

def box9456_14_gram7 : Tree 12 := .split 1 0x8793 6 9 (-105512082966050) box9456_14_gram8 box9456_14_gram9
private theorem box9456_14_gram7_checked : box9456_14_gram7.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box9456_14_gram7_run box9456_14_gram7_left_eq box9456_14_gram7_right_eq box9456_14_gram8_checked box9456_14_gram9_checked

private def box9456_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram6_right.bind (run row9456Orientation.signs 4 0x72307083a2658793))).map Grid.toRows)
private def box9456_14_gram10_run0 : Option (Grid 12) := box9456_14_gram10_run0Rows.map Grid.ofRows
private theorem box9456_14_gram10_run0_eq : (box9456_14_gram6_right.bind (run row9456Orientation.signs 4 0x72307083a2658793)) = box9456_14_gram10_run0 := by decide +kernel

private theorem box9456_14_gram10_run : box9456_14_gram6_right.bind (run row9456Orientation.signs 4 0x72307083a2658793) = box9456_14_gram10_run0 :=
  box9456_14_gram10_run0_eq

private def box9456_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram10_run0 0 0 6 9 (-105512082966050) false).map Grid.toRows)
private def box9456_14_gram10_left : Option (Grid 12) := box9456_14_gram10_leftRows.map Grid.ofRows
private theorem box9456_14_gram10_left_eq : splitChild? row9456Orientation.signs box9456_14_gram10_run0 0 0 6 9 (-105512082966050) false = box9456_14_gram10_left := by decide +kernel

private def box9456_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram10_run0 0 0 6 9 (-105512082966050) true).map Grid.toRows)
private def box9456_14_gram10_right : Option (Grid 12) := box9456_14_gram10_rightRows.map Grid.ofRows
private theorem box9456_14_gram10_right_eq : splitChild? row9456Orientation.signs box9456_14_gram10_run0 0 0 6 9 (-105512082966050) true = box9456_14_gram10_right := by decide +kernel

private def box9456_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram10_left.bind (run row9456Orientation.signs 23 0x312032a9a3989387218481748764879398738671938782a687648671829076b974b982a9b49681969176a9659265))).map Grid.toRows)
private def box9456_14_gram11_run0 : Option (Grid 12) := box9456_14_gram11_run0Rows.map Grid.ofRows
private theorem box9456_14_gram11_run0_eq : (box9456_14_gram10_left.bind (run row9456Orientation.signs 23 0x312032a9a3989387218481748764879398738671938782a687648671829076b974b982a9b49681969176a9659265)) = box9456_14_gram11_run0 := by decide +kernel

private theorem box9456_14_gram11_run : box9456_14_gram10_left.bind (run row9456Orientation.signs 23 0x312032a9a3989387218481748764879398738671938782a687648671829076b974b982a9b49681969176a9659265) = box9456_14_gram11_run0 :=
  box9456_14_gram11_run0_eq

def box9456_14_gram11 : Tree 12 := .close 23 0x312032a9a3989387218481748764879398738671938782a687648671829076b974b982a9b49681969176a9659265
private theorem box9456_14_gram11_checked : box9456_14_gram11.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box9456_14_gram11_run (by decide +kernel)

private def box9456_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram10_right.bind (run row9456Orientation.signs 32 0x408280424031824043b993b7b39782a6937642767283867372634382823140312130321063b943b9b398639893b7b397938782a68176869421848764879398738231213063203210b3986098b897938782a6869421848764879398738271938782a681968694b864876487939873867193877296819691748764867176b974b9b4968196917686949164))).map Grid.toRows)
private def box9456_14_gram12_run0 : Option (Grid 12) := box9456_14_gram12_run0Rows.map Grid.ofRows
private theorem box9456_14_gram12_run0_eq : (box9456_14_gram10_right.bind (run row9456Orientation.signs 32 0x408280424031824043b993b7b39782a6937642767283867372634382823140312130321063b943b9b398639893b7b397938782a68176869421848764879398738231213063203210b3986098b897938782a6869421848764879398738271938782a681968694b864876487939873867193877296819691748764867176b974b9b4968196917686949164)) = box9456_14_gram12_run0 := by decide +kernel

private def box9456_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram12_run0.bind (run row9456Orientation.signs 32 0x408280424031824043b993b7b39782a6937642767283867372634382823140312130321063b943b9b398639893b7b397938782a68176869421848764879398738231213063203210b398))).map Grid.toRows)
private def box9456_14_gram12_run32 : Option (Grid 12) := box9456_14_gram12_run32Rows.map Grid.ofRows
private theorem box9456_14_gram12_run32_eq : (box9456_14_gram12_run0.bind (run row9456Orientation.signs 32 0x408280424031824043b993b7b39782a6937642767283867372634382823140312130321063b943b9b398639893b7b397938782a68176869421848764879398738231213063203210b398)) = box9456_14_gram12_run32 := by decide +kernel

private def box9456_14_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram12_run32.bind (run row9456Orientation.signs 5 0x408280424031824043b9))).map Grid.toRows)
private def box9456_14_gram12_run64 : Option (Grid 12) := box9456_14_gram12_run64Rows.map Grid.ofRows
private theorem box9456_14_gram12_run64_eq : (box9456_14_gram12_run32.bind (run row9456Orientation.signs 5 0x408280424031824043b9)) = box9456_14_gram12_run64 := by decide +kernel

private theorem box9456_14_gram12_run : box9456_14_gram10_right.bind (run row9456Orientation.signs 69 0x408280424031824043b993b7b39782a6937642767283867372634382823140312130321063b943b9b398639893b7b397938782a68176869421848764879398738231213063203210b3986098b897938782a6869421848764879398738271938782a681968694b864876487939873867193877296819691748764867176b974b9b4968196917686949164) = box9456_14_gram12_run64 :=
  run_from_eq row9456Orientation.signs 32 37 0x408280424031824043b993b7b39782a6937642767283867372634382823140312130321063b943b9b398639893b7b397938782a68176869421848764879398738231213063203210b3986098b897938782a6869421848764879398738271938782a681968694b864876487939873867193877296819691748764867176b974b9b4968196917686949164 box9456_14_gram12_run0_eq (run_from_eq row9456Orientation.signs 32 5 0x408280424031824043b993b7b39782a6937642767283867372634382823140312130321063b943b9b398639893b7b397938782a68176869421848764879398738231213063203210b398 box9456_14_gram12_run32_eq (box9456_14_gram12_run64_eq))

def box9456_14_gram12 : Tree 12 := .close 69 0x408280424031824043b993b7b39782a6937642767283867372634382823140312130321063b943b9b398639893b7b397938782a68176869421848764879398738231213063203210b3986098b897938782a6869421848764879398738271938782a681968694b864876487939873867193877296819691748764867176b974b9b4968196917686949164
private theorem box9456_14_gram12_checked : box9456_14_gram12.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box9456_14_gram12_run (by decide +kernel)

def box9456_14_gram10 : Tree 12 := .split 4 0x72307083a2658793 6 9 (-105512082966050) box9456_14_gram11 box9456_14_gram12
private theorem box9456_14_gram10_checked : box9456_14_gram10.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box9456_14_gram10_run box9456_14_gram10_left_eq box9456_14_gram10_right_eq box9456_14_gram11_checked box9456_14_gram12_checked

def box9456_14_gram6 : Tree 12 := .split 11 0x938787648671879393878764879386719387879376b9 5 6 (91447278732809) box9456_14_gram7 box9456_14_gram10
private theorem box9456_14_gram6_checked : box9456_14_gram6.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box9456_14_gram6_run box9456_14_gram6_left_eq box9456_14_gram6_right_eq box9456_14_gram7_checked box9456_14_gram10_checked

private def box9456_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram5_right.bind (run row9456Orientation.signs 31 0x6320609886942184987382313210759821848764879376b974b9938782a6b49681968694967491748793987374b99387b4969674876474b9b49686947694))).map Grid.toRows)
private def box9456_14_gram13_run0 : Option (Grid 12) := box9456_14_gram13_run0Rows.map Grid.ofRows
private theorem box9456_14_gram13_run0_eq : (box9456_14_gram5_right.bind (run row9456Orientation.signs 31 0x6320609886942184987382313210759821848764879376b974b9938782a6b49681968694967491748793987374b99387b4969674876474b9b49686947694)) = box9456_14_gram13_run0 := by decide +kernel

private theorem box9456_14_gram13_run : box9456_14_gram5_right.bind (run row9456Orientation.signs 31 0x6320609886942184987382313210759821848764879376b974b9938782a6b49681968694967491748793987374b99387b4969674876474b9b49686947694) = box9456_14_gram13_run0 :=
  box9456_14_gram13_run0_eq

private def box9456_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram13_run0 0 0 5 6 (91447278732809) false).map Grid.toRows)
private def box9456_14_gram13_left : Option (Grid 12) := box9456_14_gram13_leftRows.map Grid.ofRows
private theorem box9456_14_gram13_left_eq : splitChild? row9456Orientation.signs box9456_14_gram13_run0 0 0 5 6 (91447278732809) false = box9456_14_gram13_left := by decide +kernel

private def box9456_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram13_run0 0 0 5 6 (91447278732809) true).map Grid.toRows)
private def box9456_14_gram13_right : Option (Grid 12) := box9456_14_gram13_rightRows.map Grid.ofRows
private theorem box9456_14_gram13_right_eq : splitChild? row9456Orientation.signs box9456_14_gram13_run0 0 0 5 6 (91447278732809) true = box9456_14_gram13_right := by decide +kernel

private def box9456_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram13_left.bind (run row9456Orientation.signs 3 0xa26521303210))).map Grid.toRows)
private def box9456_14_gram14_run0 : Option (Grid 12) := box9456_14_gram14_run0Rows.map Grid.ofRows
private theorem box9456_14_gram14_run0_eq : (box9456_14_gram13_left.bind (run row9456Orientation.signs 3 0xa26521303210)) = box9456_14_gram14_run0 := by decide +kernel

private theorem box9456_14_gram14_run : box9456_14_gram13_left.bind (run row9456Orientation.signs 3 0xa26521303210) = box9456_14_gram14_run0 :=
  box9456_14_gram14_run0_eq

private def box9456_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram14_run0 0 0 6 9 (-76868389647373) false).map Grid.toRows)
private def box9456_14_gram14_left : Option (Grid 12) := box9456_14_gram14_leftRows.map Grid.ofRows
private theorem box9456_14_gram14_left_eq : splitChild? row9456Orientation.signs box9456_14_gram14_run0 0 0 6 9 (-76868389647373) false = box9456_14_gram14_left := by decide +kernel

private def box9456_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram14_run0 0 0 6 9 (-76868389647373) true).map Grid.toRows)
private def box9456_14_gram14_right : Option (Grid 12) := box9456_14_gram14_rightRows.map Grid.ofRows
private theorem box9456_14_gram14_right_eq : splitChild? row9456Orientation.signs box9456_14_gram14_run0 0 0 6 9 (-76868389647373) true = box9456_14_gram14_right := by decide +kernel

private def box9456_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram14_left.bind (run row9456Orientation.signs 32 0x754374825482538243828572537243728732726182312130321082a6549654765376427621767285867571835342823185ba759863b75497b397938772b642b6759672968196b2a591746174b864876476b974b9b596b496b296))).map Grid.toRows)
private def box9456_14_gram15_run0 : Option (Grid 12) := box9456_14_gram15_run0Rows.map Grid.ofRows
private theorem box9456_14_gram15_run0_eq : (box9456_14_gram14_left.bind (run row9456Orientation.signs 32 0x754374825482538243828572537243728732726182312130321082a6549654765376427621767285867571835342823185ba759863b75497b397938772b642b6759672968196b2a591746174b864876476b974b9b596b496b296)) = box9456_14_gram15_run0 := by decide +kernel

private def box9456_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram15_run0.bind (run row9456Orientation.signs 13 0x7543748254825382438285725372437287327261823121303210))).map Grid.toRows)
private def box9456_14_gram15_run32 : Option (Grid 12) := box9456_14_gram15_run32Rows.map Grid.ofRows
private theorem box9456_14_gram15_run32_eq : (box9456_14_gram15_run0.bind (run row9456Orientation.signs 13 0x7543748254825382438285725372437287327261823121303210)) = box9456_14_gram15_run32 := by decide +kernel

private theorem box9456_14_gram15_run : box9456_14_gram14_left.bind (run row9456Orientation.signs 45 0x754374825482538243828572537243728732726182312130321082a6549654765376427621767285867571835342823185ba759863b75497b397938772b642b6759672968196b2a591746174b864876476b974b9b596b496b296) = box9456_14_gram15_run32 :=
  run_from_eq row9456Orientation.signs 32 13 0x754374825482538243828572537243728732726182312130321082a6549654765376427621767285867571835342823185ba759863b75497b397938772b642b6759672968196b2a591746174b864876476b974b9b596b496b296 box9456_14_gram15_run0_eq (box9456_14_gram15_run32_eq)

def box9456_14_gram15 : Tree 12 := .close 45 0x754374825482538243828572537243728732726182312130321082a6549654765376427621767285867571835342823185ba759863b75497b397938772b642b6759672968196b2a591746174b864876476b974b9b596b496b296
private theorem box9456_14_gram15_checked : box9456_14_gram15.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box9456_14_gram15_run (by decide +kernel)

private def box9456_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram14_right.bind (run row9456Orientation.signs 4 0x7598859675968694))).map Grid.toRows)
private def box9456_14_gram16_run0 : Option (Grid 12) := box9456_14_gram16_run0Rows.map Grid.ofRows
private theorem box9456_14_gram16_run0_eq : (box9456_14_gram14_right.bind (run row9456Orientation.signs 4 0x7598859675968694)) = box9456_14_gram16_run0 := by decide +kernel

private theorem box9456_14_gram16_run : box9456_14_gram14_right.bind (run row9456Orientation.signs 4 0x7598859675968694) = box9456_14_gram16_run0 :=
  box9456_14_gram16_run0_eq

def box9456_14_gram16 : Tree 12 := .close 4 0x7598859675968694
private theorem box9456_14_gram16_checked : box9456_14_gram16.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box9456_14_gram16_run (by decide +kernel)

def box9456_14_gram14 : Tree 12 := .split 3 0xa26521303210 6 9 (-76868389647373) box9456_14_gram15 box9456_14_gram16
private theorem box9456_14_gram14_checked : box9456_14_gram14.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box9456_14_gram14_run box9456_14_gram14_left_eq box9456_14_gram14_right_eq box9456_14_gram15_checked box9456_14_gram16_checked

private def box9456_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram13_right.bind (run row9456Orientation.signs 20 0x42808240421021844082823140313210218443828132823121303210218482312130321082a6a265))).map Grid.toRows)
private def box9456_14_gram17_run0 : Option (Grid 12) := box9456_14_gram17_run0Rows.map Grid.ofRows
private theorem box9456_14_gram17_run0_eq : (box9456_14_gram13_right.bind (run row9456Orientation.signs 20 0x42808240421021844082823140313210218443828132823121303210218482312130321082a6a265)) = box9456_14_gram17_run0 := by decide +kernel

private theorem box9456_14_gram17_run : box9456_14_gram13_right.bind (run row9456Orientation.signs 20 0x42808240421021844082823140313210218443828132823121303210218482312130321082a6a265) = box9456_14_gram17_run0 :=
  box9456_14_gram17_run0_eq

def box9456_14_gram17 : Tree 12 := .close 20 0x42808240421021844082823140313210218443828132823121303210218482312130321082a6a265
private theorem box9456_14_gram17_checked : box9456_14_gram17.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box9456_14_gram17_run (by decide +kernel)

def box9456_14_gram13 : Tree 12 := .split 31 0x6320609886942184987382313210759821848764879376b974b9938782a6b49681968694967491748793987374b99387b4969674876474b9b49686947694 5 6 (91447278732809) box9456_14_gram14 box9456_14_gram17
private theorem box9456_14_gram13_checked : box9456_14_gram13.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box9456_14_gram13_run box9456_14_gram13_left_eq box9456_14_gram13_right_eq box9456_14_gram14_checked box9456_14_gram17_checked

def box9456_14_gram5 : Tree 12 := .split 1 0xa265 6 9 (-89702118311492) box9456_14_gram6 box9456_14_gram13
private theorem box9456_14_gram5_checked : box9456_14_gram5.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box9456_14_gram5_run box9456_14_gram5_left_eq box9456_14_gram5_right_eq box9456_14_gram6_checked box9456_14_gram13_checked

def box9456_14_gram3 : Tree 12 := .split 10 0x8143431040314380214040314310403143804310 5 6 (70923643139740) box9456_14_gram4 box9456_14_gram5
private theorem box9456_14_gram3_checked : box9456_14_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box9456_14_gram3_run box9456_14_gram3_left_eq box9456_14_gram3_right_eq box9456_14_gram4_checked box9456_14_gram5_checked

def box9456_14_gram1 : Tree 12 := .split 8 0x76b94031438043104031438040314380 6 9 (-121322047620607) box9456_14_gram2 box9456_14_gram3
private theorem box9456_14_gram1_checked : box9456_14_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box9456_14_gram1_run box9456_14_gram1_left_eq box9456_14_gram1_right_eq box9456_14_gram2_checked box9456_14_gram3_checked

private def box9456_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram0_right.bind (run row9456Orientation.signs 25 0x4031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438060524031))).map Grid.toRows)
private def box9456_14_gram18_run0 : Option (Grid 12) := box9456_14_gram18_run0Rows.map Grid.ofRows
private theorem box9456_14_gram18_run0_eq : (box9456_14_gram0_right.bind (run row9456Orientation.signs 25 0x4031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438060524031)) = box9456_14_gram18_run0 := by decide +kernel

private theorem box9456_14_gram18_run : box9456_14_gram0_right.bind (run row9456Orientation.signs 25 0x4031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438060524031) = box9456_14_gram18_run0 :=
  box9456_14_gram18_run0_eq

private def box9456_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram18_run0 0 0 6 9 (-109435502241608) false).map Grid.toRows)
private def box9456_14_gram18_left : Option (Grid 12) := box9456_14_gram18_leftRows.map Grid.ofRows
private theorem box9456_14_gram18_left_eq : splitChild? row9456Orientation.signs box9456_14_gram18_run0 0 0 6 9 (-109435502241608) false = box9456_14_gram18_left := by decide +kernel

private def box9456_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram18_run0 0 0 6 9 (-109435502241608) true).map Grid.toRows)
private def box9456_14_gram18_right : Option (Grid 12) := box9456_14_gram18_rightRows.map Grid.ofRows
private theorem box9456_14_gram18_right_eq : splitChild? row9456Orientation.signs box9456_14_gram18_run0 0 0 6 9 (-109435502241608) true = box9456_14_gram18_right := by decide +kernel

private def box9456_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram18_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_14_gram19_run0 : Option (Grid 12) := box9456_14_gram19_run0Rows.map Grid.ofRows
private theorem box9456_14_gram19_run0_eq : (box9456_14_gram18_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_14_gram19_run0 := by decide +kernel

private theorem box9456_14_gram19_run : box9456_14_gram18_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_14_gram19_run0 :=
  box9456_14_gram19_run0_eq

def box9456_14_gram19 : Tree 12 := .close 1 0x9065
private theorem box9456_14_gram19_checked : box9456_14_gram19.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box9456_14_gram19_run (by decide +kernel)

private def box9456_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram18_right.bind (run row9456Orientation.signs 30 0x72307083879393878764879376b996749387876487934380214076b974b99387b4969674876487934031431076b974b9b49691644031869043804310))).map Grid.toRows)
private def box9456_14_gram20_run0 : Option (Grid 12) := box9456_14_gram20_run0Rows.map Grid.ofRows
private theorem box9456_14_gram20_run0_eq : (box9456_14_gram18_right.bind (run row9456Orientation.signs 30 0x72307083879393878764879376b996749387876487934380214076b974b99387b4969674876487934031431076b974b9b49691644031869043804310)) = box9456_14_gram20_run0 := by decide +kernel

private theorem box9456_14_gram20_run : box9456_14_gram18_right.bind (run row9456Orientation.signs 30 0x72307083879393878764879376b996749387876487934380214076b974b99387b4969674876487934031431076b974b9b49691644031869043804310) = box9456_14_gram20_run0 :=
  box9456_14_gram20_run0_eq

private def box9456_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram20_run0 0 0 5 6 (144594143520157) false).map Grid.toRows)
private def box9456_14_gram20_left : Option (Grid 12) := box9456_14_gram20_leftRows.map Grid.ofRows
private theorem box9456_14_gram20_left_eq : splitChild? row9456Orientation.signs box9456_14_gram20_run0 0 0 5 6 (144594143520157) false = box9456_14_gram20_left := by decide +kernel

private def box9456_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram20_run0 0 0 5 6 (144594143520157) true).map Grid.toRows)
private def box9456_14_gram20_right : Option (Grid 12) := box9456_14_gram20_rightRows.map Grid.ofRows
private theorem box9456_14_gram20_right_eq : splitChild? row9456Orientation.signs box9456_14_gram20_run0 0 0 5 6 (144594143520157) true = box9456_14_gram20_right := by decide +kernel

private def box9456_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram20_left.bind (run row9456Orientation.signs 1 0xa265))).map Grid.toRows)
private def box9456_14_gram21_run0 : Option (Grid 12) := box9456_14_gram21_run0Rows.map Grid.ofRows
private theorem box9456_14_gram21_run0_eq : (box9456_14_gram20_left.bind (run row9456Orientation.signs 1 0xa265)) = box9456_14_gram21_run0 := by decide +kernel

private theorem box9456_14_gram21_run : box9456_14_gram20_left.bind (run row9456Orientation.signs 1 0xa265) = box9456_14_gram21_run0 :=
  box9456_14_gram21_run0_eq

private def box9456_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram21_run0 0 0 6 9 (-84669566751961) false).map Grid.toRows)
private def box9456_14_gram21_left : Option (Grid 12) := box9456_14_gram21_leftRows.map Grid.ofRows
private theorem box9456_14_gram21_left_eq : splitChild? row9456Orientation.signs box9456_14_gram21_run0 0 0 6 9 (-84669566751961) false = box9456_14_gram21_left := by decide +kernel

private def box9456_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_14_gram21_run0 0 0 6 9 (-84669566751961) true).map Grid.toRows)
private def box9456_14_gram21_right : Option (Grid 12) := box9456_14_gram21_rightRows.map Grid.ofRows
private theorem box9456_14_gram21_right_eq : splitChild? row9456Orientation.signs box9456_14_gram21_run0 0 0 6 9 (-84669566751961) true = box9456_14_gram21_right := by decide +kernel

private def box9456_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram21_left.bind (run row9456Orientation.signs 30 0x40828042823140312130321082a6218481434382823186902130321082a68196218498738172869082907296917687649082829076b982a692658690))).map Grid.toRows)
private def box9456_14_gram22_run0 : Option (Grid 12) := box9456_14_gram22_run0Rows.map Grid.ofRows
private theorem box9456_14_gram22_run0_eq : (box9456_14_gram21_left.bind (run row9456Orientation.signs 30 0x40828042823140312130321082a6218481434382823186902130321082a68196218498738172869082907296917687649082829076b982a692658690)) = box9456_14_gram22_run0 := by decide +kernel

private theorem box9456_14_gram22_run : box9456_14_gram21_left.bind (run row9456Orientation.signs 30 0x40828042823140312130321082a6218481434382823186902130321082a68196218498738172869082907296917687649082829076b982a692658690) = box9456_14_gram22_run0 :=
  box9456_14_gram22_run0_eq

def box9456_14_gram22 : Tree 12 := .close 30 0x40828042823140312130321082a6218481434382823186902130321082a68196218498738172869082907296917687649082829076b982a692658690
private theorem box9456_14_gram22_checked : box9456_14_gram22.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box9456_14_gram22_run (by decide +kernel)

private def box9456_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram21_right.bind (run row9456Orientation.signs 32 0x208440834382408282312130321042b682a6b2968196b2a46194218496749174827186908290a480928074b972b621b682a6b496819690859265b2a486947294b194619496749174a064879371839873a480928085ba74b99387b496a4968196967491746174b8648764a0625062904174b9609885a682a6b496769491648690))).map Grid.toRows)
private def box9456_14_gram23_run0 : Option (Grid 12) := box9456_14_gram23_run0Rows.map Grid.ofRows
private theorem box9456_14_gram23_run0_eq : (box9456_14_gram21_right.bind (run row9456Orientation.signs 32 0x208440834382408282312130321042b682a6b2968196b2a46194218496749174827186908290a480928074b972b621b682a6b496819690859265b2a486947294b194619496749174a064879371839873a480928085ba74b99387b496a4968196967491746174b8648764a0625062904174b9609885a682a6b496769491648690)) = box9456_14_gram23_run0 := by decide +kernel

private def box9456_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram23_run0.bind (run row9456Orientation.signs 32 0x208440834382408282312130321042b682a6b2968196b2a46194218496749174827186908290a480928074b972b621b682a6b496819690859265b2a486947294))).map Grid.toRows)
private def box9456_14_gram23_run32 : Option (Grid 12) := box9456_14_gram23_run32Rows.map Grid.ofRows
private theorem box9456_14_gram23_run32_eq : (box9456_14_gram23_run0.bind (run row9456Orientation.signs 32 0x208440834382408282312130321042b682a6b2968196b2a46194218496749174827186908290a480928074b972b621b682a6b496819690859265b2a486947294)) = box9456_14_gram23_run32 := by decide +kernel

private theorem box9456_14_gram23_run : box9456_14_gram21_right.bind (run row9456Orientation.signs 64 0x208440834382408282312130321042b682a6b2968196b2a46194218496749174827186908290a480928074b972b621b682a6b496819690859265b2a486947294b194619496749174a064879371839873a480928085ba74b99387b496a4968196967491746174b8648764a0625062904174b9609885a682a6b496769491648690) = box9456_14_gram23_run32 :=
  run_from_eq row9456Orientation.signs 32 32 0x208440834382408282312130321042b682a6b2968196b2a46194218496749174827186908290a480928074b972b621b682a6b496819690859265b2a486947294b194619496749174a064879371839873a480928085ba74b99387b496a4968196967491746174b8648764a0625062904174b9609885a682a6b496769491648690 box9456_14_gram23_run0_eq (box9456_14_gram23_run32_eq)

def box9456_14_gram23 : Tree 12 := .close 64 0x208440834382408282312130321042b682a6b2968196b2a46194218496749174827186908290a480928074b972b621b682a6b496819690859265b2a486947294b194619496749174a064879371839873a480928085ba74b99387b496a4968196967491746174b8648764a0625062904174b9609885a682a6b496769491648690
private theorem box9456_14_gram23_checked : box9456_14_gram23.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box9456_14_gram23_run (by decide +kernel)

def box9456_14_gram21 : Tree 12 := .split 1 0xa265 6 9 (-84669566751961) box9456_14_gram22 box9456_14_gram23
private theorem box9456_14_gram21_checked : box9456_14_gram21.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box9456_14_gram21_run box9456_14_gram21_left_eq box9456_14_gram21_right_eq box9456_14_gram22_checked box9456_14_gram23_checked

private def box9456_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_14_gram20_right.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_14_gram24_run0 : Option (Grid 12) := box9456_14_gram24_run0Rows.map Grid.ofRows
private theorem box9456_14_gram24_run0_eq : (box9456_14_gram20_right.bind (run row9456Orientation.signs 1 0x9065)) = box9456_14_gram24_run0 := by decide +kernel

private theorem box9456_14_gram24_run : box9456_14_gram20_right.bind (run row9456Orientation.signs 1 0x9065) = box9456_14_gram24_run0 :=
  box9456_14_gram24_run0_eq

def box9456_14_gram24 : Tree 12 := .close 1 0x9065
private theorem box9456_14_gram24_checked : box9456_14_gram24.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box9456_14_gram24_run (by decide +kernel)

def box9456_14_gram20 : Tree 12 := .split 30 0x72307083879393878764879376b996749387876487934380214076b974b99387b4969674876487934031431076b974b9b49691644031869043804310 5 6 (144594143520157) box9456_14_gram21 box9456_14_gram24
private theorem box9456_14_gram20_checked : box9456_14_gram20.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box9456_14_gram20_run box9456_14_gram20_left_eq box9456_14_gram20_right_eq box9456_14_gram21_checked box9456_14_gram24_checked

def box9456_14_gram18 : Tree 12 := .split 25 0x4031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438060524031 6 9 (-109435502241608) box9456_14_gram19 box9456_14_gram20
private theorem box9456_14_gram18_checked : box9456_14_gram18.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_14_gram18_run box9456_14_gram18_left_eq box9456_14_gram18_right_eq box9456_14_gram19_checked box9456_14_gram20_checked

def box9456_14_gram0 : Tree 12 := .split 5 0x96746574908390425042 5 6 (111970914325878) box9456_14_gram1 box9456_14_gram18
private theorem box9456_14_gram0_checked : box9456_14_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_14_start = true :=
  Tree.checkToFrom_split_eq box9456_14_gram0_run box9456_14_gram0_left_eq box9456_14_gram0_right_eq box9456_14_gram1_checked box9456_14_gram18_checked

def box9456_14 : CoherenceTree 12 := .box box9456_14_gram0

theorem box9456_14_checked : box9456_14.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box9456_14_gram0)
    box9456_14_start_eq box9456_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
