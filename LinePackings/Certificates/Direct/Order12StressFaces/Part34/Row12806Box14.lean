module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12806_14_start : Option (Grid 12) := box12806_14_startRows.map Grid.ofRows
private theorem box12806_14_start_eq : (some (angleStart row12806Pattern row12806Cuts (208959985835573, 209329421742506))) = box12806_14_start := by decide +kernel

private def box12806_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_start.bind (run row12806Orientation.signs 12 0x21303210213032102130321021303210213086954295b1a4))).map Grid.toRows)
private def box12806_14_gram0_run0 : Option (Grid 12) := box12806_14_gram0_run0Rows.map Grid.ofRows
private theorem box12806_14_gram0_run0_eq : (box12806_14_start.bind (run row12806Orientation.signs 12 0x21303210213032102130321021303210213086954295b1a4)) = box12806_14_gram0_run0 := by decide +kernel

private theorem box12806_14_gram0_run : box12806_14_start.bind (run row12806Orientation.signs 12 0x21303210213032102130321021303210213086954295b1a4) = box12806_14_gram0_run0 :=
  box12806_14_gram0_run0_eq

private def box12806_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram0_run0 0 0 3 11 (-119053892000608) false).map Grid.toRows)
private def box12806_14_gram0_left : Option (Grid 12) := box12806_14_gram0_leftRows.map Grid.ofRows
private theorem box12806_14_gram0_left_eq : splitChild? row12806Orientation.signs box12806_14_gram0_run0 0 0 3 11 (-119053892000608) false = box12806_14_gram0_left := by decide +kernel

private def box12806_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram0_run0 0 0 3 11 (-119053892000608) true).map Grid.toRows)
private def box12806_14_gram0_right : Option (Grid 12) := box12806_14_gram0_rightRows.map Grid.ofRows
private theorem box12806_14_gram0_right_eq : splitChild? row12806Orientation.signs box12806_14_gram0_run0 0 0 3 11 (-119053892000608) true = box12806_14_gram0_right := by decide +kernel

private theorem box12806_14_gram1_run : box12806_14_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_14_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_14_gram0_left

private def box12806_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram0_left 0 0 3 4 (113890835932555) false).map Grid.toRows)
private def box12806_14_gram1_left : Option (Grid 12) := box12806_14_gram1_leftRows.map Grid.ofRows
private theorem box12806_14_gram1_left_eq : splitChild? row12806Orientation.signs box12806_14_gram0_left 0 0 3 4 (113890835932555) false = box12806_14_gram1_left := by decide +kernel

private def box12806_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram0_left 0 0 3 4 (113890835932555) true).map Grid.toRows)
private def box12806_14_gram1_right : Option (Grid 12) := box12806_14_gram1_rightRows.map Grid.ofRows
private theorem box12806_14_gram1_right_eq : splitChild? row12806Orientation.signs box12806_14_gram0_left 0 0 3 4 (113890835932555) true = box12806_14_gram1_right := by decide +kernel

private theorem box12806_14_gram2_run : box12806_14_gram1_left.bind (run row12806Orientation.signs 0 0x0) = box12806_14_gram1_left :=
  run_from_zero row12806Orientation.signs 0 box12806_14_gram1_left

private def box12806_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram1_left 0 0 3 11 (-164191656871557) false).map Grid.toRows)
private def box12806_14_gram2_left : Option (Grid 12) := box12806_14_gram2_leftRows.map Grid.ofRows
private theorem box12806_14_gram2_left_eq : splitChild? row12806Orientation.signs box12806_14_gram1_left 0 0 3 11 (-164191656871557) false = box12806_14_gram2_left := by decide +kernel

private def box12806_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram1_left 0 0 3 11 (-164191656871557) true).map Grid.toRows)
private def box12806_14_gram2_right : Option (Grid 12) := box12806_14_gram2_rightRows.map Grid.ofRows
private theorem box12806_14_gram2_right_eq : splitChild? row12806Orientation.signs box12806_14_gram1_left 0 0 3 11 (-164191656871557) true = box12806_14_gram2_right := by decide +kernel

private def box12806_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram2_left.bind (run row12806Orientation.signs 3 0x708387b3b783))).map Grid.toRows)
private def box12806_14_gram3_run0 : Option (Grid 12) := box12806_14_gram3_run0Rows.map Grid.ofRows
private theorem box12806_14_gram3_run0_eq : (box12806_14_gram2_left.bind (run row12806Orientation.signs 3 0x708387b3b783)) = box12806_14_gram3_run0 := by decide +kernel

private theorem box12806_14_gram3_run : box12806_14_gram2_left.bind (run row12806Orientation.signs 3 0x708387b3b783) = box12806_14_gram3_run0 :=
  box12806_14_gram3_run0_eq

private def box12806_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram3_run0 0 0 3 4 (71334599095632) false).map Grid.toRows)
private def box12806_14_gram3_left : Option (Grid 12) := box12806_14_gram3_leftRows.map Grid.ofRows
private theorem box12806_14_gram3_left_eq : splitChild? row12806Orientation.signs box12806_14_gram3_run0 0 0 3 4 (71334599095632) false = box12806_14_gram3_left := by decide +kernel

private def box12806_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram3_run0 0 0 3 4 (71334599095632) true).map Grid.toRows)
private def box12806_14_gram3_right : Option (Grid 12) := box12806_14_gram3_rightRows.map Grid.ofRows
private theorem box12806_14_gram3_right_eq : splitChild? row12806Orientation.signs box12806_14_gram3_run0 0 0 3 4 (71334599095632) true = box12806_14_gram3_right := by decide +kernel

private theorem box12806_14_gram4_run : box12806_14_gram3_left.bind (run row12806Orientation.signs 0 0x0) = box12806_14_gram3_left :=
  run_from_zero row12806Orientation.signs 0 box12806_14_gram3_left

private def box12806_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram3_left 0 0 3 11 (-186760539307032) false).map Grid.toRows)
private def box12806_14_gram4_left : Option (Grid 12) := box12806_14_gram4_leftRows.map Grid.ofRows
private theorem box12806_14_gram4_left_eq : splitChild? row12806Orientation.signs box12806_14_gram3_left 0 0 3 11 (-186760539307032) false = box12806_14_gram4_left := by decide +kernel

private def box12806_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram3_left 0 0 3 11 (-186760539307032) true).map Grid.toRows)
private def box12806_14_gram4_right : Option (Grid 12) := box12806_14_gram4_rightRows.map Grid.ofRows
private theorem box12806_14_gram4_right_eq : splitChild? row12806Orientation.signs box12806_14_gram3_left 0 0 3 11 (-186760539307032) true = box12806_14_gram4_right := by decide +kernel

private def box12806_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram4_left.bind (run row12806Orientation.signs 5 0xb07374ba74b584b3b783))).map Grid.toRows)
private def box12806_14_gram5_run0 : Option (Grid 12) := box12806_14_gram5_run0Rows.map Grid.ofRows
private theorem box12806_14_gram5_run0_eq : (box12806_14_gram4_left.bind (run row12806Orientation.signs 5 0xb07374ba74b584b3b783)) = box12806_14_gram5_run0 := by decide +kernel

private theorem box12806_14_gram5_run : box12806_14_gram4_left.bind (run row12806Orientation.signs 5 0xb07374ba74b584b3b783) = box12806_14_gram5_run0 :=
  box12806_14_gram5_run0_eq

private def box12806_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram5_run0 0 0 3 4 (50056480677171) false).map Grid.toRows)
private def box12806_14_gram5_left : Option (Grid 12) := box12806_14_gram5_leftRows.map Grid.ofRows
private theorem box12806_14_gram5_left_eq : splitChild? row12806Orientation.signs box12806_14_gram5_run0 0 0 3 4 (50056480677171) false = box12806_14_gram5_left := by decide +kernel

private def box12806_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram5_run0 0 0 3 4 (50056480677171) true).map Grid.toRows)
private def box12806_14_gram5_right : Option (Grid 12) := box12806_14_gram5_rightRows.map Grid.ofRows
private theorem box12806_14_gram5_right_eq : splitChild? row12806Orientation.signs box12806_14_gram5_run0 0 0 3 4 (50056480677171) true = box12806_14_gram5_right := by decide +kernel

private def box12806_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram5_left.bind (run row12806Orientation.signs 32 0x43b8b39884b7849784a59785b975937597659574975387539543653293859375637597656532324075ba74ba85b7637587b342536532b7a1324075baa1544253b7a13240a1b451b4b1544253659251ba53b4a1b45174b1543240743053baa3b4517440734253704375ba74ba51baa3b7639553b451b470b4b183b743b1438143b0434031))).map Grid.toRows)
private def box12806_14_gram6_run0 : Option (Grid 12) := box12806_14_gram6_run0Rows.map Grid.ofRows
private theorem box12806_14_gram6_run0_eq : (box12806_14_gram5_left.bind (run row12806Orientation.signs 32 0x43b8b39884b7849784a59785b975937597659574975387539543653293859375637597656532324075ba74ba85b7637587b342536532b7a1324075baa1544253b7a13240a1b451b4b1544253659251ba53b4a1b45174b1543240743053baa3b4517440734253704375ba74ba51baa3b7639553b451b470b4b183b743b1438143b0434031)) = box12806_14_gram6_run0 := by decide +kernel

private def box12806_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram6_run0.bind (run row12806Orientation.signs 32 0x43b8b39884b7849784a59785b975937597659574975387539543653293859375637597656532324075ba74ba85b7637587b342536532b7a1324075baa1544253b7a13240))).map Grid.toRows)
private def box12806_14_gram6_run32 : Option (Grid 12) := box12806_14_gram6_run32Rows.map Grid.ofRows
private theorem box12806_14_gram6_run32_eq : (box12806_14_gram6_run0.bind (run row12806Orientation.signs 32 0x43b8b39884b7849784a59785b975937597659574975387539543653293859375637597656532324075ba74ba85b7637587b342536532b7a1324075baa1544253b7a13240)) = box12806_14_gram6_run32 := by decide +kernel

private def box12806_14_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram6_run32.bind (run row12806Orientation.signs 2 0x43b8b398))).map Grid.toRows)
private def box12806_14_gram6_run64 : Option (Grid 12) := box12806_14_gram6_run64Rows.map Grid.ofRows
private theorem box12806_14_gram6_run64_eq : (box12806_14_gram6_run32.bind (run row12806Orientation.signs 2 0x43b8b398)) = box12806_14_gram6_run64 := by decide +kernel

private theorem box12806_14_gram6_run : box12806_14_gram5_left.bind (run row12806Orientation.signs 66 0x43b8b39884b7849784a59785b975937597659574975387539543653293859375637597656532324075ba74ba85b7637587b342536532b7a1324075baa1544253b7a13240a1b451b4b1544253659251ba53b4a1b45174b1543240743053baa3b4517440734253704375ba74ba51baa3b7639553b451b470b4b183b743b1438143b0434031) = box12806_14_gram6_run64 :=
  run_from_eq row12806Orientation.signs 32 34 0x43b8b39884b7849784a59785b975937597659574975387539543653293859375637597656532324075ba74ba85b7637587b342536532b7a1324075baa1544253b7a13240a1b451b4b1544253659251ba53b4a1b45174b1543240743053baa3b4517440734253704375ba74ba51baa3b7639553b451b470b4b183b743b1438143b0434031 box12806_14_gram6_run0_eq (run_from_eq row12806Orientation.signs 32 2 0x43b8b39884b7849784a59785b975937597659574975387539543653293859375637597656532324075ba74ba85b7637587b342536532b7a1324075baa1544253b7a13240 box12806_14_gram6_run32_eq (box12806_14_gram6_run64_eq))

def box12806_14_gram6 : Tree 12 := .close 66 0x43b8b39884b7849784a59785b975937597659574975387539543653293859375637597656532324075ba74ba85b7637587b342536532b7a1324075baa1544253b7a13240a1b451b4b1544253659251ba53b4a1b45174b1543240743053baa3b4517440734253704375ba74ba51baa3b7639553b451b470b4b183b743b1438143b0434031
private theorem box12806_14_gram6_checked : box12806_14_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box12806_14_gram6_run (by decide +kernel)

private def box12806_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031))).map Grid.toRows)
private def box12806_14_gram7_run0 : Option (Grid 12) := box12806_14_gram7_run0Rows.map Grid.ofRows
private theorem box12806_14_gram7_run0_eq : (box12806_14_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031)) = box12806_14_gram7_run0 := by decide +kernel

private theorem box12806_14_gram7_run : box12806_14_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031) = box12806_14_gram7_run0 :=
  box12806_14_gram7_run0_eq

def box12806_14_gram7 : Tree 12 := .close 5 0x7043432070b4b0434031
private theorem box12806_14_gram7_checked : box12806_14_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram7_run (by decide +kernel)

def box12806_14_gram5 : Tree 12 := .split 5 0xb07374ba74b584b3b783 3 4 (50056480677171) box12806_14_gram6 box12806_14_gram7
private theorem box12806_14_gram5_checked : box12806_14_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box12806_14_gram5_run box12806_14_gram5_left_eq box12806_14_gram5_right_eq box12806_14_gram6_checked box12806_14_gram7_checked

private def box12806_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram4_right.bind (run row12806Orientation.signs 6 0x53baa3b453b484b3b783b073))).map Grid.toRows)
private def box12806_14_gram8_run0 : Option (Grid 12) := box12806_14_gram8_run0Rows.map Grid.ofRows
private theorem box12806_14_gram8_run0_eq : (box12806_14_gram4_right.bind (run row12806Orientation.signs 6 0x53baa3b453b484b3b783b073)) = box12806_14_gram8_run0 := by decide +kernel

private theorem box12806_14_gram8_run : box12806_14_gram4_right.bind (run row12806Orientation.signs 6 0x53baa3b453b484b3b783b073) = box12806_14_gram8_run0 :=
  box12806_14_gram8_run0_eq

private def box12806_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram8_run0 0 0 3 4 (50056480677171) false).map Grid.toRows)
private def box12806_14_gram8_left : Option (Grid 12) := box12806_14_gram8_leftRows.map Grid.ofRows
private theorem box12806_14_gram8_left_eq : splitChild? row12806Orientation.signs box12806_14_gram8_run0 0 0 3 4 (50056480677171) false = box12806_14_gram8_left := by decide +kernel

private def box12806_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram8_run0 0 0 3 4 (50056480677171) true).map Grid.toRows)
private def box12806_14_gram8_right : Option (Grid 12) := box12806_14_gram8_rightRows.map Grid.ofRows
private theorem box12806_14_gram8_right_eq : splitChild? row12806Orientation.signs box12806_14_gram8_run0 0 0 3 4 (50056480677171) true = box12806_14_gram8_right := by decide +kernel

private def box12806_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram8_left.bind (run row12806Orientation.signs 32 0x63756532637565326375425365326375653232404253324042b5b2a121a075ba42baa073b7a1b2a121a06395a1547083a07370a851b4a0b4a8b387b3a073a043659270b1b7a151baa3b453b4a354b183b1438143b0434031))).map Grid.toRows)
private def box12806_14_gram9_run0 : Option (Grid 12) := box12806_14_gram9_run0Rows.map Grid.ofRows
private theorem box12806_14_gram9_run0_eq : (box12806_14_gram8_left.bind (run row12806Orientation.signs 32 0x63756532637565326375425365326375653232404253324042b5b2a121a075ba42baa073b7a1b2a121a06395a1547083a07370a851b4a0b4a8b387b3a073a043659270b1b7a151baa3b453b4a354b183b1438143b0434031)) = box12806_14_gram9_run0 := by decide +kernel

private def box12806_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram9_run0.bind (run row12806Orientation.signs 12 0x637565326375653263754253653263756532324042533240))).map Grid.toRows)
private def box12806_14_gram9_run32 : Option (Grid 12) := box12806_14_gram9_run32Rows.map Grid.ofRows
private theorem box12806_14_gram9_run32_eq : (box12806_14_gram9_run0.bind (run row12806Orientation.signs 12 0x637565326375653263754253653263756532324042533240)) = box12806_14_gram9_run32 := by decide +kernel

private theorem box12806_14_gram9_run : box12806_14_gram8_left.bind (run row12806Orientation.signs 44 0x63756532637565326375425365326375653232404253324042b5b2a121a075ba42baa073b7a1b2a121a06395a1547083a07370a851b4a0b4a8b387b3a073a043659270b1b7a151baa3b453b4a354b183b1438143b0434031) = box12806_14_gram9_run32 :=
  run_from_eq row12806Orientation.signs 32 12 0x63756532637565326375425365326375653232404253324042b5b2a121a075ba42baa073b7a1b2a121a06395a1547083a07370a851b4a0b4a8b387b3a073a043659270b1b7a151baa3b453b4a354b183b1438143b0434031 box12806_14_gram9_run0_eq (box12806_14_gram9_run32_eq)

private def box12806_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram9_run32 0 0 3 11 (-175476098089295) false).map Grid.toRows)
private def box12806_14_gram9_left : Option (Grid 12) := box12806_14_gram9_leftRows.map Grid.ofRows
private theorem box12806_14_gram9_left_eq : splitChild? row12806Orientation.signs box12806_14_gram9_run32 0 0 3 11 (-175476098089295) false = box12806_14_gram9_left := by decide +kernel

private def box12806_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram9_run32 0 0 3 11 (-175476098089295) true).map Grid.toRows)
private def box12806_14_gram9_right : Option (Grid 12) := box12806_14_gram9_rightRows.map Grid.ofRows
private theorem box12806_14_gram9_right_eq : splitChild? row12806Orientation.signs box12806_14_gram9_run32 0 0 3 11 (-175476098089295) true = box12806_14_gram9_right := by decide +kernel

private def box12806_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram9_left.bind (run row12806Orientation.signs 32 0x43989375976597539543653275ba93b863759365b974b983b7a175ba937563759765a15474536532b7a1324075ba74ba637553b451b4938484b3b783b183b173))).map Grid.toRows)
private def box12806_14_gram10_run0 : Option (Grid 12) := box12806_14_gram10_run0Rows.map Grid.ofRows
private theorem box12806_14_gram10_run0_eq : (box12806_14_gram9_left.bind (run row12806Orientation.signs 32 0x43989375976597539543653275ba93b863759365b974b983b7a175ba937563759765a15474536532b7a1324075ba74ba637553b451b4938484b3b783b183b173)) = box12806_14_gram10_run0 := by decide +kernel

private theorem box12806_14_gram10_run : box12806_14_gram9_left.bind (run row12806Orientation.signs 32 0x43989375976597539543653275ba93b863759365b974b983b7a175ba937563759765a15474536532b7a1324075ba74ba637553b451b4938484b3b783b183b173) = box12806_14_gram10_run0 :=
  box12806_14_gram10_run0_eq

def box12806_14_gram10 : Tree 12 := .close 32 0x43989375976597539543653275ba93b863759365b974b983b7a175ba937563759765a15474536532b7a1324075ba74ba637553b451b4938484b3b783b183b173
private theorem box12806_14_gram10_checked : box12806_14_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box12806_14_gram10_run (by decide +kernel)

private def box12806_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram9_right.bind (run row12806Orientation.signs 32 0x32a7729697539543924375ba93b84253b943b7a1324093b8b9859365a1544253b94395438543653232406375a3b453b451b4938484b3b783b1834253b14365323240))).map Grid.toRows)
private def box12806_14_gram11_run0 : Option (Grid 12) := box12806_14_gram11_run0Rows.map Grid.ofRows
private theorem box12806_14_gram11_run0_eq : (box12806_14_gram9_right.bind (run row12806Orientation.signs 32 0x32a7729697539543924375ba93b84253b943b7a1324093b8b9859365a1544253b94395438543653232406375a3b453b451b4938484b3b783b1834253b14365323240)) = box12806_14_gram11_run0 := by decide +kernel

private def box12806_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram11_run0.bind (run row12806Orientation.signs 1 0x32a7))).map Grid.toRows)
private def box12806_14_gram11_run32 : Option (Grid 12) := box12806_14_gram11_run32Rows.map Grid.ofRows
private theorem box12806_14_gram11_run32_eq : (box12806_14_gram11_run0.bind (run row12806Orientation.signs 1 0x32a7)) = box12806_14_gram11_run32 := by decide +kernel

private theorem box12806_14_gram11_run : box12806_14_gram9_right.bind (run row12806Orientation.signs 33 0x32a7729697539543924375ba93b84253b943b7a1324093b8b9859365a1544253b94395438543653232406375a3b453b451b4938484b3b783b1834253b14365323240) = box12806_14_gram11_run32 :=
  run_from_eq row12806Orientation.signs 32 1 0x32a7729697539543924375ba93b84253b943b7a1324093b8b9859365a1544253b94395438543653232406375a3b453b451b4938484b3b783b1834253b14365323240 box12806_14_gram11_run0_eq (box12806_14_gram11_run32_eq)

def box12806_14_gram11 : Tree 12 := .close 33 0x32a7729697539543924375ba93b84253b943b7a1324093b8b9859365a1544253b94395438543653232406375a3b453b451b4938484b3b783b1834253b14365323240
private theorem box12806_14_gram11_checked : box12806_14_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram11_run (by decide +kernel)

def box12806_14_gram9 : Tree 12 := .split 44 0x63756532637565326375425365326375653232404253324042b5b2a121a075ba42baa073b7a1b2a121a06395a1547083a07370a851b4a0b4a8b387b3a073a043659270b1b7a151baa3b453b4a354b183b1438143b0434031 3 11 (-175476098089295) box12806_14_gram10 box12806_14_gram11
private theorem box12806_14_gram9_checked : box12806_14_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box12806_14_gram9_run box12806_14_gram9_left_eq box12806_14_gram9_right_eq box12806_14_gram10_checked box12806_14_gram11_checked

private def box12806_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031))).map Grid.toRows)
private def box12806_14_gram12_run0 : Option (Grid 12) := box12806_14_gram12_run0Rows.map Grid.ofRows
private theorem box12806_14_gram12_run0_eq : (box12806_14_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031)) = box12806_14_gram12_run0 := by decide +kernel

private theorem box12806_14_gram12_run : box12806_14_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031) = box12806_14_gram12_run0 :=
  box12806_14_gram12_run0_eq

def box12806_14_gram12 : Tree 12 := .close 4 0x4320403143204031
private theorem box12806_14_gram12_checked : box12806_14_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram12_run (by decide +kernel)

def box12806_14_gram8 : Tree 12 := .split 6 0x53baa3b453b484b3b783b073 3 4 (50056480677171) box12806_14_gram9 box12806_14_gram12
private theorem box12806_14_gram8_checked : box12806_14_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box12806_14_gram8_run box12806_14_gram8_left_eq box12806_14_gram8_right_eq box12806_14_gram9_checked box12806_14_gram12_checked

def box12806_14_gram4 : Tree 12 := .split 0 0x0 3 11 (-186760539307032) box12806_14_gram5 box12806_14_gram8
private theorem box12806_14_gram4_checked : box12806_14_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box12806_14_gram4_run box12806_14_gram4_left_eq box12806_14_gram4_right_eq box12806_14_gram5_checked box12806_14_gram8_checked

private def box12806_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram3_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_14_gram13_run0 : Option (Grid 12) := box12806_14_gram13_run0Rows.map Grid.ofRows
private theorem box12806_14_gram13_run0_eq : (box12806_14_gram3_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_14_gram13_run0 := by decide +kernel

private theorem box12806_14_gram13_run : box12806_14_gram3_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_14_gram13_run0 :=
  box12806_14_gram13_run0_eq

def box12806_14_gram13 : Tree 12 := .close 2 0x43204031
private theorem box12806_14_gram13_checked : box12806_14_gram13.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram13_run (by decide +kernel)

def box12806_14_gram3 : Tree 12 := .split 3 0x708387b3b783 3 4 (71334599095632) box12806_14_gram4 box12806_14_gram13
private theorem box12806_14_gram3_checked : box12806_14_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_14_gram3_run box12806_14_gram3_left_eq box12806_14_gram3_right_eq box12806_14_gram4_checked box12806_14_gram13_checked

private theorem box12806_14_gram14_run : box12806_14_gram2_right.bind (run row12806Orientation.signs 0 0x0) = box12806_14_gram2_right :=
  run_from_zero row12806Orientation.signs 0 box12806_14_gram2_right

private def box12806_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram2_right 0 0 3 4 (71334599095632) false).map Grid.toRows)
private def box12806_14_gram14_left : Option (Grid 12) := box12806_14_gram14_leftRows.map Grid.ofRows
private theorem box12806_14_gram14_left_eq : splitChild? row12806Orientation.signs box12806_14_gram2_right 0 0 3 4 (71334599095632) false = box12806_14_gram14_left := by decide +kernel

private def box12806_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram2_right 0 0 3 4 (71334599095632) true).map Grid.toRows)
private def box12806_14_gram14_right : Option (Grid 12) := box12806_14_gram14_rightRows.map Grid.ofRows
private theorem box12806_14_gram14_right_eq : splitChild? row12806Orientation.signs box12806_14_gram2_right 0 0 3 4 (71334599095632) true = box12806_14_gram14_right := by decide +kernel

private def box12806_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram14_left.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_14_gram15_run0 : Option (Grid 12) := box12806_14_gram15_run0Rows.map Grid.ofRows
private theorem box12806_14_gram15_run0_eq : (box12806_14_gram14_left.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_14_gram15_run0 := by decide +kernel

private theorem box12806_14_gram15_run : box12806_14_gram14_left.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_14_gram15_run0 :=
  box12806_14_gram15_run0_eq

private def box12806_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram15_run0 0 0 3 11 (-141622774436083) false).map Grid.toRows)
private def box12806_14_gram15_left : Option (Grid 12) := box12806_14_gram15_leftRows.map Grid.ofRows
private theorem box12806_14_gram15_left_eq : splitChild? row12806Orientation.signs box12806_14_gram15_run0 0 0 3 11 (-141622774436083) false = box12806_14_gram15_left := by decide +kernel

private def box12806_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram15_run0 0 0 3 11 (-141622774436083) true).map Grid.toRows)
private def box12806_14_gram15_right : Option (Grid 12) := box12806_14_gram15_rightRows.map Grid.ofRows
private theorem box12806_14_gram15_right_eq : splitChild? row12806Orientation.signs box12806_14_gram15_run0 0 0 3 11 (-141622774436083) true = box12806_14_gram15_right := by decide +kernel

private def box12806_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram15_left.bind (run row12806Orientation.signs 24 0xb1838173a15487b3b7a1b183817387b3b7a151b4b183817387b3b7a151bab183817387b3b7a1b7a3b1838143a3b484b3))).map Grid.toRows)
private def box12806_14_gram16_run0 : Option (Grid 12) := box12806_14_gram16_run0Rows.map Grid.ofRows
private theorem box12806_14_gram16_run0_eq : (box12806_14_gram15_left.bind (run row12806Orientation.signs 24 0xb1838173a15487b3b7a1b183817387b3b7a151b4b183817387b3b7a151bab183817387b3b7a1b7a3b1838143a3b484b3)) = box12806_14_gram16_run0 := by decide +kernel

private theorem box12806_14_gram16_run : box12806_14_gram15_left.bind (run row12806Orientation.signs 24 0xb1838173a15487b3b7a1b183817387b3b7a151b4b183817387b3b7a151bab183817387b3b7a1b7a3b1838143a3b484b3) = box12806_14_gram16_run0 :=
  box12806_14_gram16_run0_eq

private def box12806_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram16_run0 0 0 3 4 (50056480677171) false).map Grid.toRows)
private def box12806_14_gram16_left : Option (Grid 12) := box12806_14_gram16_leftRows.map Grid.ofRows
private theorem box12806_14_gram16_left_eq : splitChild? row12806Orientation.signs box12806_14_gram16_run0 0 0 3 4 (50056480677171) false = box12806_14_gram16_left := by decide +kernel

private def box12806_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram16_run0 0 0 3 4 (50056480677171) true).map Grid.toRows)
private def box12806_14_gram16_right : Option (Grid 12) := box12806_14_gram16_rightRows.map Grid.ofRows
private theorem box12806_14_gram16_right_eq : splitChild? row12806Orientation.signs box12806_14_gram16_run0 0 0 3 4 (50056480677171) true = box12806_14_gram16_right := by decide +kernel

private def box12806_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram16_left.bind (run row12806Orientation.signs 14 0x32404253324063b89385845342538543659242ba53b484b3b2a14031))).map Grid.toRows)
private def box12806_14_gram17_run0 : Option (Grid 12) := box12806_14_gram17_run0Rows.map Grid.ofRows
private theorem box12806_14_gram17_run0_eq : (box12806_14_gram16_left.bind (run row12806Orientation.signs 14 0x32404253324063b89385845342538543659242ba53b484b3b2a14031)) = box12806_14_gram17_run0 := by decide +kernel

private theorem box12806_14_gram17_run : box12806_14_gram16_left.bind (run row12806Orientation.signs 14 0x32404253324063b89385845342538543659242ba53b484b3b2a14031) = box12806_14_gram17_run0 :=
  box12806_14_gram17_run0_eq

private def box12806_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram17_run0 0 0 3 11 (-152907215653820) false).map Grid.toRows)
private def box12806_14_gram17_left : Option (Grid 12) := box12806_14_gram17_leftRows.map Grid.ofRows
private theorem box12806_14_gram17_left_eq : splitChild? row12806Orientation.signs box12806_14_gram17_run0 0 0 3 11 (-152907215653820) false = box12806_14_gram17_left := by decide +kernel

private def box12806_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram17_run0 0 0 3 11 (-152907215653820) true).map Grid.toRows)
private def box12806_14_gram17_right : Option (Grid 12) := box12806_14_gram17_rightRows.map Grid.ofRows
private theorem box12806_14_gram17_right_eq : splitChild? row12806Orientation.signs box12806_14_gram17_run0 0 0 3 11 (-152907215653820) true = box12806_14_gram17_right := by decide +kernel

private def box12806_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram17_left.bind (run row12806Orientation.signs 27 0xba53a3725362653272a1213032a77296a2b56395637597539543b2439243653293b863754253b94365326375a3b453b4938484b36532))).map Grid.toRows)
private def box12806_14_gram18_run0 : Option (Grid 12) := box12806_14_gram18_run0Rows.map Grid.ofRows
private theorem box12806_14_gram18_run0_eq : (box12806_14_gram17_left.bind (run row12806Orientation.signs 27 0xba53a3725362653272a1213032a77296a2b56395637597539543b2439243653293b863754253b94365326375a3b453b4938484b36532)) = box12806_14_gram18_run0 := by decide +kernel

private theorem box12806_14_gram18_run : box12806_14_gram17_left.bind (run row12806Orientation.signs 27 0xba53a3725362653272a1213032a77296a2b56395637597539543b2439243653293b863754253b94365326375a3b453b4938484b36532) = box12806_14_gram18_run0 :=
  box12806_14_gram18_run0_eq

def box12806_14_gram18 : Tree 12 := .close 27 0xba53a3725362653272a1213032a77296a2b56395637597539543b2439243653293b863754253b94365326375a3b453b4938484b36532
private theorem box12806_14_gram18_checked : box12806_14_gram18.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box12806_14_gram18_run (by decide +kernel)

private def box12806_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram17_right.bind (run row12806Orientation.signs 12 0x32a772969753924393b84253b9439385a3b453b4938484b3))).map Grid.toRows)
private def box12806_14_gram19_run0 : Option (Grid 12) := box12806_14_gram19_run0Rows.map Grid.ofRows
private theorem box12806_14_gram19_run0_eq : (box12806_14_gram17_right.bind (run row12806Orientation.signs 12 0x32a772969753924393b84253b9439385a3b453b4938484b3)) = box12806_14_gram19_run0 := by decide +kernel

private theorem box12806_14_gram19_run : box12806_14_gram17_right.bind (run row12806Orientation.signs 12 0x32a772969753924393b84253b9439385a3b453b4938484b3) = box12806_14_gram19_run0 :=
  box12806_14_gram19_run0_eq

def box12806_14_gram19 : Tree 12 := .close 12 0x32a772969753924393b84253b9439385a3b453b4938484b3
private theorem box12806_14_gram19_checked : box12806_14_gram19.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram19_run (by decide +kernel)

def box12806_14_gram17 : Tree 12 := .split 14 0x32404253324063b89385845342538543659242ba53b484b3b2a14031 3 11 (-152907215653820) box12806_14_gram18 box12806_14_gram19
private theorem box12806_14_gram17_checked : box12806_14_gram17.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box12806_14_gram17_run box12806_14_gram17_left_eq box12806_14_gram17_right_eq box12806_14_gram18_checked box12806_14_gram19_checked

private def box12806_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram16_right.bind (run row12806Orientation.signs 4 0x4320403143204031))).map Grid.toRows)
private def box12806_14_gram20_run0 : Option (Grid 12) := box12806_14_gram20_run0Rows.map Grid.ofRows
private theorem box12806_14_gram20_run0_eq : (box12806_14_gram16_right.bind (run row12806Orientation.signs 4 0x4320403143204031)) = box12806_14_gram20_run0 := by decide +kernel

private theorem box12806_14_gram20_run : box12806_14_gram16_right.bind (run row12806Orientation.signs 4 0x4320403143204031) = box12806_14_gram20_run0 :=
  box12806_14_gram20_run0_eq

def box12806_14_gram20 : Tree 12 := .close 4 0x4320403143204031
private theorem box12806_14_gram20_checked : box12806_14_gram20.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram20_run (by decide +kernel)

def box12806_14_gram16 : Tree 12 := .split 24 0xb1838173a15487b3b7a1b183817387b3b7a151b4b183817387b3b7a151bab183817387b3b7a1b7a3b1838143a3b484b3 3 4 (50056480677171) box12806_14_gram17 box12806_14_gram20
private theorem box12806_14_gram16_checked : box12806_14_gram16.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box12806_14_gram16_run box12806_14_gram16_left_eq box12806_14_gram16_right_eq box12806_14_gram17_checked box12806_14_gram20_checked

private def box12806_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram15_right.bind (run row12806Orientation.signs 5 0x42bab2a1b183814384b3))).map Grid.toRows)
private def box12806_14_gram21_run0 : Option (Grid 12) := box12806_14_gram21_run0Rows.map Grid.ofRows
private theorem box12806_14_gram21_run0_eq : (box12806_14_gram15_right.bind (run row12806Orientation.signs 5 0x42bab2a1b183814384b3)) = box12806_14_gram21_run0 := by decide +kernel

private theorem box12806_14_gram21_run : box12806_14_gram15_right.bind (run row12806Orientation.signs 5 0x42bab2a1b183814384b3) = box12806_14_gram21_run0 :=
  box12806_14_gram21_run0_eq

private def box12806_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram21_run0 0 0 3 4 (50056480677171) false).map Grid.toRows)
private def box12806_14_gram21_left : Option (Grid 12) := box12806_14_gram21_leftRows.map Grid.ofRows
private theorem box12806_14_gram21_left_eq : splitChild? row12806Orientation.signs box12806_14_gram21_run0 0 0 3 4 (50056480677171) false = box12806_14_gram21_left := by decide +kernel

private def box12806_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram21_run0 0 0 3 4 (50056480677171) true).map Grid.toRows)
private def box12806_14_gram21_right : Option (Grid 12) := box12806_14_gram21_rightRows.map Grid.ofRows
private theorem box12806_14_gram21_right_eq : splitChild? row12806Orientation.signs box12806_14_gram21_run0 0 0 3 4 (50056480677171) true = box12806_14_gram21_right := by decide +kernel

private def box12806_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram21_left.bind (run row12806Orientation.signs 32 0x32a7729632b4975395439243324093b8a3b453b4b94340314321213093b842b532b4b9434321213093b8b943b243324093b832b421b44253b943b2433240938484534253938553b484b3b18381434031))).map Grid.toRows)
private def box12806_14_gram22_run0 : Option (Grid 12) := box12806_14_gram22_run0Rows.map Grid.ofRows
private theorem box12806_14_gram22_run0_eq : (box12806_14_gram21_left.bind (run row12806Orientation.signs 32 0x32a7729632b4975395439243324093b8a3b453b4b94340314321213093b842b532b4b9434321213093b8b943b243324093b832b421b44253b943b2433240938484534253938553b484b3b18381434031)) = box12806_14_gram22_run0 := by decide +kernel

private def box12806_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram22_run0.bind (run row12806Orientation.signs 8 0x32a7729632b4975395439243324093b8))).map Grid.toRows)
private def box12806_14_gram22_run32 : Option (Grid 12) := box12806_14_gram22_run32Rows.map Grid.ofRows
private theorem box12806_14_gram22_run32_eq : (box12806_14_gram22_run0.bind (run row12806Orientation.signs 8 0x32a7729632b4975395439243324093b8)) = box12806_14_gram22_run32 := by decide +kernel

private theorem box12806_14_gram22_run : box12806_14_gram21_left.bind (run row12806Orientation.signs 40 0x32a7729632b4975395439243324093b8a3b453b4b94340314321213093b842b532b4b9434321213093b8b943b243324093b832b421b44253b943b2433240938484534253938553b484b3b18381434031) = box12806_14_gram22_run32 :=
  run_from_eq row12806Orientation.signs 32 8 0x32a7729632b4975395439243324093b8a3b453b4b94340314321213093b842b532b4b9434321213093b8b943b243324093b832b421b44253b943b2433240938484534253938553b484b3b18381434031 box12806_14_gram22_run0_eq (box12806_14_gram22_run32_eq)

def box12806_14_gram22 : Tree 12 := .close 40 0x32a7729632b4975395439243324093b8a3b453b4b94340314321213093b842b532b4b9434321213093b8b943b243324093b832b421b44253b943b2433240938484534253938553b484b3b18381434031
private theorem box12806_14_gram22_checked : box12806_14_gram22.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box12806_14_gram22_run (by decide +kernel)

private def box12806_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram21_right.bind (run row12806Orientation.signs 10 0x312032b421b4425332404320421053b4b1434031))).map Grid.toRows)
private def box12806_14_gram23_run0 : Option (Grid 12) := box12806_14_gram23_run0Rows.map Grid.ofRows
private theorem box12806_14_gram23_run0_eq : (box12806_14_gram21_right.bind (run row12806Orientation.signs 10 0x312032b421b4425332404320421053b4b1434031)) = box12806_14_gram23_run0 := by decide +kernel

private theorem box12806_14_gram23_run : box12806_14_gram21_right.bind (run row12806Orientation.signs 10 0x312032b421b4425332404320421053b4b1434031) = box12806_14_gram23_run0 :=
  box12806_14_gram23_run0_eq

def box12806_14_gram23 : Tree 12 := .close 10 0x312032b421b4425332404320421053b4b1434031
private theorem box12806_14_gram23_checked : box12806_14_gram23.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram23_run (by decide +kernel)

def box12806_14_gram21 : Tree 12 := .split 5 0x42bab2a1b183814384b3 3 4 (50056480677171) box12806_14_gram22 box12806_14_gram23
private theorem box12806_14_gram21_checked : box12806_14_gram21.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box12806_14_gram21_run box12806_14_gram21_left_eq box12806_14_gram21_right_eq box12806_14_gram22_checked box12806_14_gram23_checked

def box12806_14_gram15 : Tree 12 := .split 2 0x53baa3b4 3 11 (-141622774436083) box12806_14_gram16 box12806_14_gram21
private theorem box12806_14_gram15_checked : box12806_14_gram15.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box12806_14_gram15_run box12806_14_gram15_left_eq box12806_14_gram15_right_eq box12806_14_gram16_checked box12806_14_gram21_checked

private def box12806_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram14_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_14_gram24_run0 : Option (Grid 12) := box12806_14_gram24_run0Rows.map Grid.ofRows
private theorem box12806_14_gram24_run0_eq : (box12806_14_gram14_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_14_gram24_run0 := by decide +kernel

private theorem box12806_14_gram24_run : box12806_14_gram14_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_14_gram24_run0 :=
  box12806_14_gram24_run0_eq

def box12806_14_gram24 : Tree 12 := .close 2 0x43204031
private theorem box12806_14_gram24_checked : box12806_14_gram24.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram24_run (by decide +kernel)

def box12806_14_gram14 : Tree 12 := .split 0 0x0 3 4 (71334599095632) box12806_14_gram15 box12806_14_gram24
private theorem box12806_14_gram14_checked : box12806_14_gram14.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12806_14_gram14_run box12806_14_gram14_left_eq box12806_14_gram14_right_eq box12806_14_gram15_checked box12806_14_gram24_checked

def box12806_14_gram2 : Tree 12 := .split 0 0x0 3 11 (-164191656871557) box12806_14_gram3 box12806_14_gram14
private theorem box12806_14_gram2_checked : box12806_14_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_14_gram2_run box12806_14_gram2_left_eq box12806_14_gram2_right_eq box12806_14_gram3_checked box12806_14_gram14_checked

private def box12806_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram1_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_14_gram25_run0 : Option (Grid 12) := box12806_14_gram25_run0Rows.map Grid.ofRows
private theorem box12806_14_gram25_run0_eq : (box12806_14_gram1_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_14_gram25_run0 := by decide +kernel

private theorem box12806_14_gram25_run : box12806_14_gram1_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_14_gram25_run0 :=
  box12806_14_gram25_run0_eq

def box12806_14_gram25 : Tree 12 := .close 1 0x3041
private theorem box12806_14_gram25_checked : box12806_14_gram25.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram25_run (by decide +kernel)

def box12806_14_gram1 : Tree 12 := .split 0 0x0 3 4 (113890835932555) box12806_14_gram2 box12806_14_gram25
private theorem box12806_14_gram1_checked : box12806_14_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_14_gram1_run box12806_14_gram1_left_eq box12806_14_gram1_right_eq box12806_14_gram2_checked box12806_14_gram25_checked

private theorem box12806_14_gram26_run : box12806_14_gram0_right.bind (run row12806Orientation.signs 0 0x0) = box12806_14_gram0_right :=
  run_from_zero row12806Orientation.signs 0 box12806_14_gram0_right

private def box12806_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram0_right 0 0 3 4 (108397485035406) false).map Grid.toRows)
private def box12806_14_gram26_left : Option (Grid 12) := box12806_14_gram26_leftRows.map Grid.ofRows
private theorem box12806_14_gram26_left_eq : splitChild? row12806Orientation.signs box12806_14_gram0_right 0 0 3 4 (108397485035406) false = box12806_14_gram26_left := by decide +kernel

private def box12806_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram0_right 0 0 3 4 (108397485035406) true).map Grid.toRows)
private def box12806_14_gram26_right : Option (Grid 12) := box12806_14_gram26_rightRows.map Grid.ofRows
private theorem box12806_14_gram26_right_eq : splitChild? row12806Orientation.signs box12806_14_gram0_right 0 0 3 4 (108397485035406) true = box12806_14_gram26_right := by decide +kernel

private theorem box12806_14_gram27_run : box12806_14_gram26_left.bind (run row12806Orientation.signs 0 0x0) = box12806_14_gram26_left :=
  run_from_zero row12806Orientation.signs 0 box12806_14_gram26_left

private def box12806_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram26_left 0 0 3 11 (-73916127129659) false).map Grid.toRows)
private def box12806_14_gram27_left : Option (Grid 12) := box12806_14_gram27_leftRows.map Grid.ofRows
private theorem box12806_14_gram27_left_eq : splitChild? row12806Orientation.signs box12806_14_gram26_left 0 0 3 11 (-73916127129659) false = box12806_14_gram27_left := by decide +kernel

private def box12806_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram26_left 0 0 3 11 (-73916127129659) true).map Grid.toRows)
private def box12806_14_gram27_right : Option (Grid 12) := box12806_14_gram27_rightRows.map Grid.ofRows
private theorem box12806_14_gram27_right_eq : splitChild? row12806Orientation.signs box12806_14_gram26_left 0 0 3 11 (-73916127129659) true = box12806_14_gram27_right := by decide +kernel

private def box12806_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram27_left.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_14_gram28_run0 : Option (Grid 12) := box12806_14_gram28_run0Rows.map Grid.ofRows
private theorem box12806_14_gram28_run0_eq : (box12806_14_gram27_left.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_14_gram28_run0 := by decide +kernel

private theorem box12806_14_gram28_run : box12806_14_gram27_left.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_14_gram28_run0 :=
  box12806_14_gram28_run0_eq

private def box12806_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram28_run0 0 0 3 4 (68587923647058) false).map Grid.toRows)
private def box12806_14_gram28_left : Option (Grid 12) := box12806_14_gram28_leftRows.map Grid.ofRows
private theorem box12806_14_gram28_left_eq : splitChild? row12806Orientation.signs box12806_14_gram28_run0 0 0 3 4 (68587923647058) false = box12806_14_gram28_left := by decide +kernel

private def box12806_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram28_run0 0 0 3 4 (68587923647058) true).map Grid.toRows)
private def box12806_14_gram28_right : Option (Grid 12) := box12806_14_gram28_rightRows.map Grid.ofRows
private theorem box12806_14_gram28_right_eq : splitChild? row12806Orientation.signs box12806_14_gram28_run0 0 0 3 4 (68587923647058) true = box12806_14_gram28_right := by decide +kernel

private theorem box12806_14_gram29_run : box12806_14_gram28_left.bind (run row12806Orientation.signs 0 0x0) = box12806_14_gram28_left :=
  run_from_zero row12806Orientation.signs 0 box12806_14_gram28_left

private def box12806_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram28_left 0 0 3 11 (-96485009565134) false).map Grid.toRows)
private def box12806_14_gram29_left : Option (Grid 12) := box12806_14_gram29_leftRows.map Grid.ofRows
private theorem box12806_14_gram29_left_eq : splitChild? row12806Orientation.signs box12806_14_gram28_left 0 0 3 11 (-96485009565134) false = box12806_14_gram29_left := by decide +kernel

private def box12806_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram28_left 0 0 3 11 (-96485009565134) true).map Grid.toRows)
private def box12806_14_gram29_right : Option (Grid 12) := box12806_14_gram29_rightRows.map Grid.ofRows
private theorem box12806_14_gram29_right_eq : splitChild? row12806Orientation.signs box12806_14_gram28_left 0 0 3 11 (-96485009565134) true = box12806_14_gram29_right := by decide +kernel

private def box12806_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram29_left.bind (run row12806Orientation.signs 7 0x42bab2a151bab183814353b484b3))).map Grid.toRows)
private def box12806_14_gram30_run0 : Option (Grid 12) := box12806_14_gram30_run0Rows.map Grid.ofRows
private theorem box12806_14_gram30_run0_eq : (box12806_14_gram29_left.bind (run row12806Orientation.signs 7 0x42bab2a151bab183814353b484b3)) = box12806_14_gram30_run0 := by decide +kernel

private theorem box12806_14_gram30_run : box12806_14_gram29_left.bind (run row12806Orientation.signs 7 0x42bab2a151bab183814353b484b3) = box12806_14_gram30_run0 :=
  box12806_14_gram30_run0_eq

private def box12806_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram30_run0 0 0 3 4 (48683142952884) false).map Grid.toRows)
private def box12806_14_gram30_left : Option (Grid 12) := box12806_14_gram30_leftRows.map Grid.ofRows
private theorem box12806_14_gram30_left_eq : splitChild? row12806Orientation.signs box12806_14_gram30_run0 0 0 3 4 (48683142952884) false = box12806_14_gram30_left := by decide +kernel

private def box12806_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram30_run0 0 0 3 4 (48683142952884) true).map Grid.toRows)
private def box12806_14_gram30_right : Option (Grid 12) := box12806_14_gram30_rightRows.map Grid.ofRows
private theorem box12806_14_gram30_right_eq : splitChild? row12806Orientation.signs box12806_14_gram30_run0 0 0 3 4 (48683142952884) true = box12806_14_gram30_right := by decide +kernel

private def box12806_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram30_left.bind (run row12806Orientation.signs 7 0x432032b4b2544253324053b44031))).map Grid.toRows)
private def box12806_14_gram31_run0 : Option (Grid 12) := box12806_14_gram31_run0Rows.map Grid.ofRows
private theorem box12806_14_gram31_run0_eq : (box12806_14_gram30_left.bind (run row12806Orientation.signs 7 0x432032b4b2544253324053b44031)) = box12806_14_gram31_run0 := by decide +kernel

private theorem box12806_14_gram31_run : box12806_14_gram30_left.bind (run row12806Orientation.signs 7 0x432032b4b2544253324053b44031) = box12806_14_gram31_run0 :=
  box12806_14_gram31_run0_eq

def box12806_14_gram31 : Tree 12 := .close 7 0x432032b4b2544253324053b44031
private theorem box12806_14_gram31_checked : box12806_14_gram31.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box12806_14_gram31_run (by decide +kernel)

private def box12806_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram30_right.bind (run row12806Orientation.signs 5 0xb4204253b04353414031))).map Grid.toRows)
private def box12806_14_gram32_run0 : Option (Grid 12) := box12806_14_gram32_run0Rows.map Grid.ofRows
private theorem box12806_14_gram32_run0_eq : (box12806_14_gram30_right.bind (run row12806Orientation.signs 5 0xb4204253b04353414031)) = box12806_14_gram32_run0 := by decide +kernel

private theorem box12806_14_gram32_run : box12806_14_gram30_right.bind (run row12806Orientation.signs 5 0xb4204253b04353414031) = box12806_14_gram32_run0 :=
  box12806_14_gram32_run0_eq

def box12806_14_gram32 : Tree 12 := .close 5 0xb4204253b04353414031
private theorem box12806_14_gram32_checked : box12806_14_gram32.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram32_run (by decide +kernel)

def box12806_14_gram30 : Tree 12 := .split 7 0x42bab2a151bab183814353b484b3 3 4 (48683142952884) box12806_14_gram31 box12806_14_gram32
private theorem box12806_14_gram30_checked : box12806_14_gram30.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box12806_14_gram30_run box12806_14_gram30_left_eq box12806_14_gram30_right_eq box12806_14_gram31_checked box12806_14_gram32_checked

private def box12806_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram29_right.bind (run row12806Orientation.signs 7 0x42bab2a151bab183814353b484b3))).map Grid.toRows)
private def box12806_14_gram33_run0 : Option (Grid 12) := box12806_14_gram33_run0Rows.map Grid.ofRows
private theorem box12806_14_gram33_run0_eq : (box12806_14_gram29_right.bind (run row12806Orientation.signs 7 0x42bab2a151bab183814353b484b3)) = box12806_14_gram33_run0 := by decide +kernel

private theorem box12806_14_gram33_run : box12806_14_gram29_right.bind (run row12806Orientation.signs 7 0x42bab2a151bab183814353b484b3) = box12806_14_gram33_run0 :=
  box12806_14_gram33_run0_eq

private def box12806_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram33_run0 0 0 3 4 (48683142952884) false).map Grid.toRows)
private def box12806_14_gram33_left : Option (Grid 12) := box12806_14_gram33_leftRows.map Grid.ofRows
private theorem box12806_14_gram33_left_eq : splitChild? row12806Orientation.signs box12806_14_gram33_run0 0 0 3 4 (48683142952884) false = box12806_14_gram33_left := by decide +kernel

private def box12806_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram33_run0 0 0 3 4 (48683142952884) true).map Grid.toRows)
private def box12806_14_gram33_right : Option (Grid 12) := box12806_14_gram33_rightRows.map Grid.ofRows
private theorem box12806_14_gram33_right_eq : splitChild? row12806Orientation.signs box12806_14_gram33_run0 0 0 3 4 (48683142952884) true = box12806_14_gram33_right := by decide +kernel

private def box12806_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram33_left.bind (run row12806Orientation.signs 5 0x432032b4425353b44031))).map Grid.toRows)
private def box12806_14_gram34_run0 : Option (Grid 12) := box12806_14_gram34_run0Rows.map Grid.ofRows
private theorem box12806_14_gram34_run0_eq : (box12806_14_gram33_left.bind (run row12806Orientation.signs 5 0x432032b4425353b44031)) = box12806_14_gram34_run0 := by decide +kernel

private theorem box12806_14_gram34_run : box12806_14_gram33_left.bind (run row12806Orientation.signs 5 0x432032b4425353b44031) = box12806_14_gram34_run0 :=
  box12806_14_gram34_run0_eq

def box12806_14_gram34 : Tree 12 := .close 5 0x432032b4425353b44031
private theorem box12806_14_gram34_checked : box12806_14_gram34.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box12806_14_gram34_run (by decide +kernel)

private def box12806_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram33_right.bind (run row12806Orientation.signs 7 0x312032b421b4b183425381435341))).map Grid.toRows)
private def box12806_14_gram35_run0 : Option (Grid 12) := box12806_14_gram35_run0Rows.map Grid.ofRows
private theorem box12806_14_gram35_run0_eq : (box12806_14_gram33_right.bind (run row12806Orientation.signs 7 0x312032b421b4b183425381435341)) = box12806_14_gram35_run0 := by decide +kernel

private theorem box12806_14_gram35_run : box12806_14_gram33_right.bind (run row12806Orientation.signs 7 0x312032b421b4b183425381435341) = box12806_14_gram35_run0 :=
  box12806_14_gram35_run0_eq

def box12806_14_gram35 : Tree 12 := .close 7 0x312032b421b4b183425381435341
private theorem box12806_14_gram35_checked : box12806_14_gram35.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram35_run (by decide +kernel)

def box12806_14_gram33 : Tree 12 := .split 7 0x42bab2a151bab183814353b484b3 3 4 (48683142952884) box12806_14_gram34 box12806_14_gram35
private theorem box12806_14_gram33_checked : box12806_14_gram33.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box12806_14_gram33_run box12806_14_gram33_left_eq box12806_14_gram33_right_eq box12806_14_gram34_checked box12806_14_gram35_checked

def box12806_14_gram29 : Tree 12 := .split 0 0x0 3 11 (-96485009565134) box12806_14_gram30 box12806_14_gram33
private theorem box12806_14_gram29_checked : box12806_14_gram29.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box12806_14_gram29_run box12806_14_gram29_left_eq box12806_14_gram29_right_eq box12806_14_gram30_checked box12806_14_gram33_checked

private def box12806_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram28_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_14_gram36_run0 : Option (Grid 12) := box12806_14_gram36_run0Rows.map Grid.ofRows
private theorem box12806_14_gram36_run0_eq : (box12806_14_gram28_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_14_gram36_run0 := by decide +kernel

private theorem box12806_14_gram36_run : box12806_14_gram28_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_14_gram36_run0 :=
  box12806_14_gram36_run0_eq

def box12806_14_gram36 : Tree 12 := .close 2 0x43204031
private theorem box12806_14_gram36_checked : box12806_14_gram36.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram36_run (by decide +kernel)

def box12806_14_gram28 : Tree 12 := .split 2 0x53baa3b4 3 4 (68587923647058) box12806_14_gram29 box12806_14_gram36
private theorem box12806_14_gram28_checked : box12806_14_gram28.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box12806_14_gram28_run box12806_14_gram28_left_eq box12806_14_gram28_right_eq box12806_14_gram29_checked box12806_14_gram36_checked

private def box12806_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram27_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_14_gram37_run0 : Option (Grid 12) := box12806_14_gram37_run0Rows.map Grid.ofRows
private theorem box12806_14_gram37_run0_eq : (box12806_14_gram27_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_14_gram37_run0 := by decide +kernel

private theorem box12806_14_gram37_run : box12806_14_gram27_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_14_gram37_run0 :=
  box12806_14_gram37_run0_eq

private def box12806_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram37_run0 0 0 3 4 (68587923647058) false).map Grid.toRows)
private def box12806_14_gram37_left : Option (Grid 12) := box12806_14_gram37_leftRows.map Grid.ofRows
private theorem box12806_14_gram37_left_eq : splitChild? row12806Orientation.signs box12806_14_gram37_run0 0 0 3 4 (68587923647058) false = box12806_14_gram37_left := by decide +kernel

private def box12806_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_14_gram37_run0 0 0 3 4 (68587923647058) true).map Grid.toRows)
private def box12806_14_gram37_right : Option (Grid 12) := box12806_14_gram37_rightRows.map Grid.ofRows
private theorem box12806_14_gram37_right_eq : splitChild? row12806Orientation.signs box12806_14_gram37_run0 0 0 3 4 (68587923647058) true = box12806_14_gram37_right := by decide +kernel

private def box12806_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram37_left.bind (run row12806Orientation.signs 13 0x42b3b243324042b5b24342bab243321021a0a0b4b043a0414031))).map Grid.toRows)
private def box12806_14_gram38_run0 : Option (Grid 12) := box12806_14_gram38_run0Rows.map Grid.ofRows
private theorem box12806_14_gram38_run0_eq : (box12806_14_gram37_left.bind (run row12806Orientation.signs 13 0x42b3b243324042b5b24342bab243321021a0a0b4b043a0414031)) = box12806_14_gram38_run0 := by decide +kernel

private theorem box12806_14_gram38_run : box12806_14_gram37_left.bind (run row12806Orientation.signs 13 0x42b3b243324042b5b24342bab243321021a0a0b4b043a0414031) = box12806_14_gram38_run0 :=
  box12806_14_gram38_run0_eq

def box12806_14_gram38 : Tree 12 := .close 13 0x42b3b243324042b5b24342bab243321021a0a0b4b043a0414031
private theorem box12806_14_gram38_checked : box12806_14_gram38.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box12806_14_gram38_run (by decide +kernel)

private def box12806_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram37_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031))).map Grid.toRows)
private def box12806_14_gram39_run0 : Option (Grid 12) := box12806_14_gram39_run0Rows.map Grid.ofRows
private theorem box12806_14_gram39_run0_eq : (box12806_14_gram37_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031)) = box12806_14_gram39_run0 := by decide +kernel

private theorem box12806_14_gram39_run : box12806_14_gram37_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031) = box12806_14_gram39_run0 :=
  box12806_14_gram39_run0_eq

def box12806_14_gram39 : Tree 12 := .close 4 0x10b4b143b0434031
private theorem box12806_14_gram39_checked : box12806_14_gram39.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram39_run (by decide +kernel)

def box12806_14_gram37 : Tree 12 := .split 1 0xb083 3 4 (68587923647058) box12806_14_gram38 box12806_14_gram39
private theorem box12806_14_gram37_checked : box12806_14_gram37.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box12806_14_gram37_run box12806_14_gram37_left_eq box12806_14_gram37_right_eq box12806_14_gram38_checked box12806_14_gram39_checked

def box12806_14_gram27 : Tree 12 := .split 0 0x0 3 11 (-73916127129659) box12806_14_gram28 box12806_14_gram37
private theorem box12806_14_gram27_checked : box12806_14_gram27.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box12806_14_gram27_run box12806_14_gram27_left_eq box12806_14_gram27_right_eq box12806_14_gram28_checked box12806_14_gram37_checked

private def box12806_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_14_gram26_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_14_gram40_run0 : Option (Grid 12) := box12806_14_gram40_run0Rows.map Grid.ofRows
private theorem box12806_14_gram40_run0_eq : (box12806_14_gram26_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_14_gram40_run0 := by decide +kernel

private theorem box12806_14_gram40_run : box12806_14_gram26_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_14_gram40_run0 :=
  box12806_14_gram40_run0_eq

def box12806_14_gram40 : Tree 12 := .close 1 0x3041
private theorem box12806_14_gram40_checked : box12806_14_gram40.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box12806_14_gram40_run (by decide +kernel)

def box12806_14_gram26 : Tree 12 := .split 0 0x0 3 4 (108397485035406) box12806_14_gram27 box12806_14_gram40
private theorem box12806_14_gram26_checked : box12806_14_gram26.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12806_14_gram26_run box12806_14_gram26_left_eq box12806_14_gram26_right_eq box12806_14_gram27_checked box12806_14_gram40_checked

def box12806_14_gram0 : Tree 12 := .split 12 0x21303210213032102130321021303210213086954295b1a4 3 11 (-119053892000608) box12806_14_gram1 box12806_14_gram26
private theorem box12806_14_gram0_checked : box12806_14_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_14_start = true :=
  Tree.checkToFrom_split_eq box12806_14_gram0_run box12806_14_gram0_left_eq box12806_14_gram0_right_eq box12806_14_gram1_checked box12806_14_gram26_checked

def box12806_14 : CoherenceTree 12 := .box box12806_14_gram0

theorem box12806_14_checked : box12806_14.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12806_14_gram0)
    box12806_14_start_eq box12806_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
