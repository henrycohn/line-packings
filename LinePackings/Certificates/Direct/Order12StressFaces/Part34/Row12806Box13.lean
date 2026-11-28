module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12806_13_start : Option (Grid 12) := box12806_13_startRows.map Grid.ofRows
private theorem box12806_13_start_eq : (some (angleStart row12806Pattern row12806Cuts (208590549928640, 208959985835573))) = box12806_13_start := by decide +kernel

private def box12806_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_start.bind (run row12806Orientation.signs 8 0x3210213032102130321021304295b1a4))).map Grid.toRows)
private def box12806_13_gram0_run0 : Option (Grid 12) := box12806_13_gram0_run0Rows.map Grid.ofRows
private theorem box12806_13_gram0_run0_eq : (box12806_13_start.bind (run row12806Orientation.signs 8 0x3210213032102130321021304295b1a4)) = box12806_13_gram0_run0 := by decide +kernel

private theorem box12806_13_gram0_run : box12806_13_start.bind (run row12806Orientation.signs 8 0x3210213032102130321021304295b1a4) = box12806_13_gram0_run0 :=
  box12806_13_gram0_run0_eq

private def box12806_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram0_run0 0 0 3 11 (-118321138968951) false).map Grid.toRows)
private def box12806_13_gram0_left : Option (Grid 12) := box12806_13_gram0_leftRows.map Grid.ofRows
private theorem box12806_13_gram0_left_eq : splitChild? row12806Orientation.signs box12806_13_gram0_run0 0 0 3 11 (-118321138968951) false = box12806_13_gram0_left := by decide +kernel

private def box12806_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram0_run0 0 0 3 11 (-118321138968951) true).map Grid.toRows)
private def box12806_13_gram0_right : Option (Grid 12) := box12806_13_gram0_rightRows.map Grid.ofRows
private theorem box12806_13_gram0_right_eq : splitChild? row12806Orientation.signs box12806_13_gram0_run0 0 0 3 11 (-118321138968951) true = box12806_13_gram0_right := by decide +kernel

private theorem box12806_13_gram1_run : box12806_13_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_13_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_13_gram0_left

private def box12806_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram0_left 0 0 3 4 (113807947509048) false).map Grid.toRows)
private def box12806_13_gram1_left : Option (Grid 12) := box12806_13_gram1_leftRows.map Grid.ofRows
private theorem box12806_13_gram1_left_eq : splitChild? row12806Orientation.signs box12806_13_gram0_left 0 0 3 4 (113807947509048) false = box12806_13_gram1_left := by decide +kernel

private def box12806_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram0_left 0 0 3 4 (113807947509048) true).map Grid.toRows)
private def box12806_13_gram1_right : Option (Grid 12) := box12806_13_gram1_rightRows.map Grid.ofRows
private theorem box12806_13_gram1_right_eq : splitChild? row12806Orientation.signs box12806_13_gram0_left 0 0 3 4 (113807947509048) true = box12806_13_gram1_right := by decide +kernel

private theorem box12806_13_gram2_run : box12806_13_gram1_left.bind (run row12806Orientation.signs 0 0x0) = box12806_13_gram1_left :=
  run_from_zero row12806Orientation.signs 0 box12806_13_gram1_left

private def box12806_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram1_left 0 0 3 11 (-163640562402262) false).map Grid.toRows)
private def box12806_13_gram2_left : Option (Grid 12) := box12806_13_gram2_leftRows.map Grid.ofRows
private theorem box12806_13_gram2_left_eq : splitChild? row12806Orientation.signs box12806_13_gram1_left 0 0 3 11 (-163640562402262) false = box12806_13_gram2_left := by decide +kernel

private def box12806_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram1_left 0 0 3 11 (-163640562402262) true).map Grid.toRows)
private def box12806_13_gram2_right : Option (Grid 12) := box12806_13_gram2_rightRows.map Grid.ofRows
private theorem box12806_13_gram2_right_eq : splitChild? row12806Orientation.signs box12806_13_gram1_left 0 0 3 11 (-163640562402262) true = box12806_13_gram2_right := by decide +kernel

private def box12806_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram2_left.bind (run row12806Orientation.signs 3 0x708387b3b783))).map Grid.toRows)
private def box12806_13_gram3_run0 : Option (Grid 12) := box12806_13_gram3_run0Rows.map Grid.ofRows
private theorem box12806_13_gram3_run0_eq : (box12806_13_gram2_left.bind (run row12806Orientation.signs 3 0x708387b3b783)) = box12806_13_gram3_run0 := by decide +kernel

private theorem box12806_13_gram3_run : box12806_13_gram2_left.bind (run row12806Orientation.signs 3 0x708387b3b783) = box12806_13_gram3_run0 :=
  box12806_13_gram3_run0_eq

private def box12806_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram3_run0 0 0 3 4 (70745119805688) false).map Grid.toRows)
private def box12806_13_gram3_left : Option (Grid 12) := box12806_13_gram3_leftRows.map Grid.ofRows
private theorem box12806_13_gram3_left_eq : splitChild? row12806Orientation.signs box12806_13_gram3_run0 0 0 3 4 (70745119805688) false = box12806_13_gram3_left := by decide +kernel

private def box12806_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram3_run0 0 0 3 4 (70745119805688) true).map Grid.toRows)
private def box12806_13_gram3_right : Option (Grid 12) := box12806_13_gram3_rightRows.map Grid.ofRows
private theorem box12806_13_gram3_right_eq : splitChild? row12806Orientation.signs box12806_13_gram3_run0 0 0 3 4 (70745119805688) true = box12806_13_gram3_right := by decide +kernel

private theorem box12806_13_gram4_run : box12806_13_gram3_left.bind (run row12806Orientation.signs 0 0x0) = box12806_13_gram3_left :=
  run_from_zero row12806Orientation.signs 0 box12806_13_gram3_left

private def box12806_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram3_left 0 0 3 11 (-186300274118918) false).map Grid.toRows)
private def box12806_13_gram4_left : Option (Grid 12) := box12806_13_gram4_leftRows.map Grid.ofRows
private theorem box12806_13_gram4_left_eq : splitChild? row12806Orientation.signs box12806_13_gram3_left 0 0 3 11 (-186300274118918) false = box12806_13_gram4_left := by decide +kernel

private def box12806_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram3_left 0 0 3 11 (-186300274118918) true).map Grid.toRows)
private def box12806_13_gram4_right : Option (Grid 12) := box12806_13_gram4_rightRows.map Grid.ofRows
private theorem box12806_13_gram4_right_eq : splitChild? row12806Orientation.signs box12806_13_gram3_left 0 0 3 11 (-186300274118918) true = box12806_13_gram4_right := by decide +kernel

private def box12806_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram4_left.bind (run row12806Orientation.signs 5 0xb07374ba74b584b3b783))).map Grid.toRows)
private def box12806_13_gram5_run0 : Option (Grid 12) := box12806_13_gram5_run0Rows.map Grid.ofRows
private theorem box12806_13_gram5_run0_eq : (box12806_13_gram4_left.bind (run row12806Orientation.signs 5 0xb07374ba74b584b3b783)) = box12806_13_gram5_run0 := by decide +kernel

private theorem box12806_13_gram5_run : box12806_13_gram4_left.bind (run row12806Orientation.signs 5 0xb07374ba74b584b3b783) = box12806_13_gram5_run0 :=
  box12806_13_gram5_run0_eq

private def box12806_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram5_run0 0 0 3 4 (49213705954008) false).map Grid.toRows)
private def box12806_13_gram5_left : Option (Grid 12) := box12806_13_gram5_leftRows.map Grid.ofRows
private theorem box12806_13_gram5_left_eq : splitChild? row12806Orientation.signs box12806_13_gram5_run0 0 0 3 4 (49213705954008) false = box12806_13_gram5_left := by decide +kernel

private def box12806_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram5_run0 0 0 3 4 (49213705954008) true).map Grid.toRows)
private def box12806_13_gram5_right : Option (Grid 12) := box12806_13_gram5_rightRows.map Grid.ofRows
private theorem box12806_13_gram5_right_eq : splitChild? row12806Orientation.signs box12806_13_gram5_run0 0 0 3 4 (49213705954008) true = box12806_13_gram5_right := by decide +kernel

private def box12806_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram5_left.bind (run row12806Orientation.signs 32 0x743143b8749884b7849784a59785976587536532b7a1324075ba74ba85b7b187637587b381b342536532b7a1324075bab154a154715442536592b7a13240a1b451b45174b15442533240743051ba53b4a1b4b17451744073425375ba74ba53baa3b76395a3b453b451b470b4b183b173b7438143b0434031))).map Grid.toRows)
private def box12806_13_gram6_run0 : Option (Grid 12) := box12806_13_gram6_run0Rows.map Grid.ofRows
private theorem box12806_13_gram6_run0_eq : (box12806_13_gram5_left.bind (run row12806Orientation.signs 32 0x743143b8749884b7849784a59785976587536532b7a1324075ba74ba85b7b187637587b381b342536532b7a1324075bab154a154715442536592b7a13240a1b451b45174b15442533240743051ba53b4a1b4b17451744073425375ba74ba53baa3b76395a3b453b451b470b4b183b173b7438143b0434031)) = box12806_13_gram6_run0 := by decide +kernel

private def box12806_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram6_run0.bind (run row12806Orientation.signs 28 0x743143b8749884b7849784a59785976587536532b7a1324075ba74ba85b7b187637587b381b342536532b7a1324075bab154a15471544253))).map Grid.toRows)
private def box12806_13_gram6_run32 : Option (Grid 12) := box12806_13_gram6_run32Rows.map Grid.ofRows
private theorem box12806_13_gram6_run32_eq : (box12806_13_gram6_run0.bind (run row12806Orientation.signs 28 0x743143b8749884b7849784a59785976587536532b7a1324075ba74ba85b7b187637587b381b342536532b7a1324075bab154a15471544253)) = box12806_13_gram6_run32 := by decide +kernel

private theorem box12806_13_gram6_run : box12806_13_gram5_left.bind (run row12806Orientation.signs 60 0x743143b8749884b7849784a59785976587536532b7a1324075ba74ba85b7b187637587b381b342536532b7a1324075bab154a154715442536592b7a13240a1b451b45174b15442533240743051ba53b4a1b4b17451744073425375ba74ba53baa3b76395a3b453b451b470b4b183b173b7438143b0434031) = box12806_13_gram6_run32 :=
  run_from_eq row12806Orientation.signs 32 28 0x743143b8749884b7849784a59785976587536532b7a1324075ba74ba85b7b187637587b381b342536532b7a1324075bab154a154715442536592b7a13240a1b451b45174b15442533240743051ba53b4a1b4b17451744073425375ba74ba53baa3b76395a3b453b451b470b4b183b173b7438143b0434031 box12806_13_gram6_run0_eq (box12806_13_gram6_run32_eq)

def box12806_13_gram6 : Tree 12 := .close 60 0x743143b8749884b7849784a59785976587536532b7a1324075ba74ba85b7b187637587b381b342536532b7a1324075bab154a154715442536592b7a13240a1b451b45174b15442533240743051ba53b4a1b4b17451744073425375ba74ba53baa3b76395a3b453b451b470b4b183b173b7438143b0434031
private theorem box12806_13_gram6_checked : box12806_13_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box12806_13_gram6_run (by decide +kernel)

private def box12806_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031))).map Grid.toRows)
private def box12806_13_gram7_run0 : Option (Grid 12) := box12806_13_gram7_run0Rows.map Grid.ofRows
private theorem box12806_13_gram7_run0_eq : (box12806_13_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031)) = box12806_13_gram7_run0 := by decide +kernel

private theorem box12806_13_gram7_run : box12806_13_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031) = box12806_13_gram7_run0 :=
  box12806_13_gram7_run0_eq

def box12806_13_gram7 : Tree 12 := .close 5 0x7043432070b4b0434031
private theorem box12806_13_gram7_checked : box12806_13_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box12806_13_gram7_run (by decide +kernel)

def box12806_13_gram5 : Tree 12 := .split 5 0xb07374ba74b584b3b783 3 4 (49213705954008) box12806_13_gram6 box12806_13_gram7
private theorem box12806_13_gram5_checked : box12806_13_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box12806_13_gram5_run box12806_13_gram5_left_eq box12806_13_gram5_right_eq box12806_13_gram6_checked box12806_13_gram7_checked

private def box12806_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram4_right.bind (run row12806Orientation.signs 6 0x53baa3b453b484b3b783b073))).map Grid.toRows)
private def box12806_13_gram8_run0 : Option (Grid 12) := box12806_13_gram8_run0Rows.map Grid.ofRows
private theorem box12806_13_gram8_run0_eq : (box12806_13_gram4_right.bind (run row12806Orientation.signs 6 0x53baa3b453b484b3b783b073)) = box12806_13_gram8_run0 := by decide +kernel

private theorem box12806_13_gram8_run : box12806_13_gram4_right.bind (run row12806Orientation.signs 6 0x53baa3b453b484b3b783b073) = box12806_13_gram8_run0 :=
  box12806_13_gram8_run0_eq

private def box12806_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram8_run0 0 0 3 4 (49213705954008) false).map Grid.toRows)
private def box12806_13_gram8_left : Option (Grid 12) := box12806_13_gram8_leftRows.map Grid.ofRows
private theorem box12806_13_gram8_left_eq : splitChild? row12806Orientation.signs box12806_13_gram8_run0 0 0 3 4 (49213705954008) false = box12806_13_gram8_left := by decide +kernel

private def box12806_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram8_run0 0 0 3 4 (49213705954008) true).map Grid.toRows)
private def box12806_13_gram8_right : Option (Grid 12) := box12806_13_gram8_rightRows.map Grid.ofRows
private theorem box12806_13_gram8_right_eq : splitChild? row12806Orientation.signs box12806_13_gram8_run0 0 0 3 4 (49213705954008) true = box12806_13_gram8_right := by decide +kernel

private def box12806_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram8_left.bind (run row12806Orientation.signs 32 0x637565326375653263756532324063754253653232406375425365323240425332404253324075ba42bab7a1b2a121a0a154a073659270a851b4a0b4a8b387b3a073a043b7a151ba63a7a3b453b4a354b183b1438143b0434031))).map Grid.toRows)
private def box12806_13_gram9_run0 : Option (Grid 12) := box12806_13_gram9_run0Rows.map Grid.ofRows
private theorem box12806_13_gram9_run0_eq : (box12806_13_gram8_left.bind (run row12806Orientation.signs 32 0x637565326375653263756532324063754253653232406375425365323240425332404253324075ba42bab7a1b2a121a0a154a073659270a851b4a0b4a8b387b3a073a043b7a151ba63a7a3b453b4a354b183b1438143b0434031)) = box12806_13_gram9_run0 := by decide +kernel

private def box12806_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram9_run0.bind (run row12806Orientation.signs 13 0x6375653263756532637565323240637542536532324063754253))).map Grid.toRows)
private def box12806_13_gram9_run32 : Option (Grid 12) := box12806_13_gram9_run32Rows.map Grid.ofRows
private theorem box12806_13_gram9_run32_eq : (box12806_13_gram9_run0.bind (run row12806Orientation.signs 13 0x6375653263756532637565323240637542536532324063754253)) = box12806_13_gram9_run32 := by decide +kernel

private theorem box12806_13_gram9_run : box12806_13_gram8_left.bind (run row12806Orientation.signs 45 0x637565326375653263756532324063754253653232406375425365323240425332404253324075ba42bab7a1b2a121a0a154a073659270a851b4a0b4a8b387b3a073a043b7a151ba63a7a3b453b4a354b183b1438143b0434031) = box12806_13_gram9_run32 :=
  run_from_eq row12806Orientation.signs 32 13 0x637565326375653263756532324063754253653232406375425365323240425332404253324075ba42bab7a1b2a121a0a154a073659270a851b4a0b4a8b387b3a073a043b7a151ba63a7a3b453b4a354b183b1438143b0434031 box12806_13_gram9_run0_eq (box12806_13_gram9_run32_eq)

private def box12806_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram9_run32 0 0 3 11 (-174970418260590) false).map Grid.toRows)
private def box12806_13_gram9_left : Option (Grid 12) := box12806_13_gram9_leftRows.map Grid.ofRows
private theorem box12806_13_gram9_left_eq : splitChild? row12806Orientation.signs box12806_13_gram9_run32 0 0 3 11 (-174970418260590) false = box12806_13_gram9_left := by decide +kernel

private def box12806_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram9_run32 0 0 3 11 (-174970418260590) true).map Grid.toRows)
private def box12806_13_gram9_right : Option (Grid 12) := box12806_13_gram9_rightRows.map Grid.ofRows
private theorem box12806_13_gram9_right_eq : splitChild? row12806Orientation.signs box12806_13_gram9_run32 0 0 3 11 (-174970418260590) true = box12806_13_gram9_right := by decide +kernel

private def box12806_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram9_left.bind (run row12806Orientation.signs 23 0x43989375976597539543653275ba93b8937563759765b9436532b7a175ba6375936553b4938484b3b783b1836532))).map Grid.toRows)
private def box12806_13_gram10_run0 : Option (Grid 12) := box12806_13_gram10_run0Rows.map Grid.ofRows
private theorem box12806_13_gram10_run0_eq : (box12806_13_gram9_left.bind (run row12806Orientation.signs 23 0x43989375976597539543653275ba93b8937563759765b9436532b7a175ba6375936553b4938484b3b783b1836532)) = box12806_13_gram10_run0 := by decide +kernel

private theorem box12806_13_gram10_run : box12806_13_gram9_left.bind (run row12806Orientation.signs 23 0x43989375976597539543653275ba93b8937563759765b9436532b7a175ba6375936553b4938484b3b783b1836532) = box12806_13_gram10_run0 :=
  box12806_13_gram10_run0_eq

def box12806_13_gram10 : Tree 12 := .close 23 0x43989375976597539543653275ba93b8937563759765b9436532b7a175ba6375936553b4938484b3b783b1836532
private theorem box12806_13_gram10_checked : box12806_13_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box12806_13_gram10_run (by decide +kernel)

private def box12806_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram9_right.bind (run row12806Orientation.signs 11 0x32a772969753924393b84253b943936553b4938484b3))).map Grid.toRows)
private def box12806_13_gram11_run0 : Option (Grid 12) := box12806_13_gram11_run0Rows.map Grid.ofRows
private theorem box12806_13_gram11_run0_eq : (box12806_13_gram9_right.bind (run row12806Orientation.signs 11 0x32a772969753924393b84253b943936553b4938484b3)) = box12806_13_gram11_run0 := by decide +kernel

private theorem box12806_13_gram11_run : box12806_13_gram9_right.bind (run row12806Orientation.signs 11 0x32a772969753924393b84253b943936553b4938484b3) = box12806_13_gram11_run0 :=
  box12806_13_gram11_run0_eq

def box12806_13_gram11 : Tree 12 := .close 11 0x32a772969753924393b84253b943936553b4938484b3
private theorem box12806_13_gram11_checked : box12806_13_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box12806_13_gram11_run (by decide +kernel)

def box12806_13_gram9 : Tree 12 := .split 45 0x637565326375653263756532324063754253653232406375425365323240425332404253324075ba42bab7a1b2a121a0a154a073659270a851b4a0b4a8b387b3a073a043b7a151ba63a7a3b453b4a354b183b1438143b0434031 3 11 (-174970418260590) box12806_13_gram10 box12806_13_gram11
private theorem box12806_13_gram9_checked : box12806_13_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box12806_13_gram9_run box12806_13_gram9_left_eq box12806_13_gram9_right_eq box12806_13_gram10_checked box12806_13_gram11_checked

private def box12806_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031))).map Grid.toRows)
private def box12806_13_gram12_run0 : Option (Grid 12) := box12806_13_gram12_run0Rows.map Grid.ofRows
private theorem box12806_13_gram12_run0_eq : (box12806_13_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031)) = box12806_13_gram12_run0 := by decide +kernel

private theorem box12806_13_gram12_run : box12806_13_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031) = box12806_13_gram12_run0 :=
  box12806_13_gram12_run0_eq

def box12806_13_gram12 : Tree 12 := .close 4 0x4320403143204031
private theorem box12806_13_gram12_checked : box12806_13_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box12806_13_gram12_run (by decide +kernel)

def box12806_13_gram8 : Tree 12 := .split 6 0x53baa3b453b484b3b783b073 3 4 (49213705954008) box12806_13_gram9 box12806_13_gram12
private theorem box12806_13_gram8_checked : box12806_13_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box12806_13_gram8_run box12806_13_gram8_left_eq box12806_13_gram8_right_eq box12806_13_gram9_checked box12806_13_gram12_checked

def box12806_13_gram4 : Tree 12 := .split 0 0x0 3 11 (-186300274118918) box12806_13_gram5 box12806_13_gram8
private theorem box12806_13_gram4_checked : box12806_13_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box12806_13_gram4_run box12806_13_gram4_left_eq box12806_13_gram4_right_eq box12806_13_gram5_checked box12806_13_gram8_checked

private def box12806_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram3_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_13_gram13_run0 : Option (Grid 12) := box12806_13_gram13_run0Rows.map Grid.ofRows
private theorem box12806_13_gram13_run0_eq : (box12806_13_gram3_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_13_gram13_run0 := by decide +kernel

private theorem box12806_13_gram13_run : box12806_13_gram3_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_13_gram13_run0 :=
  box12806_13_gram13_run0_eq

def box12806_13_gram13 : Tree 12 := .close 2 0x43204031
private theorem box12806_13_gram13_checked : box12806_13_gram13.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box12806_13_gram13_run (by decide +kernel)

def box12806_13_gram3 : Tree 12 := .split 3 0x708387b3b783 3 4 (70745119805688) box12806_13_gram4 box12806_13_gram13
private theorem box12806_13_gram3_checked : box12806_13_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_13_gram3_run box12806_13_gram3_left_eq box12806_13_gram3_right_eq box12806_13_gram4_checked box12806_13_gram13_checked

private theorem box12806_13_gram14_run : box12806_13_gram2_right.bind (run row12806Orientation.signs 0 0x0) = box12806_13_gram2_right :=
  run_from_zero row12806Orientation.signs 0 box12806_13_gram2_right

private def box12806_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram2_right 0 0 3 4 (70745119805688) false).map Grid.toRows)
private def box12806_13_gram14_left : Option (Grid 12) := box12806_13_gram14_leftRows.map Grid.ofRows
private theorem box12806_13_gram14_left_eq : splitChild? row12806Orientation.signs box12806_13_gram2_right 0 0 3 4 (70745119805688) false = box12806_13_gram14_left := by decide +kernel

private def box12806_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram2_right 0 0 3 4 (70745119805688) true).map Grid.toRows)
private def box12806_13_gram14_right : Option (Grid 12) := box12806_13_gram14_rightRows.map Grid.ofRows
private theorem box12806_13_gram14_right_eq : splitChild? row12806Orientation.signs box12806_13_gram2_right 0 0 3 4 (70745119805688) true = box12806_13_gram14_right := by decide +kernel

private def box12806_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram14_left.bind (run row12806Orientation.signs 3 0x53baa3b44031))).map Grid.toRows)
private def box12806_13_gram15_run0 : Option (Grid 12) := box12806_13_gram15_run0Rows.map Grid.ofRows
private theorem box12806_13_gram15_run0_eq : (box12806_13_gram14_left.bind (run row12806Orientation.signs 3 0x53baa3b44031)) = box12806_13_gram15_run0 := by decide +kernel

private theorem box12806_13_gram15_run : box12806_13_gram14_left.bind (run row12806Orientation.signs 3 0x53baa3b44031) = box12806_13_gram15_run0 :=
  box12806_13_gram15_run0_eq

private def box12806_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram15_run0 0 0 3 11 (-140980850685607) false).map Grid.toRows)
private def box12806_13_gram15_left : Option (Grid 12) := box12806_13_gram15_leftRows.map Grid.ofRows
private theorem box12806_13_gram15_left_eq : splitChild? row12806Orientation.signs box12806_13_gram15_run0 0 0 3 11 (-140980850685607) false = box12806_13_gram15_left := by decide +kernel

private def box12806_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram15_run0 0 0 3 11 (-140980850685607) true).map Grid.toRows)
private def box12806_13_gram15_right : Option (Grid 12) := box12806_13_gram15_rightRows.map Grid.ofRows
private theorem box12806_13_gram15_right_eq : splitChild? row12806Orientation.signs box12806_13_gram15_run0 0 0 3 11 (-140980850685607) true = box12806_13_gram15_right := by decide +kernel

private def box12806_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram15_left.bind (run row12806Orientation.signs 3 0xb183814384b3))).map Grid.toRows)
private def box12806_13_gram16_run0 : Option (Grid 12) := box12806_13_gram16_run0Rows.map Grid.ofRows
private theorem box12806_13_gram16_run0_eq : (box12806_13_gram15_left.bind (run row12806Orientation.signs 3 0xb183814384b3)) = box12806_13_gram16_run0 := by decide +kernel

private theorem box12806_13_gram16_run : box12806_13_gram15_left.bind (run row12806Orientation.signs 3 0xb183814384b3) = box12806_13_gram16_run0 :=
  box12806_13_gram16_run0_eq

private def box12806_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram16_run0 0 0 3 4 (49213705954008) false).map Grid.toRows)
private def box12806_13_gram16_left : Option (Grid 12) := box12806_13_gram16_leftRows.map Grid.ofRows
private theorem box12806_13_gram16_left_eq : splitChild? row12806Orientation.signs box12806_13_gram16_run0 0 0 3 4 (49213705954008) false = box12806_13_gram16_left := by decide +kernel

private def box12806_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram16_run0 0 0 3 4 (49213705954008) true).map Grid.toRows)
private def box12806_13_gram16_right : Option (Grid 12) := box12806_13_gram16_rightRows.map Grid.ofRows
private theorem box12806_13_gram16_right_eq : splitChild? row12806Orientation.signs box12806_13_gram16_run0 0 0 3 4 (49213705954008) true = box12806_13_gram16_right := by decide +kernel

private def box12806_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram16_left.bind (run row12806Orientation.signs 10 0x3240213042533240425342ba53b48143b2a14031))).map Grid.toRows)
private def box12806_13_gram17_run0 : Option (Grid 12) := box12806_13_gram17_run0Rows.map Grid.ofRows
private theorem box12806_13_gram17_run0_eq : (box12806_13_gram16_left.bind (run row12806Orientation.signs 10 0x3240213042533240425342ba53b48143b2a14031)) = box12806_13_gram17_run0 := by decide +kernel

private theorem box12806_13_gram17_run : box12806_13_gram16_left.bind (run row12806Orientation.signs 10 0x3240213042533240425342ba53b48143b2a14031) = box12806_13_gram17_run0 :=
  box12806_13_gram17_run0_eq

private def box12806_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram17_run0 0 0 3 11 (-152310706543935) false).map Grid.toRows)
private def box12806_13_gram17_left : Option (Grid 12) := box12806_13_gram17_leftRows.map Grid.ofRows
private theorem box12806_13_gram17_left_eq : splitChild? row12806Orientation.signs box12806_13_gram17_run0 0 0 3 11 (-152310706543935) false = box12806_13_gram17_left := by decide +kernel

private def box12806_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram17_run0 0 0 3 11 (-152310706543935) true).map Grid.toRows)
private def box12806_13_gram17_right : Option (Grid 12) := box12806_13_gram17_rightRows.map Grid.ofRows
private theorem box12806_13_gram17_right_eq : splitChild? row12806Orientation.signs box12806_13_gram17_run0 0 0 3 11 (-152310706543935) true = box12806_13_gram17_right := by decide +kernel

private def box12806_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram17_left.bind (run row12806Orientation.signs 11 0x32a7729697539543924393b8b943a3b453b4938484b3))).map Grid.toRows)
private def box12806_13_gram18_run0 : Option (Grid 12) := box12806_13_gram18_run0Rows.map Grid.ofRows
private theorem box12806_13_gram18_run0_eq : (box12806_13_gram17_left.bind (run row12806Orientation.signs 11 0x32a7729697539543924393b8b943a3b453b4938484b3)) = box12806_13_gram18_run0 := by decide +kernel

private theorem box12806_13_gram18_run : box12806_13_gram17_left.bind (run row12806Orientation.signs 11 0x32a7729697539543924393b8b943a3b453b4938484b3) = box12806_13_gram18_run0 :=
  box12806_13_gram18_run0_eq

def box12806_13_gram18 : Tree 12 := .close 11 0x32a7729697539543924393b8b943a3b453b4938484b3
private theorem box12806_13_gram18_checked : box12806_13_gram18.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box12806_13_gram18_run (by decide +kernel)

private def box12806_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram17_right.bind (run row12806Orientation.signs 15 0x21a7729697539543924393b84253b943938553b421b4938484b3b183b243))).map Grid.toRows)
private def box12806_13_gram19_run0 : Option (Grid 12) := box12806_13_gram19_run0Rows.map Grid.ofRows
private theorem box12806_13_gram19_run0_eq : (box12806_13_gram17_right.bind (run row12806Orientation.signs 15 0x21a7729697539543924393b84253b943938553b421b4938484b3b183b243)) = box12806_13_gram19_run0 := by decide +kernel

private theorem box12806_13_gram19_run : box12806_13_gram17_right.bind (run row12806Orientation.signs 15 0x21a7729697539543924393b84253b943938553b421b4938484b3b183b243) = box12806_13_gram19_run0 :=
  box12806_13_gram19_run0_eq

def box12806_13_gram19 : Tree 12 := .close 15 0x21a7729697539543924393b84253b943938553b421b4938484b3b183b243
private theorem box12806_13_gram19_checked : box12806_13_gram19.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box12806_13_gram19_run (by decide +kernel)

def box12806_13_gram17 : Tree 12 := .split 10 0x3240213042533240425342ba53b48143b2a14031 3 11 (-152310706543935) box12806_13_gram18 box12806_13_gram19
private theorem box12806_13_gram17_checked : box12806_13_gram17.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box12806_13_gram17_run box12806_13_gram17_left_eq box12806_13_gram17_right_eq box12806_13_gram18_checked box12806_13_gram19_checked

private def box12806_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram16_right.bind (run row12806Orientation.signs 4 0x4320403143204031))).map Grid.toRows)
private def box12806_13_gram20_run0 : Option (Grid 12) := box12806_13_gram20_run0Rows.map Grid.ofRows
private theorem box12806_13_gram20_run0_eq : (box12806_13_gram16_right.bind (run row12806Orientation.signs 4 0x4320403143204031)) = box12806_13_gram20_run0 := by decide +kernel

private theorem box12806_13_gram20_run : box12806_13_gram16_right.bind (run row12806Orientation.signs 4 0x4320403143204031) = box12806_13_gram20_run0 :=
  box12806_13_gram20_run0_eq

def box12806_13_gram20 : Tree 12 := .close 4 0x4320403143204031
private theorem box12806_13_gram20_checked : box12806_13_gram20.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box12806_13_gram20_run (by decide +kernel)

def box12806_13_gram16 : Tree 12 := .split 3 0xb183814384b3 3 4 (49213705954008) box12806_13_gram17 box12806_13_gram20
private theorem box12806_13_gram16_checked : box12806_13_gram16.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box12806_13_gram16_run box12806_13_gram16_left_eq box12806_13_gram16_right_eq box12806_13_gram17_checked box12806_13_gram20_checked

private def box12806_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram15_right.bind (run row12806Orientation.signs 22 0x3240213042b5b2434253324042b542bab2a1a154b183817351b487b3b7a151bab7a3b1838143a3b453b484b3))).map Grid.toRows)
private def box12806_13_gram21_run0 : Option (Grid 12) := box12806_13_gram21_run0Rows.map Grid.ofRows
private theorem box12806_13_gram21_run0_eq : (box12806_13_gram15_right.bind (run row12806Orientation.signs 22 0x3240213042b5b2434253324042b542bab2a1a154b183817351b487b3b7a151bab7a3b1838143a3b453b484b3)) = box12806_13_gram21_run0 := by decide +kernel

private theorem box12806_13_gram21_run : box12806_13_gram15_right.bind (run row12806Orientation.signs 22 0x3240213042b5b2434253324042b542bab2a1a154b183817351b487b3b7a151bab7a3b1838143a3b453b484b3) = box12806_13_gram21_run0 :=
  box12806_13_gram21_run0_eq

private def box12806_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram21_run0 0 0 3 4 (49213705954008) false).map Grid.toRows)
private def box12806_13_gram21_left : Option (Grid 12) := box12806_13_gram21_leftRows.map Grid.ofRows
private theorem box12806_13_gram21_left_eq : splitChild? row12806Orientation.signs box12806_13_gram21_run0 0 0 3 4 (49213705954008) false = box12806_13_gram21_left := by decide +kernel

private def box12806_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram21_run0 0 0 3 4 (49213705954008) true).map Grid.toRows)
private def box12806_13_gram21_right : Option (Grid 12) := box12806_13_gram21_rightRows.map Grid.ofRows
private theorem box12806_13_gram21_right_eq : splitChild? row12806Orientation.signs box12806_13_gram21_run0 0 0 3 4 (49213705954008) true = box12806_13_gram21_right := by decide +kernel

private def box12806_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram21_left.bind (run row12806Orientation.signs 32 0x32a7729632b4975395439243a342432132402130321093b8a2b542b553b432b4b943b24340314321402132402130938553b432b4938484b384534253432140213240213042b553b432b421b4b1834253b24381434031))).map Grid.toRows)
private def box12806_13_gram22_run0 : Option (Grid 12) := box12806_13_gram22_run0Rows.map Grid.ofRows
private theorem box12806_13_gram22_run0_eq : (box12806_13_gram21_left.bind (run row12806Orientation.signs 32 0x32a7729632b4975395439243a342432132402130321093b8a2b542b553b432b4b943b24340314321402132402130938553b432b4938484b384534253432140213240213042b553b432b421b4b1834253b24381434031)) = box12806_13_gram22_run0 := by decide +kernel

private def box12806_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram22_run0.bind (run row12806Orientation.signs 11 0x32a7729632b4975395439243a3424321324021303210))).map Grid.toRows)
private def box12806_13_gram22_run32 : Option (Grid 12) := box12806_13_gram22_run32Rows.map Grid.ofRows
private theorem box12806_13_gram22_run32_eq : (box12806_13_gram22_run0.bind (run row12806Orientation.signs 11 0x32a7729632b4975395439243a3424321324021303210)) = box12806_13_gram22_run32 := by decide +kernel

private theorem box12806_13_gram22_run : box12806_13_gram21_left.bind (run row12806Orientation.signs 43 0x32a7729632b4975395439243a342432132402130321093b8a2b542b553b432b4b943b24340314321402132402130938553b432b4938484b384534253432140213240213042b553b432b421b4b1834253b24381434031) = box12806_13_gram22_run32 :=
  run_from_eq row12806Orientation.signs 32 11 0x32a7729632b4975395439243a342432132402130321093b8a2b542b553b432b4b943b24340314321402132402130938553b432b4938484b384534253432140213240213042b553b432b421b4b1834253b24381434031 box12806_13_gram22_run0_eq (box12806_13_gram22_run32_eq)

def box12806_13_gram22 : Tree 12 := .close 43 0x32a7729632b4975395439243a342432132402130321093b8a2b542b553b432b4b943b24340314321402132402130938553b432b4938484b384534253432140213240213042b553b432b421b4b1834253b24381434031
private theorem box12806_13_gram22_checked : box12806_13_gram22.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box12806_13_gram22_run (by decide +kernel)

private def box12806_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram21_right.bind (run row12806Orientation.signs 11 0xb432b2413241423121304320321021b4b243b1434031))).map Grid.toRows)
private def box12806_13_gram23_run0 : Option (Grid 12) := box12806_13_gram23_run0Rows.map Grid.ofRows
private theorem box12806_13_gram23_run0_eq : (box12806_13_gram21_right.bind (run row12806Orientation.signs 11 0xb432b2413241423121304320321021b4b243b1434031)) = box12806_13_gram23_run0 := by decide +kernel

private theorem box12806_13_gram23_run : box12806_13_gram21_right.bind (run row12806Orientation.signs 11 0xb432b2413241423121304320321021b4b243b1434031) = box12806_13_gram23_run0 :=
  box12806_13_gram23_run0_eq

def box12806_13_gram23 : Tree 12 := .close 11 0xb432b2413241423121304320321021b4b243b1434031
private theorem box12806_13_gram23_checked : box12806_13_gram23.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box12806_13_gram23_run (by decide +kernel)

def box12806_13_gram21 : Tree 12 := .split 22 0x3240213042b5b2434253324042b542bab2a1a154b183817351b487b3b7a151bab7a3b1838143a3b453b484b3 3 4 (49213705954008) box12806_13_gram22 box12806_13_gram23
private theorem box12806_13_gram21_checked : box12806_13_gram21.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box12806_13_gram21_run box12806_13_gram21_left_eq box12806_13_gram21_right_eq box12806_13_gram22_checked box12806_13_gram23_checked

def box12806_13_gram15 : Tree 12 := .split 3 0x53baa3b44031 3 11 (-140980850685607) box12806_13_gram16 box12806_13_gram21
private theorem box12806_13_gram15_checked : box12806_13_gram15.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box12806_13_gram15_run box12806_13_gram15_left_eq box12806_13_gram15_right_eq box12806_13_gram16_checked box12806_13_gram21_checked

private def box12806_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram14_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_13_gram24_run0 : Option (Grid 12) := box12806_13_gram24_run0Rows.map Grid.ofRows
private theorem box12806_13_gram24_run0_eq : (box12806_13_gram14_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_13_gram24_run0 := by decide +kernel

private theorem box12806_13_gram24_run : box12806_13_gram14_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_13_gram24_run0 :=
  box12806_13_gram24_run0_eq

def box12806_13_gram24 : Tree 12 := .close 2 0x43204031
private theorem box12806_13_gram24_checked : box12806_13_gram24.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box12806_13_gram24_run (by decide +kernel)

def box12806_13_gram14 : Tree 12 := .split 0 0x0 3 4 (70745119805688) box12806_13_gram15 box12806_13_gram24
private theorem box12806_13_gram14_checked : box12806_13_gram14.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12806_13_gram14_run box12806_13_gram14_left_eq box12806_13_gram14_right_eq box12806_13_gram15_checked box12806_13_gram24_checked

def box12806_13_gram2 : Tree 12 := .split 0 0x0 3 11 (-163640562402262) box12806_13_gram3 box12806_13_gram14
private theorem box12806_13_gram2_checked : box12806_13_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_13_gram2_run box12806_13_gram2_left_eq box12806_13_gram2_right_eq box12806_13_gram3_checked box12806_13_gram14_checked

private def box12806_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram1_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_13_gram25_run0 : Option (Grid 12) := box12806_13_gram25_run0Rows.map Grid.ofRows
private theorem box12806_13_gram25_run0_eq : (box12806_13_gram1_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_13_gram25_run0 := by decide +kernel

private theorem box12806_13_gram25_run : box12806_13_gram1_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_13_gram25_run0 :=
  box12806_13_gram25_run0_eq

def box12806_13_gram25 : Tree 12 := .close 1 0x3041
private theorem box12806_13_gram25_checked : box12806_13_gram25.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box12806_13_gram25_run (by decide +kernel)

def box12806_13_gram1 : Tree 12 := .split 0 0x0 3 4 (113807947509048) box12806_13_gram2 box12806_13_gram25
private theorem box12806_13_gram1_checked : box12806_13_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_13_gram1_run box12806_13_gram1_left_eq box12806_13_gram1_right_eq box12806_13_gram2_checked box12806_13_gram25_checked

private theorem box12806_13_gram26_run : box12806_13_gram0_right.bind (run row12806Orientation.signs 0 0x0) = box12806_13_gram0_right :=
  run_from_zero row12806Orientation.signs 0 box12806_13_gram0_right

private def box12806_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram0_right 0 0 3 4 (108472532860172) false).map Grid.toRows)
private def box12806_13_gram26_left : Option (Grid 12) := box12806_13_gram26_leftRows.map Grid.ofRows
private theorem box12806_13_gram26_left_eq : splitChild? row12806Orientation.signs box12806_13_gram0_right 0 0 3 4 (108472532860172) false = box12806_13_gram26_left := by decide +kernel

private def box12806_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram0_right 0 0 3 4 (108472532860172) true).map Grid.toRows)
private def box12806_13_gram26_right : Option (Grid 12) := box12806_13_gram26_rightRows.map Grid.ofRows
private theorem box12806_13_gram26_right_eq : splitChild? row12806Orientation.signs box12806_13_gram0_right 0 0 3 4 (108472532860172) true = box12806_13_gram26_right := by decide +kernel

private theorem box12806_13_gram27_run : box12806_13_gram26_left.bind (run row12806Orientation.signs 0 0x0) = box12806_13_gram26_left :=
  run_from_zero row12806Orientation.signs 0 box12806_13_gram26_left

private def box12806_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram26_left 0 0 3 11 (-73001715535640) false).map Grid.toRows)
private def box12806_13_gram27_left : Option (Grid 12) := box12806_13_gram27_leftRows.map Grid.ofRows
private theorem box12806_13_gram27_left_eq : splitChild? row12806Orientation.signs box12806_13_gram26_left 0 0 3 11 (-73001715535640) false = box12806_13_gram27_left := by decide +kernel

private def box12806_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram26_left 0 0 3 11 (-73001715535640) true).map Grid.toRows)
private def box12806_13_gram27_right : Option (Grid 12) := box12806_13_gram27_rightRows.map Grid.ofRows
private theorem box12806_13_gram27_right_eq : splitChild? row12806Orientation.signs box12806_13_gram26_left 0 0 3 11 (-73001715535640) true = box12806_13_gram27_right := by decide +kernel

private def box12806_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram27_left.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_13_gram28_run0 : Option (Grid 12) := box12806_13_gram28_run0Rows.map Grid.ofRows
private theorem box12806_13_gram28_run0_eq : (box12806_13_gram27_left.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_13_gram28_run0 := by decide +kernel

private theorem box12806_13_gram28_run : box12806_13_gram27_left.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_13_gram28_run0 :=
  box12806_13_gram28_run0_eq

private def box12806_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram28_run0 0 0 3 4 (68077412481250) false).map Grid.toRows)
private def box12806_13_gram28_left : Option (Grid 12) := box12806_13_gram28_leftRows.map Grid.ofRows
private theorem box12806_13_gram28_left_eq : splitChild? row12806Orientation.signs box12806_13_gram28_run0 0 0 3 4 (68077412481250) false = box12806_13_gram28_left := by decide +kernel

private def box12806_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram28_run0 0 0 3 4 (68077412481250) true).map Grid.toRows)
private def box12806_13_gram28_right : Option (Grid 12) := box12806_13_gram28_rightRows.map Grid.ofRows
private theorem box12806_13_gram28_right_eq : splitChild? row12806Orientation.signs box12806_13_gram28_run0 0 0 3 4 (68077412481250) true = box12806_13_gram28_right := by decide +kernel

private def box12806_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram28_left.bind (run row12806Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12806_13_gram29_run0 : Option (Grid 12) := box12806_13_gram29_run0Rows.map Grid.ofRows
private theorem box12806_13_gram29_run0_eq : (box12806_13_gram28_left.bind (run row12806Orientation.signs 1 0x4031)) = box12806_13_gram29_run0 := by decide +kernel

private theorem box12806_13_gram29_run : box12806_13_gram28_left.bind (run row12806Orientation.signs 1 0x4031) = box12806_13_gram29_run0 :=
  box12806_13_gram29_run0_eq

private def box12806_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram29_run0 0 0 3 11 (-95661427252296) false).map Grid.toRows)
private def box12806_13_gram29_left : Option (Grid 12) := box12806_13_gram29_leftRows.map Grid.ofRows
private theorem box12806_13_gram29_left_eq : splitChild? row12806Orientation.signs box12806_13_gram29_run0 0 0 3 11 (-95661427252296) false = box12806_13_gram29_left := by decide +kernel

private def box12806_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram29_run0 0 0 3 11 (-95661427252296) true).map Grid.toRows)
private def box12806_13_gram29_right : Option (Grid 12) := box12806_13_gram29_rightRows.map Grid.ofRows
private theorem box12806_13_gram29_right_eq : splitChild? row12806Orientation.signs box12806_13_gram29_run0 0 0 3 11 (-95661427252296) true = box12806_13_gram29_right := by decide +kernel

private def box12806_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram29_left.bind (run row12806Orientation.signs 20 0x40b3b043b04242b1b241403140212130432032b44253b243324042b542bab2a1b183814353b484b3))).map Grid.toRows)
private def box12806_13_gram30_run0 : Option (Grid 12) := box12806_13_gram30_run0Rows.map Grid.ofRows
private theorem box12806_13_gram30_run0_eq : (box12806_13_gram29_left.bind (run row12806Orientation.signs 20 0x40b3b043b04242b1b241403140212130432032b44253b243324042b542bab2a1b183814353b484b3)) = box12806_13_gram30_run0 := by decide +kernel

private theorem box12806_13_gram30_run : box12806_13_gram29_left.bind (run row12806Orientation.signs 20 0x40b3b043b04242b1b241403140212130432032b44253b243324042b542bab2a1b183814353b484b3) = box12806_13_gram30_run0 :=
  box12806_13_gram30_run0_eq

def box12806_13_gram30 : Tree 12 := .close 20 0x40b3b043b04242b1b241403140212130432032b44253b243324042b542bab2a1b183814353b484b3
private theorem box12806_13_gram30_checked : box12806_13_gram30.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box12806_13_gram30_run (by decide +kernel)

private def box12806_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram29_right.bind (run row12806Orientation.signs 5 0xb2a151bab183814384b3))).map Grid.toRows)
private def box12806_13_gram31_run0 : Option (Grid 12) := box12806_13_gram31_run0Rows.map Grid.ofRows
private theorem box12806_13_gram31_run0_eq : (box12806_13_gram29_right.bind (run row12806Orientation.signs 5 0xb2a151bab183814384b3)) = box12806_13_gram31_run0 := by decide +kernel

private theorem box12806_13_gram31_run : box12806_13_gram29_right.bind (run row12806Orientation.signs 5 0xb2a151bab183814384b3) = box12806_13_gram31_run0 :=
  box12806_13_gram31_run0_eq

private def box12806_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram31_run0 0 0 3 4 (47879852291789) false).map Grid.toRows)
private def box12806_13_gram31_left : Option (Grid 12) := box12806_13_gram31_leftRows.map Grid.ofRows
private theorem box12806_13_gram31_left_eq : splitChild? row12806Orientation.signs box12806_13_gram31_run0 0 0 3 4 (47879852291789) false = box12806_13_gram31_left := by decide +kernel

private def box12806_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram31_run0 0 0 3 4 (47879852291789) true).map Grid.toRows)
private def box12806_13_gram31_right : Option (Grid 12) := box12806_13_gram31_rightRows.map Grid.ofRows
private theorem box12806_13_gram31_right_eq : splitChild? row12806Orientation.signs box12806_13_gram31_run0 0 0 3 4 (47879852291789) true = box12806_13_gram31_right := by decide +kernel

private def box12806_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram31_left.bind (run row12806Orientation.signs 9 0x312032b421b44253b2a142ba53b4b1838143))).map Grid.toRows)
private def box12806_13_gram32_run0 : Option (Grid 12) := box12806_13_gram32_run0Rows.map Grid.ofRows
private theorem box12806_13_gram32_run0_eq : (box12806_13_gram31_left.bind (run row12806Orientation.signs 9 0x312032b421b44253b2a142ba53b4b1838143)) = box12806_13_gram32_run0 := by decide +kernel

private theorem box12806_13_gram32_run : box12806_13_gram31_left.bind (run row12806Orientation.signs 9 0x312032b421b44253b2a142ba53b4b1838143) = box12806_13_gram32_run0 :=
  box12806_13_gram32_run0_eq

def box12806_13_gram32 : Tree 12 := .close 9 0x312032b421b44253b2a142ba53b4b1838143
private theorem box12806_13_gram32_checked : box12806_13_gram32.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box12806_13_gram32_run (by decide +kernel)

private def box12806_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram31_right.bind (run row12806Orientation.signs 2 0x43b55341))).map Grid.toRows)
private def box12806_13_gram33_run0 : Option (Grid 12) := box12806_13_gram33_run0Rows.map Grid.ofRows
private theorem box12806_13_gram33_run0_eq : (box12806_13_gram31_right.bind (run row12806Orientation.signs 2 0x43b55341)) = box12806_13_gram33_run0 := by decide +kernel

private theorem box12806_13_gram33_run : box12806_13_gram31_right.bind (run row12806Orientation.signs 2 0x43b55341) = box12806_13_gram33_run0 :=
  box12806_13_gram33_run0_eq

def box12806_13_gram33 : Tree 12 := .close 2 0x43b55341
private theorem box12806_13_gram33_checked : box12806_13_gram33.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box12806_13_gram33_run (by decide +kernel)

def box12806_13_gram31 : Tree 12 := .split 5 0xb2a151bab183814384b3 3 4 (47879852291789) box12806_13_gram32 box12806_13_gram33
private theorem box12806_13_gram31_checked : box12806_13_gram31.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box12806_13_gram31_run box12806_13_gram31_left_eq box12806_13_gram31_right_eq box12806_13_gram32_checked box12806_13_gram33_checked

def box12806_13_gram29 : Tree 12 := .split 1 0x4031 3 11 (-95661427252296) box12806_13_gram30 box12806_13_gram31
private theorem box12806_13_gram29_checked : box12806_13_gram29.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box12806_13_gram29_run box12806_13_gram29_left_eq box12806_13_gram29_right_eq box12806_13_gram30_checked box12806_13_gram31_checked

private def box12806_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram28_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_13_gram34_run0 : Option (Grid 12) := box12806_13_gram34_run0Rows.map Grid.ofRows
private theorem box12806_13_gram34_run0_eq : (box12806_13_gram28_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_13_gram34_run0 := by decide +kernel

private theorem box12806_13_gram34_run : box12806_13_gram28_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_13_gram34_run0 :=
  box12806_13_gram34_run0_eq

def box12806_13_gram34 : Tree 12 := .close 2 0x43204031
private theorem box12806_13_gram34_checked : box12806_13_gram34.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box12806_13_gram34_run (by decide +kernel)

def box12806_13_gram28 : Tree 12 := .split 2 0x53baa3b4 3 4 (68077412481250) box12806_13_gram29 box12806_13_gram34
private theorem box12806_13_gram28_checked : box12806_13_gram28.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box12806_13_gram28_run box12806_13_gram28_left_eq box12806_13_gram28_right_eq box12806_13_gram29_checked box12806_13_gram34_checked

private def box12806_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram27_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_13_gram35_run0 : Option (Grid 12) := box12806_13_gram35_run0Rows.map Grid.ofRows
private theorem box12806_13_gram35_run0_eq : (box12806_13_gram27_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_13_gram35_run0 := by decide +kernel

private theorem box12806_13_gram35_run : box12806_13_gram27_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_13_gram35_run0 :=
  box12806_13_gram35_run0_eq

private def box12806_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram35_run0 0 0 3 4 (68077412481250) false).map Grid.toRows)
private def box12806_13_gram35_left : Option (Grid 12) := box12806_13_gram35_leftRows.map Grid.ofRows
private theorem box12806_13_gram35_left_eq : splitChild? row12806Orientation.signs box12806_13_gram35_run0 0 0 3 4 (68077412481250) false = box12806_13_gram35_left := by decide +kernel

private def box12806_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_13_gram35_run0 0 0 3 4 (68077412481250) true).map Grid.toRows)
private def box12806_13_gram35_right : Option (Grid 12) := box12806_13_gram35_rightRows.map Grid.ofRows
private theorem box12806_13_gram35_right_eq : splitChild? row12806Orientation.signs box12806_13_gram35_run0 0 0 3 4 (68077412481250) true = box12806_13_gram35_right := by decide +kernel

private def box12806_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram35_left.bind (run row12806Orientation.signs 15 0x42b3b243324042b5b243321042bab24321a042baa0b4b243b043a0414031))).map Grid.toRows)
private def box12806_13_gram36_run0 : Option (Grid 12) := box12806_13_gram36_run0Rows.map Grid.ofRows
private theorem box12806_13_gram36_run0_eq : (box12806_13_gram35_left.bind (run row12806Orientation.signs 15 0x42b3b243324042b5b243321042bab24321a042baa0b4b243b043a0414031)) = box12806_13_gram36_run0 := by decide +kernel

private theorem box12806_13_gram36_run : box12806_13_gram35_left.bind (run row12806Orientation.signs 15 0x42b3b243324042b5b243321042bab24321a042baa0b4b243b043a0414031) = box12806_13_gram36_run0 :=
  box12806_13_gram36_run0_eq

def box12806_13_gram36 : Tree 12 := .close 15 0x42b3b243324042b5b243321042bab24321a042baa0b4b243b043a0414031
private theorem box12806_13_gram36_checked : box12806_13_gram36.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box12806_13_gram36_run (by decide +kernel)

private def box12806_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram35_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031))).map Grid.toRows)
private def box12806_13_gram37_run0 : Option (Grid 12) := box12806_13_gram37_run0Rows.map Grid.ofRows
private theorem box12806_13_gram37_run0_eq : (box12806_13_gram35_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031)) = box12806_13_gram37_run0 := by decide +kernel

private theorem box12806_13_gram37_run : box12806_13_gram35_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031) = box12806_13_gram37_run0 :=
  box12806_13_gram37_run0_eq

def box12806_13_gram37 : Tree 12 := .close 4 0x10b4b143b0434031
private theorem box12806_13_gram37_checked : box12806_13_gram37.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box12806_13_gram37_run (by decide +kernel)

def box12806_13_gram35 : Tree 12 := .split 1 0xb083 3 4 (68077412481250) box12806_13_gram36 box12806_13_gram37
private theorem box12806_13_gram35_checked : box12806_13_gram35.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box12806_13_gram35_run box12806_13_gram35_left_eq box12806_13_gram35_right_eq box12806_13_gram36_checked box12806_13_gram37_checked

def box12806_13_gram27 : Tree 12 := .split 0 0x0 3 11 (-73001715535640) box12806_13_gram28 box12806_13_gram35
private theorem box12806_13_gram27_checked : box12806_13_gram27.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box12806_13_gram27_run box12806_13_gram27_left_eq box12806_13_gram27_right_eq box12806_13_gram28_checked box12806_13_gram35_checked

private def box12806_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_13_gram26_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_13_gram38_run0 : Option (Grid 12) := box12806_13_gram38_run0Rows.map Grid.ofRows
private theorem box12806_13_gram38_run0_eq : (box12806_13_gram26_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_13_gram38_run0 := by decide +kernel

private theorem box12806_13_gram38_run : box12806_13_gram26_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_13_gram38_run0 :=
  box12806_13_gram38_run0_eq

def box12806_13_gram38 : Tree 12 := .close 1 0x3041
private theorem box12806_13_gram38_checked : box12806_13_gram38.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box12806_13_gram38_run (by decide +kernel)

def box12806_13_gram26 : Tree 12 := .split 0 0x0 3 4 (108472532860172) box12806_13_gram27 box12806_13_gram38
private theorem box12806_13_gram26_checked : box12806_13_gram26.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12806_13_gram26_run box12806_13_gram26_left_eq box12806_13_gram26_right_eq box12806_13_gram27_checked box12806_13_gram38_checked

def box12806_13_gram0 : Tree 12 := .split 8 0x3210213032102130321021304295b1a4 3 11 (-118321138968951) box12806_13_gram1 box12806_13_gram26
private theorem box12806_13_gram0_checked : box12806_13_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_13_start = true :=
  Tree.checkToFrom_split_eq box12806_13_gram0_run box12806_13_gram0_left_eq box12806_13_gram0_right_eq box12806_13_gram1_checked box12806_13_gram26_checked

def box12806_13 : CoherenceTree 12 := .box box12806_13_gram0

theorem box12806_13_checked : box12806_13.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12806_13_gram0)
    box12806_13_start_eq box12806_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
