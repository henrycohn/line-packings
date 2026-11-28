module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34500 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34500_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34500Pattern row34500Cuts (194647598996347, 195077464062342)))).map Grid.toRows)
private def box34500_1_start : Option (Grid 11) := box34500_1_startRows.map Grid.ofRows
private theorem box34500_1_start_eq : (some (angleStart row34500Pattern row34500Cuts (194647598996347, 195077464062342))) = box34500_1_start := by decide +kernel

private def box34500_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_start.bind (run row34500Orientation.signs 7 0xa165549350939153904360413210))).map Grid.toRows)
private def box34500_1_gram0_run0 : Option (Grid 11) := box34500_1_gram0_run0Rows.map Grid.ofRows
private theorem box34500_1_gram0_run0_eq : (box34500_1_start.bind (run row34500Orientation.signs 7 0xa165549350939153904360413210)) = box34500_1_gram0_run0 := by decide +kernel

private theorem box34500_1_gram0_run : box34500_1_start.bind (run row34500Orientation.signs 7 0xa165549350939153904360413210) = box34500_1_gram0_run0 :=
  box34500_1_gram0_run0_eq

private def box34500_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram0_run0 0 0 0 7 (91405350363414) false).map Grid.toRows)
private def box34500_1_gram0_left : Option (Grid 11) := box34500_1_gram0_leftRows.map Grid.ofRows
private theorem box34500_1_gram0_left_eq : splitChild? row34500Orientation.signs box34500_1_gram0_run0 0 0 0 7 (91405350363414) false = box34500_1_gram0_left := by decide +kernel

private def box34500_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram0_run0 0 0 0 7 (91405350363414) true).map Grid.toRows)
private def box34500_1_gram0_right : Option (Grid 11) := box34500_1_gram0_rightRows.map Grid.ofRows
private theorem box34500_1_gram0_right_eq : splitChild? row34500Orientation.signs box34500_1_gram0_run0 0 0 0 7 (91405350363414) true = box34500_1_gram0_right := by decide +kernel

private def box34500_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram0_left.bind (run row34500Orientation.signs 2 0x91309072))).map Grid.toRows)
private def box34500_1_gram1_run0 : Option (Grid 11) := box34500_1_gram1_run0Rows.map Grid.ofRows
private theorem box34500_1_gram1_run0_eq : (box34500_1_gram0_left.bind (run row34500Orientation.signs 2 0x91309072)) = box34500_1_gram1_run0 := by decide +kernel

private theorem box34500_1_gram1_run : box34500_1_gram0_left.bind (run row34500Orientation.signs 2 0x91309072) = box34500_1_gram1_run0 :=
  box34500_1_gram1_run0_eq

private def box34500_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram1_run0 0 0 4 7 (-91405350363414) false).map Grid.toRows)
private def box34500_1_gram1_left : Option (Grid 11) := box34500_1_gram1_leftRows.map Grid.ofRows
private theorem box34500_1_gram1_left_eq : splitChild? row34500Orientation.signs box34500_1_gram1_run0 0 0 4 7 (-91405350363414) false = box34500_1_gram1_left := by decide +kernel

private def box34500_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram1_run0 0 0 4 7 (-91405350363414) true).map Grid.toRows)
private def box34500_1_gram1_right : Option (Grid 11) := box34500_1_gram1_rightRows.map Grid.ofRows
private theorem box34500_1_gram1_right_eq : splitChild? row34500Orientation.signs box34500_1_gram1_run0 0 0 4 7 (-91405350363414) true = box34500_1_gram1_right := by decide +kernel

private def box34500_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram1_left.bind (run row34500Orientation.signs 2 0x70947490))).map Grid.toRows)
private def box34500_1_gram2_run0 : Option (Grid 11) := box34500_1_gram2_run0Rows.map Grid.ofRows
private theorem box34500_1_gram2_run0_eq : (box34500_1_gram1_left.bind (run row34500Orientation.signs 2 0x70947490)) = box34500_1_gram2_run0 := by decide +kernel

private theorem box34500_1_gram2_run : box34500_1_gram1_left.bind (run row34500Orientation.signs 2 0x70947490) = box34500_1_gram2_run0 :=
  box34500_1_gram2_run0_eq

def box34500_1_gram2 : Tree 11 := .close 2 0x70947490
private theorem box34500_1_gram2_checked : box34500_1_gram2.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box34500_1_gram2_run (by decide +kernel)

private def box34500_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram1_right.bind (run row34500Orientation.signs 1 0x7490))).map Grid.toRows)
private def box34500_1_gram3_run0 : Option (Grid 11) := box34500_1_gram3_run0Rows.map Grid.ofRows
private theorem box34500_1_gram3_run0_eq : (box34500_1_gram1_right.bind (run row34500Orientation.signs 1 0x7490)) = box34500_1_gram3_run0 := by decide +kernel

private theorem box34500_1_gram3_run : box34500_1_gram1_right.bind (run row34500Orientation.signs 1 0x7490) = box34500_1_gram3_run0 :=
  box34500_1_gram3_run0_eq

private def box34500_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram3_run0 0 0 0 7 (39569293513950) false).map Grid.toRows)
private def box34500_1_gram3_left : Option (Grid 11) := box34500_1_gram3_leftRows.map Grid.ofRows
private theorem box34500_1_gram3_left_eq : splitChild? row34500Orientation.signs box34500_1_gram3_run0 0 0 0 7 (39569293513950) false = box34500_1_gram3_left := by decide +kernel

private def box34500_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram3_run0 0 0 0 7 (39569293513950) true).map Grid.toRows)
private def box34500_1_gram3_right : Option (Grid 11) := box34500_1_gram3_rightRows.map Grid.ofRows
private theorem box34500_1_gram3_right_eq : splitChild? row34500Orientation.signs box34500_1_gram3_run0 0 0 0 7 (39569293513950) true = box34500_1_gram3_right := by decide +kernel

private def box34500_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram3_left.bind (run row34500Orientation.signs 8 0x706476216021213074107195327075407340714071307320))).map Grid.toRows)
private def box34500_1_gram4_run0 : Option (Grid 11) := box34500_1_gram4_run0Rows.map Grid.ofRows
private theorem box34500_1_gram4_run0_eq : (box34500_1_gram3_left.bind (run row34500Orientation.signs 8 0x706476216021213074107195327075407340714071307320)) = box34500_1_gram4_run0 := by decide +kernel

private def box34500_1_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram4_run0.bind (run row34500Orientation.signs 4 0x7064762160212130))).map Grid.toRows)
private def box34500_1_gram4_run8 : Option (Grid 11) := box34500_1_gram4_run8Rows.map Grid.ofRows
private theorem box34500_1_gram4_run8_eq : (box34500_1_gram4_run0.bind (run row34500Orientation.signs 4 0x7064762160212130)) = box34500_1_gram4_run8 := by decide +kernel

private theorem box34500_1_gram4_run : box34500_1_gram3_left.bind (run row34500Orientation.signs 12 0x706476216021213074107195327075407340714071307320) = box34500_1_gram4_run8 :=
  run_from_eq row34500Orientation.signs 8 4 0x706476216021213074107195327075407340714071307320 box34500_1_gram4_run0_eq (box34500_1_gram4_run8_eq)

def box34500_1_gram4 : Tree 11 := .close 12 0x706476216021213074107195327075407340714071307320
private theorem box34500_1_gram4_checked : box34500_1_gram4.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box34500_1_gram4_run (by decide +kernel)

private def box34500_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram3_right.bind (run row34500Orientation.signs 8 0x8290984082303210809390729281904198709130213032108043907284702130927480737490427032707340))).map Grid.toRows)
private def box34500_1_gram5_run0 : Option (Grid 11) := box34500_1_gram5_run0Rows.map Grid.ofRows
private theorem box34500_1_gram5_run0_eq : (box34500_1_gram3_right.bind (run row34500Orientation.signs 8 0x8290984082303210809390729281904198709130213032108043907284702130927480737490427032707340)) = box34500_1_gram5_run0 := by decide +kernel

private def box34500_1_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram5_run0.bind (run row34500Orientation.signs 8 0x82909840823032108093907292819041987091302130321080439072))).map Grid.toRows)
private def box34500_1_gram5_run8 : Option (Grid 11) := box34500_1_gram5_run8Rows.map Grid.ofRows
private theorem box34500_1_gram5_run8_eq : (box34500_1_gram5_run0.bind (run row34500Orientation.signs 8 0x82909840823032108093907292819041987091302130321080439072)) = box34500_1_gram5_run8 := by decide +kernel

private def box34500_1_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram5_run8.bind (run row34500Orientation.signs 6 0x829098408230321080939072))).map Grid.toRows)
private def box34500_1_gram5_run16 : Option (Grid 11) := box34500_1_gram5_run16Rows.map Grid.ofRows
private theorem box34500_1_gram5_run16_eq : (box34500_1_gram5_run8.bind (run row34500Orientation.signs 6 0x829098408230321080939072)) = box34500_1_gram5_run16 := by decide +kernel

private theorem box34500_1_gram5_run : box34500_1_gram3_right.bind (run row34500Orientation.signs 22 0x8290984082303210809390729281904198709130213032108043907284702130927480737490427032707340) = box34500_1_gram5_run16 :=
  run_from_eq row34500Orientation.signs 8 14 0x8290984082303210809390729281904198709130213032108043907284702130927480737490427032707340 box34500_1_gram5_run0_eq (run_from_eq row34500Orientation.signs 8 6 0x82909840823032108093907292819041987091302130321080439072 box34500_1_gram5_run8_eq (box34500_1_gram5_run16_eq))

def box34500_1_gram5 : Tree 11 := .close 22 0x8290984082303210809390729281904198709130213032108043907284702130927480737490427032707340
private theorem box34500_1_gram5_checked : box34500_1_gram5.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box34500_1_gram5_run (by decide +kernel)

def box34500_1_gram3 : Tree 11 := .split 1 0x7490 0 7 (39569293513950) box34500_1_gram4 box34500_1_gram5
private theorem box34500_1_gram3_checked : box34500_1_gram3.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box34500_1_gram3_run box34500_1_gram3_left_eq box34500_1_gram3_right_eq box34500_1_gram4_checked box34500_1_gram5_checked

def box34500_1_gram1 : Tree 11 := .split 2 0x91309072 4 7 (-91405350363414) box34500_1_gram2 box34500_1_gram3
private theorem box34500_1_gram1_checked : box34500_1_gram1.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box34500_1_gram1_run box34500_1_gram1_left_eq box34500_1_gram1_right_eq box34500_1_gram2_checked box34500_1_gram3_checked

private theorem box34500_1_gram6_run : box34500_1_gram0_right.bind (run row34500Orientation.signs 0 0x0) = box34500_1_gram0_right :=
  run_from_zero row34500Orientation.signs 0 box34500_1_gram0_right

private def box34500_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram0_right 0 0 4 7 (-91405350363414) false).map Grid.toRows)
private def box34500_1_gram6_left : Option (Grid 11) := box34500_1_gram6_leftRows.map Grid.ofRows
private theorem box34500_1_gram6_left_eq : splitChild? row34500Orientation.signs box34500_1_gram0_right 0 0 4 7 (-91405350363414) false = box34500_1_gram6_left := by decide +kernel

private def box34500_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram0_right 0 0 4 7 (-91405350363414) true).map Grid.toRows)
private def box34500_1_gram6_right : Option (Grid 11) := box34500_1_gram6_rightRows.map Grid.ofRows
private theorem box34500_1_gram6_right_eq : splitChild? row34500Orientation.signs box34500_1_gram0_right 0 0 4 7 (-91405350363414) true = box34500_1_gram6_right := by decide +kernel

private theorem box34500_1_gram7_run : box34500_1_gram6_left.bind (run row34500Orientation.signs 0 0x0) = box34500_1_gram6_left :=
  run_from_zero row34500Orientation.signs 0 box34500_1_gram6_left

private def box34500_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram6_left 0 0 0 7 (143241407212878) false).map Grid.toRows)
private def box34500_1_gram7_left : Option (Grid 11) := box34500_1_gram7_leftRows.map Grid.ofRows
private theorem box34500_1_gram7_left_eq : splitChild? row34500Orientation.signs box34500_1_gram6_left 0 0 0 7 (143241407212878) false = box34500_1_gram7_left := by decide +kernel

private def box34500_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram6_left 0 0 0 7 (143241407212878) true).map Grid.toRows)
private def box34500_1_gram7_right : Option (Grid 11) := box34500_1_gram7_rightRows.map Grid.ofRows
private theorem box34500_1_gram7_right_eq : splitChild? row34500Orientation.signs box34500_1_gram6_left 0 0 0 7 (143241407212878) true = box34500_1_gram7_right := by decide +kernel

private def box34500_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram7_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_1_gram8_run0 : Option (Grid 11) := box34500_1_gram8_run0Rows.map Grid.ofRows
private theorem box34500_1_gram8_run0_eq : (box34500_1_gram7_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_1_gram8_run0 := by decide +kernel

private theorem box34500_1_gram8_run : box34500_1_gram7_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_1_gram8_run0 :=
  box34500_1_gram8_run0_eq

private def box34500_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram8_run0 0 0 4 7 (-143241407212878) false).map Grid.toRows)
private def box34500_1_gram8_left : Option (Grid 11) := box34500_1_gram8_leftRows.map Grid.ofRows
private theorem box34500_1_gram8_left_eq : splitChild? row34500Orientation.signs box34500_1_gram8_run0 0 0 4 7 (-143241407212878) false = box34500_1_gram8_left := by decide +kernel

private def box34500_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram8_run0 0 0 4 7 (-143241407212878) true).map Grid.toRows)
private def box34500_1_gram8_right : Option (Grid 11) := box34500_1_gram8_rightRows.map Grid.ofRows
private theorem box34500_1_gram8_right_eq : splitChild? row34500Orientation.signs box34500_1_gram8_run0 0 0 4 7 (-143241407212878) true = box34500_1_gram8_right := by decide +kernel

private def box34500_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram8_left.bind (run row34500Orientation.signs 8 0x9074907274909087987575939273807332707340))).map Grid.toRows)
private def box34500_1_gram9_run0 : Option (Grid 11) := box34500_1_gram9_run0Rows.map Grid.ofRows
private theorem box34500_1_gram9_run0_eq : (box34500_1_gram8_left.bind (run row34500Orientation.signs 8 0x9074907274909087987575939273807332707340)) = box34500_1_gram9_run0 := by decide +kernel

private def box34500_1_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram9_run0.bind (run row34500Orientation.signs 2 0x90749072))).map Grid.toRows)
private def box34500_1_gram9_run8 : Option (Grid 11) := box34500_1_gram9_run8Rows.map Grid.ofRows
private theorem box34500_1_gram9_run8_eq : (box34500_1_gram9_run0.bind (run row34500Orientation.signs 2 0x90749072)) = box34500_1_gram9_run8 := by decide +kernel

private theorem box34500_1_gram9_run : box34500_1_gram8_left.bind (run row34500Orientation.signs 10 0x9074907274909087987575939273807332707340) = box34500_1_gram9_run8 :=
  run_from_eq row34500Orientation.signs 8 2 0x9074907274909087987575939273807332707340 box34500_1_gram9_run0_eq (box34500_1_gram9_run8_eq)

def box34500_1_gram9 : Tree 11 := .close 10 0x9074907274909087987575939273807332707340
private theorem box34500_1_gram9_checked : box34500_1_gram9.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box34500_1_gram9_run (by decide +kernel)

private def box34500_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram8_right.bind (run row34500Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box34500_1_gram10_run0 : Option (Grid 11) := box34500_1_gram10_run0Rows.map Grid.ofRows
private theorem box34500_1_gram10_run0_eq : (box34500_1_gram8_right.bind (run row34500Orientation.signs 2 0x70949074)) = box34500_1_gram10_run0 := by decide +kernel

private theorem box34500_1_gram10_run : box34500_1_gram8_right.bind (run row34500Orientation.signs 2 0x70949074) = box34500_1_gram10_run0 :=
  box34500_1_gram10_run0_eq

def box34500_1_gram10 : Tree 11 := .close 2 0x70949074
private theorem box34500_1_gram10_checked : box34500_1_gram10.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box34500_1_gram10_run (by decide +kernel)

def box34500_1_gram8 : Tree 11 := .split 1 0x9072 4 7 (-143241407212878) box34500_1_gram9 box34500_1_gram10
private theorem box34500_1_gram8_checked : box34500_1_gram8.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box34500_1_gram8_run box34500_1_gram8_left_eq box34500_1_gram8_right_eq box34500_1_gram9_checked box34500_1_gram10_checked

private def box34500_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram7_right.bind (run row34500Orientation.signs 8 0x607276206072762060727620607273407320))).map Grid.toRows)
private def box34500_1_gram11_run0 : Option (Grid 11) := box34500_1_gram11_run0Rows.map Grid.ofRows
private theorem box34500_1_gram11_run0_eq : (box34500_1_gram7_right.bind (run row34500Orientation.signs 8 0x607276206072762060727620607273407320)) = box34500_1_gram11_run0 := by decide +kernel

private def box34500_1_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram11_run0.bind (run row34500Orientation.signs 1 0x6072))).map Grid.toRows)
private def box34500_1_gram11_run8 : Option (Grid 11) := box34500_1_gram11_run8Rows.map Grid.ofRows
private theorem box34500_1_gram11_run8_eq : (box34500_1_gram11_run0.bind (run row34500Orientation.signs 1 0x6072)) = box34500_1_gram11_run8 := by decide +kernel

private theorem box34500_1_gram11_run : box34500_1_gram7_right.bind (run row34500Orientation.signs 9 0x607276206072762060727620607273407320) = box34500_1_gram11_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x607276206072762060727620607273407320 box34500_1_gram11_run0_eq (box34500_1_gram11_run8_eq)

private def box34500_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram11_run8 0 0 4 7 (-143241407212878) false).map Grid.toRows)
private def box34500_1_gram11_left : Option (Grid 11) := box34500_1_gram11_leftRows.map Grid.ofRows
private theorem box34500_1_gram11_left_eq : splitChild? row34500Orientation.signs box34500_1_gram11_run8 0 0 4 7 (-143241407212878) false = box34500_1_gram11_left := by decide +kernel

private def box34500_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram11_run8 0 0 4 7 (-143241407212878) true).map Grid.toRows)
private def box34500_1_gram11_right : Option (Grid 11) := box34500_1_gram11_rightRows.map Grid.ofRows
private theorem box34500_1_gram11_right_eq : splitChild? row34500Orientation.signs box34500_1_gram11_run8 0 0 4 7 (-143241407212878) true = box34500_1_gram11_right := by decide +kernel

private def box34500_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram11_left.bind (run row34500Orientation.signs 8 0x967292617690967021609640614076209087987580436072706285718471713071a5769475937340))).map Grid.toRows)
private def box34500_1_gram12_run0 : Option (Grid 11) := box34500_1_gram12_run0Rows.map Grid.ofRows
private theorem box34500_1_gram12_run0_eq : (box34500_1_gram11_left.bind (run row34500Orientation.signs 8 0x967292617690967021609640614076209087987580436072706285718471713071a5769475937340)) = box34500_1_gram12_run0 := by decide +kernel

private def box34500_1_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram12_run0.bind (run row34500Orientation.signs 8 0x967292617690967021609640614076209087987580436072))).map Grid.toRows)
private def box34500_1_gram12_run8 : Option (Grid 11) := box34500_1_gram12_run8Rows.map Grid.ofRows
private theorem box34500_1_gram12_run8_eq : (box34500_1_gram12_run0.bind (run row34500Orientation.signs 8 0x967292617690967021609640614076209087987580436072)) = box34500_1_gram12_run8 := by decide +kernel

private def box34500_1_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram12_run8.bind (run row34500Orientation.signs 4 0x9672926176909670))).map Grid.toRows)
private def box34500_1_gram12_run16 : Option (Grid 11) := box34500_1_gram12_run16Rows.map Grid.ofRows
private theorem box34500_1_gram12_run16_eq : (box34500_1_gram12_run8.bind (run row34500Orientation.signs 4 0x9672926176909670)) = box34500_1_gram12_run16 := by decide +kernel

private theorem box34500_1_gram12_run : box34500_1_gram11_left.bind (run row34500Orientation.signs 20 0x967292617690967021609640614076209087987580436072706285718471713071a5769475937340) = box34500_1_gram12_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0x967292617690967021609640614076209087987580436072706285718471713071a5769475937340 box34500_1_gram12_run0_eq (run_from_eq row34500Orientation.signs 8 4 0x967292617690967021609640614076209087987580436072 box34500_1_gram12_run8_eq (box34500_1_gram12_run16_eq))

def box34500_1_gram12 : Tree 11 := .close 20 0x967292617690967021609640614076209087987580436072706285718471713071a5769475937340
private theorem box34500_1_gram12_checked : box34500_1_gram12.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box34500_1_gram12_run (by decide +kernel)

private def box34500_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram11_right.bind (run row34500Orientation.signs 4 0x7594719460727620))).map Grid.toRows)
private def box34500_1_gram13_run0 : Option (Grid 11) := box34500_1_gram13_run0Rows.map Grid.ofRows
private theorem box34500_1_gram13_run0_eq : (box34500_1_gram11_right.bind (run row34500Orientation.signs 4 0x7594719460727620)) = box34500_1_gram13_run0 := by decide +kernel

private theorem box34500_1_gram13_run : box34500_1_gram11_right.bind (run row34500Orientation.signs 4 0x7594719460727620) = box34500_1_gram13_run0 :=
  box34500_1_gram13_run0_eq

private def box34500_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram13_run0 0 0 0 7 (169159435637610) false).map Grid.toRows)
private def box34500_1_gram13_left : Option (Grid 11) := box34500_1_gram13_leftRows.map Grid.ofRows
private theorem box34500_1_gram13_left_eq : splitChild? row34500Orientation.signs box34500_1_gram13_run0 0 0 0 7 (169159435637610) false = box34500_1_gram13_left := by decide +kernel

private def box34500_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram13_run0 0 0 0 7 (169159435637610) true).map Grid.toRows)
private def box34500_1_gram13_right : Option (Grid 11) := box34500_1_gram13_rightRows.map Grid.ofRows
private theorem box34500_1_gram13_right_eq : splitChild? row34500Orientation.signs box34500_1_gram13_run0 0 0 0 7 (169159435637610) true = box34500_1_gram13_right := by decide +kernel

private def box34500_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram13_left.bind (run row34500Orientation.signs 8 0x709490749054504354717593734071407130))).map Grid.toRows)
private def box34500_1_gram14_run0 : Option (Grid 11) := box34500_1_gram14_run0Rows.map Grid.ofRows
private theorem box34500_1_gram14_run0_eq : (box34500_1_gram13_left.bind (run row34500Orientation.signs 8 0x709490749054504354717593734071407130)) = box34500_1_gram14_run0 := by decide +kernel

private def box34500_1_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram14_run0.bind (run row34500Orientation.signs 1 0x7094))).map Grid.toRows)
private def box34500_1_gram14_run8 : Option (Grid 11) := box34500_1_gram14_run8Rows.map Grid.ofRows
private theorem box34500_1_gram14_run8_eq : (box34500_1_gram14_run0.bind (run row34500Orientation.signs 1 0x7094)) = box34500_1_gram14_run8 := by decide +kernel

private theorem box34500_1_gram14_run : box34500_1_gram13_left.bind (run row34500Orientation.signs 9 0x709490749054504354717593734071407130) = box34500_1_gram14_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x709490749054504354717593734071407130 box34500_1_gram14_run0_eq (box34500_1_gram14_run8_eq)

def box34500_1_gram14 : Tree 11 := .close 9 0x709490749054504354717593734071407130
private theorem box34500_1_gram14_checked : box34500_1_gram14.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box34500_1_gram14_run (by decide +kernel)

private def box34500_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram13_right.bind (run row34500Orientation.signs 8 0x817686a576a571a561a5a162a781a281857165718271a761a261762165a885a686a5a165719486718571657176212130917696747593327073407140713076207320))).map Grid.toRows)
private def box34500_1_gram15_run0 : Option (Grid 11) := box34500_1_gram15_run0Rows.map Grid.ofRows
private theorem box34500_1_gram15_run0_eq : (box34500_1_gram13_right.bind (run row34500Orientation.signs 8 0x817686a576a571a561a5a162a781a281857165718271a761a261762165a885a686a5a165719486718571657176212130917696747593327073407140713076207320)) = box34500_1_gram15_run0 := by decide +kernel

private def box34500_1_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram15_run0.bind (run row34500Orientation.signs 8 0x817686a576a571a561a5a162a781a281857165718271a761a261762165a885a686a5a1657194867185716571762121309176))).map Grid.toRows)
private def box34500_1_gram15_run8 : Option (Grid 11) := box34500_1_gram15_run8Rows.map Grid.ofRows
private theorem box34500_1_gram15_run8_eq : (box34500_1_gram15_run0.bind (run row34500Orientation.signs 8 0x817686a576a571a561a5a162a781a281857165718271a761a261762165a885a686a5a1657194867185716571762121309176)) = box34500_1_gram15_run8 := by decide +kernel

private def box34500_1_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram15_run8.bind (run row34500Orientation.signs 8 0x817686a576a571a561a5a162a781a281857165718271a761a261762165a885a686a5))).map Grid.toRows)
private def box34500_1_gram15_run16 : Option (Grid 11) := box34500_1_gram15_run16Rows.map Grid.ofRows
private theorem box34500_1_gram15_run16_eq : (box34500_1_gram15_run8.bind (run row34500Orientation.signs 8 0x817686a576a571a561a5a162a781a281857165718271a761a261762165a885a686a5)) = box34500_1_gram15_run16 := by decide +kernel

private def box34500_1_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram15_run16.bind (run row34500Orientation.signs 8 0x817686a576a571a561a5a162a781a2818571))).map Grid.toRows)
private def box34500_1_gram15_run24 : Option (Grid 11) := box34500_1_gram15_run24Rows.map Grid.ofRows
private theorem box34500_1_gram15_run24_eq : (box34500_1_gram15_run16.bind (run row34500Orientation.signs 8 0x817686a576a571a561a5a162a781a2818571)) = box34500_1_gram15_run24 := by decide +kernel

private def box34500_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram15_run24.bind (run row34500Orientation.signs 1 0x8176))).map Grid.toRows)
private def box34500_1_gram15_run32 : Option (Grid 11) := box34500_1_gram15_run32Rows.map Grid.ofRows
private theorem box34500_1_gram15_run32_eq : (box34500_1_gram15_run24.bind (run row34500Orientation.signs 1 0x8176)) = box34500_1_gram15_run32 := by decide +kernel

private theorem box34500_1_gram15_run : box34500_1_gram13_right.bind (run row34500Orientation.signs 33 0x817686a576a571a561a5a162a781a281857165718271a761a261762165a885a686a5a165719486718571657176212130917696747593327073407140713076207320) = box34500_1_gram15_run32 :=
  run_from_eq row34500Orientation.signs 8 25 0x817686a576a571a561a5a162a781a281857165718271a761a261762165a885a686a5a165719486718571657176212130917696747593327073407140713076207320 box34500_1_gram15_run0_eq (run_from_eq row34500Orientation.signs 8 17 0x817686a576a571a561a5a162a781a281857165718271a761a261762165a885a686a5a1657194867185716571762121309176 box34500_1_gram15_run8_eq (run_from_eq row34500Orientation.signs 8 9 0x817686a576a571a561a5a162a781a281857165718271a761a261762165a885a686a5 box34500_1_gram15_run16_eq (run_from_eq row34500Orientation.signs 8 1 0x817686a576a571a561a5a162a781a2818571 box34500_1_gram15_run24_eq (box34500_1_gram15_run32_eq))))

def box34500_1_gram15 : Tree 11 := .close 33 0x817686a576a571a561a5a162a781a281857165718271a761a261762165a885a686a5a165719486718571657176212130917696747593327073407140713076207320
private theorem box34500_1_gram15_checked : box34500_1_gram15.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box34500_1_gram15_run (by decide +kernel)

def box34500_1_gram13 : Tree 11 := .split 4 0x7594719460727620 0 7 (169159435637610) box34500_1_gram14 box34500_1_gram15
private theorem box34500_1_gram13_checked : box34500_1_gram13.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box34500_1_gram13_run box34500_1_gram13_left_eq box34500_1_gram13_right_eq box34500_1_gram14_checked box34500_1_gram15_checked

def box34500_1_gram11 : Tree 11 := .split 9 0x607276206072762060727620607273407320 4 7 (-143241407212878) box34500_1_gram12 box34500_1_gram13
private theorem box34500_1_gram11_checked : box34500_1_gram11.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box34500_1_gram11_run box34500_1_gram11_left_eq box34500_1_gram11_right_eq box34500_1_gram12_checked box34500_1_gram13_checked

def box34500_1_gram7 : Tree 11 := .split 0 0x0 0 7 (143241407212878) box34500_1_gram8 box34500_1_gram11
private theorem box34500_1_gram7_checked : box34500_1_gram7.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box34500_1_gram7_run box34500_1_gram7_left_eq box34500_1_gram7_right_eq box34500_1_gram8_checked box34500_1_gram11_checked

private theorem box34500_1_gram16_run : box34500_1_gram6_right.bind (run row34500Orientation.signs 0 0x0) = box34500_1_gram6_right :=
  run_from_zero row34500Orientation.signs 0 box34500_1_gram6_right

private def box34500_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram6_right 0 0 0 7 (143241407212878) false).map Grid.toRows)
private def box34500_1_gram16_left : Option (Grid 11) := box34500_1_gram16_leftRows.map Grid.ofRows
private theorem box34500_1_gram16_left_eq : splitChild? row34500Orientation.signs box34500_1_gram6_right 0 0 0 7 (143241407212878) false = box34500_1_gram16_left := by decide +kernel

private def box34500_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram6_right 0 0 0 7 (143241407212878) true).map Grid.toRows)
private def box34500_1_gram16_right : Option (Grid 11) := box34500_1_gram16_rightRows.map Grid.ofRows
private theorem box34500_1_gram16_right_eq : splitChild? row34500Orientation.signs box34500_1_gram6_right 0 0 0 7 (143241407212878) true = box34500_1_gram16_right := by decide +kernel

private def box34500_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram16_left.bind (run row34500Orientation.signs 4 0x9072927442707130))).map Grid.toRows)
private def box34500_1_gram17_run0 : Option (Grid 11) := box34500_1_gram17_run0Rows.map Grid.ofRows
private theorem box34500_1_gram17_run0_eq : (box34500_1_gram16_left.bind (run row34500Orientation.signs 4 0x9072927442707130)) = box34500_1_gram17_run0 := by decide +kernel

private theorem box34500_1_gram17_run : box34500_1_gram16_left.bind (run row34500Orientation.signs 4 0x9072927442707130) = box34500_1_gram17_run0 :=
  box34500_1_gram17_run0_eq

private def box34500_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram17_run0 0 0 4 7 (-39569293513950) false).map Grid.toRows)
private def box34500_1_gram17_left : Option (Grid 11) := box34500_1_gram17_leftRows.map Grid.ofRows
private theorem box34500_1_gram17_left_eq : splitChild? row34500Orientation.signs box34500_1_gram17_run0 0 0 4 7 (-39569293513950) false = box34500_1_gram17_left := by decide +kernel

private def box34500_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram17_run0 0 0 4 7 (-39569293513950) true).map Grid.toRows)
private def box34500_1_gram17_right : Option (Grid 11) := box34500_1_gram17_rightRows.map Grid.ofRows
private theorem box34500_1_gram17_right_eq : splitChild? row34500Orientation.signs box34500_1_gram17_run0 0 0 4 7 (-39569293513950) true = box34500_1_gram17_right := by decide +kernel

private def box34500_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram17_left.bind (run row34500Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box34500_1_gram18_run0 : Option (Grid 11) := box34500_1_gram18_run0Rows.map Grid.ofRows
private theorem box34500_1_gram18_run0_eq : (box34500_1_gram17_left.bind (run row34500Orientation.signs 2 0x70949074)) = box34500_1_gram18_run0 := by decide +kernel

private theorem box34500_1_gram18_run : box34500_1_gram17_left.bind (run row34500Orientation.signs 2 0x70949074) = box34500_1_gram18_run0 :=
  box34500_1_gram18_run0_eq

def box34500_1_gram18 : Tree 11 := .close 2 0x70949074
private theorem box34500_1_gram18_checked : box34500_1_gram18.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box34500_1_gram18_run (by decide +kernel)

private def box34500_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram17_right.bind (run row34500Orientation.signs 8 0xa983a982a3529832539152918271a2618261a9513290928021809870934091406140913052103210a186607450938043907286718271762160212180847082709274804384718041847042707140))).map Grid.toRows)
private def box34500_1_gram19_run0 : Option (Grid 11) := box34500_1_gram19_run0Rows.map Grid.ofRows
private theorem box34500_1_gram19_run0_eq : (box34500_1_gram17_right.bind (run row34500Orientation.signs 8 0xa983a982a3529832539152918271a2618261a9513290928021809870934091406140913052103210a186607450938043907286718271762160212180847082709274804384718041847042707140)) = box34500_1_gram19_run0 := by decide +kernel

private def box34500_1_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram19_run0.bind (run row34500Orientation.signs 8 0xa983a982a3529832539152918271a2618261a9513290928021809870934091406140913052103210a1866074509380439072867182717621602121808470))).map Grid.toRows)
private def box34500_1_gram19_run8 : Option (Grid 11) := box34500_1_gram19_run8Rows.map Grid.ofRows
private theorem box34500_1_gram19_run8_eq : (box34500_1_gram19_run0.bind (run row34500Orientation.signs 8 0xa983a982a3529832539152918271a2618261a9513290928021809870934091406140913052103210a1866074509380439072867182717621602121808470)) = box34500_1_gram19_run8 := by decide +kernel

private def box34500_1_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram19_run8.bind (run row34500Orientation.signs 8 0xa983a982a3529832539152918271a2618261a9513290928021809870934091406140913052103210a18660745093))).map Grid.toRows)
private def box34500_1_gram19_run16 : Option (Grid 11) := box34500_1_gram19_run16Rows.map Grid.ofRows
private theorem box34500_1_gram19_run16_eq : (box34500_1_gram19_run8.bind (run row34500Orientation.signs 8 0xa983a982a3529832539152918271a2618261a9513290928021809870934091406140913052103210a18660745093)) = box34500_1_gram19_run16 := by decide +kernel

private def box34500_1_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram19_run16.bind (run row34500Orientation.signs 8 0xa983a982a3529832539152918271a2618261a95132909280218098709340))).map Grid.toRows)
private def box34500_1_gram19_run24 : Option (Grid 11) := box34500_1_gram19_run24Rows.map Grid.ofRows
private theorem box34500_1_gram19_run24_eq : (box34500_1_gram19_run16.bind (run row34500Orientation.signs 8 0xa983a982a3529832539152918271a2618261a95132909280218098709340)) = box34500_1_gram19_run24 := by decide +kernel

private def box34500_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram19_run24.bind (run row34500Orientation.signs 7 0xa983a982a3529832539152918271))).map Grid.toRows)
private def box34500_1_gram19_run32 : Option (Grid 11) := box34500_1_gram19_run32Rows.map Grid.ofRows
private theorem box34500_1_gram19_run32_eq : (box34500_1_gram19_run24.bind (run row34500Orientation.signs 7 0xa983a982a3529832539152918271)) = box34500_1_gram19_run32 := by decide +kernel

private theorem box34500_1_gram19_run : box34500_1_gram17_right.bind (run row34500Orientation.signs 39 0xa983a982a3529832539152918271a2618261a9513290928021809870934091406140913052103210a186607450938043907286718271762160212180847082709274804384718041847042707140) = box34500_1_gram19_run32 :=
  run_from_eq row34500Orientation.signs 8 31 0xa983a982a3529832539152918271a2618261a9513290928021809870934091406140913052103210a186607450938043907286718271762160212180847082709274804384718041847042707140 box34500_1_gram19_run0_eq (run_from_eq row34500Orientation.signs 8 23 0xa983a982a3529832539152918271a2618261a9513290928021809870934091406140913052103210a1866074509380439072867182717621602121808470 box34500_1_gram19_run8_eq (run_from_eq row34500Orientation.signs 8 15 0xa983a982a3529832539152918271a2618261a9513290928021809870934091406140913052103210a18660745093 box34500_1_gram19_run16_eq (run_from_eq row34500Orientation.signs 8 7 0xa983a982a3529832539152918271a2618261a95132909280218098709340 box34500_1_gram19_run24_eq (box34500_1_gram19_run32_eq))))

def box34500_1_gram19 : Tree 11 := .close 39 0xa983a982a3529832539152918271a2618261a9513290928021809870934091406140913052103210a186607450938043907286718271762160212180847082709274804384718041847042707140
private theorem box34500_1_gram19_checked : box34500_1_gram19.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box34500_1_gram19_run (by decide +kernel)

def box34500_1_gram17 : Tree 11 := .split 4 0x9072927442707130 4 7 (-39569293513950) box34500_1_gram18 box34500_1_gram19
private theorem box34500_1_gram17_checked : box34500_1_gram17.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box34500_1_gram17_run box34500_1_gram17_left_eq box34500_1_gram17_right_eq box34500_1_gram18_checked box34500_1_gram19_checked

private def box34500_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram16_right.bind (run row34500Orientation.signs 2 0x71307320))).map Grid.toRows)
private def box34500_1_gram20_run0 : Option (Grid 11) := box34500_1_gram20_run0Rows.map Grid.ofRows
private theorem box34500_1_gram20_run0_eq : (box34500_1_gram16_right.bind (run row34500Orientation.signs 2 0x71307320)) = box34500_1_gram20_run0 := by decide +kernel

private theorem box34500_1_gram20_run : box34500_1_gram16_right.bind (run row34500Orientation.signs 2 0x71307320) = box34500_1_gram20_run0 :=
  box34500_1_gram20_run0_eq

private def box34500_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram20_run0 0 0 4 7 (-39569293513950) false).map Grid.toRows)
private def box34500_1_gram20_left : Option (Grid 11) := box34500_1_gram20_leftRows.map Grid.ofRows
private theorem box34500_1_gram20_left_eq : splitChild? row34500Orientation.signs box34500_1_gram20_run0 0 0 4 7 (-39569293513950) false = box34500_1_gram20_left := by decide +kernel

private def box34500_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram20_run0 0 0 4 7 (-39569293513950) true).map Grid.toRows)
private def box34500_1_gram20_right : Option (Grid 11) := box34500_1_gram20_rightRows.map Grid.ofRows
private theorem box34500_1_gram20_right_eq : splitChild? row34500Orientation.signs box34500_1_gram20_run0 0 0 4 7 (-39569293513950) true = box34500_1_gram20_right := by decide +kernel

private theorem box34500_1_gram21_run : box34500_1_gram20_left.bind (run row34500Orientation.signs 0 0x0) = box34500_1_gram20_left :=
  run_from_zero row34500Orientation.signs 0 box34500_1_gram20_left

private def box34500_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram20_left 0 0 0 7 (169159435637610) false).map Grid.toRows)
private def box34500_1_gram21_left : Option (Grid 11) := box34500_1_gram21_leftRows.map Grid.ofRows
private theorem box34500_1_gram21_left_eq : splitChild? row34500Orientation.signs box34500_1_gram20_left 0 0 0 7 (169159435637610) false = box34500_1_gram21_left := by decide +kernel

private def box34500_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_1_gram20_left 0 0 0 7 (169159435637610) true).map Grid.toRows)
private def box34500_1_gram21_right : Option (Grid 11) := box34500_1_gram21_rightRows.map Grid.ofRows
private theorem box34500_1_gram21_right_eq : splitChild? row34500Orientation.signs box34500_1_gram20_left 0 0 0 7 (169159435637610) true = box34500_1_gram21_right := by decide +kernel

private def box34500_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram21_left.bind (run row34500Orientation.signs 4 0x4097907292744270))).map Grid.toRows)
private def box34500_1_gram22_run0 : Option (Grid 11) := box34500_1_gram22_run0Rows.map Grid.ofRows
private theorem box34500_1_gram22_run0_eq : (box34500_1_gram21_left.bind (run row34500Orientation.signs 4 0x4097907292744270)) = box34500_1_gram22_run0 := by decide +kernel

private theorem box34500_1_gram22_run : box34500_1_gram21_left.bind (run row34500Orientation.signs 4 0x4097907292744270) = box34500_1_gram22_run0 :=
  box34500_1_gram22_run0_eq

def box34500_1_gram22 : Tree 11 := .close 4 0x4097907292744270
private theorem box34500_1_gram22_checked : box34500_1_gram22.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box34500_1_gram22_run (by decide +kernel)

private def box34500_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram21_right.bind (run row34500Orientation.signs 8 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a18690748072607286718271904121607640917460748043607276819176719496747620917696746074807360727642847142707340714071307320))).map Grid.toRows)
private def box34500_1_gram23_run0 : Option (Grid 11) := box34500_1_gram23_run0Rows.map Grid.ofRows
private theorem box34500_1_gram23_run0_eq : (box34500_1_gram21_right.bind (run row34500Orientation.signs 8 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a18690748072607286718271904121607640917460748043607276819176719496747620917696746074807360727642847142707340714071307320)) = box34500_1_gram23_run0 := by decide +kernel

private def box34500_1_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram23_run0.bind (run row34500Orientation.signs 8 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a186907480726072867182719041216076409174607480436072768191767194967476209176967460748073))).map Grid.toRows)
private def box34500_1_gram23_run8 : Option (Grid 11) := box34500_1_gram23_run8Rows.map Grid.ofRows
private theorem box34500_1_gram23_run8_eq : (box34500_1_gram23_run0.bind (run row34500Orientation.signs 8 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a186907480726072867182719041216076409174607480436072768191767194967476209176967460748073)) = box34500_1_gram23_run8 := by decide +kernel

private def box34500_1_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram23_run8.bind (run row34500Orientation.signs 8 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a1869074807260728671827190412160764091746074804360727681))).map Grid.toRows)
private def box34500_1_gram23_run16 : Option (Grid 11) := box34500_1_gram23_run16Rows.map Grid.ofRows
private theorem box34500_1_gram23_run16_eq : (box34500_1_gram23_run8.bind (run row34500Orientation.signs 8 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a1869074807260728671827190412160764091746074804360727681)) = box34500_1_gram23_run16 := by decide +kernel

private def box34500_1_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram23_run16.bind (run row34500Orientation.signs 8 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a18690748072607286718271))).map Grid.toRows)
private def box34500_1_gram23_run24 : Option (Grid 11) := box34500_1_gram23_run24Rows.map Grid.ofRows
private theorem box34500_1_gram23_run24_eq : (box34500_1_gram23_run16.bind (run row34500Orientation.signs 8 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a18690748072607286718271)) = box34500_1_gram23_run24 := by decide +kernel

private def box34500_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram23_run24.bind (run row34500Orientation.signs 8 0x81a686a561a5a16565938543549186718471749096407640934063409140))).map Grid.toRows)
private def box34500_1_gram23_run32 : Option (Grid 11) := box34500_1_gram23_run32Rows.map Grid.ofRows
private theorem box34500_1_gram23_run32_eq : (box34500_1_gram23_run24.bind (run row34500Orientation.signs 8 0x81a686a561a5a16565938543549186718471749096407640934063409140)) = box34500_1_gram23_run32 := by decide +kernel

private def box34500_1_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram23_run32.bind (run row34500Orientation.signs 7 0x81a686a561a5a165659385435491))).map Grid.toRows)
private def box34500_1_gram23_run40 : Option (Grid 11) := box34500_1_gram23_run40Rows.map Grid.ofRows
private theorem box34500_1_gram23_run40_eq : (box34500_1_gram23_run32.bind (run row34500Orientation.signs 7 0x81a686a561a5a165659385435491)) = box34500_1_gram23_run40 := by decide +kernel

private theorem box34500_1_gram23_run : box34500_1_gram21_right.bind (run row34500Orientation.signs 47 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a18690748072607286718271904121607640917460748043607276819176719496747620917696746074807360727642847142707340714071307320) = box34500_1_gram23_run40 :=
  run_from_eq row34500Orientation.signs 8 39 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a18690748072607286718271904121607640917460748043607276819176719496747620917696746074807360727642847142707340714071307320 box34500_1_gram23_run0_eq (run_from_eq row34500Orientation.signs 8 31 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a186907480726072867182719041216076409174607480436072768191767194967476209176967460748073 box34500_1_gram23_run8_eq (run_from_eq row34500Orientation.signs 8 23 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a1869074807260728671827190412160764091746074804360727681 box34500_1_gram23_run16_eq (run_from_eq row34500Orientation.signs 8 15 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a18690748072607286718271 box34500_1_gram23_run24_eq (run_from_eq row34500Orientation.signs 8 7 0x81a686a561a5a16565938543549186718471749096407640934063409140 box34500_1_gram23_run32_eq (box34500_1_gram23_run40_eq)))))

def box34500_1_gram23 : Tree 11 := .close 47 0x81a686a561a5a1656593854354918671847174909640764093406340914084306310a18690748072607286718271904121607640917460748043607276819176719496747620917696746074807360727642847142707340714071307320
private theorem box34500_1_gram23_checked : box34500_1_gram23.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box34500_1_gram23_run (by decide +kernel)

def box34500_1_gram21 : Tree 11 := .split 0 0x0 0 7 (169159435637610) box34500_1_gram22 box34500_1_gram23
private theorem box34500_1_gram21_checked : box34500_1_gram21.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box34500_1_gram21_run box34500_1_gram21_left_eq box34500_1_gram21_right_eq box34500_1_gram22_checked box34500_1_gram23_checked

private def box34500_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram20_right.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261216096406174607490726072764063407620927460746072764242707140))).map Grid.toRows)
private def box34500_1_gram24_run0 : Option (Grid 11) := box34500_1_gram24_run0Rows.map Grid.ofRows
private theorem box34500_1_gram24_run0_eq : (box34500_1_gram20_right.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261216096406174607490726072764063407620927460746072764242707140)) = box34500_1_gram24_run0 := by decide +kernel

private def box34500_1_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram24_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2612160964061746074907260727640))).map Grid.toRows)
private def box34500_1_gram24_run8 : Option (Grid 11) := box34500_1_gram24_run8Rows.map Grid.ofRows
private theorem box34500_1_gram24_run8_eq : (box34500_1_gram24_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2612160964061746074907260727640)) = box34500_1_gram24_run8 := by decide +kernel

private def box34500_1_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_1_gram24_run8.bind (run row34500Orientation.signs 4 0x61a56593a1828271))).map Grid.toRows)
private def box34500_1_gram24_run16 : Option (Grid 11) := box34500_1_gram24_run16Rows.map Grid.ofRows
private theorem box34500_1_gram24_run16_eq : (box34500_1_gram24_run8.bind (run row34500Orientation.signs 4 0x61a56593a1828271)) = box34500_1_gram24_run16 := by decide +kernel

private theorem box34500_1_gram24_run : box34500_1_gram20_right.bind (run row34500Orientation.signs 20 0x61a56593a1828271a261216096406174607490726072764063407620927460746072764242707140) = box34500_1_gram24_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0x61a56593a1828271a261216096406174607490726072764063407620927460746072764242707140 box34500_1_gram24_run0_eq (run_from_eq row34500Orientation.signs 8 4 0x61a56593a1828271a2612160964061746074907260727640 box34500_1_gram24_run8_eq (box34500_1_gram24_run16_eq))

def box34500_1_gram24 : Tree 11 := .close 20 0x61a56593a1828271a261216096406174607490726072764063407620927460746072764242707140
private theorem box34500_1_gram24_checked : box34500_1_gram24.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box34500_1_gram24_run (by decide +kernel)

def box34500_1_gram20 : Tree 11 := .split 2 0x71307320 4 7 (-39569293513950) box34500_1_gram21 box34500_1_gram24
private theorem box34500_1_gram20_checked : box34500_1_gram20.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box34500_1_gram20_run box34500_1_gram20_left_eq box34500_1_gram20_right_eq box34500_1_gram21_checked box34500_1_gram24_checked

def box34500_1_gram16 : Tree 11 := .split 0 0x0 0 7 (143241407212878) box34500_1_gram17 box34500_1_gram20
private theorem box34500_1_gram16_checked : box34500_1_gram16.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box34500_1_gram16_run box34500_1_gram16_left_eq box34500_1_gram16_right_eq box34500_1_gram17_checked box34500_1_gram20_checked

def box34500_1_gram6 : Tree 11 := .split 0 0x0 4 7 (-91405350363414) box34500_1_gram7 box34500_1_gram16
private theorem box34500_1_gram6_checked : box34500_1_gram6.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box34500_1_gram6_run box34500_1_gram6_left_eq box34500_1_gram6_right_eq box34500_1_gram7_checked box34500_1_gram16_checked

def box34500_1_gram0 : Tree 11 := .split 7 0xa165549350939153904360413210 0 7 (91405350363414) box34500_1_gram1 box34500_1_gram6
private theorem box34500_1_gram0_checked : box34500_1_gram0.checkToFrom row34500Orientation.signs (fun _ => false) box34500_1_start = true :=
  Tree.checkToFrom_split_eq box34500_1_gram0_run box34500_1_gram0_left_eq box34500_1_gram0_right_eq box34500_1_gram1_checked box34500_1_gram6_checked

def box34500_1 : CoherenceTree 11 := .box box34500_1_gram0

theorem box34500_1_checked : box34500_1.withAngles row34500Pattern row34500Orientation.signs row34500Cuts
    (fun _ _ => false) (194647598996347, 195077464062342) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34500Pattern) (s := row34500Orientation.signs) (cuts := row34500Cuts)
    (finish := (fun _ _ => false)) (b := (194647598996347, 195077464062342)) (t := box34500_1_gram0)
    box34500_1_start_eq box34500_1_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
