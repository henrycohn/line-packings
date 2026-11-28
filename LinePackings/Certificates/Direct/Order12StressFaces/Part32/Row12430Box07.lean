module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12430 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12430_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12430Pattern row12430Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12430_7_start : Option (Grid 12) := box12430_7_startRows.map Grid.ofRows
private theorem box12430_7_start_eq : (some (angleStart row12430Pattern row12430Cuts (206373934487043, 206743370393976))) = box12430_7_start := by decide +kernel

private def box12430_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_start.bind (run row12430Orientation.signs 3 0x213074ba3270))).map Grid.toRows)
private def box12430_7_gram0_run0 : Option (Grid 12) := box12430_7_gram0_run0Rows.map Grid.ofRows
private theorem box12430_7_gram0_run0_eq : (box12430_7_start.bind (run row12430Orientation.signs 3 0x213074ba3270)) = box12430_7_gram0_run0 := by decide +kernel

private theorem box12430_7_gram0_run : box12430_7_start.bind (run row12430Orientation.signs 3 0x213074ba3270) = box12430_7_gram0_run0 :=
  box12430_7_gram0_run0_eq

private def box12430_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram0_run0 0 0 3 4 (104235779372519) false).map Grid.toRows)
private def box12430_7_gram0_left : Option (Grid 12) := box12430_7_gram0_leftRows.map Grid.ofRows
private theorem box12430_7_gram0_left_eq : splitChild? row12430Orientation.signs box12430_7_gram0_run0 0 0 3 4 (104235779372519) false = box12430_7_gram0_left := by decide +kernel

private def box12430_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram0_run0 0 0 3 4 (104235779372519) true).map Grid.toRows)
private def box12430_7_gram0_right : Option (Grid 12) := box12430_7_gram0_rightRows.map Grid.ofRows
private theorem box12430_7_gram0_right_eq : splitChild? row12430Orientation.signs box12430_7_gram0_run0 0 0 3 4 (104235779372519) true = box12430_7_gram0_right := by decide +kernel

private theorem box12430_7_gram1_run : box12430_7_gram0_left.bind (run row12430Orientation.signs 0 0x0) = box12430_7_gram0_left :=
  run_from_zero row12430Orientation.signs 0 box12430_7_gram0_left

private def box12430_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram0_left 0 0 4 7 (-128729686645062) false).map Grid.toRows)
private def box12430_7_gram1_left : Option (Grid 12) := box12430_7_gram1_leftRows.map Grid.ofRows
private theorem box12430_7_gram1_left_eq : splitChild? row12430Orientation.signs box12430_7_gram0_left 0 0 4 7 (-128729686645062) false = box12430_7_gram1_left := by decide +kernel

private def box12430_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram0_left 0 0 4 7 (-128729686645062) true).map Grid.toRows)
private def box12430_7_gram1_right : Option (Grid 12) := box12430_7_gram1_rightRows.map Grid.ofRows
private theorem box12430_7_gram1_right_eq : splitChild? row12430Orientation.signs box12430_7_gram0_left 0 0 4 7 (-128729686645062) true = box12430_7_gram1_right := by decide +kernel

private theorem box12430_7_gram2_run : box12430_7_gram1_left.bind (run row12430Orientation.signs 0 0x0) = box12430_7_gram1_left :=
  run_from_zero row12430Orientation.signs 0 box12430_7_gram1_left

private def box12430_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram1_left 0 0 3 4 (62691190422649) false).map Grid.toRows)
private def box12430_7_gram2_left : Option (Grid 12) := box12430_7_gram2_leftRows.map Grid.ofRows
private theorem box12430_7_gram2_left_eq : splitChild? row12430Orientation.signs box12430_7_gram1_left 0 0 3 4 (62691190422649) false = box12430_7_gram2_left := by decide +kernel

private def box12430_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram1_left 0 0 3 4 (62691190422649) true).map Grid.toRows)
private def box12430_7_gram2_right : Option (Grid 12) := box12430_7_gram2_rightRows.map Grid.ofRows
private theorem box12430_7_gram2_right_eq : splitChild? row12430Orientation.signs box12430_7_gram1_left 0 0 3 4 (62691190422649) true = box12430_7_gram2_right := by decide +kernel

private theorem box12430_7_gram3_run : box12430_7_gram2_left.bind (run row12430Orientation.signs 0 0x0) = box12430_7_gram2_left :=
  run_from_zero row12430Orientation.signs 0 box12430_7_gram2_left

private def box12430_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram2_left 0 0 4 7 (-167736528519519) false).map Grid.toRows)
private def box12430_7_gram3_left : Option (Grid 12) := box12430_7_gram3_leftRows.map Grid.ofRows
private theorem box12430_7_gram3_left_eq : splitChild? row12430Orientation.signs box12430_7_gram2_left 0 0 4 7 (-167736528519519) false = box12430_7_gram3_left := by decide +kernel

private def box12430_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram2_left 0 0 4 7 (-167736528519519) true).map Grid.toRows)
private def box12430_7_gram3_right : Option (Grid 12) := box12430_7_gram3_rightRows.map Grid.ofRows
private theorem box12430_7_gram3_right_eq : splitChild? row12430Orientation.signs box12430_7_gram2_left 0 0 4 7 (-167736528519519) true = box12430_7_gram3_right := by decide +kernel

private def box12430_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram3_left.bind (run row12430Orientation.signs 32 0x31203297219792a6a276a2b57695a97597a474939743a54395439143b27193b8b19853b743a7a597a397b97597a471a4a394a194b374b17491747493819397439543914393b843a7b975b9a497a4a394a953974393b8b975a5b497a4a354a951b47551a4a574b37451749741))).map Grid.toRows)
private def box12430_7_gram4_run0 : Option (Grid 12) := box12430_7_gram4_run0Rows.map Grid.ofRows
private theorem box12430_7_gram4_run0_eq : (box12430_7_gram3_left.bind (run row12430Orientation.signs 32 0x31203297219792a6a276a2b57695a97597a474939743a54395439143b27193b8b19853b743a7a597a397b97597a471a4a394a194b374b17491747493819397439543914393b843a7b975b9a497a4a394a953974393b8b975a5b497a4a354a951b47551a4a574b37451749741)) = box12430_7_gram4_run0 := by decide +kernel

private def box12430_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram4_run0.bind (run row12430Orientation.signs 22 0x31203297219792a6a276a2b57695a97597a474939743a54395439143b27193b8b19853b743a7a597a397b975))).map Grid.toRows)
private def box12430_7_gram4_run32 : Option (Grid 12) := box12430_7_gram4_run32Rows.map Grid.ofRows
private theorem box12430_7_gram4_run32_eq : (box12430_7_gram4_run0.bind (run row12430Orientation.signs 22 0x31203297219792a6a276a2b57695a97597a474939743a54395439143b27193b8b19853b743a7a597a397b975)) = box12430_7_gram4_run32 := by decide +kernel

private theorem box12430_7_gram4_run : box12430_7_gram3_left.bind (run row12430Orientation.signs 54 0x31203297219792a6a276a2b57695a97597a474939743a54395439143b27193b8b19853b743a7a597a397b97597a471a4a394a194b374b17491747493819397439543914393b843a7b975b9a497a4a394a953974393b8b975a5b497a4a354a951b47551a4a574b37451749741) = box12430_7_gram4_run32 :=
  run_from_eq row12430Orientation.signs 32 22 0x31203297219792a6a276a2b57695a97597a474939743a54395439143b27193b8b19853b743a7a597a397b97597a471a4a394a194b374b17491747493819397439543914393b843a7b975b9a497a4a394a953974393b8b975a5b497a4a354a951b47551a4a574b37451749741 box12430_7_gram4_run0_eq (box12430_7_gram4_run32_eq)

def box12430_7_gram4 : Tree 12 := .close 54 0x31203297219792a6a276a2b57695a97597a474939743a54395439143b27193b8b19853b743a7a597a397b97597a471a4a394a194b374b17491747493819397439543914393b843a7b975b9a497a4a394a953974393b8b975a5b497a4a354a951b47551a4a574b37451749741
private theorem box12430_7_gram4_checked : box12430_7_gram4.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box12430_7_gram4_run (by decide +kernel)

private def box12430_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram3_right.bind (run row12430Orientation.signs 4 0xa965a5b4b475a574))).map Grid.toRows)
private def box12430_7_gram5_run0 : Option (Grid 12) := box12430_7_gram5_run0Rows.map Grid.ofRows
private theorem box12430_7_gram5_run0_eq : (box12430_7_gram3_right.bind (run row12430Orientation.signs 4 0xa965a5b4b475a574)) = box12430_7_gram5_run0 := by decide +kernel

private theorem box12430_7_gram5_run : box12430_7_gram3_right.bind (run row12430Orientation.signs 4 0xa965a5b4b475a574) = box12430_7_gram5_run0 :=
  box12430_7_gram5_run0_eq

private def box12430_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram5_run0 0 0 3 4 (41918895947714) false).map Grid.toRows)
private def box12430_7_gram5_left : Option (Grid 12) := box12430_7_gram5_leftRows.map Grid.ofRows
private theorem box12430_7_gram5_left_eq : splitChild? row12430Orientation.signs box12430_7_gram5_run0 0 0 3 4 (41918895947714) false = box12430_7_gram5_left := by decide +kernel

private def box12430_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram5_run0 0 0 3 4 (41918895947714) true).map Grid.toRows)
private def box12430_7_gram5_right : Option (Grid 12) := box12430_7_gram5_rightRows.map Grid.ofRows
private theorem box12430_7_gram5_right_eq : splitChild? row12430Orientation.signs box12430_7_gram5_run0 0 0 3 4 (41918895947714) true = box12430_7_gram5_right := by decide +kernel

private def box12430_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram5_left.bind (run row12430Orientation.signs 1 0xa354))).map Grid.toRows)
private def box12430_7_gram6_run0 : Option (Grid 12) := box12430_7_gram6_run0Rows.map Grid.ofRows
private theorem box12430_7_gram6_run0_eq : (box12430_7_gram5_left.bind (run row12430Orientation.signs 1 0xa354)) = box12430_7_gram6_run0 := by decide +kernel

private theorem box12430_7_gram6_run : box12430_7_gram5_left.bind (run row12430Orientation.signs 1 0xa354) = box12430_7_gram6_run0 :=
  box12430_7_gram6_run0_eq

private def box12430_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram6_run0 0 0 4 7 (-148233107582291) false).map Grid.toRows)
private def box12430_7_gram6_left : Option (Grid 12) := box12430_7_gram6_leftRows.map Grid.ofRows
private theorem box12430_7_gram6_left_eq : splitChild? row12430Orientation.signs box12430_7_gram6_run0 0 0 4 7 (-148233107582291) false = box12430_7_gram6_left := by decide +kernel

private def box12430_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram6_run0 0 0 4 7 (-148233107582291) true).map Grid.toRows)
private def box12430_7_gram6_right : Option (Grid 12) := box12430_7_gram6_rightRows.map Grid.ofRows
private theorem box12430_7_gram6_right_eq : splitChild? row12430Orientation.signs box12430_7_gram6_run0 0 0 4 7 (-148233107582291) true = box12430_7_gram6_right := by decide +kernel

private def box12430_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram6_left.bind (run row12430Orientation.signs 12 0x95b8b97595b8b9a497a4a953974393b8ba75b9a4a574b374))).map Grid.toRows)
private def box12430_7_gram7_run0 : Option (Grid 12) := box12430_7_gram7_run0Rows.map Grid.ofRows
private theorem box12430_7_gram7_run0_eq : (box12430_7_gram6_left.bind (run row12430Orientation.signs 12 0x95b8b97595b8b9a497a4a953974393b8ba75b9a4a574b374)) = box12430_7_gram7_run0 := by decide +kernel

private theorem box12430_7_gram7_run : box12430_7_gram6_left.bind (run row12430Orientation.signs 12 0x95b8b97595b8b9a497a4a953974393b8ba75b9a4a574b374) = box12430_7_gram7_run0 :=
  box12430_7_gram7_run0_eq

def box12430_7_gram7 : Tree 12 := .close 12 0x95b8b97595b8b9a497a4a953974393b8ba75b9a4a574b374
private theorem box12430_7_gram7_checked : box12430_7_gram7.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box12430_7_gram7_run (by decide +kernel)

private def box12430_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram6_right.bind (run row12430Orientation.signs 17 0x95b8b975974395b893b8b9a497a4a95393b853a7a3b4b9a4ba75b475a965a574b374))).map Grid.toRows)
private def box12430_7_gram8_run0 : Option (Grid 12) := box12430_7_gram8_run0Rows.map Grid.ofRows
private theorem box12430_7_gram8_run0_eq : (box12430_7_gram6_right.bind (run row12430Orientation.signs 17 0x95b8b975974395b893b8b9a497a4a95393b853a7a3b4b9a4ba75b475a965a574b374)) = box12430_7_gram8_run0 := by decide +kernel

private theorem box12430_7_gram8_run : box12430_7_gram6_right.bind (run row12430Orientation.signs 17 0x95b8b975974395b893b8b9a497a4a95393b853a7a3b4b9a4ba75b475a965a574b374) = box12430_7_gram8_run0 :=
  box12430_7_gram8_run0_eq

def box12430_7_gram8 : Tree 12 := .close 17 0x95b8b975974395b893b8b9a497a4a95393b853a7a3b4b9a4ba75b475a965a574b374
private theorem box12430_7_gram8_checked : box12430_7_gram8.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box12430_7_gram8_run (by decide +kernel)

def box12430_7_gram6 : Tree 12 := .split 1 0xa354 4 7 (-148233107582291) box12430_7_gram7 box12430_7_gram8
private theorem box12430_7_gram6_checked : box12430_7_gram6.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box12430_7_gram6_run box12430_7_gram6_left_eq box12430_7_gram6_right_eq box12430_7_gram7_checked box12430_7_gram8_checked

private def box12430_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram5_right.bind (run row12430Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box12430_7_gram9_run0 : Option (Grid 12) := box12430_7_gram9_run0Rows.map Grid.ofRows
private theorem box12430_7_gram9_run0_eq : (box12430_7_gram5_right.bind (run row12430Orientation.signs 3 0x432042534031)) = box12430_7_gram9_run0 := by decide +kernel

private theorem box12430_7_gram9_run : box12430_7_gram5_right.bind (run row12430Orientation.signs 3 0x432042534031) = box12430_7_gram9_run0 :=
  box12430_7_gram9_run0_eq

def box12430_7_gram9 : Tree 12 := .close 3 0x432042534031
private theorem box12430_7_gram9_checked : box12430_7_gram9.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box12430_7_gram9_run (by decide +kernel)

def box12430_7_gram5 : Tree 12 := .split 4 0xa965a5b4b475a574 3 4 (41918895947714) box12430_7_gram6 box12430_7_gram9
private theorem box12430_7_gram5_checked : box12430_7_gram5.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box12430_7_gram5_run box12430_7_gram5_left_eq box12430_7_gram5_right_eq box12430_7_gram6_checked box12430_7_gram9_checked

def box12430_7_gram3 : Tree 12 := .split 0 0x0 4 7 (-167736528519519) box12430_7_gram4 box12430_7_gram5
private theorem box12430_7_gram3_checked : box12430_7_gram3.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12430_7_gram3_run box12430_7_gram3_left_eq box12430_7_gram3_right_eq box12430_7_gram4_checked box12430_7_gram5_checked

private def box12430_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram2_right.bind (run row12430Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12430_7_gram10_run0 : Option (Grid 12) := box12430_7_gram10_run0Rows.map Grid.ofRows
private theorem box12430_7_gram10_run0_eq : (box12430_7_gram2_right.bind (run row12430Orientation.signs 2 0x43204031)) = box12430_7_gram10_run0 := by decide +kernel

private theorem box12430_7_gram10_run : box12430_7_gram2_right.bind (run row12430Orientation.signs 2 0x43204031) = box12430_7_gram10_run0 :=
  box12430_7_gram10_run0_eq

def box12430_7_gram10 : Tree 12 := .close 2 0x43204031
private theorem box12430_7_gram10_checked : box12430_7_gram10.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box12430_7_gram10_run (by decide +kernel)

def box12430_7_gram2 : Tree 12 := .split 0 0x0 3 4 (62691190422649) box12430_7_gram3 box12430_7_gram10
private theorem box12430_7_gram2_checked : box12430_7_gram2.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12430_7_gram2_run box12430_7_gram2_left_eq box12430_7_gram2_right_eq box12430_7_gram3_checked box12430_7_gram10_checked

private def box12430_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram1_right.bind (run row12430Orientation.signs 2 0x42a74275))).map Grid.toRows)
private def box12430_7_gram11_run0 : Option (Grid 12) := box12430_7_gram11_run0Rows.map Grid.ofRows
private theorem box12430_7_gram11_run0_eq : (box12430_7_gram1_right.bind (run row12430Orientation.signs 2 0x42a74275)) = box12430_7_gram11_run0 := by decide +kernel

private theorem box12430_7_gram11_run : box12430_7_gram1_right.bind (run row12430Orientation.signs 2 0x42a74275) = box12430_7_gram11_run0 :=
  box12430_7_gram11_run0_eq

private def box12430_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram11_run0 0 0 3 4 (62691190422649) false).map Grid.toRows)
private def box12430_7_gram11_left : Option (Grid 12) := box12430_7_gram11_leftRows.map Grid.ofRows
private theorem box12430_7_gram11_left_eq : splitChild? row12430Orientation.signs box12430_7_gram11_run0 0 0 3 4 (62691190422649) false = box12430_7_gram11_left := by decide +kernel

private def box12430_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram11_run0 0 0 3 4 (62691190422649) true).map Grid.toRows)
private def box12430_7_gram11_right : Option (Grid 12) := box12430_7_gram11_rightRows.map Grid.ofRows
private theorem box12430_7_gram11_right_eq : splitChild? row12430Orientation.signs box12430_7_gram11_run0 0 0 3 4 (62691190422649) true = box12430_7_gram11_right := by decide +kernel

private theorem box12430_7_gram12_run : box12430_7_gram11_left.bind (run row12430Orientation.signs 0 0x0) = box12430_7_gram11_left :=
  run_from_zero row12430Orientation.signs 0 box12430_7_gram11_left

private def box12430_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram11_left 0 0 4 7 (-89722844770605) false).map Grid.toRows)
private def box12430_7_gram12_left : Option (Grid 12) := box12430_7_gram12_leftRows.map Grid.ofRows
private theorem box12430_7_gram12_left_eq : splitChild? row12430Orientation.signs box12430_7_gram11_left 0 0 4 7 (-89722844770605) false = box12430_7_gram12_left := by decide +kernel

private def box12430_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram11_left 0 0 4 7 (-89722844770605) true).map Grid.toRows)
private def box12430_7_gram12_right : Option (Grid 12) := box12430_7_gram12_rightRows.map Grid.ofRows
private theorem box12430_7_gram12_right_eq : splitChild? row12430Orientation.signs box12430_7_gram11_left 0 0 4 7 (-89722844770605) true = box12430_7_gram12_right := by decide +kernel

private theorem box12430_7_gram13_run : box12430_7_gram12_left.bind (run row12430Orientation.signs 0 0x0) = box12430_7_gram12_left :=
  run_from_zero row12430Orientation.signs 0 box12430_7_gram12_left

private def box12430_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram12_left 0 0 3 4 (41918895947714) false).map Grid.toRows)
private def box12430_7_gram13_left : Option (Grid 12) := box12430_7_gram13_leftRows.map Grid.ofRows
private theorem box12430_7_gram13_left_eq : splitChild? row12430Orientation.signs box12430_7_gram12_left 0 0 3 4 (41918895947714) false = box12430_7_gram13_left := by decide +kernel

private def box12430_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_7_gram12_left 0 0 3 4 (41918895947714) true).map Grid.toRows)
private def box12430_7_gram13_right : Option (Grid 12) := box12430_7_gram13_rightRows.map Grid.ofRows
private theorem box12430_7_gram13_right_eq : splitChild? row12430Orientation.signs box12430_7_gram12_left 0 0 3 4 (41918895947714) true = box12430_7_gram13_right := by decide +kernel

private def box12430_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram13_left.bind (run row12430Orientation.signs 7 0x4273425332414230213032744031))).map Grid.toRows)
private def box12430_7_gram14_run0 : Option (Grid 12) := box12430_7_gram14_run0Rows.map Grid.ofRows
private theorem box12430_7_gram14_run0_eq : (box12430_7_gram13_left.bind (run row12430Orientation.signs 7 0x4273425332414230213032744031)) = box12430_7_gram14_run0 := by decide +kernel

private theorem box12430_7_gram14_run : box12430_7_gram13_left.bind (run row12430Orientation.signs 7 0x4273425332414230213032744031) = box12430_7_gram14_run0 :=
  box12430_7_gram14_run0_eq

def box12430_7_gram14 : Tree 12 := .close 7 0x4273425332414230213032744031
private theorem box12430_7_gram14_checked : box12430_7_gram14.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box12430_7_gram14_run (by decide +kernel)

private def box12430_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram13_right.bind (run row12430Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12430_7_gram15_run0 : Option (Grid 12) := box12430_7_gram15_run0Rows.map Grid.ofRows
private theorem box12430_7_gram15_run0_eq : (box12430_7_gram13_right.bind (run row12430Orientation.signs 2 0x43204031)) = box12430_7_gram15_run0 := by decide +kernel

private theorem box12430_7_gram15_run : box12430_7_gram13_right.bind (run row12430Orientation.signs 2 0x43204031) = box12430_7_gram15_run0 :=
  box12430_7_gram15_run0_eq

def box12430_7_gram15 : Tree 12 := .close 2 0x43204031
private theorem box12430_7_gram15_checked : box12430_7_gram15.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box12430_7_gram15_run (by decide +kernel)

def box12430_7_gram13 : Tree 12 := .split 0 0x0 3 4 (41918895947714) box12430_7_gram14 box12430_7_gram15
private theorem box12430_7_gram13_checked : box12430_7_gram13.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box12430_7_gram13_run box12430_7_gram13_left_eq box12430_7_gram13_right_eq box12430_7_gram14_checked box12430_7_gram15_checked

private def box12430_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram12_right.bind (run row12430Orientation.signs 7 0x312021a732b5b2a5a275a574b374))).map Grid.toRows)
private def box12430_7_gram16_run0 : Option (Grid 12) := box12430_7_gram16_run0Rows.map Grid.ofRows
private theorem box12430_7_gram16_run0_eq : (box12430_7_gram12_right.bind (run row12430Orientation.signs 7 0x312021a732b5b2a5a275a574b374)) = box12430_7_gram16_run0 := by decide +kernel

private theorem box12430_7_gram16_run : box12430_7_gram12_right.bind (run row12430Orientation.signs 7 0x312021a732b5b2a5a275a574b374) = box12430_7_gram16_run0 :=
  box12430_7_gram16_run0_eq

def box12430_7_gram16 : Tree 12 := .close 7 0x312021a732b5b2a5a275a574b374
private theorem box12430_7_gram16_checked : box12430_7_gram16.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box12430_7_gram16_run (by decide +kernel)

def box12430_7_gram12 : Tree 12 := .split 0 0x0 4 7 (-89722844770605) box12430_7_gram13 box12430_7_gram16
private theorem box12430_7_gram12_checked : box12430_7_gram12.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box12430_7_gram12_run box12430_7_gram12_left_eq box12430_7_gram12_right_eq box12430_7_gram13_checked box12430_7_gram16_checked

private def box12430_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram11_right.bind (run row12430Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12430_7_gram17_run0 : Option (Grid 12) := box12430_7_gram17_run0Rows.map Grid.ofRows
private theorem box12430_7_gram17_run0_eq : (box12430_7_gram11_right.bind (run row12430Orientation.signs 2 0x43204031)) = box12430_7_gram17_run0 := by decide +kernel

private theorem box12430_7_gram17_run : box12430_7_gram11_right.bind (run row12430Orientation.signs 2 0x43204031) = box12430_7_gram17_run0 :=
  box12430_7_gram17_run0_eq

def box12430_7_gram17 : Tree 12 := .close 2 0x43204031
private theorem box12430_7_gram17_checked : box12430_7_gram17.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box12430_7_gram17_run (by decide +kernel)

def box12430_7_gram11 : Tree 12 := .split 2 0x42a74275 3 4 (62691190422649) box12430_7_gram12 box12430_7_gram17
private theorem box12430_7_gram11_checked : box12430_7_gram11.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12430_7_gram11_run box12430_7_gram11_left_eq box12430_7_gram11_right_eq box12430_7_gram12_checked box12430_7_gram17_checked

def box12430_7_gram1 : Tree 12 := .split 0 0x0 4 7 (-128729686645062) box12430_7_gram2 box12430_7_gram11
private theorem box12430_7_gram1_checked : box12430_7_gram1.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12430_7_gram1_run box12430_7_gram1_left_eq box12430_7_gram1_right_eq box12430_7_gram2_checked box12430_7_gram11_checked

private def box12430_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_7_gram0_right.bind (run row12430Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12430_7_gram18_run0 : Option (Grid 12) := box12430_7_gram18_run0Rows.map Grid.ofRows
private theorem box12430_7_gram18_run0_eq : (box12430_7_gram0_right.bind (run row12430Orientation.signs 1 0x3041)) = box12430_7_gram18_run0 := by decide +kernel

private theorem box12430_7_gram18_run : box12430_7_gram0_right.bind (run row12430Orientation.signs 1 0x3041) = box12430_7_gram18_run0 :=
  box12430_7_gram18_run0_eq

def box12430_7_gram18 : Tree 12 := .close 1 0x3041
private theorem box12430_7_gram18_checked : box12430_7_gram18.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box12430_7_gram18_run (by decide +kernel)

def box12430_7_gram0 : Tree 12 := .split 3 0x213074ba3270 3 4 (104235779372519) box12430_7_gram1 box12430_7_gram18
private theorem box12430_7_gram0_checked : box12430_7_gram0.checkToFrom row12430Orientation.signs (fun _ => false) box12430_7_start = true :=
  Tree.checkToFrom_split_eq box12430_7_gram0_run box12430_7_gram0_left_eq box12430_7_gram0_right_eq box12430_7_gram1_checked box12430_7_gram18_checked

def box12430_7 : CoherenceTree 12 := .box box12430_7_gram0

theorem box12430_7_checked : box12430_7.withAngles row12430Pattern row12430Orientation.signs row12430Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12430Pattern) (s := row12430Orientation.signs) (cuts := row12430Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12430_7_gram0)
    box12430_7_start_eq box12430_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
