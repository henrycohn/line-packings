module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10542 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10542_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10542Pattern row10542Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box10542_2_start : Option (Grid 12) := box10542_2_startRows.map Grid.ofRows
private theorem box10542_2_start_eq : (some (angleStart row10542Pattern row10542Cuts (204526754952379, 204896190859312))) = box10542_2_start := by decide +kernel

private def box10542_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_start.bind (run row10542Orientation.signs 16 0x403121304310321040312130321021303210a9b4b194a0839083439121303210))).map Grid.toRows)
private def box10542_2_gram0_run0 : Option (Grid 12) := box10542_2_gram0_run0Rows.map Grid.ofRows
private theorem box10542_2_gram0_run0_eq : (box10542_2_start.bind (run row10542Orientation.signs 16 0x403121304310321040312130321021303210a9b4b194a0839083439121303210)) = box10542_2_gram0_run0 := by decide +kernel

private theorem box10542_2_gram0_run : box10542_2_start.bind (run row10542Orientation.signs 16 0x403121304310321040312130321021303210a9b4b194a0839083439121303210) = box10542_2_gram0_run0 :=
  box10542_2_gram0_run0_eq

private def box10542_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram0_run0 0 0 1 10 (116763334660308) false).map Grid.toRows)
private def box10542_2_gram0_left : Option (Grid 12) := box10542_2_gram0_leftRows.map Grid.ofRows
private theorem box10542_2_gram0_left_eq : splitChild? row10542Orientation.signs box10542_2_gram0_run0 0 0 1 10 (116763334660308) false = box10542_2_gram0_left := by decide +kernel

private def box10542_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram0_run0 0 0 1 10 (116763334660308) true).map Grid.toRows)
private def box10542_2_gram0_right : Option (Grid 12) := box10542_2_gram0_rightRows.map Grid.ofRows
private theorem box10542_2_gram0_right_eq : splitChild? row10542Orientation.signs box10542_2_gram0_run0 0 0 1 10 (116763334660308) true = box10542_2_gram0_right := by decide +kernel

private def box10542_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram0_left.bind (run row10542Orientation.signs 10 0x8143a04143104031431040314310a1b440314310))).map Grid.toRows)
private def box10542_2_gram1_run0 : Option (Grid 12) := box10542_2_gram1_run0Rows.map Grid.ofRows
private theorem box10542_2_gram1_run0_eq : (box10542_2_gram0_left.bind (run row10542Orientation.signs 10 0x8143a04143104031431040314310a1b440314310)) = box10542_2_gram1_run0 := by decide +kernel

private theorem box10542_2_gram1_run : box10542_2_gram0_left.bind (run row10542Orientation.signs 10 0x8143a04143104031431040314310a1b440314310) = box10542_2_gram1_run0 :=
  box10542_2_gram1_run0_eq

private def box10542_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram1_run0 0 0 1 8 (148356577894842) false).map Grid.toRows)
private def box10542_2_gram1_left : Option (Grid 12) := box10542_2_gram1_leftRows.map Grid.ofRows
private theorem box10542_2_gram1_left_eq : splitChild? row10542Orientation.signs box10542_2_gram1_run0 0 0 1 8 (148356577894842) false = box10542_2_gram1_left := by decide +kernel

private def box10542_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram1_run0 0 0 1 8 (148356577894842) true).map Grid.toRows)
private def box10542_2_gram1_right : Option (Grid 12) := box10542_2_gram1_rightRows.map Grid.ofRows
private theorem box10542_2_gram1_right_eq : splitChild? row10542Orientation.signs box10542_2_gram1_run0 0 0 1 8 (148356577894842) true = box10542_2_gram1_right := by decide +kernel

private def box10542_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram1_left.bind (run row10542Orientation.signs 13 0x4098809490629271804197319231403160a8918481434381a081))).map Grid.toRows)
private def box10542_2_gram2_run0 : Option (Grid 12) := box10542_2_gram2_run0Rows.map Grid.ofRows
private theorem box10542_2_gram2_run0_eq : (box10542_2_gram1_left.bind (run row10542Orientation.signs 13 0x4098809490629271804197319231403160a8918481434381a081)) = box10542_2_gram2_run0 := by decide +kernel

private theorem box10542_2_gram2_run : box10542_2_gram1_left.bind (run row10542Orientation.signs 13 0x4098809490629271804197319231403160a8918481434381a081) = box10542_2_gram2_run0 :=
  box10542_2_gram2_run0_eq

def box10542_2_gram2 : Tree 12 := .close 13 0x4098809490629271804197319231403160a8918481434381a081
private theorem box10542_2_gram2_checked : box10542_2_gram2.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box10542_2_gram2_run (by decide +kernel)

private def box10542_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram1_right.bind (run row10542Orientation.signs 2 0x43919184))).map Grid.toRows)
private def box10542_2_gram3_run0 : Option (Grid 12) := box10542_2_gram3_run0Rows.map Grid.ofRows
private theorem box10542_2_gram3_run0_eq : (box10542_2_gram1_right.bind (run row10542Orientation.signs 2 0x43919184)) = box10542_2_gram3_run0 := by decide +kernel

private theorem box10542_2_gram3_run : box10542_2_gram1_right.bind (run row10542Orientation.signs 2 0x43919184) = box10542_2_gram3_run0 :=
  box10542_2_gram3_run0_eq

private def box10542_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram3_run0 0 0 1 10 (72755126338961) false).map Grid.toRows)
private def box10542_2_gram3_left : Option (Grid 12) := box10542_2_gram3_leftRows.map Grid.ofRows
private theorem box10542_2_gram3_left_eq : splitChild? row10542Orientation.signs box10542_2_gram3_run0 0 0 1 10 (72755126338961) false = box10542_2_gram3_left := by decide +kernel

private def box10542_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram3_run0 0 0 1 10 (72755126338961) true).map Grid.toRows)
private def box10542_2_gram3_right : Option (Grid 12) := box10542_2_gram3_rightRows.map Grid.ofRows
private theorem box10542_2_gram3_right_eq : splitChild? row10542Orientation.signs box10542_2_gram3_run0 0 0 1 10 (72755126338961) true = box10542_2_gram3_right := by decide +kernel

private def box10542_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram3_left.bind (run row10542Orientation.signs 3 0xa87387a1a391))).map Grid.toRows)
private def box10542_2_gram4_run0 : Option (Grid 12) := box10542_2_gram4_run0Rows.map Grid.ofRows
private theorem box10542_2_gram4_run0_eq : (box10542_2_gram3_left.bind (run row10542Orientation.signs 3 0xa87387a1a391)) = box10542_2_gram4_run0 := by decide +kernel

private theorem box10542_2_gram4_run : box10542_2_gram3_left.bind (run row10542Orientation.signs 3 0xa87387a1a391) = box10542_2_gram4_run0 :=
  box10542_2_gram4_run0_eq

def box10542_2_gram4 : Tree 12 := .close 3 0xa87387a1a391
private theorem box10542_2_gram4_checked : box10542_2_gram4.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box10542_2_gram4_run (by decide +kernel)

private def box10542_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram3_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_2_gram5_run0 : Option (Grid 12) := box10542_2_gram5_run0Rows.map Grid.ofRows
private theorem box10542_2_gram5_run0_eq : (box10542_2_gram3_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_2_gram5_run0 := by decide +kernel

private theorem box10542_2_gram5_run : box10542_2_gram3_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_2_gram5_run0 :=
  box10542_2_gram5_run0_eq

private def box10542_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram5_run0 0 0 1 8 (176626384377077) false).map Grid.toRows)
private def box10542_2_gram5_left : Option (Grid 12) := box10542_2_gram5_leftRows.map Grid.ofRows
private theorem box10542_2_gram5_left_eq : splitChild? row10542Orientation.signs box10542_2_gram5_run0 0 0 1 8 (176626384377077) false = box10542_2_gram5_left := by decide +kernel

private def box10542_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram5_run0 0 0 1 8 (176626384377077) true).map Grid.toRows)
private def box10542_2_gram5_right : Option (Grid 12) := box10542_2_gram5_rightRows.map Grid.ofRows
private theorem box10542_2_gram5_right_eq : splitChild? row10542Orientation.signs box10542_2_gram5_run0 0 0 1 8 (176626384377077) true = box10542_2_gram5_right := by decide +kernel

private def box10542_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram5_left.bind (run row10542Orientation.signs 12 0x93212130321021baa286ba41a6808230b1849184a0818031))).map Grid.toRows)
private def box10542_2_gram6_run0 : Option (Grid 12) := box10542_2_gram6_run0Rows.map Grid.ofRows
private theorem box10542_2_gram6_run0_eq : (box10542_2_gram5_left.bind (run row10542Orientation.signs 12 0x93212130321021baa286ba41a6808230b1849184a0818031)) = box10542_2_gram6_run0 := by decide +kernel

private theorem box10542_2_gram6_run : box10542_2_gram5_left.bind (run row10542Orientation.signs 12 0x93212130321021baa286ba41a6808230b1849184a0818031) = box10542_2_gram6_run0 :=
  box10542_2_gram6_run0_eq

def box10542_2_gram6 : Tree 12 := .close 12 0x93212130321021baa286ba41a6808230b1849184a0818031
private theorem box10542_2_gram6_checked : box10542_2_gram6.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box10542_2_gram6_run (by decide +kernel)

private def box10542_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram5_right.bind (run row10542Orientation.signs 29 0x90629231903132409310431040b9b0984296b094b0849062923190314031648093b843b860a8b384b3914391a081a0414031b184918443818031))).map Grid.toRows)
private def box10542_2_gram7_run0 : Option (Grid 12) := box10542_2_gram7_run0Rows.map Grid.ofRows
private theorem box10542_2_gram7_run0_eq : (box10542_2_gram5_right.bind (run row10542Orientation.signs 29 0x90629231903132409310431040b9b0984296b094b0849062923190314031648093b843b860a8b384b3914391a081a0414031b184918443818031)) = box10542_2_gram7_run0 := by decide +kernel

private theorem box10542_2_gram7_run : box10542_2_gram5_right.bind (run row10542Orientation.signs 29 0x90629231903132409310431040b9b0984296b094b0849062923190314031648093b843b860a8b384b3914391a081a0414031b184918443818031) = box10542_2_gram7_run0 :=
  box10542_2_gram7_run0_eq

def box10542_2_gram7 : Tree 12 := .close 29 0x90629231903132409310431040b9b0984296b094b0849062923190314031648093b843b860a8b384b3914391a081a0414031b184918443818031
private theorem box10542_2_gram7_checked : box10542_2_gram7.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box10542_2_gram7_run (by decide +kernel)

def box10542_2_gram5 : Tree 12 := .split 1 0xa041 1 8 (176626384377077) box10542_2_gram6 box10542_2_gram7
private theorem box10542_2_gram5_checked : box10542_2_gram5.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box10542_2_gram5_run box10542_2_gram5_left_eq box10542_2_gram5_right_eq box10542_2_gram6_checked box10542_2_gram7_checked

def box10542_2_gram3 : Tree 12 := .split 2 0x43919184 1 10 (72755126338961) box10542_2_gram4 box10542_2_gram5
private theorem box10542_2_gram3_checked : box10542_2_gram3.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box10542_2_gram3_run box10542_2_gram3_left_eq box10542_2_gram3_right_eq box10542_2_gram4_checked box10542_2_gram5_checked

def box10542_2_gram1 : Tree 12 := .split 10 0x8143a04143104031431040314310a1b440314310 1 8 (148356577894842) box10542_2_gram2 box10542_2_gram3
private theorem box10542_2_gram1_checked : box10542_2_gram1.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box10542_2_gram1_run box10542_2_gram1_left_eq box10542_2_gram1_right_eq box10542_2_gram2_checked box10542_2_gram3_checked

private def box10542_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram0_right.bind (run row10542Orientation.signs 5 0x81434310a04140314310))).map Grid.toRows)
private def box10542_2_gram8_run0 : Option (Grid 12) := box10542_2_gram8_run0Rows.map Grid.ofRows
private theorem box10542_2_gram8_run0_eq : (box10542_2_gram0_right.bind (run row10542Orientation.signs 5 0x81434310a04140314310)) = box10542_2_gram8_run0 := by decide +kernel

private theorem box10542_2_gram8_run : box10542_2_gram0_right.bind (run row10542Orientation.signs 5 0x81434310a04140314310) = box10542_2_gram8_run0 :=
  box10542_2_gram8_run0_eq

private def box10542_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram8_run0 0 0 1 8 (148356577894842) false).map Grid.toRows)
private def box10542_2_gram8_left : Option (Grid 12) := box10542_2_gram8_leftRows.map Grid.ofRows
private theorem box10542_2_gram8_left_eq : splitChild? row10542Orientation.signs box10542_2_gram8_run0 0 0 1 8 (148356577894842) false = box10542_2_gram8_left := by decide +kernel

private def box10542_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram8_run0 0 0 1 8 (148356577894842) true).map Grid.toRows)
private def box10542_2_gram8_right : Option (Grid 12) := box10542_2_gram8_rightRows.map Grid.ofRows
private theorem box10542_2_gram8_right_eq : splitChild? row10542Orientation.signs box10542_2_gram8_run0 0 0 1 8 (148356577894842) true = box10542_2_gram8_right := by decide +kernel

private def box10542_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram8_left.bind (run row10542Orientation.signs 15 0x43104098906243919271804197319231403160a89184a083814343818041))).map Grid.toRows)
private def box10542_2_gram9_run0 : Option (Grid 12) := box10542_2_gram9_run0Rows.map Grid.ofRows
private theorem box10542_2_gram9_run0_eq : (box10542_2_gram8_left.bind (run row10542Orientation.signs 15 0x43104098906243919271804197319231403160a89184a083814343818041)) = box10542_2_gram9_run0 := by decide +kernel

private theorem box10542_2_gram9_run : box10542_2_gram8_left.bind (run row10542Orientation.signs 15 0x43104098906243919271804197319231403160a89184a083814343818041) = box10542_2_gram9_run0 :=
  box10542_2_gram9_run0_eq

def box10542_2_gram9 : Tree 12 := .close 15 0x43104098906243919271804197319231403160a89184a083814343818041
private theorem box10542_2_gram9_checked : box10542_2_gram9.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box10542_2_gram9_run (by decide +kernel)

private def box10542_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram8_right.bind (run row10542Orientation.signs 1 0xb184))).map Grid.toRows)
private def box10542_2_gram10_run0 : Option (Grid 12) := box10542_2_gram10_run0Rows.map Grid.ofRows
private theorem box10542_2_gram10_run0_eq : (box10542_2_gram8_right.bind (run row10542Orientation.signs 1 0xb184)) = box10542_2_gram10_run0 := by decide +kernel

private theorem box10542_2_gram10_run : box10542_2_gram8_right.bind (run row10542Orientation.signs 1 0xb184) = box10542_2_gram10_run0 :=
  box10542_2_gram10_run0_eq

private def box10542_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram10_run0 0 0 1 10 (160829762759810) false).map Grid.toRows)
private def box10542_2_gram10_left : Option (Grid 12) := box10542_2_gram10_leftRows.map Grid.ofRows
private theorem box10542_2_gram10_left_eq : splitChild? row10542Orientation.signs box10542_2_gram10_run0 0 0 1 10 (160829762759810) false = box10542_2_gram10_left := by decide +kernel

private def box10542_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram10_run0 0 0 1 10 (160829762759810) true).map Grid.toRows)
private def box10542_2_gram10_right : Option (Grid 12) := box10542_2_gram10_rightRows.map Grid.ofRows
private theorem box10542_2_gram10_right_eq : splitChild? row10542Orientation.signs box10542_2_gram10_run0 0 0 1 10 (160829762759810) true = box10542_2_gram10_right := by decide +kernel

private theorem box10542_2_gram11_run : box10542_2_gram10_left.bind (run row10542Orientation.signs 0 0x0) = box10542_2_gram10_left :=
  run_from_zero row10542Orientation.signs 0 box10542_2_gram10_left

private def box10542_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram10_left 0 0 1 8 (176626384377077) false).map Grid.toRows)
private def box10542_2_gram11_left : Option (Grid 12) := box10542_2_gram11_leftRows.map Grid.ofRows
private theorem box10542_2_gram11_left_eq : splitChild? row10542Orientation.signs box10542_2_gram10_left 0 0 1 8 (176626384377077) false = box10542_2_gram11_left := by decide +kernel

private def box10542_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram10_left 0 0 1 8 (176626384377077) true).map Grid.toRows)
private def box10542_2_gram11_right : Option (Grid 12) := box10542_2_gram11_rightRows.map Grid.ofRows
private theorem box10542_2_gram11_right_eq : splitChild? row10542Orientation.signs box10542_2_gram10_left 0 0 1 8 (176626384377077) true = box10542_2_gram11_right := by decide +kernel

private def box10542_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram11_left.bind (run row10542Orientation.signs 13 0x4098809490629231403193b860a8b384b39143919184a0818031))).map Grid.toRows)
private def box10542_2_gram12_run0 : Option (Grid 12) := box10542_2_gram12_run0Rows.map Grid.ofRows
private theorem box10542_2_gram12_run0_eq : (box10542_2_gram11_left.bind (run row10542Orientation.signs 13 0x4098809490629231403193b860a8b384b39143919184a0818031)) = box10542_2_gram12_run0 := by decide +kernel

private theorem box10542_2_gram12_run : box10542_2_gram11_left.bind (run row10542Orientation.signs 13 0x4098809490629231403193b860a8b384b39143919184a0818031) = box10542_2_gram12_run0 :=
  box10542_2_gram12_run0_eq

def box10542_2_gram12 : Tree 12 := .close 13 0x4098809490629231403193b860a8b384b39143919184a0818031
private theorem box10542_2_gram12_checked : box10542_2_gram12.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box10542_2_gram12_run (by decide +kernel)

private def box10542_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram11_right.bind (run row10542Orientation.signs 17 0x9231903193b8b384b0844031b39193b843b8b3914391a680b384b184918443818031))).map Grid.toRows)
private def box10542_2_gram13_run0 : Option (Grid 12) := box10542_2_gram13_run0Rows.map Grid.ofRows
private theorem box10542_2_gram13_run0_eq : (box10542_2_gram11_right.bind (run row10542Orientation.signs 17 0x9231903193b8b384b0844031b39193b843b8b3914391a680b384b184918443818031)) = box10542_2_gram13_run0 := by decide +kernel

private theorem box10542_2_gram13_run : box10542_2_gram11_right.bind (run row10542Orientation.signs 17 0x9231903193b8b384b0844031b39193b843b8b3914391a680b384b184918443818031) = box10542_2_gram13_run0 :=
  box10542_2_gram13_run0_eq

private def box10542_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram13_run0 0 0 1 10 (138796548710059) false).map Grid.toRows)
private def box10542_2_gram13_left : Option (Grid 12) := box10542_2_gram13_leftRows.map Grid.ofRows
private theorem box10542_2_gram13_left_eq : splitChild? row10542Orientation.signs box10542_2_gram13_run0 0 0 1 10 (138796548710059) false = box10542_2_gram13_left := by decide +kernel

private def box10542_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram13_run0 0 0 1 10 (138796548710059) true).map Grid.toRows)
private def box10542_2_gram13_right : Option (Grid 12) := box10542_2_gram13_rightRows.map Grid.ofRows
private theorem box10542_2_gram13_right_eq : splitChild? row10542Orientation.signs box10542_2_gram13_run0 0 0 1 10 (138796548710059) true = box10542_2_gram13_right := by decide +kernel

private def box10542_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram13_left.bind (run row10542Orientation.signs 16 0x9062923132404310421040b9b0984296b0949062648060a8a083a391a941a841))).map Grid.toRows)
private def box10542_2_gram14_run0 : Option (Grid 12) := box10542_2_gram14_run0Rows.map Grid.ofRows
private theorem box10542_2_gram14_run0_eq : (box10542_2_gram13_left.bind (run row10542Orientation.signs 16 0x9062923132404310421040b9b0984296b0949062648060a8a083a391a941a841)) = box10542_2_gram14_run0 := by decide +kernel

private theorem box10542_2_gram14_run : box10542_2_gram13_left.bind (run row10542Orientation.signs 16 0x9062923132404310421040b9b0984296b0949062648060a8a083a391a941a841) = box10542_2_gram14_run0 :=
  box10542_2_gram14_run0_eq

def box10542_2_gram14 : Tree 12 := .close 16 0x9062923132404310421040b9b0984296b0949062648060a8a083a391a941a841
private theorem box10542_2_gram14_checked : box10542_2_gram14.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box10542_2_gram14_run (by decide +kernel)

private def box10542_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram13_right.bind (run row10542Orientation.signs 32 0x906292312130321060a821a551ba519353ba95b853a8ba41a84185baba8581b4b1a485baba85ba4185bab1a4ba41ba85b1a485baba8585baba8585baba8551a4a083a391ba41a941a841))).map Grid.toRows)
private def box10542_2_gram15_run0 : Option (Grid 12) := box10542_2_gram15_run0Rows.map Grid.ofRows
private theorem box10542_2_gram15_run0_eq : (box10542_2_gram13_right.bind (run row10542Orientation.signs 32 0x906292312130321060a821a551ba519353ba95b853a8ba41a84185baba8581b4b1a485baba85ba4185bab1a4ba41ba85b1a485baba8585baba8585baba8551a4a083a391ba41a941a841)) = box10542_2_gram15_run0 := by decide +kernel

private def box10542_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram15_run0.bind (run row10542Orientation.signs 5 0x906292312130321060a8))).map Grid.toRows)
private def box10542_2_gram15_run32 : Option (Grid 12) := box10542_2_gram15_run32Rows.map Grid.ofRows
private theorem box10542_2_gram15_run32_eq : (box10542_2_gram15_run0.bind (run row10542Orientation.signs 5 0x906292312130321060a8)) = box10542_2_gram15_run32 := by decide +kernel

private theorem box10542_2_gram15_run : box10542_2_gram13_right.bind (run row10542Orientation.signs 37 0x906292312130321060a821a551ba519353ba95b853a8ba41a84185baba8581b4b1a485baba85ba4185bab1a4ba41ba85b1a485baba8585baba8585baba8551a4a083a391ba41a941a841) = box10542_2_gram15_run32 :=
  run_from_eq row10542Orientation.signs 32 5 0x906292312130321060a821a551ba519353ba95b853a8ba41a84185baba8581b4b1a485baba85ba4185bab1a4ba41ba85b1a485baba8585baba8585baba8551a4a083a391ba41a941a841 box10542_2_gram15_run0_eq (box10542_2_gram15_run32_eq)

def box10542_2_gram15 : Tree 12 := .close 37 0x906292312130321060a821a551ba519353ba95b853a8ba41a84185baba8581b4b1a485baba85ba4185bab1a4ba41ba85b1a485baba8585baba8585baba8551a4a083a391ba41a941a841
private theorem box10542_2_gram15_checked : box10542_2_gram15.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box10542_2_gram15_run (by decide +kernel)

def box10542_2_gram13 : Tree 12 := .split 17 0x9231903193b8b384b0844031b39193b843b8b3914391a680b384b184918443818031 1 10 (138796548710059) box10542_2_gram14 box10542_2_gram15
private theorem box10542_2_gram13_checked : box10542_2_gram13.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box10542_2_gram13_run box10542_2_gram13_left_eq box10542_2_gram13_right_eq box10542_2_gram14_checked box10542_2_gram15_checked

def box10542_2_gram11 : Tree 12 := .split 0 0x0 1 8 (176626384377077) box10542_2_gram12 box10542_2_gram13
private theorem box10542_2_gram11_checked : box10542_2_gram11.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box10542_2_gram11_run box10542_2_gram11_left_eq box10542_2_gram11_right_eq box10542_2_gram12_checked box10542_2_gram13_checked

private def box10542_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram10_right.bind (run row10542Orientation.signs 3 0xa9b4ba41a041))).map Grid.toRows)
private def box10542_2_gram16_run0 : Option (Grid 12) := box10542_2_gram16_run0Rows.map Grid.ofRows
private theorem box10542_2_gram16_run0_eq : (box10542_2_gram10_right.bind (run row10542Orientation.signs 3 0xa9b4ba41a041)) = box10542_2_gram16_run0 := by decide +kernel

private theorem box10542_2_gram16_run : box10542_2_gram10_right.bind (run row10542Orientation.signs 3 0xa9b4ba41a041) = box10542_2_gram16_run0 :=
  box10542_2_gram16_run0_eq

private def box10542_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram16_run0 0 0 1 8 (176626384377077) false).map Grid.toRows)
private def box10542_2_gram16_left : Option (Grid 12) := box10542_2_gram16_leftRows.map Grid.ofRows
private theorem box10542_2_gram16_left_eq : splitChild? row10542Orientation.signs box10542_2_gram16_run0 0 0 1 8 (176626384377077) false = box10542_2_gram16_left := by decide +kernel

private def box10542_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram16_run0 0 0 1 8 (176626384377077) true).map Grid.toRows)
private def box10542_2_gram16_right : Option (Grid 12) := box10542_2_gram16_rightRows.map Grid.ofRows
private theorem box10542_2_gram16_right_eq : splitChild? row10542Orientation.signs box10542_2_gram16_run0 0 0 1 8 (176626384377077) true = box10542_2_gram16_right := by decide +kernel

private def box10542_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram16_left.bind (run row10542Orientation.signs 18 0x431040b9b098b0948094906292319031403193b860a8b384b39143919184a08343818031))).map Grid.toRows)
private def box10542_2_gram17_run0 : Option (Grid 12) := box10542_2_gram17_run0Rows.map Grid.ofRows
private theorem box10542_2_gram17_run0_eq : (box10542_2_gram16_left.bind (run row10542Orientation.signs 18 0x431040b9b098b0948094906292319031403193b860a8b384b39143919184a08343818031)) = box10542_2_gram17_run0 := by decide +kernel

private theorem box10542_2_gram17_run : box10542_2_gram16_left.bind (run row10542Orientation.signs 18 0x431040b9b098b0948094906292319031403193b860a8b384b39143919184a08343818031) = box10542_2_gram17_run0 :=
  box10542_2_gram17_run0_eq

def box10542_2_gram17 : Tree 12 := .close 18 0x431040b9b098b0948094906292319031403193b860a8b384b39143919184a08343818031
private theorem box10542_2_gram17_checked : box10542_2_gram17.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box10542_2_gram17_run (by decide +kernel)

private def box10542_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram16_right.bind (run row10542Orientation.signs 24 0x53a8ba8551a485baba8585baba8585baba8585baba8593b853b8b384b391a3914391ba41a9414031a680b18491844381))).map Grid.toRows)
private def box10542_2_gram18_run0 : Option (Grid 12) := box10542_2_gram18_run0Rows.map Grid.ofRows
private theorem box10542_2_gram18_run0_eq : (box10542_2_gram16_right.bind (run row10542Orientation.signs 24 0x53a8ba8551a485baba8585baba8585baba8585baba8593b853b8b384b391a3914391ba41a9414031a680b18491844381)) = box10542_2_gram18_run0 := by decide +kernel

private theorem box10542_2_gram18_run : box10542_2_gram16_right.bind (run row10542Orientation.signs 24 0x53a8ba8551a485baba8585baba8585baba8585baba8593b853b8b384b391a3914391ba41a9414031a680b18491844381) = box10542_2_gram18_run0 :=
  box10542_2_gram18_run0_eq

private def box10542_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram18_run0 0 0 1 10 (182862976809561) false).map Grid.toRows)
private def box10542_2_gram18_left : Option (Grid 12) := box10542_2_gram18_leftRows.map Grid.ofRows
private theorem box10542_2_gram18_left_eq : splitChild? row10542Orientation.signs box10542_2_gram18_run0 0 0 1 10 (182862976809561) false = box10542_2_gram18_left := by decide +kernel

private def box10542_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_2_gram18_run0 0 0 1 10 (182862976809561) true).map Grid.toRows)
private def box10542_2_gram18_right : Option (Grid 12) := box10542_2_gram18_rightRows.map Grid.ofRows
private theorem box10542_2_gram18_right_eq : splitChild? row10542Orientation.signs box10542_2_gram18_run0 0 0 1 10 (182862976809561) true = box10542_2_gram18_right := by decide +kernel

private def box10542_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram18_left.bind (run row10542Orientation.signs 24 0x10b9b098b1a4b09491849062605250a1ba4192319031803151ba51b995b860a8a8b5a1b491b481b4b1a495a3ba41a941))).map Grid.toRows)
private def box10542_2_gram19_run0 : Option (Grid 12) := box10542_2_gram19_run0Rows.map Grid.ofRows
private theorem box10542_2_gram19_run0_eq : (box10542_2_gram18_left.bind (run row10542Orientation.signs 24 0x10b9b098b1a4b09491849062605250a1ba4192319031803151ba51b995b860a8a8b5a1b491b481b4b1a495a3ba41a941)) = box10542_2_gram19_run0 := by decide +kernel

private theorem box10542_2_gram19_run : box10542_2_gram18_left.bind (run row10542Orientation.signs 24 0x10b9b098b1a4b09491849062605250a1ba4192319031803151ba51b995b860a8a8b5a1b491b481b4b1a495a3ba41a941) = box10542_2_gram19_run0 :=
  box10542_2_gram19_run0_eq

def box10542_2_gram19 : Tree 12 := .close 24 0x10b9b098b1a4b09491849062605250a1ba4192319031803151ba51b995b860a8a8b5a1b491b481b4b1a495a3ba41a941
private theorem box10542_2_gram19_checked : box10542_2_gram19.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box10542_2_gram19_run (by decide +kernel)

private def box10542_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_2_gram18_right.bind (run row10542Orientation.signs 1 0xa031))).map Grid.toRows)
private def box10542_2_gram20_run0 : Option (Grid 12) := box10542_2_gram20_run0Rows.map Grid.ofRows
private theorem box10542_2_gram20_run0_eq : (box10542_2_gram18_right.bind (run row10542Orientation.signs 1 0xa031)) = box10542_2_gram20_run0 := by decide +kernel

private theorem box10542_2_gram20_run : box10542_2_gram18_right.bind (run row10542Orientation.signs 1 0xa031) = box10542_2_gram20_run0 :=
  box10542_2_gram20_run0_eq

def box10542_2_gram20 : Tree 12 := .close 1 0xa031
private theorem box10542_2_gram20_checked : box10542_2_gram20.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box10542_2_gram20_run (by decide +kernel)

def box10542_2_gram18 : Tree 12 := .split 24 0x53a8ba8551a485baba8585baba8585baba8585baba8593b853b8b384b391a3914391ba41a9414031a680b18491844381 1 10 (182862976809561) box10542_2_gram19 box10542_2_gram20
private theorem box10542_2_gram18_checked : box10542_2_gram18.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box10542_2_gram18_run box10542_2_gram18_left_eq box10542_2_gram18_right_eq box10542_2_gram19_checked box10542_2_gram20_checked

def box10542_2_gram16 : Tree 12 := .split 3 0xa9b4ba41a041 1 8 (176626384377077) box10542_2_gram17 box10542_2_gram18
private theorem box10542_2_gram16_checked : box10542_2_gram16.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box10542_2_gram16_run box10542_2_gram16_left_eq box10542_2_gram16_right_eq box10542_2_gram17_checked box10542_2_gram18_checked

def box10542_2_gram10 : Tree 12 := .split 1 0xb184 1 10 (160829762759810) box10542_2_gram11 box10542_2_gram16
private theorem box10542_2_gram10_checked : box10542_2_gram10.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box10542_2_gram10_run box10542_2_gram10_left_eq box10542_2_gram10_right_eq box10542_2_gram11_checked box10542_2_gram16_checked

def box10542_2_gram8 : Tree 12 := .split 5 0x81434310a04140314310 1 8 (148356577894842) box10542_2_gram9 box10542_2_gram10
private theorem box10542_2_gram8_checked : box10542_2_gram8.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box10542_2_gram8_run box10542_2_gram8_left_eq box10542_2_gram8_right_eq box10542_2_gram9_checked box10542_2_gram10_checked

def box10542_2_gram0 : Tree 12 := .split 16 0x403121304310321040312130321021303210a9b4b194a0839083439121303210 1 10 (116763334660308) box10542_2_gram1 box10542_2_gram8
private theorem box10542_2_gram0_checked : box10542_2_gram0.checkToFrom row10542Orientation.signs (fun _ => false) box10542_2_start = true :=
  Tree.checkToFrom_split_eq box10542_2_gram0_run box10542_2_gram0_left_eq box10542_2_gram0_right_eq box10542_2_gram1_checked box10542_2_gram8_checked

def box10542_2 : CoherenceTree 12 := .box box10542_2_gram0

theorem box10542_2_checked : box10542_2.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10542Pattern) (s := row10542Orientation.signs) (cuts := row10542Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box10542_2_gram0)
    box10542_2_start_eq box10542_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
