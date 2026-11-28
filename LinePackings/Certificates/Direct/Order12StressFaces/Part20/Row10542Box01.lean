module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10542 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10542_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10542Pattern row10542Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box10542_1_start : Option (Grid 12) := box10542_1_startRows.map Grid.ofRows
private theorem box10542_1_start_eq : (some (angleStart row10542Pattern row10542Cuts (204157319045446, 204526754952379))) = box10542_1_start := by decide +kernel

private def box10542_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_1_start.bind (run row10542Orientation.signs 19 0x40312130431032104031213043103210403121303210a9b4b19487a3a0839083439121303210))).map Grid.toRows)
private def box10542_1_gram0_run0 : Option (Grid 12) := box10542_1_gram0_run0Rows.map Grid.ofRows
private theorem box10542_1_gram0_run0_eq : (box10542_1_start.bind (run row10542Orientation.signs 19 0x40312130431032104031213043103210403121303210a9b4b19487a3a0839083439121303210)) = box10542_1_gram0_run0 := by decide +kernel

private theorem box10542_1_gram0_run : box10542_1_start.bind (run row10542Orientation.signs 19 0x40312130431032104031213043103210403121303210a9b4b19487a3a0839083439121303210) = box10542_1_gram0_run0 :=
  box10542_1_gram0_run0_eq

private def box10542_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram0_run0 0 0 1 10 (115775543137439) false).map Grid.toRows)
private def box10542_1_gram0_left : Option (Grid 12) := box10542_1_gram0_leftRows.map Grid.ofRows
private theorem box10542_1_gram0_left_eq : splitChild? row10542Orientation.signs box10542_1_gram0_run0 0 0 1 10 (115775543137439) false = box10542_1_gram0_left := by decide +kernel

private def box10542_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram0_run0 0 0 1 10 (115775543137439) true).map Grid.toRows)
private def box10542_1_gram0_right : Option (Grid 12) := box10542_1_gram0_rightRows.map Grid.ofRows
private theorem box10542_1_gram0_right_eq : splitChild? row10542Orientation.signs box10542_1_gram0_run0 0 0 1 10 (115775543137439) true = box10542_1_gram0_right := by decide +kernel

private def box10542_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_1_gram0_left.bind (run row10542Orientation.signs 10 0x8143a04143104031431040314310a1b440314310))).map Grid.toRows)
private def box10542_1_gram1_run0 : Option (Grid 12) := box10542_1_gram1_run0Rows.map Grid.ofRows
private theorem box10542_1_gram1_run0_eq : (box10542_1_gram0_left.bind (run row10542Orientation.signs 10 0x8143a04143104031431040314310a1b440314310)) = box10542_1_gram1_run0 := by decide +kernel

private theorem box10542_1_gram1_run : box10542_1_gram0_left.bind (run row10542Orientation.signs 10 0x8143a04143104031431040314310a1b440314310) = box10542_1_gram1_run0 :=
  box10542_1_gram1_run0_eq

private def box10542_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram1_run0 0 0 1 8 (147893724525307) false).map Grid.toRows)
private def box10542_1_gram1_left : Option (Grid 12) := box10542_1_gram1_leftRows.map Grid.ofRows
private theorem box10542_1_gram1_left_eq : splitChild? row10542Orientation.signs box10542_1_gram1_run0 0 0 1 8 (147893724525307) false = box10542_1_gram1_left := by decide +kernel

private def box10542_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram1_run0 0 0 1 8 (147893724525307) true).map Grid.toRows)
private def box10542_1_gram1_right : Option (Grid 12) := box10542_1_gram1_rightRows.map Grid.ofRows
private theorem box10542_1_gram1_right_eq : splitChild? row10542Orientation.signs box10542_1_gram1_run0 0 0 1 8 (147893724525307) true = box10542_1_gram1_right := by decide +kernel

private def box10542_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_1_gram1_left.bind (run row10542Orientation.signs 12 0x809490629271804197319231403160a8918481434381a081))).map Grid.toRows)
private def box10542_1_gram2_run0 : Option (Grid 12) := box10542_1_gram2_run0Rows.map Grid.ofRows
private theorem box10542_1_gram2_run0_eq : (box10542_1_gram1_left.bind (run row10542Orientation.signs 12 0x809490629271804197319231403160a8918481434381a081)) = box10542_1_gram2_run0 := by decide +kernel

private theorem box10542_1_gram2_run : box10542_1_gram1_left.bind (run row10542Orientation.signs 12 0x809490629271804197319231403160a8918481434381a081) = box10542_1_gram2_run0 :=
  box10542_1_gram2_run0_eq

def box10542_1_gram2 : Tree 12 := .close 12 0x809490629271804197319231403160a8918481434381a081
private theorem box10542_1_gram2_checked : box10542_1_gram2.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box10542_1_gram2_run (by decide +kernel)

private def box10542_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_1_gram1_right.bind (run row10542Orientation.signs 2 0x43919184))).map Grid.toRows)
private def box10542_1_gram3_run0 : Option (Grid 12) := box10542_1_gram3_run0Rows.map Grid.ofRows
private theorem box10542_1_gram3_run0_eq : (box10542_1_gram1_right.bind (run row10542Orientation.signs 2 0x43919184)) = box10542_1_gram3_run0 := by decide +kernel

private theorem box10542_1_gram3_run : box10542_1_gram1_right.bind (run row10542Orientation.signs 2 0x43919184) = box10542_1_gram3_run0 :=
  box10542_1_gram3_run0_eq

private def box10542_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram3_run0 0 0 1 10 (71448762101121) false).map Grid.toRows)
private def box10542_1_gram3_left : Option (Grid 12) := box10542_1_gram3_leftRows.map Grid.ofRows
private theorem box10542_1_gram3_left_eq : splitChild? row10542Orientation.signs box10542_1_gram3_run0 0 0 1 10 (71448762101121) false = box10542_1_gram3_left := by decide +kernel

private def box10542_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram3_run0 0 0 1 10 (71448762101121) true).map Grid.toRows)
private def box10542_1_gram3_right : Option (Grid 12) := box10542_1_gram3_rightRows.map Grid.ofRows
private theorem box10542_1_gram3_right_eq : splitChild? row10542Orientation.signs box10542_1_gram3_run0 0 0 1 10 (71448762101121) true = box10542_1_gram3_right := by decide +kernel

private def box10542_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_1_gram3_left.bind (run row10542Orientation.signs 3 0xa87387a1a391))).map Grid.toRows)
private def box10542_1_gram4_run0 : Option (Grid 12) := box10542_1_gram4_run0Rows.map Grid.ofRows
private theorem box10542_1_gram4_run0_eq : (box10542_1_gram3_left.bind (run row10542Orientation.signs 3 0xa87387a1a391)) = box10542_1_gram4_run0 := by decide +kernel

private theorem box10542_1_gram4_run : box10542_1_gram3_left.bind (run row10542Orientation.signs 3 0xa87387a1a391) = box10542_1_gram4_run0 :=
  box10542_1_gram4_run0_eq

def box10542_1_gram4 : Tree 12 := .close 3 0xa87387a1a391
private theorem box10542_1_gram4_checked : box10542_1_gram4.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box10542_1_gram4_run (by decide +kernel)

private theorem box10542_1_gram5_run : box10542_1_gram3_right.bind (run row10542Orientation.signs 0 0x0) = box10542_1_gram3_right :=
  run_from_zero row10542Orientation.signs 0 box10542_1_gram3_right

private def box10542_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram3_right 0 0 1 8 (176210239738843) false).map Grid.toRows)
private def box10542_1_gram5_left : Option (Grid 12) := box10542_1_gram5_leftRows.map Grid.ofRows
private theorem box10542_1_gram5_left_eq : splitChild? row10542Orientation.signs box10542_1_gram3_right 0 0 1 8 (176210239738843) false = box10542_1_gram5_left := by decide +kernel

private def box10542_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram3_right 0 0 1 8 (176210239738843) true).map Grid.toRows)
private def box10542_1_gram5_right : Option (Grid 12) := box10542_1_gram5_rightRows.map Grid.ofRows
private theorem box10542_1_gram5_right_eq : splitChild? row10542Orientation.signs box10542_1_gram3_right 0 0 1 8 (176210239738843) true = box10542_1_gram5_right := by decide +kernel

private def box10542_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_1_gram5_left.bind (run row10542Orientation.signs 19 0x431040b9b098b094b084906243919271973192319031403160a89184718387a14381a0818031))).map Grid.toRows)
private def box10542_1_gram6_run0 : Option (Grid 12) := box10542_1_gram6_run0Rows.map Grid.ofRows
private theorem box10542_1_gram6_run0_eq : (box10542_1_gram5_left.bind (run row10542Orientation.signs 19 0x431040b9b098b094b084906243919271973192319031403160a89184718387a14381a0818031)) = box10542_1_gram6_run0 := by decide +kernel

private theorem box10542_1_gram6_run : box10542_1_gram5_left.bind (run row10542Orientation.signs 19 0x431040b9b098b094b084906243919271973192319031403160a89184718387a14381a0818031) = box10542_1_gram6_run0 :=
  box10542_1_gram6_run0_eq

def box10542_1_gram6 : Tree 12 := .close 19 0x431040b9b098b094b084906243919271973192319031403160a89184718387a14381a0818031
private theorem box10542_1_gram6_checked : box10542_1_gram6.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box10542_1_gram6_run (by decide +kernel)

private def box10542_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_1_gram5_right.bind (run row10542Orientation.signs 20 0x431040b9b098b094906292319031403193b860a8b384b3914391a081a0414031b184918443818031))).map Grid.toRows)
private def box10542_1_gram7_run0 : Option (Grid 12) := box10542_1_gram7_run0Rows.map Grid.ofRows
private theorem box10542_1_gram7_run0_eq : (box10542_1_gram5_right.bind (run row10542Orientation.signs 20 0x431040b9b098b094906292319031403193b860a8b384b3914391a081a0414031b184918443818031)) = box10542_1_gram7_run0 := by decide +kernel

private theorem box10542_1_gram7_run : box10542_1_gram5_right.bind (run row10542Orientation.signs 20 0x431040b9b098b094906292319031403193b860a8b384b3914391a081a0414031b184918443818031) = box10542_1_gram7_run0 :=
  box10542_1_gram7_run0_eq

def box10542_1_gram7 : Tree 12 := .close 20 0x431040b9b098b094906292319031403193b860a8b384b3914391a081a0414031b184918443818031
private theorem box10542_1_gram7_checked : box10542_1_gram7.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box10542_1_gram7_run (by decide +kernel)

def box10542_1_gram5 : Tree 12 := .split 0 0x0 1 8 (176210239738843) box10542_1_gram6 box10542_1_gram7
private theorem box10542_1_gram5_checked : box10542_1_gram5.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box10542_1_gram5_run box10542_1_gram5_left_eq box10542_1_gram5_right_eq box10542_1_gram6_checked box10542_1_gram7_checked

def box10542_1_gram3 : Tree 12 := .split 2 0x43919184 1 10 (71448762101121) box10542_1_gram4 box10542_1_gram5
private theorem box10542_1_gram3_checked : box10542_1_gram3.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box10542_1_gram3_run box10542_1_gram3_left_eq box10542_1_gram3_right_eq box10542_1_gram4_checked box10542_1_gram5_checked

def box10542_1_gram1 : Tree 12 := .split 10 0x8143a04143104031431040314310a1b440314310 1 8 (147893724525307) box10542_1_gram2 box10542_1_gram3
private theorem box10542_1_gram1_checked : box10542_1_gram1.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box10542_1_gram1_run box10542_1_gram1_left_eq box10542_1_gram1_right_eq box10542_1_gram2_checked box10542_1_gram3_checked

private def box10542_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_1_gram0_right.bind (run row10542Orientation.signs 8 0x81434031431040314310a04140314310))).map Grid.toRows)
private def box10542_1_gram8_run0 : Option (Grid 12) := box10542_1_gram8_run0Rows.map Grid.ofRows
private theorem box10542_1_gram8_run0_eq : (box10542_1_gram0_right.bind (run row10542Orientation.signs 8 0x81434031431040314310a04140314310)) = box10542_1_gram8_run0 := by decide +kernel

private theorem box10542_1_gram8_run : box10542_1_gram0_right.bind (run row10542Orientation.signs 8 0x81434031431040314310a04140314310) = box10542_1_gram8_run0 :=
  box10542_1_gram8_run0_eq

private def box10542_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram8_run0 0 0 1 8 (147893724525307) false).map Grid.toRows)
private def box10542_1_gram8_left : Option (Grid 12) := box10542_1_gram8_leftRows.map Grid.ofRows
private theorem box10542_1_gram8_left_eq : splitChild? row10542Orientation.signs box10542_1_gram8_run0 0 0 1 8 (147893724525307) false = box10542_1_gram8_left := by decide +kernel

private def box10542_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram8_run0 0 0 1 8 (147893724525307) true).map Grid.toRows)
private def box10542_1_gram8_right : Option (Grid 12) := box10542_1_gram8_rightRows.map Grid.ofRows
private theorem box10542_1_gram8_right_eq : splitChild? row10542Orientation.signs box10542_1_gram8_run0 0 0 1 8 (147893724525307) true = box10542_1_gram8_right := by decide +kernel

private def box10542_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_1_gram8_left.bind (run row10542Orientation.signs 14 0x4098809490629271804197319231403160a89184a083814343818041))).map Grid.toRows)
private def box10542_1_gram9_run0 : Option (Grid 12) := box10542_1_gram9_run0Rows.map Grid.ofRows
private theorem box10542_1_gram9_run0_eq : (box10542_1_gram8_left.bind (run row10542Orientation.signs 14 0x4098809490629271804197319231403160a89184a083814343818041)) = box10542_1_gram9_run0 := by decide +kernel

private theorem box10542_1_gram9_run : box10542_1_gram8_left.bind (run row10542Orientation.signs 14 0x4098809490629271804197319231403160a89184a083814343818041) = box10542_1_gram9_run0 :=
  box10542_1_gram9_run0_eq

def box10542_1_gram9 : Tree 12 := .close 14 0x4098809490629271804197319231403160a89184a083814343818041
private theorem box10542_1_gram9_checked : box10542_1_gram9.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box10542_1_gram9_run (by decide +kernel)

private theorem box10542_1_gram10_run : box10542_1_gram8_right.bind (run row10542Orientation.signs 0 0x0) = box10542_1_gram8_right :=
  run_from_zero row10542Orientation.signs 0 box10542_1_gram8_right

private def box10542_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram8_right 0 0 1 10 (160151149044909) false).map Grid.toRows)
private def box10542_1_gram10_left : Option (Grid 12) := box10542_1_gram10_leftRows.map Grid.ofRows
private theorem box10542_1_gram10_left_eq : splitChild? row10542Orientation.signs box10542_1_gram8_right 0 0 1 10 (160151149044909) false = box10542_1_gram10_left := by decide +kernel

private def box10542_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram8_right 0 0 1 10 (160151149044909) true).map Grid.toRows)
private def box10542_1_gram10_right : Option (Grid 12) := box10542_1_gram10_rightRows.map Grid.ofRows
private theorem box10542_1_gram10_right_eq : splitChild? row10542Orientation.signs box10542_1_gram8_right 0 0 1 10 (160151149044909) true = box10542_1_gram10_right := by decide +kernel

private theorem box10542_1_gram11_run : box10542_1_gram10_left.bind (run row10542Orientation.signs 0 0x0) = box10542_1_gram10_left :=
  run_from_zero row10542Orientation.signs 0 box10542_1_gram10_left

private def box10542_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram10_left 0 0 1 8 (176210239738843) false).map Grid.toRows)
private def box10542_1_gram11_left : Option (Grid 12) := box10542_1_gram11_leftRows.map Grid.ofRows
private theorem box10542_1_gram11_left_eq : splitChild? row10542Orientation.signs box10542_1_gram10_left 0 0 1 8 (176210239738843) false = box10542_1_gram11_left := by decide +kernel

private def box10542_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram10_left 0 0 1 8 (176210239738843) true).map Grid.toRows)
private def box10542_1_gram11_right : Option (Grid 12) := box10542_1_gram11_rightRows.map Grid.ofRows
private theorem box10542_1_gram11_right_eq : splitChild? row10542Orientation.signs box10542_1_gram10_left 0 0 1 8 (176210239738843) true = box10542_1_gram11_right := by decide +kernel

private def box10542_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_1_gram11_left.bind (run row10542Orientation.signs 12 0x90629231903193b860a8b384b3914391b1849184a0818031))).map Grid.toRows)
private def box10542_1_gram12_run0 : Option (Grid 12) := box10542_1_gram12_run0Rows.map Grid.ofRows
private theorem box10542_1_gram12_run0_eq : (box10542_1_gram11_left.bind (run row10542Orientation.signs 12 0x90629231903193b860a8b384b3914391b1849184a0818031)) = box10542_1_gram12_run0 := by decide +kernel

private theorem box10542_1_gram12_run : box10542_1_gram11_left.bind (run row10542Orientation.signs 12 0x90629231903193b860a8b384b3914391b1849184a0818031) = box10542_1_gram12_run0 :=
  box10542_1_gram12_run0_eq

def box10542_1_gram12 : Tree 12 := .close 12 0x90629231903193b860a8b384b3914391b1849184a0818031
private theorem box10542_1_gram12_checked : box10542_1_gram12.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box10542_1_gram12_run (by decide +kernel)

private def box10542_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_1_gram11_right.bind (run row10542Orientation.signs 22 0x431040b9b098b0949062923190313240421042969231648093b8b384403143b860a8b3914391b18491848031))).map Grid.toRows)
private def box10542_1_gram13_run0 : Option (Grid 12) := box10542_1_gram13_run0Rows.map Grid.ofRows
private theorem box10542_1_gram13_run0_eq : (box10542_1_gram11_right.bind (run row10542Orientation.signs 22 0x431040b9b098b0949062923190313240421042969231648093b8b384403143b860a8b3914391b18491848031)) = box10542_1_gram13_run0 := by decide +kernel

private theorem box10542_1_gram13_run : box10542_1_gram11_right.bind (run row10542Orientation.signs 22 0x431040b9b098b0949062923190313240421042969231648093b8b384403143b860a8b3914391b18491848031) = box10542_1_gram13_run0 :=
  box10542_1_gram13_run0_eq

def box10542_1_gram13 : Tree 12 := .close 22 0x431040b9b098b0949062923190313240421042969231648093b8b384403143b860a8b3914391b18491848031
private theorem box10542_1_gram13_checked : box10542_1_gram13.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box10542_1_gram13_run (by decide +kernel)

def box10542_1_gram11 : Tree 12 := .split 0 0x0 1 8 (176210239738843) box10542_1_gram12 box10542_1_gram13
private theorem box10542_1_gram11_checked : box10542_1_gram11.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box10542_1_gram11_run box10542_1_gram11_left_eq box10542_1_gram11_right_eq box10542_1_gram12_checked box10542_1_gram13_checked

private theorem box10542_1_gram14_run : box10542_1_gram10_right.bind (run row10542Orientation.signs 0 0x0) = box10542_1_gram10_right :=
  run_from_zero row10542Orientation.signs 0 box10542_1_gram10_right

private def box10542_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram10_right 0 0 1 8 (176210239738843) false).map Grid.toRows)
private def box10542_1_gram14_left : Option (Grid 12) := box10542_1_gram14_leftRows.map Grid.ofRows
private theorem box10542_1_gram14_left_eq : splitChild? row10542Orientation.signs box10542_1_gram10_right 0 0 1 8 (176210239738843) false = box10542_1_gram14_left := by decide +kernel

private def box10542_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_1_gram10_right 0 0 1 8 (176210239738843) true).map Grid.toRows)
private def box10542_1_gram14_right : Option (Grid 12) := box10542_1_gram14_rightRows.map Grid.ofRows
private theorem box10542_1_gram14_right_eq : splitChild? row10542Orientation.signs box10542_1_gram10_right 0 0 1 8 (176210239738843) true = box10542_1_gram14_right := by decide +kernel

private def box10542_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_1_gram14_left.bind (run row10542Orientation.signs 17 0x40988094906292314031431093b860a8b384b39143914031b1849184a08343818031))).map Grid.toRows)
private def box10542_1_gram15_run0 : Option (Grid 12) := box10542_1_gram15_run0Rows.map Grid.ofRows
private theorem box10542_1_gram15_run0_eq : (box10542_1_gram14_left.bind (run row10542Orientation.signs 17 0x40988094906292314031431093b860a8b384b39143914031b1849184a08343818031)) = box10542_1_gram15_run0 := by decide +kernel

private theorem box10542_1_gram15_run : box10542_1_gram14_left.bind (run row10542Orientation.signs 17 0x40988094906292314031431093b860a8b384b39143914031b1849184a08343818031) = box10542_1_gram15_run0 :=
  box10542_1_gram15_run0_eq

def box10542_1_gram15 : Tree 12 := .close 17 0x40988094906292314031431093b860a8b384b39143914031b1849184a08343818031
private theorem box10542_1_gram15_checked : box10542_1_gram15.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box10542_1_gram15_run (by decide +kernel)

private def box10542_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_1_gram14_right.bind (run row10542Orientation.signs 22 0x431040b9b098b0949062923190313240421042969231648093b8b384403143b860a8b3914391b18491848031))).map Grid.toRows)
private def box10542_1_gram16_run0 : Option (Grid 12) := box10542_1_gram16_run0Rows.map Grid.ofRows
private theorem box10542_1_gram16_run0_eq : (box10542_1_gram14_right.bind (run row10542Orientation.signs 22 0x431040b9b098b0949062923190313240421042969231648093b8b384403143b860a8b3914391b18491848031)) = box10542_1_gram16_run0 := by decide +kernel

private theorem box10542_1_gram16_run : box10542_1_gram14_right.bind (run row10542Orientation.signs 22 0x431040b9b098b0949062923190313240421042969231648093b8b384403143b860a8b3914391b18491848031) = box10542_1_gram16_run0 :=
  box10542_1_gram16_run0_eq

def box10542_1_gram16 : Tree 12 := .close 22 0x431040b9b098b0949062923190313240421042969231648093b8b384403143b860a8b3914391b18491848031
private theorem box10542_1_gram16_checked : box10542_1_gram16.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box10542_1_gram16_run (by decide +kernel)

def box10542_1_gram14 : Tree 12 := .split 0 0x0 1 8 (176210239738843) box10542_1_gram15 box10542_1_gram16
private theorem box10542_1_gram14_checked : box10542_1_gram14.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box10542_1_gram14_run box10542_1_gram14_left_eq box10542_1_gram14_right_eq box10542_1_gram15_checked box10542_1_gram16_checked

def box10542_1_gram10 : Tree 12 := .split 0 0x0 1 10 (160151149044909) box10542_1_gram11 box10542_1_gram14
private theorem box10542_1_gram10_checked : box10542_1_gram10.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box10542_1_gram10_run box10542_1_gram10_left_eq box10542_1_gram10_right_eq box10542_1_gram11_checked box10542_1_gram14_checked

def box10542_1_gram8 : Tree 12 := .split 8 0x81434031431040314310a04140314310 1 8 (147893724525307) box10542_1_gram9 box10542_1_gram10
private theorem box10542_1_gram8_checked : box10542_1_gram8.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box10542_1_gram8_run box10542_1_gram8_left_eq box10542_1_gram8_right_eq box10542_1_gram9_checked box10542_1_gram10_checked

def box10542_1_gram0 : Tree 12 := .split 19 0x40312130431032104031213043103210403121303210a9b4b19487a3a0839083439121303210 1 10 (115775543137439) box10542_1_gram1 box10542_1_gram8
private theorem box10542_1_gram0_checked : box10542_1_gram0.checkToFrom row10542Orientation.signs (fun _ => false) box10542_1_start = true :=
  Tree.checkToFrom_split_eq box10542_1_gram0_run box10542_1_gram0_left_eq box10542_1_gram0_right_eq box10542_1_gram1_checked box10542_1_gram8_checked

def box10542_1 : CoherenceTree 12 := .box box10542_1_gram0

theorem box10542_1_checked : box10542_1.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10542Pattern) (s := row10542Orientation.signs) (cuts := row10542Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box10542_1_gram0)
    box10542_1_start_eq box10542_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
