module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (198516384590305, 198946249656300)))).map Grid.toRows)
private def box34449_10_start : Option (Grid 11) := box34449_10_startRows.map Grid.ofRows
private theorem box34449_10_start_eq : (some (angleStart row34449Pattern row34449Cuts (198516384590305, 198946249656300))) = box34449_10_start := by decide +kernel

private def box34449_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_start.bind (run row34449Orientation.signs 4 0x2130703260313270))).map Grid.toRows)
private def box34449_10_gram0_run0 : Option (Grid 11) := box34449_10_gram0_run0Rows.map Grid.ofRows
private theorem box34449_10_gram0_run0_eq : (box34449_10_start.bind (run row34449Orientation.signs 4 0x2130703260313270)) = box34449_10_gram0_run0 := by decide +kernel

private theorem box34449_10_gram0_run : box34449_10_start.bind (run row34449Orientation.signs 4 0x2130703260313270) = box34449_10_gram0_run0 :=
  box34449_10_gram0_run0_eq

private def box34449_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram0_run0 0 0 1 9 (98743659251047) false).map Grid.toRows)
private def box34449_10_gram0_left : Option (Grid 11) := box34449_10_gram0_leftRows.map Grid.ofRows
private theorem box34449_10_gram0_left_eq : splitChild? row34449Orientation.signs box34449_10_gram0_run0 0 0 1 9 (98743659251047) false = box34449_10_gram0_left := by decide +kernel

private def box34449_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram0_run0 0 0 1 9 (98743659251047) true).map Grid.toRows)
private def box34449_10_gram0_right : Option (Grid 11) := box34449_10_gram0_rightRows.map Grid.ofRows
private theorem box34449_10_gram0_right_eq : splitChild? row34449Orientation.signs box34449_10_gram0_run0 0 0 1 9 (98743659251047) true = box34449_10_gram0_right := by decide +kernel

private theorem box34449_10_gram1_run : box34449_10_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_10_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_10_gram0_left

private def box34449_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram0_left 0 0 3 9 (-98743659251047) false).map Grid.toRows)
private def box34449_10_gram1_left : Option (Grid 11) := box34449_10_gram1_leftRows.map Grid.ofRows
private theorem box34449_10_gram1_left_eq : splitChild? row34449Orientation.signs box34449_10_gram0_left 0 0 3 9 (-98743659251047) false = box34449_10_gram1_left := by decide +kernel

private def box34449_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram0_left 0 0 3 9 (-98743659251047) true).map Grid.toRows)
private def box34449_10_gram1_right : Option (Grid 11) := box34449_10_gram1_rightRows.map Grid.ofRows
private theorem box34449_10_gram1_right_eq : splitChild? row34449Orientation.signs box34449_10_gram0_left 0 0 3 9 (-98743659251047) true = box34449_10_gram1_right := by decide +kernel

private def box34449_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram1_left.bind (run row34449Orientation.signs 1 0x9043))).map Grid.toRows)
private def box34449_10_gram2_run0 : Option (Grid 11) := box34449_10_gram2_run0Rows.map Grid.ofRows
private theorem box34449_10_gram2_run0_eq : (box34449_10_gram1_left.bind (run row34449Orientation.signs 1 0x9043)) = box34449_10_gram2_run0 := by decide +kernel

private theorem box34449_10_gram2_run : box34449_10_gram1_left.bind (run row34449Orientation.signs 1 0x9043) = box34449_10_gram2_run0 :=
  box34449_10_gram2_run0_eq

private def box34449_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram2_run0 0 0 1 9 (48642364048420) false).map Grid.toRows)
private def box34449_10_gram2_left : Option (Grid 11) := box34449_10_gram2_leftRows.map Grid.ofRows
private theorem box34449_10_gram2_left_eq : splitChild? row34449Orientation.signs box34449_10_gram2_run0 0 0 1 9 (48642364048420) false = box34449_10_gram2_left := by decide +kernel

private def box34449_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram2_run0 0 0 1 9 (48642364048420) true).map Grid.toRows)
private def box34449_10_gram2_right : Option (Grid 11) := box34449_10_gram2_rightRows.map Grid.ofRows
private theorem box34449_10_gram2_right_eq : splitChild? row34449Orientation.signs box34449_10_gram2_run0 0 0 1 9 (48642364048420) true = box34449_10_gram2_right := by decide +kernel

private theorem box34449_10_gram3_run : box34449_10_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_10_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_10_gram2_left

private def box34449_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram2_left 0 0 3 9 (-148811718746650) false).map Grid.toRows)
private def box34449_10_gram3_left : Option (Grid 11) := box34449_10_gram3_leftRows.map Grid.ofRows
private theorem box34449_10_gram3_left_eq : splitChild? row34449Orientation.signs box34449_10_gram2_left 0 0 3 9 (-148811718746650) false = box34449_10_gram3_left := by decide +kernel

private def box34449_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram2_left 0 0 3 9 (-148811718746650) true).map Grid.toRows)
private def box34449_10_gram3_right : Option (Grid 11) := box34449_10_gram3_rightRows.map Grid.ofRows
private theorem box34449_10_gram3_right_eq : splitChild? row34449Orientation.signs box34449_10_gram2_left 0 0 3 9 (-148811718746650) true = box34449_10_gram3_right := by decide +kernel

private def box34449_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram3_left.bind (run row34449Orientation.signs 1 0x7398))).map Grid.toRows)
private def box34449_10_gram4_run0 : Option (Grid 11) := box34449_10_gram4_run0Rows.map Grid.ofRows
private theorem box34449_10_gram4_run0_eq : (box34449_10_gram3_left.bind (run row34449Orientation.signs 1 0x7398)) = box34449_10_gram4_run0 := by decide +kernel

private theorem box34449_10_gram4_run : box34449_10_gram3_left.bind (run row34449Orientation.signs 1 0x7398) = box34449_10_gram4_run0 :=
  box34449_10_gram4_run0_eq

def box34449_10_gram4 : Tree 11 := .close 1 0x7398
private theorem box34449_10_gram4_checked : box34449_10_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram4_run (by decide +kernel)

private def box34449_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram3_right.bind (run row34449Orientation.signs 1 0x8793))).map Grid.toRows)
private def box34449_10_gram5_run0 : Option (Grid 11) := box34449_10_gram5_run0Rows.map Grid.ofRows
private theorem box34449_10_gram5_run0_eq : (box34449_10_gram3_right.bind (run row34449Orientation.signs 1 0x8793)) = box34449_10_gram5_run0 := by decide +kernel

private theorem box34449_10_gram5_run : box34449_10_gram3_right.bind (run row34449Orientation.signs 1 0x8793) = box34449_10_gram5_run0 :=
  box34449_10_gram5_run0_eq

private def box34449_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram5_run0 0 0 1 9 (23591716447107) false).map Grid.toRows)
private def box34449_10_gram5_left : Option (Grid 11) := box34449_10_gram5_leftRows.map Grid.ofRows
private theorem box34449_10_gram5_left_eq : splitChild? row34449Orientation.signs box34449_10_gram5_run0 0 0 1 9 (23591716447107) false = box34449_10_gram5_left := by decide +kernel

private def box34449_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram5_run0 0 0 1 9 (23591716447107) true).map Grid.toRows)
private def box34449_10_gram5_right : Option (Grid 11) := box34449_10_gram5_rightRows.map Grid.ofRows
private theorem box34449_10_gram5_right_eq : splitChild? row34449Orientation.signs box34449_10_gram5_run0 0 0 1 9 (23591716447107) true = box34449_10_gram5_right := by decide +kernel

private def box34449_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram5_left.bind (run row34449Orientation.signs 8 0x7064607270627691967176406074706460727691967470646072769196817194709386919651964194319031))).map Grid.toRows)
private def box34449_10_gram6_run0 : Option (Grid 11) := box34449_10_gram6_run0Rows.map Grid.ofRows
private theorem box34449_10_gram6_run0_eq : (box34449_10_gram5_left.bind (run row34449Orientation.signs 8 0x7064607270627691967176406074706460727691967470646072769196817194709386919651964194319031)) = box34449_10_gram6_run0 := by decide +kernel

private def box34449_10_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram6_run0.bind (run row34449Orientation.signs 8 0x70646072706276919671764060747064607276919674706460727691))).map Grid.toRows)
private def box34449_10_gram6_run8 : Option (Grid 11) := box34449_10_gram6_run8Rows.map Grid.ofRows
private theorem box34449_10_gram6_run8_eq : (box34449_10_gram6_run0.bind (run row34449Orientation.signs 8 0x70646072706276919671764060747064607276919674706460727691)) = box34449_10_gram6_run8 := by decide +kernel

private def box34449_10_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram6_run8.bind (run row34449Orientation.signs 6 0x706460727062769196717640))).map Grid.toRows)
private def box34449_10_gram6_run16 : Option (Grid 11) := box34449_10_gram6_run16Rows.map Grid.ofRows
private theorem box34449_10_gram6_run16_eq : (box34449_10_gram6_run8.bind (run row34449Orientation.signs 6 0x706460727062769196717640)) = box34449_10_gram6_run16 := by decide +kernel

private theorem box34449_10_gram6_run : box34449_10_gram5_left.bind (run row34449Orientation.signs 22 0x7064607270627691967176406074706460727691967470646072769196817194709386919651964194319031) = box34449_10_gram6_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x7064607270627691967176406074706460727691967470646072769196817194709386919651964194319031 box34449_10_gram6_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x70646072706276919671764060747064607276919674706460727691 box34449_10_gram6_run8_eq (box34449_10_gram6_run16_eq))

def box34449_10_gram6 : Tree 11 := .close 22 0x7064607270627691967176406074706460727691967470646072769196817194709386919651964194319031
private theorem box34449_10_gram6_checked : box34449_10_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram6_run (by decide +kernel)

private def box34449_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram5_right.bind (run row34449Orientation.signs 3 0x768171949431))).map Grid.toRows)
private def box34449_10_gram7_run0 : Option (Grid 11) := box34449_10_gram7_run0Rows.map Grid.ofRows
private theorem box34449_10_gram7_run0_eq : (box34449_10_gram5_right.bind (run row34449Orientation.signs 3 0x768171949431)) = box34449_10_gram7_run0 := by decide +kernel

private theorem box34449_10_gram7_run : box34449_10_gram5_right.bind (run row34449Orientation.signs 3 0x768171949431) = box34449_10_gram7_run0 :=
  box34449_10_gram7_run0_eq

private def box34449_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram7_run0 0 0 3 9 (-123777688998849) false).map Grid.toRows)
private def box34449_10_gram7_left : Option (Grid 11) := box34449_10_gram7_leftRows.map Grid.ofRows
private theorem box34449_10_gram7_left_eq : splitChild? row34449Orientation.signs box34449_10_gram7_run0 0 0 3 9 (-123777688998849) false = box34449_10_gram7_left := by decide +kernel

private def box34449_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram7_run0 0 0 3 9 (-123777688998849) true).map Grid.toRows)
private def box34449_10_gram7_right : Option (Grid 11) := box34449_10_gram7_rightRows.map Grid.ofRows
private theorem box34449_10_gram7_right_eq : splitChild? row34449Orientation.signs box34449_10_gram7_run0 0 0 3 9 (-123777688998849) true = box34449_10_gram7_right := by decide +kernel

private def box34449_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram7_left.bind (run row34449Orientation.signs 8 0x967292739681327096a8861085738073a953607276818793714370437398))).map Grid.toRows)
private def box34449_10_gram8_run0 : Option (Grid 11) := box34449_10_gram8_run0Rows.map Grid.ofRows
private theorem box34449_10_gram8_run0_eq : (box34449_10_gram7_left.bind (run row34449Orientation.signs 8 0x967292739681327096a8861085738073a953607276818793714370437398)) = box34449_10_gram8_run0 := by decide +kernel

private def box34449_10_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram8_run0.bind (run row34449Orientation.signs 7 0x967292739681327096a886108573))).map Grid.toRows)
private def box34449_10_gram8_run8 : Option (Grid 11) := box34449_10_gram8_run8Rows.map Grid.ofRows
private theorem box34449_10_gram8_run8_eq : (box34449_10_gram8_run0.bind (run row34449Orientation.signs 7 0x967292739681327096a886108573)) = box34449_10_gram8_run8 := by decide +kernel

private theorem box34449_10_gram8_run : box34449_10_gram7_left.bind (run row34449Orientation.signs 15 0x967292739681327096a8861085738073a953607276818793714370437398) = box34449_10_gram8_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x967292739681327096a8861085738073a953607276818793714370437398 box34449_10_gram8_run0_eq (box34449_10_gram8_run8_eq)

private def box34449_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram8_run8 0 0 1 9 (36117040247763) false).map Grid.toRows)
private def box34449_10_gram8_left : Option (Grid 11) := box34449_10_gram8_leftRows.map Grid.ofRows
private theorem box34449_10_gram8_left_eq : splitChild? row34449Orientation.signs box34449_10_gram8_run8 0 0 1 9 (36117040247763) false = box34449_10_gram8_left := by decide +kernel

private def box34449_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram8_run8 0 0 1 9 (36117040247763) true).map Grid.toRows)
private def box34449_10_gram8_right : Option (Grid 11) := box34449_10_gram8_rightRows.map Grid.ofRows
private theorem box34449_10_gram8_right_eq : splitChild? row34449Orientation.signs box34449_10_gram8_run8 0 0 1 9 (36117040247763) true = box34449_10_gram8_right := by decide +kernel

private def box34449_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram8_left.bind (run row34449Orientation.signs 8 0x706460727062769196817081608171949431))).map Grid.toRows)
private def box34449_10_gram9_run0 : Option (Grid 11) := box34449_10_gram9_run0Rows.map Grid.ofRows
private theorem box34449_10_gram9_run0_eq : (box34449_10_gram8_left.bind (run row34449Orientation.signs 8 0x706460727062769196817081608171949431)) = box34449_10_gram9_run0 := by decide +kernel

private def box34449_10_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram9_run0.bind (run row34449Orientation.signs 1 0x7064))).map Grid.toRows)
private def box34449_10_gram9_run8 : Option (Grid 11) := box34449_10_gram9_run8Rows.map Grid.ofRows
private theorem box34449_10_gram9_run8_eq : (box34449_10_gram9_run0.bind (run row34449Orientation.signs 1 0x7064)) = box34449_10_gram9_run8 := by decide +kernel

private theorem box34449_10_gram9_run : box34449_10_gram8_left.bind (run row34449Orientation.signs 9 0x706460727062769196817081608171949431) = box34449_10_gram9_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x706460727062769196817081608171949431 box34449_10_gram9_run0_eq (box34449_10_gram9_run8_eq)

def box34449_10_gram9 : Tree 11 := .close 9 0x706460727062769196817081608171949431
private theorem box34449_10_gram9_checked : box34449_10_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram9_run (by decide +kernel)

private def box34449_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram8_right.bind (run row34449Orientation.signs 8 0x408686a5807360727062869176919640654065a871946194609496747064504360727691859184915491509190419431))).map Grid.toRows)
private def box34449_10_gram10_run0 : Option (Grid 11) := box34449_10_gram10_run0Rows.map Grid.ofRows
private theorem box34449_10_gram10_run0_eq : (box34449_10_gram8_right.bind (run row34449Orientation.signs 8 0x408686a5807360727062869176919640654065a871946194609496747064504360727691859184915491509190419431)) = box34449_10_gram10_run0 := by decide +kernel

private def box34449_10_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram10_run0.bind (run row34449Orientation.signs 8 0x408686a5807360727062869176919640654065a8719461946094967470645043))).map Grid.toRows)
private def box34449_10_gram10_run8 : Option (Grid 11) := box34449_10_gram10_run8Rows.map Grid.ofRows
private theorem box34449_10_gram10_run8_eq : (box34449_10_gram10_run0.bind (run row34449Orientation.signs 8 0x408686a5807360727062869176919640654065a8719461946094967470645043)) = box34449_10_gram10_run8 := by decide +kernel

private def box34449_10_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram10_run8.bind (run row34449Orientation.signs 8 0x408686a5807360727062869176919640))).map Grid.toRows)
private def box34449_10_gram10_run16 : Option (Grid 11) := box34449_10_gram10_run16Rows.map Grid.ofRows
private theorem box34449_10_gram10_run16_eq : (box34449_10_gram10_run8.bind (run row34449Orientation.signs 8 0x408686a5807360727062869176919640)) = box34449_10_gram10_run16 := by decide +kernel

private theorem box34449_10_gram10_run : box34449_10_gram8_right.bind (run row34449Orientation.signs 24 0x408686a5807360727062869176919640654065a871946194609496747064504360727691859184915491509190419431) = box34449_10_gram10_run16 :=
  run_from_eq row34449Orientation.signs 8 16 0x408686a5807360727062869176919640654065a871946194609496747064504360727691859184915491509190419431 box34449_10_gram10_run0_eq (run_from_eq row34449Orientation.signs 8 8 0x408686a5807360727062869176919640654065a8719461946094967470645043 box34449_10_gram10_run8_eq (box34449_10_gram10_run16_eq))

def box34449_10_gram10 : Tree 11 := .close 24 0x408686a5807360727062869176919640654065a871946194609496747064504360727691859184915491509190419431
private theorem box34449_10_gram10_checked : box34449_10_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram10_run (by decide +kernel)

def box34449_10_gram8 : Tree 11 := .split 15 0x967292739681327096a8861085738073a953607276818793714370437398 1 9 (36117040247763) box34449_10_gram9 box34449_10_gram10
private theorem box34449_10_gram8_checked : box34449_10_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram8_run box34449_10_gram8_left_eq box34449_10_gram8_right_eq box34449_10_gram9_checked box34449_10_gram10_checked

private def box34449_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram7_right.bind (run row34449Orientation.signs 8 0x6074607276919681967186717641703196407194967494319031))).map Grid.toRows)
private def box34449_10_gram11_run0 : Option (Grid 11) := box34449_10_gram11_run0Rows.map Grid.ofRows
private theorem box34449_10_gram11_run0_eq : (box34449_10_gram7_right.bind (run row34449Orientation.signs 8 0x6074607276919681967186717641703196407194967494319031)) = box34449_10_gram11_run0 := by decide +kernel

private def box34449_10_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram11_run0.bind (run row34449Orientation.signs 5 0x60746072769196819671))).map Grid.toRows)
private def box34449_10_gram11_run8 : Option (Grid 11) := box34449_10_gram11_run8Rows.map Grid.ofRows
private theorem box34449_10_gram11_run8_eq : (box34449_10_gram11_run0.bind (run row34449Orientation.signs 5 0x60746072769196819671)) = box34449_10_gram11_run8 := by decide +kernel

private theorem box34449_10_gram11_run : box34449_10_gram7_right.bind (run row34449Orientation.signs 13 0x6074607276919681967186717641703196407194967494319031) = box34449_10_gram11_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x6074607276919681967186717641703196407194967494319031 box34449_10_gram11_run0_eq (box34449_10_gram11_run8_eq)

def box34449_10_gram11 : Tree 11 := .close 13 0x6074607276919681967186717641703196407194967494319031
private theorem box34449_10_gram11_checked : box34449_10_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram11_run (by decide +kernel)

def box34449_10_gram7 : Tree 11 := .split 3 0x768171949431 3 9 (-123777688998849) box34449_10_gram8 box34449_10_gram11
private theorem box34449_10_gram7_checked : box34449_10_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram7_run box34449_10_gram7_left_eq box34449_10_gram7_right_eq box34449_10_gram8_checked box34449_10_gram11_checked

def box34449_10_gram5 : Tree 11 := .split 1 0x8793 1 9 (23591716447107) box34449_10_gram6 box34449_10_gram7
private theorem box34449_10_gram5_checked : box34449_10_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram5_run box34449_10_gram5_left_eq box34449_10_gram5_right_eq box34449_10_gram6_checked box34449_10_gram7_checked

def box34449_10_gram3 : Tree 11 := .split 0 0x0 3 9 (-148811718746650) box34449_10_gram4 box34449_10_gram5
private theorem box34449_10_gram3_checked : box34449_10_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram3_run box34449_10_gram3_left_eq box34449_10_gram3_right_eq box34449_10_gram4_checked box34449_10_gram5_checked

private def box34449_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram2_right.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_10_gram12_run0 : Option (Grid 11) := box34449_10_gram12_run0Rows.map Grid.ofRows
private theorem box34449_10_gram12_run0_eq : (box34449_10_gram2_right.bind (run row34449Orientation.signs 1 0x9341)) = box34449_10_gram12_run0 := by decide +kernel

private theorem box34449_10_gram12_run : box34449_10_gram2_right.bind (run row34449Orientation.signs 1 0x9341) = box34449_10_gram12_run0 :=
  box34449_10_gram12_run0_eq

private def box34449_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram12_run0 0 0 3 9 (-137175955501128) false).map Grid.toRows)
private def box34449_10_gram12_left : Option (Grid 11) := box34449_10_gram12_leftRows.map Grid.ofRows
private theorem box34449_10_gram12_left_eq : splitChild? row34449Orientation.signs box34449_10_gram12_run0 0 0 3 9 (-137175955501128) false = box34449_10_gram12_left := by decide +kernel

private def box34449_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram12_run0 0 0 3 9 (-137175955501128) true).map Grid.toRows)
private def box34449_10_gram12_right : Option (Grid 11) := box34449_10_gram12_rightRows.map Grid.ofRows
private theorem box34449_10_gram12_right_eq : splitChild? row34449Orientation.signs box34449_10_gram12_run0 0 0 3 9 (-137175955501128) true = box34449_10_gram12_right := by decide +kernel

private def box34449_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram12_left.bind (run row34449Orientation.signs 8 0x80648093907386436372607284917681904132709387879394738473714370437398))).map Grid.toRows)
private def box34449_10_gram13_run0 : Option (Grid 11) := box34449_10_gram13_run0Rows.map Grid.ofRows
private theorem box34449_10_gram13_run0_eq : (box34449_10_gram12_left.bind (run row34449Orientation.signs 8 0x80648093907386436372607284917681904132709387879394738473714370437398)) = box34449_10_gram13_run0 := by decide +kernel

private def box34449_10_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram13_run0.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176819041))).map Grid.toRows)
private def box34449_10_gram13_run8 : Option (Grid 11) := box34449_10_gram13_run8Rows.map Grid.ofRows
private theorem box34449_10_gram13_run8_eq : (box34449_10_gram13_run0.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176819041)) = box34449_10_gram13_run8 := by decide +kernel

private def box34449_10_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram13_run8.bind (run row34449Orientation.signs 1 0x8064))).map Grid.toRows)
private def box34449_10_gram13_run16 : Option (Grid 11) := box34449_10_gram13_run16Rows.map Grid.ofRows
private theorem box34449_10_gram13_run16_eq : (box34449_10_gram13_run8.bind (run row34449Orientation.signs 1 0x8064)) = box34449_10_gram13_run16 := by decide +kernel

private theorem box34449_10_gram13_run : box34449_10_gram12_left.bind (run row34449Orientation.signs 17 0x80648093907386436372607284917681904132709387879394738473714370437398) = box34449_10_gram13_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x80648093907386436372607284917681904132709387879394738473714370437398 box34449_10_gram13_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x806480939073864363726072849176819041 box34449_10_gram13_run8_eq (box34449_10_gram13_run16_eq))

def box34449_10_gram13 : Tree 11 := .close 17 0x80648093907386436372607284917681904132709387879394738473714370437398
private theorem box34449_10_gram13_checked : box34449_10_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram13_run (by decide +kernel)

private def box34449_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram12_right.bind (run row34449Orientation.signs 2 0x85738793))).map Grid.toRows)
private def box34449_10_gram14_run0 : Option (Grid 11) := box34449_10_gram14_run0Rows.map Grid.ofRows
private theorem box34449_10_gram14_run0_eq : (box34449_10_gram12_right.bind (run row34449Orientation.signs 2 0x85738793)) = box34449_10_gram14_run0 := by decide +kernel

private theorem box34449_10_gram14_run : box34449_10_gram12_right.bind (run row34449Orientation.signs 2 0x85738793) = box34449_10_gram14_run0 :=
  box34449_10_gram14_run0_eq

private def box34449_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram14_run0 0 0 1 9 (73693011649733) false).map Grid.toRows)
private def box34449_10_gram14_left : Option (Grid 11) := box34449_10_gram14_leftRows.map Grid.ofRows
private theorem box34449_10_gram14_left_eq : splitChild? row34449Orientation.signs box34449_10_gram14_run0 0 0 1 9 (73693011649733) false = box34449_10_gram14_left := by decide +kernel

private def box34449_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram14_run0 0 0 1 9 (73693011649733) true).map Grid.toRows)
private def box34449_10_gram14_right : Option (Grid 11) := box34449_10_gram14_rightRows.map Grid.ofRows
private theorem box34449_10_gram14_right_eq : splitChild? row34449Orientation.signs box34449_10_gram14_run0 0 0 1 9 (73693011649733) true = box34449_10_gram14_right := by decide +kernel

private theorem box34449_10_gram15_run : box34449_10_gram14_left.bind (run row34449Orientation.signs 0 0x0) = box34449_10_gram14_left :=
  run_from_zero row34449Orientation.signs 0 box34449_10_gram14_left

private def box34449_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram14_left 0 0 3 9 (-117959807376088) false).map Grid.toRows)
private def box34449_10_gram15_left : Option (Grid 11) := box34449_10_gram15_leftRows.map Grid.ofRows
private theorem box34449_10_gram15_left_eq : splitChild? row34449Orientation.signs box34449_10_gram14_left 0 0 3 9 (-117959807376088) false = box34449_10_gram15_left := by decide +kernel

private def box34449_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram14_left 0 0 3 9 (-117959807376088) true).map Grid.toRows)
private def box34449_10_gram15_right : Option (Grid 11) := box34449_10_gram15_rightRows.map Grid.ofRows
private theorem box34449_10_gram15_right_eq : splitChild? row34449Orientation.signs box34449_10_gram14_left 0 0 3 9 (-117959807376088) true = box34449_10_gram15_right := by decide +kernel

private def box34449_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram15_left.bind (run row34449Orientation.signs 8 0x96a88670a953967260727681a398a98587939273a953714370438591a798739885938093904194319031))).map Grid.toRows)
private def box34449_10_gram16_run0 : Option (Grid 11) := box34449_10_gram16_run0Rows.map Grid.ofRows
private theorem box34449_10_gram16_run0_eq : (box34449_10_gram15_left.bind (run row34449Orientation.signs 8 0x96a88670a953967260727681a398a98587939273a953714370438591a798739885938093904194319031)) = box34449_10_gram16_run0 := by decide +kernel

private def box34449_10_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram16_run0.bind (run row34449Orientation.signs 8 0x96a88670a953967260727681a398a98587939273a95371437043))).map Grid.toRows)
private def box34449_10_gram16_run8 : Option (Grid 11) := box34449_10_gram16_run8Rows.map Grid.ofRows
private theorem box34449_10_gram16_run8_eq : (box34449_10_gram16_run0.bind (run row34449Orientation.signs 8 0x96a88670a953967260727681a398a98587939273a95371437043)) = box34449_10_gram16_run8 := by decide +kernel

private def box34449_10_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram16_run8.bind (run row34449Orientation.signs 5 0x96a88670a95396726072))).map Grid.toRows)
private def box34449_10_gram16_run16 : Option (Grid 11) := box34449_10_gram16_run16Rows.map Grid.ofRows
private theorem box34449_10_gram16_run16_eq : (box34449_10_gram16_run8.bind (run row34449Orientation.signs 5 0x96a88670a95396726072)) = box34449_10_gram16_run16 := by decide +kernel

private theorem box34449_10_gram16_run : box34449_10_gram15_left.bind (run row34449Orientation.signs 21 0x96a88670a953967260727681a398a98587939273a953714370438591a798739885938093904194319031) = box34449_10_gram16_run16 :=
  run_from_eq row34449Orientation.signs 8 13 0x96a88670a953967260727681a398a98587939273a953714370438591a798739885938093904194319031 box34449_10_gram16_run0_eq (run_from_eq row34449Orientation.signs 8 5 0x96a88670a953967260727681a398a98587939273a95371437043 box34449_10_gram16_run8_eq (box34449_10_gram16_run16_eq))

private def box34449_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram16_run16 0 0 1 9 (61167687849076) false).map Grid.toRows)
private def box34449_10_gram16_left : Option (Grid 11) := box34449_10_gram16_leftRows.map Grid.ofRows
private theorem box34449_10_gram16_left_eq : splitChild? row34449Orientation.signs box34449_10_gram16_run16 0 0 1 9 (61167687849076) false = box34449_10_gram16_left := by decide +kernel

private def box34449_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram16_run16 0 0 1 9 (61167687849076) true).map Grid.toRows)
private def box34449_10_gram16_right : Option (Grid 11) := box34449_10_gram16_rightRows.map Grid.ofRows
private theorem box34449_10_gram16_right_eq : splitChild? row34449Orientation.signs box34449_10_gram16_run16 0 0 1 9 (61167687849076) true = box34449_10_gram16_right := by decide +kernel

private def box34449_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram16_left.bind (run row34449Orientation.signs 8 0x70646072706276919681608186717194967481939431))).map Grid.toRows)
private def box34449_10_gram17_run0 : Option (Grid 11) := box34449_10_gram17_run0Rows.map Grid.ofRows
private theorem box34449_10_gram17_run0_eq : (box34449_10_gram16_left.bind (run row34449Orientation.signs 8 0x70646072706276919681608186717194967481939431)) = box34449_10_gram17_run0 := by decide +kernel

private def box34449_10_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram17_run0.bind (run row34449Orientation.signs 3 0x706460727062))).map Grid.toRows)
private def box34449_10_gram17_run8 : Option (Grid 11) := box34449_10_gram17_run8Rows.map Grid.ofRows
private theorem box34449_10_gram17_run8_eq : (box34449_10_gram17_run0.bind (run row34449Orientation.signs 3 0x706460727062)) = box34449_10_gram17_run8 := by decide +kernel

private theorem box34449_10_gram17_run : box34449_10_gram16_left.bind (run row34449Orientation.signs 11 0x70646072706276919681608186717194967481939431) = box34449_10_gram17_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x70646072706276919681608186717194967481939431 box34449_10_gram17_run0_eq (box34449_10_gram17_run8_eq)

def box34449_10_gram17 : Tree 11 := .close 11 0x70646072706276919681608186717194967481939431
private theorem box34449_10_gram17_checked : box34449_10_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram17_run (by decide +kernel)

private def box34449_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram16_right.bind (run row34449Orientation.signs 8 0x706265919681608196a8a9858093869185919041))).map Grid.toRows)
private def box34449_10_gram18_run0 : Option (Grid 11) := box34449_10_gram18_run0Rows.map Grid.ofRows
private theorem box34449_10_gram18_run0_eq : (box34449_10_gram16_right.bind (run row34449Orientation.signs 8 0x706265919681608196a8a9858093869185919041)) = box34449_10_gram18_run0 := by decide +kernel

private def box34449_10_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram18_run0.bind (run row34449Orientation.signs 2 0x70626591))).map Grid.toRows)
private def box34449_10_gram18_run8 : Option (Grid 11) := box34449_10_gram18_run8Rows.map Grid.ofRows
private theorem box34449_10_gram18_run8_eq : (box34449_10_gram18_run0.bind (run row34449Orientation.signs 2 0x70626591)) = box34449_10_gram18_run8 := by decide +kernel

private theorem box34449_10_gram18_run : box34449_10_gram16_right.bind (run row34449Orientation.signs 10 0x706265919681608196a8a9858093869185919041) = box34449_10_gram18_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x706265919681608196a8a9858093869185919041 box34449_10_gram18_run0_eq (box34449_10_gram18_run8_eq)

private def box34449_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram18_run8 0 0 3 9 (-127567881438608) false).map Grid.toRows)
private def box34449_10_gram18_left : Option (Grid 11) := box34449_10_gram18_leftRows.map Grid.ofRows
private theorem box34449_10_gram18_left_eq : splitChild? row34449Orientation.signs box34449_10_gram18_run8 0 0 3 9 (-127567881438608) false = box34449_10_gram18_left := by decide +kernel

private def box34449_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram18_run8 0 0 3 9 (-127567881438608) true).map Grid.toRows)
private def box34449_10_gram18_right : Option (Grid 11) := box34449_10_gram18_rightRows.map Grid.ofRows
private theorem box34449_10_gram18_right_eq : splitChild? row34449Orientation.signs box34449_10_gram18_run8 0 0 3 9 (-127567881438608) true = box34449_10_gram18_right := by decide +kernel

private def box34449_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram18_left.bind (run row34449Orientation.signs 8 0x942042a6a27392739073a753a45370627681a398739860949674a76487937593a953a453549190419431))).map Grid.toRows)
private def box34449_10_gram19_run0 : Option (Grid 11) := box34449_10_gram19_run0Rows.map Grid.ofRows
private theorem box34449_10_gram19_run0_eq : (box34449_10_gram18_left.bind (run row34449Orientation.signs 8 0x942042a6a27392739073a753a45370627681a398739860949674a76487937593a953a453549190419431)) = box34449_10_gram19_run0 := by decide +kernel

private def box34449_10_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram19_run0.bind (run row34449Orientation.signs 8 0x942042a6a27392739073a753a45370627681a398739860949674))).map Grid.toRows)
private def box34449_10_gram19_run8 : Option (Grid 11) := box34449_10_gram19_run8Rows.map Grid.ofRows
private theorem box34449_10_gram19_run8_eq : (box34449_10_gram19_run0.bind (run row34449Orientation.signs 8 0x942042a6a27392739073a753a45370627681a398739860949674)) = box34449_10_gram19_run8 := by decide +kernel

private def box34449_10_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram19_run8.bind (run row34449Orientation.signs 5 0x942042a6a27392739073))).map Grid.toRows)
private def box34449_10_gram19_run16 : Option (Grid 11) := box34449_10_gram19_run16Rows.map Grid.ofRows
private theorem box34449_10_gram19_run16_eq : (box34449_10_gram19_run8.bind (run row34449Orientation.signs 5 0x942042a6a27392739073)) = box34449_10_gram19_run16 := by decide +kernel

private theorem box34449_10_gram19_run : box34449_10_gram18_left.bind (run row34449Orientation.signs 21 0x942042a6a27392739073a753a45370627681a398739860949674a76487937593a953a453549190419431) = box34449_10_gram19_run16 :=
  run_from_eq row34449Orientation.signs 8 13 0x942042a6a27392739073a753a45370627681a398739860949674a76487937593a953a453549190419431 box34449_10_gram19_run0_eq (run_from_eq row34449Orientation.signs 8 5 0x942042a6a27392739073a753a45370627681a398739860949674 box34449_10_gram19_run8_eq (box34449_10_gram19_run16_eq))

def box34449_10_gram19 : Tree 11 := .close 21 0x942042a6a27392739073a753a45370627681a398739860949674a76487937593a953a453549190419431
private theorem box34449_10_gram19_checked : box34449_10_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram19_run (by decide +kernel)

private def box34449_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram18_right.bind (run row34449Orientation.signs 8 0x87607620608786a56574879385937593809370935491539194319031))).map Grid.toRows)
private def box34449_10_gram20_run0 : Option (Grid 11) := box34449_10_gram20_run0Rows.map Grid.ofRows
private theorem box34449_10_gram20_run0_eq : (box34449_10_gram18_right.bind (run row34449Orientation.signs 8 0x87607620608786a56574879385937593809370935491539194319031)) = box34449_10_gram20_run0 := by decide +kernel

private def box34449_10_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram20_run0.bind (run row34449Orientation.signs 6 0x87607620608786a565748793))).map Grid.toRows)
private def box34449_10_gram20_run8 : Option (Grid 11) := box34449_10_gram20_run8Rows.map Grid.ofRows
private theorem box34449_10_gram20_run8_eq : (box34449_10_gram20_run0.bind (run row34449Orientation.signs 6 0x87607620608786a565748793)) = box34449_10_gram20_run8 := by decide +kernel

private theorem box34449_10_gram20_run : box34449_10_gram18_right.bind (run row34449Orientation.signs 14 0x87607620608786a56574879385937593809370935491539194319031) = box34449_10_gram20_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x87607620608786a56574879385937593809370935491539194319031 box34449_10_gram20_run0_eq (box34449_10_gram20_run8_eq)

def box34449_10_gram20 : Tree 11 := .close 14 0x87607620608786a56574879385937593809370935491539194319031
private theorem box34449_10_gram20_checked : box34449_10_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram20_run (by decide +kernel)

def box34449_10_gram18 : Tree 11 := .split 10 0x706265919681608196a8a9858093869185919041 3 9 (-127567881438608) box34449_10_gram19 box34449_10_gram20
private theorem box34449_10_gram18_checked : box34449_10_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram18_run box34449_10_gram18_left_eq box34449_10_gram18_right_eq box34449_10_gram19_checked box34449_10_gram20_checked

def box34449_10_gram16 : Tree 11 := .split 21 0x96a88670a953967260727681a398a98587939273a953714370438591a798739885938093904194319031 1 9 (61167687849076) box34449_10_gram17 box34449_10_gram18
private theorem box34449_10_gram16_checked : box34449_10_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram16_run box34449_10_gram16_left_eq box34449_10_gram16_right_eq box34449_10_gram17_checked box34449_10_gram18_checked

private def box34449_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram15_right.bind (run row34449Orientation.signs 8 0x70646072769176409674706460729681768186719640719487938193709394319031))).map Grid.toRows)
private def box34449_10_gram21_run0 : Option (Grid 11) := box34449_10_gram21_run0Rows.map Grid.ofRows
private theorem box34449_10_gram21_run0_eq : (box34449_10_gram15_right.bind (run row34449Orientation.signs 8 0x70646072769176409674706460729681768186719640719487938193709394319031)) = box34449_10_gram21_run0 := by decide +kernel

private def box34449_10_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram21_run0.bind (run row34449Orientation.signs 8 0x706460727691764096747064607296817681))).map Grid.toRows)
private def box34449_10_gram21_run8 : Option (Grid 11) := box34449_10_gram21_run8Rows.map Grid.ofRows
private theorem box34449_10_gram21_run8_eq : (box34449_10_gram21_run0.bind (run row34449Orientation.signs 8 0x706460727691764096747064607296817681)) = box34449_10_gram21_run8 := by decide +kernel

private def box34449_10_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram21_run8.bind (run row34449Orientation.signs 1 0x7064))).map Grid.toRows)
private def box34449_10_gram21_run16 : Option (Grid 11) := box34449_10_gram21_run16Rows.map Grid.ofRows
private theorem box34449_10_gram21_run16_eq : (box34449_10_gram21_run8.bind (run row34449Orientation.signs 1 0x7064)) = box34449_10_gram21_run16 := by decide +kernel

private theorem box34449_10_gram21_run : box34449_10_gram15_right.bind (run row34449Orientation.signs 17 0x70646072769176409674706460729681768186719640719487938193709394319031) = box34449_10_gram21_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x70646072769176409674706460729681768186719640719487938193709394319031 box34449_10_gram21_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x706460727691764096747064607296817681 box34449_10_gram21_run8_eq (box34449_10_gram21_run16_eq))

def box34449_10_gram21 : Tree 11 := .close 17 0x70646072769176409674706460729681768186719640719487938193709394319031
private theorem box34449_10_gram21_checked : box34449_10_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram21_run (by decide +kernel)

def box34449_10_gram15 : Tree 11 := .split 0 0x0 3 9 (-117959807376088) box34449_10_gram16 box34449_10_gram21
private theorem box34449_10_gram15_checked : box34449_10_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram15_run box34449_10_gram15_left_eq box34449_10_gram15_right_eq box34449_10_gram16_checked box34449_10_gram21_checked

private def box34449_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram14_right.bind (run row34449Orientation.signs 2 0xa9858591))).map Grid.toRows)
private def box34449_10_gram22_run0 : Option (Grid 11) := box34449_10_gram22_run0Rows.map Grid.ofRows
private theorem box34449_10_gram22_run0_eq : (box34449_10_gram14_right.bind (run row34449Orientation.signs 2 0xa9858591)) = box34449_10_gram22_run0 := by decide +kernel

private theorem box34449_10_gram22_run : box34449_10_gram14_right.bind (run row34449Orientation.signs 2 0xa9858591) = box34449_10_gram22_run0 :=
  box34449_10_gram22_run0_eq

private def box34449_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram22_run0 0 0 3 9 (-117959807376088) false).map Grid.toRows)
private def box34449_10_gram22_left : Option (Grid 11) := box34449_10_gram22_leftRows.map Grid.ofRows
private theorem box34449_10_gram22_left_eq : splitChild? row34449Orientation.signs box34449_10_gram22_run0 0 0 3 9 (-117959807376088) false = box34449_10_gram22_left := by decide +kernel

private def box34449_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram22_run0 0 0 3 9 (-117959807376088) true).map Grid.toRows)
private def box34449_10_gram22_right : Option (Grid 11) := box34449_10_gram22_rightRows.map Grid.ofRows
private theorem box34449_10_gram22_right_eq : splitChild? row34449Orientation.signs box34449_10_gram22_run0 0 0 3 9 (-117959807376088) true = box34449_10_gram22_right := by decide +kernel

private def box34449_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram22_left.bind (run row34449Orientation.signs 8 0x96a8a39892738273a95386703270607270627681a3988793a953714370436081a79873987193809390419431))).map Grid.toRows)
private def box34449_10_gram23_run0 : Option (Grid 11) := box34449_10_gram23_run0Rows.map Grid.ofRows
private theorem box34449_10_gram23_run0_eq : (box34449_10_gram22_left.bind (run row34449Orientation.signs 8 0x96a8a39892738273a95386703270607270627681a3988793a953714370436081a79873987193809390419431)) = box34449_10_gram23_run0 := by decide +kernel

private def box34449_10_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram23_run0.bind (run row34449Orientation.signs 8 0x96a8a39892738273a95386703270607270627681a3988793a9537143))).map Grid.toRows)
private def box34449_10_gram23_run8 : Option (Grid 11) := box34449_10_gram23_run8Rows.map Grid.ofRows
private theorem box34449_10_gram23_run8_eq : (box34449_10_gram23_run0.bind (run row34449Orientation.signs 8 0x96a8a39892738273a95386703270607270627681a3988793a9537143)) = box34449_10_gram23_run8 := by decide +kernel

private def box34449_10_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram23_run8.bind (run row34449Orientation.signs 6 0x96a8a39892738273a9538670))).map Grid.toRows)
private def box34449_10_gram23_run16 : Option (Grid 11) := box34449_10_gram23_run16Rows.map Grid.ofRows
private theorem box34449_10_gram23_run16_eq : (box34449_10_gram23_run8.bind (run row34449Orientation.signs 6 0x96a8a39892738273a9538670)) = box34449_10_gram23_run16 := by decide +kernel

private theorem box34449_10_gram23_run : box34449_10_gram22_left.bind (run row34449Orientation.signs 22 0x96a8a39892738273a95386703270607270627681a3988793a953714370436081a79873987193809390419431) = box34449_10_gram23_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x96a8a39892738273a95386703270607270627681a3988793a953714370436081a79873987193809390419431 box34449_10_gram23_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x96a8a39892738273a95386703270607270627681a3988793a9537143 box34449_10_gram23_run8_eq (box34449_10_gram23_run16_eq))

private def box34449_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram23_run16 0 0 1 9 (86218335450390) false).map Grid.toRows)
private def box34449_10_gram23_left : Option (Grid 11) := box34449_10_gram23_leftRows.map Grid.ofRows
private theorem box34449_10_gram23_left_eq : splitChild? row34449Orientation.signs box34449_10_gram23_run16 0 0 1 9 (86218335450390) false = box34449_10_gram23_left := by decide +kernel

private def box34449_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram23_run16 0 0 1 9 (86218335450390) true).map Grid.toRows)
private def box34449_10_gram23_right : Option (Grid 11) := box34449_10_gram23_rightRows.map Grid.ofRows
private theorem box34449_10_gram23_right_eq : splitChild? row34449Orientation.signs box34449_10_gram23_run16 0 0 1 9 (86218335450390) true = box34449_10_gram23_right := by decide +kernel

private def box34449_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram23_left.bind (run row34449Orientation.signs 8 0x82408420821082a642a621a6a1956174a973a2738273a7627691a26186703270216076407140a273a753706296a1608142907598a195a9859674a7648093a45385915491968190419431))).map Grid.toRows)
private def box34449_10_gram24_run0 : Option (Grid 11) := box34449_10_gram24_run0Rows.map Grid.ofRows
private theorem box34449_10_gram24_run0_eq : (box34449_10_gram23_left.bind (run row34449Orientation.signs 8 0x82408420821082a642a621a6a1956174a973a2738273a7627691a26186703270216076407140a273a753706296a1608142907598a195a9859674a7648093a45385915491968190419431)) = box34449_10_gram24_run0 := by decide +kernel

private def box34449_10_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram24_run0.bind (run row34449Orientation.signs 8 0x82408420821082a642a621a6a1956174a973a2738273a7627691a26186703270216076407140a273a753706296a1608142907598a195a9859674))).map Grid.toRows)
private def box34449_10_gram24_run8 : Option (Grid 11) := box34449_10_gram24_run8Rows.map Grid.ofRows
private theorem box34449_10_gram24_run8_eq : (box34449_10_gram24_run0.bind (run row34449Orientation.signs 8 0x82408420821082a642a621a6a1956174a973a2738273a7627691a26186703270216076407140a273a753706296a1608142907598a195a9859674)) = box34449_10_gram24_run8 := by decide +kernel

private def box34449_10_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram24_run8.bind (run row34449Orientation.signs 8 0x82408420821082a642a621a6a1956174a973a2738273a7627691a26186703270216076407140a273a753))).map Grid.toRows)
private def box34449_10_gram24_run16 : Option (Grid 11) := box34449_10_gram24_run16Rows.map Grid.ofRows
private theorem box34449_10_gram24_run16_eq : (box34449_10_gram24_run8.bind (run row34449Orientation.signs 8 0x82408420821082a642a621a6a1956174a973a2738273a7627691a26186703270216076407140a273a753)) = box34449_10_gram24_run16 := by decide +kernel

private def box34449_10_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram24_run16.bind (run row34449Orientation.signs 8 0x82408420821082a642a621a6a1956174a973a2738273a7627691))).map Grid.toRows)
private def box34449_10_gram24_run24 : Option (Grid 11) := box34449_10_gram24_run24Rows.map Grid.ofRows
private theorem box34449_10_gram24_run24_eq : (box34449_10_gram24_run16.bind (run row34449Orientation.signs 8 0x82408420821082a642a621a6a1956174a973a2738273a7627691)) = box34449_10_gram24_run24 := by decide +kernel

private def box34449_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram24_run24.bind (run row34449Orientation.signs 5 0x82408420821082a642a6))).map Grid.toRows)
private def box34449_10_gram24_run32 : Option (Grid 11) := box34449_10_gram24_run32Rows.map Grid.ofRows
private theorem box34449_10_gram24_run32_eq : (box34449_10_gram24_run24.bind (run row34449Orientation.signs 5 0x82408420821082a642a6)) = box34449_10_gram24_run32 := by decide +kernel

private theorem box34449_10_gram24_run : box34449_10_gram23_left.bind (run row34449Orientation.signs 37 0x82408420821082a642a621a6a1956174a973a2738273a7627691a26186703270216076407140a273a753706296a1608142907598a195a9859674a7648093a45385915491968190419431) = box34449_10_gram24_run32 :=
  run_from_eq row34449Orientation.signs 8 29 0x82408420821082a642a621a6a1956174a973a2738273a7627691a26186703270216076407140a273a753706296a1608142907598a195a9859674a7648093a45385915491968190419431 box34449_10_gram24_run0_eq (run_from_eq row34449Orientation.signs 8 21 0x82408420821082a642a621a6a1956174a973a2738273a7627691a26186703270216076407140a273a753706296a1608142907598a195a9859674 box34449_10_gram24_run8_eq (run_from_eq row34449Orientation.signs 8 13 0x82408420821082a642a621a6a1956174a973a2738273a7627691a26186703270216076407140a273a753 box34449_10_gram24_run16_eq (run_from_eq row34449Orientation.signs 8 5 0x82408420821082a642a621a6a1956174a973a2738273a7627691 box34449_10_gram24_run24_eq (box34449_10_gram24_run32_eq))))

def box34449_10_gram24 : Tree 11 := .close 37 0x82408420821082a642a621a6a1956174a973a2738273a7627691a26186703270216076407140a273a753706296a1608142907598a195a9859674a7648093a45385915491968190419431
private theorem box34449_10_gram24_checked : box34449_10_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram24_run (by decide +kernel)

private def box34449_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram23_right.bind (run row34449Orientation.signs 8 0x4032324142313270214042a6a273a753a45370627591608142902180a387a76471938093a453549190419431))).map Grid.toRows)
private def box34449_10_gram25_run0 : Option (Grid 11) := box34449_10_gram25_run0Rows.map Grid.ofRows
private theorem box34449_10_gram25_run0_eq : (box34449_10_gram23_right.bind (run row34449Orientation.signs 8 0x4032324142313270214042a6a273a753a45370627591608142902180a387a76471938093a453549190419431)) = box34449_10_gram25_run0 := by decide +kernel

private def box34449_10_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram25_run0.bind (run row34449Orientation.signs 8 0x4032324142313270214042a6a273a753a45370627591608142902180))).map Grid.toRows)
private def box34449_10_gram25_run8 : Option (Grid 11) := box34449_10_gram25_run8Rows.map Grid.ofRows
private theorem box34449_10_gram25_run8_eq : (box34449_10_gram25_run0.bind (run row34449Orientation.signs 8 0x4032324142313270214042a6a273a753a45370627591608142902180)) = box34449_10_gram25_run8 := by decide +kernel

private def box34449_10_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram25_run8.bind (run row34449Orientation.signs 6 0x4032324142313270214042a6))).map Grid.toRows)
private def box34449_10_gram25_run16 : Option (Grid 11) := box34449_10_gram25_run16Rows.map Grid.ofRows
private theorem box34449_10_gram25_run16_eq : (box34449_10_gram25_run8.bind (run row34449Orientation.signs 6 0x4032324142313270214042a6)) = box34449_10_gram25_run16 := by decide +kernel

private theorem box34449_10_gram25_run : box34449_10_gram23_right.bind (run row34449Orientation.signs 22 0x4032324142313270214042a6a273a753a45370627591608142902180a387a76471938093a453549190419431) = box34449_10_gram25_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x4032324142313270214042a6a273a753a45370627591608142902180a387a76471938093a453549190419431 box34449_10_gram25_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x4032324142313270214042a6a273a753a45370627591608142902180 box34449_10_gram25_run8_eq (box34449_10_gram25_run16_eq))

def box34449_10_gram25 : Tree 11 := .close 22 0x4032324142313270214042a6a273a753a45370627591608142902180a387a76471938093a453549190419431
private theorem box34449_10_gram25_checked : box34449_10_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram25_run (by decide +kernel)

def box34449_10_gram23 : Tree 11 := .split 22 0x96a8a39892738273a95386703270607270627681a3988793a953714370436081a79873987193809390419431 1 9 (86218335450390) box34449_10_gram24 box34449_10_gram25
private theorem box34449_10_gram23_checked : box34449_10_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram23_run box34449_10_gram23_left_eq box34449_10_gram23_right_eq box34449_10_gram24_checked box34449_10_gram25_checked

private def box34449_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram22_right.bind (run row34449Orientation.signs 3 0x7681a7988793))).map Grid.toRows)
private def box34449_10_gram26_run0 : Option (Grid 11) := box34449_10_gram26_run0Rows.map Grid.ofRows
private theorem box34449_10_gram26_run0_eq : (box34449_10_gram22_right.bind (run row34449Orientation.signs 3 0x7681a7988793)) = box34449_10_gram26_run0 := by decide +kernel

private theorem box34449_10_gram26_run : box34449_10_gram22_right.bind (run row34449Orientation.signs 3 0x7681a7988793) = box34449_10_gram26_run0 :=
  box34449_10_gram26_run0_eq

private def box34449_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram26_run0 0 0 1 9 (86218335450390) false).map Grid.toRows)
private def box34449_10_gram26_left : Option (Grid 11) := box34449_10_gram26_leftRows.map Grid.ofRows
private theorem box34449_10_gram26_left_eq : splitChild? row34449Orientation.signs box34449_10_gram26_run0 0 0 1 9 (86218335450390) false = box34449_10_gram26_left := by decide +kernel

private def box34449_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram26_run0 0 0 1 9 (86218335450390) true).map Grid.toRows)
private def box34449_10_gram26_right : Option (Grid 11) := box34449_10_gram26_rightRows.map Grid.ofRows
private theorem box34449_10_gram26_right_eq : splitChild? row34449Orientation.signs box34449_10_gram26_run0 0 0 1 9 (86218335450390) true = box34449_10_gram26_right := by decide +kernel

private def box34449_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram26_left.bind (run row34449Orientation.signs 8 0x907470627691968170816081867196a5a985719496746574759381938093a95385915491539194319031))).map Grid.toRows)
private def box34449_10_gram27_run0 : Option (Grid 11) := box34449_10_gram27_run0Rows.map Grid.ofRows
private theorem box34449_10_gram27_run0_eq : (box34449_10_gram26_left.bind (run row34449Orientation.signs 8 0x907470627691968170816081867196a5a985719496746574759381938093a95385915491539194319031)) = box34449_10_gram27_run0 := by decide +kernel

private def box34449_10_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram27_run0.bind (run row34449Orientation.signs 8 0x907470627691968170816081867196a5a9857194967465747593))).map Grid.toRows)
private def box34449_10_gram27_run8 : Option (Grid 11) := box34449_10_gram27_run8Rows.map Grid.ofRows
private theorem box34449_10_gram27_run8_eq : (box34449_10_gram27_run0.bind (run row34449Orientation.signs 8 0x907470627691968170816081867196a5a9857194967465747593)) = box34449_10_gram27_run8 := by decide +kernel

private def box34449_10_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram27_run8.bind (run row34449Orientation.signs 5 0x90747062769196817081))).map Grid.toRows)
private def box34449_10_gram27_run16 : Option (Grid 11) := box34449_10_gram27_run16Rows.map Grid.ofRows
private theorem box34449_10_gram27_run16_eq : (box34449_10_gram27_run8.bind (run row34449Orientation.signs 5 0x90747062769196817081)) = box34449_10_gram27_run16 := by decide +kernel

private theorem box34449_10_gram27_run : box34449_10_gram26_left.bind (run row34449Orientation.signs 21 0x907470627691968170816081867196a5a985719496746574759381938093a95385915491539194319031) = box34449_10_gram27_run16 :=
  run_from_eq row34449Orientation.signs 8 13 0x907470627691968170816081867196a5a985719496746574759381938093a95385915491539194319031 box34449_10_gram27_run0_eq (run_from_eq row34449Orientation.signs 8 5 0x907470627691968170816081867196a5a9857194967465747593 box34449_10_gram27_run8_eq (box34449_10_gram27_run16_eq))

def box34449_10_gram27 : Tree 11 := .close 21 0x907470627691968170816081867196a5a985719496746574759381938093a95385915491539194319031
private theorem box34449_10_gram27_checked : box34449_10_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram27_run (by decide +kernel)

private theorem box34449_10_gram28_run : box34449_10_gram26_right.bind (run row34449Orientation.signs 0 0x0) = box34449_10_gram26_right :=
  run_from_zero row34449Orientation.signs 0 box34449_10_gram26_right

private def box34449_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram26_right 0 0 3 9 (-108351733313568) false).map Grid.toRows)
private def box34449_10_gram28_left : Option (Grid 11) := box34449_10_gram28_leftRows.map Grid.ofRows
private theorem box34449_10_gram28_left_eq : splitChild? row34449Orientation.signs box34449_10_gram26_right 0 0 3 9 (-108351733313568) false = box34449_10_gram28_left := by decide +kernel

private def box34449_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram26_right 0 0 3 9 (-108351733313568) true).map Grid.toRows)
private def box34449_10_gram28_right : Option (Grid 11) := box34449_10_gram28_rightRows.map Grid.ofRows
private theorem box34449_10_gram28_right_eq : splitChild? row34449Orientation.signs box34449_10_gram26_right 0 0 3 9 (-108351733313568) true = box34449_10_gram28_right := by decide +kernel

private def box34449_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram28_left.bind (run row34449Orientation.signs 8 0x8793759382737062768160815041a398739887938093a9538491549194319031))).map Grid.toRows)
private def box34449_10_gram29_run0 : Option (Grid 11) := box34449_10_gram29_run0Rows.map Grid.ofRows
private theorem box34449_10_gram29_run0_eq : (box34449_10_gram28_left.bind (run row34449Orientation.signs 8 0x8793759382737062768160815041a398739887938093a9538491549194319031)) = box34449_10_gram29_run0 := by decide +kernel

private def box34449_10_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram29_run0.bind (run row34449Orientation.signs 8 0x8793759382737062768160815041a398))).map Grid.toRows)
private def box34449_10_gram29_run8 : Option (Grid 11) := box34449_10_gram29_run8Rows.map Grid.ofRows
private theorem box34449_10_gram29_run8_eq : (box34449_10_gram29_run0.bind (run row34449Orientation.signs 8 0x8793759382737062768160815041a398)) = box34449_10_gram29_run8 := by decide +kernel

private theorem box34449_10_gram29_run : box34449_10_gram28_left.bind (run row34449Orientation.signs 16 0x8793759382737062768160815041a398739887938093a9538491549194319031) = box34449_10_gram29_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x8793759382737062768160815041a398739887938093a9538491549194319031 box34449_10_gram29_run0_eq (box34449_10_gram29_run8_eq)

private def box34449_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram29_run8 0 0 1 9 (92480997350718) false).map Grid.toRows)
private def box34449_10_gram29_left : Option (Grid 11) := box34449_10_gram29_leftRows.map Grid.ofRows
private theorem box34449_10_gram29_left_eq : splitChild? row34449Orientation.signs box34449_10_gram29_run8 0 0 1 9 (92480997350718) false = box34449_10_gram29_left := by decide +kernel

private def box34449_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram29_run8 0 0 1 9 (92480997350718) true).map Grid.toRows)
private def box34449_10_gram29_right : Option (Grid 11) := box34449_10_gram29_rightRows.map Grid.ofRows
private theorem box34449_10_gram29_right_eq : splitChild? row34449Orientation.signs box34449_10_gram29_run8 0 0 1 9 (92480997350718) true = box34449_10_gram29_right := by decide +kernel

private def box34449_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram29_left.bind (run row34449Orientation.signs 8 0x706276816081704160212180714086a571947094657485937593819380935491539190419431))).map Grid.toRows)
private def box34449_10_gram30_run0 : Option (Grid 11) := box34449_10_gram30_run0Rows.map Grid.ofRows
private theorem box34449_10_gram30_run0_eq : (box34449_10_gram29_left.bind (run row34449Orientation.signs 8 0x706276816081704160212180714086a571947094657485937593819380935491539190419431)) = box34449_10_gram30_run0 := by decide +kernel

private def box34449_10_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram30_run0.bind (run row34449Orientation.signs 8 0x706276816081704160212180714086a5719470946574))).map Grid.toRows)
private def box34449_10_gram30_run8 : Option (Grid 11) := box34449_10_gram30_run8Rows.map Grid.ofRows
private theorem box34449_10_gram30_run8_eq : (box34449_10_gram30_run0.bind (run row34449Orientation.signs 8 0x706276816081704160212180714086a5719470946574)) = box34449_10_gram30_run8 := by decide +kernel

private def box34449_10_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram30_run8.bind (run row34449Orientation.signs 3 0x706276816081))).map Grid.toRows)
private def box34449_10_gram30_run16 : Option (Grid 11) := box34449_10_gram30_run16Rows.map Grid.ofRows
private theorem box34449_10_gram30_run16_eq : (box34449_10_gram30_run8.bind (run row34449Orientation.signs 3 0x706276816081)) = box34449_10_gram30_run16 := by decide +kernel

private theorem box34449_10_gram30_run : box34449_10_gram29_left.bind (run row34449Orientation.signs 19 0x706276816081704160212180714086a571947094657485937593819380935491539190419431) = box34449_10_gram30_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x706276816081704160212180714086a571947094657485937593819380935491539190419431 box34449_10_gram30_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x706276816081704160212180714086a5719470946574 box34449_10_gram30_run8_eq (box34449_10_gram30_run16_eq))

def box34449_10_gram30 : Tree 11 := .close 19 0x706276816081704160212180714086a571947094657485937593819380935491539190419431
private theorem box34449_10_gram30_checked : box34449_10_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram30_run (by decide +kernel)

private def box34449_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram29_right.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195a764a953a753a453814365a1869121805210a398a38796a5a195a98596746574a76484938093a4538591549190419431))).map Grid.toRows)
private def box34449_10_gram31_run0 : Option (Grid 11) := box34449_10_gram31_run0Rows.map Grid.ofRows
private theorem box34449_10_gram31_run0_eq : (box34449_10_gram29_right.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195a764a953a753a453814365a1869121805210a398a38796a5a195a98596746574a76484938093a4538591549190419431)) = box34449_10_gram31_run0 := by decide +kernel

private def box34449_10_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram31_run0.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195a764a953a753a453814365a1869121805210a398a38796a5a195a98596746574))).map Grid.toRows)
private def box34449_10_gram31_run8 : Option (Grid 11) := box34449_10_gram31_run8Rows.map Grid.ofRows
private theorem box34449_10_gram31_run8_eq : (box34449_10_gram31_run0.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195a764a953a753a453814365a1869121805210a398a38796a5a195a98596746574)) = box34449_10_gram31_run8 := by decide +kernel

private def box34449_10_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram31_run8.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195a764a953a753a453814365a186912180))).map Grid.toRows)
private def box34449_10_gram31_run16 : Option (Grid 11) := box34449_10_gram31_run16Rows.map Grid.ofRows
private theorem box34449_10_gram31_run16_eq : (box34449_10_gram31_run8.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195a764a953a753a453814365a186912180)) = box34449_10_gram31_run16 := by decide +kernel

private def box34449_10_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram31_run16.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195))).map Grid.toRows)
private def box34449_10_gram31_run24 : Option (Grid 11) := box34449_10_gram31_run24Rows.map Grid.ofRows
private theorem box34449_10_gram31_run24_eq : (box34449_10_gram31_run16.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195)) = box34449_10_gram31_run24 := by decide +kernel

private def box34449_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram31_run24.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152829152919281a2618261218082a6a2739273))).map Grid.toRows)
private def box34449_10_gram31_run32 : Option (Grid 11) := box34449_10_gram31_run32Rows.map Grid.ofRows
private theorem box34449_10_gram31_run32_eq : (box34449_10_gram31_run24.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152829152919281a2618261218082a6a2739273)) = box34449_10_gram31_run32 := by decide +kernel

private def box34449_10_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram31_run32.bind (run row34449Orientation.signs 6 0x108381a2a1828072a1528291))).map Grid.toRows)
private def box34449_10_gram31_run40 : Option (Grid 11) := box34449_10_gram31_run40Rows.map Grid.ofRows
private theorem box34449_10_gram31_run40_eq : (box34449_10_gram31_run32.bind (run row34449Orientation.signs 6 0x108381a2a1828072a1528291)) = box34449_10_gram31_run40 := by decide +kernel

private theorem box34449_10_gram31_run : box34449_10_gram29_right.bind (run row34449Orientation.signs 46 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195a764a953a753a453814365a1869121805210a398a38796a5a195a98596746574a76484938093a4538591549190419431) = box34449_10_gram31_run40 :=
  run_from_eq row34449Orientation.signs 8 38 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195a764a953a753a453814365a1869121805210a398a38796a5a195a98596746574a76484938093a4538591549190419431 box34449_10_gram31_run0_eq (run_from_eq row34449Orientation.signs 8 30 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195a764a953a753a453814365a1869121805210a398a38796a5a195a98596746574 box34449_10_gram31_run8_eq (run_from_eq row34449Orientation.signs 8 22 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195a764a953a753a453814365a186912180 box34449_10_gram31_run16_eq (run_from_eq row34449Orientation.signs 8 14 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195 box34449_10_gram31_run24_eq (run_from_eq row34449Orientation.signs 8 6 0x108381a2a1828072a152829152919281a2618261218082a6a2739273 box34449_10_gram31_run32_eq (box34449_10_gram31_run40_eq)))))

def box34449_10_gram31 : Tree 11 := .close 46 0x108381a2a1828072a152829152919281a2618261218082a6a2739273827386a1a26121803210a38786a5a195a764a953a753a453814365a1869121805210a398a38796a5a195a98596746574a76484938093a4538591549190419431
private theorem box34449_10_gram31_checked : box34449_10_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram31_run (by decide +kernel)

def box34449_10_gram29 : Tree 11 := .split 16 0x8793759382737062768160815041a398739887938093a9538491549194319031 1 9 (92480997350718) box34449_10_gram30 box34449_10_gram31
private theorem box34449_10_gram29_checked : box34449_10_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram29_run box34449_10_gram29_left_eq box34449_10_gram29_right_eq box34449_10_gram30_checked box34449_10_gram31_checked

private def box34449_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram28_right.bind (run row34449Orientation.signs 8 0x607276817081608186a5719465748593759380935491539194319031))).map Grid.toRows)
private def box34449_10_gram32_run0 : Option (Grid 11) := box34449_10_gram32_run0Rows.map Grid.ofRows
private theorem box34449_10_gram32_run0_eq : (box34449_10_gram28_right.bind (run row34449Orientation.signs 8 0x607276817081608186a5719465748593759380935491539194319031)) = box34449_10_gram32_run0 := by decide +kernel

private def box34449_10_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram32_run0.bind (run row34449Orientation.signs 6 0x607276817081608186a57194))).map Grid.toRows)
private def box34449_10_gram32_run8 : Option (Grid 11) := box34449_10_gram32_run8Rows.map Grid.ofRows
private theorem box34449_10_gram32_run8_eq : (box34449_10_gram32_run0.bind (run row34449Orientation.signs 6 0x607276817081608186a57194)) = box34449_10_gram32_run8 := by decide +kernel

private theorem box34449_10_gram32_run : box34449_10_gram28_right.bind (run row34449Orientation.signs 14 0x607276817081608186a5719465748593759380935491539194319031) = box34449_10_gram32_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x607276817081608186a5719465748593759380935491539194319031 box34449_10_gram32_run0_eq (box34449_10_gram32_run8_eq)

def box34449_10_gram32 : Tree 11 := .close 14 0x607276817081608186a5719465748593759380935491539194319031
private theorem box34449_10_gram32_checked : box34449_10_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram32_run (by decide +kernel)

def box34449_10_gram28 : Tree 11 := .split 0 0x0 3 9 (-108351733313568) box34449_10_gram29 box34449_10_gram32
private theorem box34449_10_gram28_checked : box34449_10_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram28_run box34449_10_gram28_left_eq box34449_10_gram28_right_eq box34449_10_gram29_checked box34449_10_gram32_checked

def box34449_10_gram26 : Tree 11 := .split 3 0x7681a7988793 1 9 (86218335450390) box34449_10_gram27 box34449_10_gram28
private theorem box34449_10_gram26_checked : box34449_10_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram26_run box34449_10_gram26_left_eq box34449_10_gram26_right_eq box34449_10_gram27_checked box34449_10_gram28_checked

def box34449_10_gram22 : Tree 11 := .split 2 0xa9858591 3 9 (-117959807376088) box34449_10_gram23 box34449_10_gram26
private theorem box34449_10_gram22_checked : box34449_10_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram22_run box34449_10_gram22_left_eq box34449_10_gram22_right_eq box34449_10_gram23_checked box34449_10_gram26_checked

def box34449_10_gram14 : Tree 11 := .split 2 0x85738793 1 9 (73693011649733) box34449_10_gram15 box34449_10_gram22
private theorem box34449_10_gram14_checked : box34449_10_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram14_run box34449_10_gram14_left_eq box34449_10_gram14_right_eq box34449_10_gram15_checked box34449_10_gram22_checked

def box34449_10_gram12 : Tree 11 := .split 1 0x9341 3 9 (-137175955501128) box34449_10_gram13 box34449_10_gram14
private theorem box34449_10_gram12_checked : box34449_10_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram12_run box34449_10_gram12_left_eq box34449_10_gram12_right_eq box34449_10_gram13_checked box34449_10_gram14_checked

def box34449_10_gram2 : Tree 11 := .split 1 0x9043 1 9 (48642364048420) box34449_10_gram3 box34449_10_gram12
private theorem box34449_10_gram2_checked : box34449_10_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram2_run box34449_10_gram2_left_eq box34449_10_gram2_right_eq box34449_10_gram3_checked box34449_10_gram12_checked

private def box34449_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram1_right.bind (run row34449Orientation.signs 3 0x719575939073))).map Grid.toRows)
private def box34449_10_gram33_run0 : Option (Grid 11) := box34449_10_gram33_run0Rows.map Grid.ofRows
private theorem box34449_10_gram33_run0_eq : (box34449_10_gram1_right.bind (run row34449Orientation.signs 3 0x719575939073)) = box34449_10_gram33_run0 := by decide +kernel

private theorem box34449_10_gram33_run : box34449_10_gram1_right.bind (run row34449Orientation.signs 3 0x719575939073) = box34449_10_gram33_run0 :=
  box34449_10_gram33_run0_eq

private def box34449_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram33_run0 0 0 1 9 (48642364048420) false).map Grid.toRows)
private def box34449_10_gram33_left : Option (Grid 11) := box34449_10_gram33_leftRows.map Grid.ofRows
private theorem box34449_10_gram33_left_eq : splitChild? row34449Orientation.signs box34449_10_gram33_run0 0 0 1 9 (48642364048420) false = box34449_10_gram33_left := by decide +kernel

private def box34449_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram33_run0 0 0 1 9 (48642364048420) true).map Grid.toRows)
private def box34449_10_gram33_right : Option (Grid 11) := box34449_10_gram33_rightRows.map Grid.ofRows
private theorem box34449_10_gram33_right_eq : splitChild? row34449Orientation.signs box34449_10_gram33_run0 0 0 1 9 (48642364048420) true = box34449_10_gram33_right := by decide +kernel

private def box34449_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram33_left.bind (run row34449Orientation.signs 8 0x70646072769196717640607276917641703171959681965196419431))).map Grid.toRows)
private def box34449_10_gram34_run0 : Option (Grid 11) := box34449_10_gram34_run0Rows.map Grid.ofRows
private theorem box34449_10_gram34_run0_eq : (box34449_10_gram33_left.bind (run row34449Orientation.signs 8 0x70646072769196717640607276917641703171959681965196419431)) = box34449_10_gram34_run0 := by decide +kernel

private def box34449_10_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram34_run0.bind (run row34449Orientation.signs 6 0x706460727691967176406072))).map Grid.toRows)
private def box34449_10_gram34_run8 : Option (Grid 11) := box34449_10_gram34_run8Rows.map Grid.ofRows
private theorem box34449_10_gram34_run8_eq : (box34449_10_gram34_run0.bind (run row34449Orientation.signs 6 0x706460727691967176406072)) = box34449_10_gram34_run8 := by decide +kernel

private theorem box34449_10_gram34_run : box34449_10_gram33_left.bind (run row34449Orientation.signs 14 0x70646072769196717640607276917641703171959681965196419431) = box34449_10_gram34_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x70646072769196717640607276917641703171959681965196419431 box34449_10_gram34_run0_eq (box34449_10_gram34_run8_eq)

def box34449_10_gram34 : Tree 11 := .close 14 0x70646072769196717640607276917641703171959681965196419431
private theorem box34449_10_gram34_checked : box34449_10_gram34.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram34_run (by decide +kernel)

private def box34449_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram33_right.bind (run row34449Orientation.signs 2 0x90519431))).map Grid.toRows)
private def box34449_10_gram35_run0 : Option (Grid 11) := box34449_10_gram35_run0Rows.map Grid.ofRows
private theorem box34449_10_gram35_run0_eq : (box34449_10_gram33_right.bind (run row34449Orientation.signs 2 0x90519431)) = box34449_10_gram35_run0 := by decide +kernel

private theorem box34449_10_gram35_run : box34449_10_gram33_right.bind (run row34449Orientation.signs 2 0x90519431) = box34449_10_gram35_run0 :=
  box34449_10_gram35_run0_eq

private def box34449_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram35_run0 0 0 3 9 (-48642364048421) false).map Grid.toRows)
private def box34449_10_gram35_left : Option (Grid 11) := box34449_10_gram35_leftRows.map Grid.ofRows
private theorem box34449_10_gram35_left_eq : splitChild? row34449Orientation.signs box34449_10_gram35_run0 0 0 3 9 (-48642364048421) false = box34449_10_gram35_left := by decide +kernel

private def box34449_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram35_run0 0 0 3 9 (-48642364048421) true).map Grid.toRows)
private def box34449_10_gram35_right : Option (Grid 11) := box34449_10_gram35_rightRows.map Grid.ofRows
private theorem box34449_10_gram35_right_eq : splitChild? row34449Orientation.signs box34449_10_gram35_run0 0 0 3 9 (-48642364048421) true = box34449_10_gram35_right := by decide +kernel

private def box34449_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram35_left.bind (run row34449Orientation.signs 5 0x85737681879392739043))).map Grid.toRows)
private def box34449_10_gram36_run0 : Option (Grid 11) := box34449_10_gram36_run0Rows.map Grid.ofRows
private theorem box34449_10_gram36_run0_eq : (box34449_10_gram35_left.bind (run row34449Orientation.signs 5 0x85737681879392739043)) = box34449_10_gram36_run0 := by decide +kernel

private theorem box34449_10_gram36_run : box34449_10_gram35_left.bind (run row34449Orientation.signs 5 0x85737681879392739043) = box34449_10_gram36_run0 :=
  box34449_10_gram36_run0_eq

private def box34449_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram36_run0 0 0 1 9 (73693011649733) false).map Grid.toRows)
private def box34449_10_gram36_left : Option (Grid 11) := box34449_10_gram36_leftRows.map Grid.ofRows
private theorem box34449_10_gram36_left_eq : splitChild? row34449Orientation.signs box34449_10_gram36_run0 0 0 1 9 (73693011649733) false = box34449_10_gram36_left := by decide +kernel

private def box34449_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram36_run0 0 0 1 9 (73693011649733) true).map Grid.toRows)
private def box34449_10_gram36_right : Option (Grid 11) := box34449_10_gram36_rightRows.map Grid.ofRows
private theorem box34449_10_gram36_right_eq : splitChild? row34449Orientation.signs box34449_10_gram36_run0 0 0 1 9 (73693011649733) true = box34449_10_gram36_right := by decide +kernel

private def box34449_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram36_left.bind (run row34449Orientation.signs 8 0x40727062769196714231327076407340714021303210429760747064219392736072703276919681867132909640923071949674709394319031))).map Grid.toRows)
private def box34449_10_gram37_run0 : Option (Grid 11) := box34449_10_gram37_run0Rows.map Grid.ofRows
private theorem box34449_10_gram37_run0_eq : (box34449_10_gram36_left.bind (run row34449Orientation.signs 8 0x40727062769196714231327076407340714021303210429760747064219392736072703276919681867132909640923071949674709394319031)) = box34449_10_gram37_run0 := by decide +kernel

private def box34449_10_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram37_run0.bind (run row34449Orientation.signs 8 0x407270627691967142313270764073407140213032104297607470642193927360727032769196818671))).map Grid.toRows)
private def box34449_10_gram37_run8 : Option (Grid 11) := box34449_10_gram37_run8Rows.map Grid.ofRows
private theorem box34449_10_gram37_run8_eq : (box34449_10_gram37_run0.bind (run row34449Orientation.signs 8 0x407270627691967142313270764073407140213032104297607470642193927360727032769196818671)) = box34449_10_gram37_run8 := by decide +kernel

private def box34449_10_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram37_run8.bind (run row34449Orientation.signs 8 0x4072706276919671423132707640734071402130321042976074))).map Grid.toRows)
private def box34449_10_gram37_run16 : Option (Grid 11) := box34449_10_gram37_run16Rows.map Grid.ofRows
private theorem box34449_10_gram37_run16_eq : (box34449_10_gram37_run8.bind (run row34449Orientation.signs 8 0x4072706276919671423132707640734071402130321042976074)) = box34449_10_gram37_run16 := by decide +kernel

private def box34449_10_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram37_run16.bind (run row34449Orientation.signs 5 0x40727062769196714231))).map Grid.toRows)
private def box34449_10_gram37_run24 : Option (Grid 11) := box34449_10_gram37_run24Rows.map Grid.ofRows
private theorem box34449_10_gram37_run24_eq : (box34449_10_gram37_run16.bind (run row34449Orientation.signs 5 0x40727062769196714231)) = box34449_10_gram37_run24 := by decide +kernel

private theorem box34449_10_gram37_run : box34449_10_gram36_left.bind (run row34449Orientation.signs 29 0x40727062769196714231327076407340714021303210429760747064219392736072703276919681867132909640923071949674709394319031) = box34449_10_gram37_run24 :=
  run_from_eq row34449Orientation.signs 8 21 0x40727062769196714231327076407340714021303210429760747064219392736072703276919681867132909640923071949674709394319031 box34449_10_gram37_run0_eq (run_from_eq row34449Orientation.signs 8 13 0x407270627691967142313270764073407140213032104297607470642193927360727032769196818671 box34449_10_gram37_run8_eq (run_from_eq row34449Orientation.signs 8 5 0x4072706276919671423132707640734071402130321042976074 box34449_10_gram37_run16_eq (box34449_10_gram37_run24_eq)))

def box34449_10_gram37 : Tree 11 := .close 29 0x40727062769196714231327076407340714021303210429760747064219392736072703276919681867132909640923071949674709394319031
private theorem box34449_10_gram37_checked : box34449_10_gram37.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram37_run (by decide +kernel)

private def box34449_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram36_right.bind (run row34449Orientation.signs 8 0x92733290927332909273329092733290927332909273327070939031a98190419431))).map Grid.toRows)
private def box34449_10_gram38_run0 : Option (Grid 11) := box34449_10_gram38_run0Rows.map Grid.ofRows
private theorem box34449_10_gram38_run0_eq : (box34449_10_gram36_right.bind (run row34449Orientation.signs 8 0x92733290927332909273329092733290927332909273327070939031a98190419431)) = box34449_10_gram38_run0 := by decide +kernel

private def box34449_10_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram38_run0.bind (run row34449Orientation.signs 8 0x927332909273329092733290927332909273))).map Grid.toRows)
private def box34449_10_gram38_run8 : Option (Grid 11) := box34449_10_gram38_run8Rows.map Grid.ofRows
private theorem box34449_10_gram38_run8_eq : (box34449_10_gram38_run0.bind (run row34449Orientation.signs 8 0x927332909273329092733290927332909273)) = box34449_10_gram38_run8 := by decide +kernel

private def box34449_10_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram38_run8.bind (run row34449Orientation.signs 1 0x9273))).map Grid.toRows)
private def box34449_10_gram38_run16 : Option (Grid 11) := box34449_10_gram38_run16Rows.map Grid.ofRows
private theorem box34449_10_gram38_run16_eq : (box34449_10_gram38_run8.bind (run row34449Orientation.signs 1 0x9273)) = box34449_10_gram38_run16 := by decide +kernel

private theorem box34449_10_gram38_run : box34449_10_gram36_right.bind (run row34449Orientation.signs 17 0x92733290927332909273329092733290927332909273327070939031a98190419431) = box34449_10_gram38_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x92733290927332909273329092733290927332909273327070939031a98190419431 box34449_10_gram38_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x927332909273329092733290927332909273 box34449_10_gram38_run8_eq (box34449_10_gram38_run16_eq))

private def box34449_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram38_run16 0 0 3 9 (-73693011649734) false).map Grid.toRows)
private def box34449_10_gram38_left : Option (Grid 11) := box34449_10_gram38_leftRows.map Grid.ofRows
private theorem box34449_10_gram38_left_eq : splitChild? row34449Orientation.signs box34449_10_gram38_run16 0 0 3 9 (-73693011649734) false = box34449_10_gram38_left := by decide +kernel

private def box34449_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram38_run16 0 0 3 9 (-73693011649734) true).map Grid.toRows)
private def box34449_10_gram38_right : Option (Grid 11) := box34449_10_gram38_rightRows.map Grid.ofRows
private theorem box34449_10_gram38_right_eq : splitChild? row34449Orientation.signs box34449_10_gram38_run16 0 0 3 9 (-73693011649734) true = box34449_10_gram38_right := by decide +kernel

private def box34449_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram38_left.bind (run row34449Orientation.signs 8 0x608786a57064607276916591968196718671764096a865a870646072703286919621213096a89674706492736072768186713290a98571948793859381938093709392735391943190313290))).map Grid.toRows)
private def box34449_10_gram39_run0 : Option (Grid 11) := box34449_10_gram39_run0Rows.map Grid.ofRows
private theorem box34449_10_gram39_run0_eq : (box34449_10_gram38_left.bind (run row34449Orientation.signs 8 0x608786a57064607276916591968196718671764096a865a870646072703286919621213096a89674706492736072768186713290a98571948793859381938093709392735391943190313290)) = box34449_10_gram39_run0 := by decide +kernel

private def box34449_10_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram39_run0.bind (run row34449Orientation.signs 8 0x608786a57064607276916591968196718671764096a865a870646072703286919621213096a89674706492736072768186713290a985719487938593))).map Grid.toRows)
private def box34449_10_gram39_run8 : Option (Grid 11) := box34449_10_gram39_run8Rows.map Grid.ofRows
private theorem box34449_10_gram39_run8_eq : (box34449_10_gram39_run0.bind (run row34449Orientation.signs 8 0x608786a57064607276916591968196718671764096a865a870646072703286919621213096a89674706492736072768186713290a985719487938593)) = box34449_10_gram39_run8 := by decide +kernel

private def box34449_10_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram39_run8.bind (run row34449Orientation.signs 8 0x608786a57064607276916591968196718671764096a865a870646072703286919621213096a8967470649273))).map Grid.toRows)
private def box34449_10_gram39_run16 : Option (Grid 11) := box34449_10_gram39_run16Rows.map Grid.ofRows
private theorem box34449_10_gram39_run16_eq : (box34449_10_gram39_run8.bind (run row34449Orientation.signs 8 0x608786a57064607276916591968196718671764096a865a870646072703286919621213096a8967470649273)) = box34449_10_gram39_run16 := by decide +kernel

private def box34449_10_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram39_run16.bind (run row34449Orientation.signs 8 0x608786a57064607276916591968196718671764096a865a870646072))).map Grid.toRows)
private def box34449_10_gram39_run24 : Option (Grid 11) := box34449_10_gram39_run24Rows.map Grid.ofRows
private theorem box34449_10_gram39_run24_eq : (box34449_10_gram39_run16.bind (run row34449Orientation.signs 8 0x608786a57064607276916591968196718671764096a865a870646072)) = box34449_10_gram39_run24 := by decide +kernel

private def box34449_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram39_run24.bind (run row34449Orientation.signs 6 0x608786a57064607276916591))).map Grid.toRows)
private def box34449_10_gram39_run32 : Option (Grid 11) := box34449_10_gram39_run32Rows.map Grid.ofRows
private theorem box34449_10_gram39_run32_eq : (box34449_10_gram39_run24.bind (run row34449Orientation.signs 6 0x608786a57064607276916591)) = box34449_10_gram39_run32 := by decide +kernel

private theorem box34449_10_gram39_run : box34449_10_gram38_left.bind (run row34449Orientation.signs 38 0x608786a57064607276916591968196718671764096a865a870646072703286919621213096a89674706492736072768186713290a98571948793859381938093709392735391943190313290) = box34449_10_gram39_run32 :=
  run_from_eq row34449Orientation.signs 8 30 0x608786a57064607276916591968196718671764096a865a870646072703286919621213096a89674706492736072768186713290a98571948793859381938093709392735391943190313290 box34449_10_gram39_run0_eq (run_from_eq row34449Orientation.signs 8 22 0x608786a57064607276916591968196718671764096a865a870646072703286919621213096a89674706492736072768186713290a985719487938593 box34449_10_gram39_run8_eq (run_from_eq row34449Orientation.signs 8 14 0x608786a57064607276916591968196718671764096a865a870646072703286919621213096a8967470649273 box34449_10_gram39_run16_eq (run_from_eq row34449Orientation.signs 8 6 0x608786a57064607276916591968196718671764096a865a870646072 box34449_10_gram39_run24_eq (box34449_10_gram39_run32_eq))))

def box34449_10_gram39 : Tree 11 := .close 38 0x608786a57064607276916591968196718671764096a865a870646072703286919621213096a89674706492736072768186713290a98571948793859381938093709392735391943190313290
private theorem box34449_10_gram39_checked : box34449_10_gram39.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram39_run (by decide +kernel)

private def box34449_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram38_right.bind (run row34449Orientation.signs 8 0x97323290734092309074709392739073703294319031))).map Grid.toRows)
private def box34449_10_gram40_run0 : Option (Grid 11) := box34449_10_gram40_run0Rows.map Grid.ofRows
private theorem box34449_10_gram40_run0_eq : (box34449_10_gram38_right.bind (run row34449Orientation.signs 8 0x97323290734092309074709392739073703294319031)) = box34449_10_gram40_run0 := by decide +kernel

private def box34449_10_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram40_run0.bind (run row34449Orientation.signs 3 0x973232907340))).map Grid.toRows)
private def box34449_10_gram40_run8 : Option (Grid 11) := box34449_10_gram40_run8Rows.map Grid.ofRows
private theorem box34449_10_gram40_run8_eq : (box34449_10_gram40_run0.bind (run row34449Orientation.signs 3 0x973232907340)) = box34449_10_gram40_run8 := by decide +kernel

private theorem box34449_10_gram40_run : box34449_10_gram38_right.bind (run row34449Orientation.signs 11 0x97323290734092309074709392739073703294319031) = box34449_10_gram40_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x97323290734092309074709392739073703294319031 box34449_10_gram40_run0_eq (box34449_10_gram40_run8_eq)

def box34449_10_gram40 : Tree 11 := .close 11 0x97323290734092309074709392739073703294319031
private theorem box34449_10_gram40_checked : box34449_10_gram40.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram40_run (by decide +kernel)

def box34449_10_gram38 : Tree 11 := .split 17 0x92733290927332909273329092733290927332909273327070939031a98190419431 3 9 (-73693011649734) box34449_10_gram39 box34449_10_gram40
private theorem box34449_10_gram38_checked : box34449_10_gram38.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram38_run box34449_10_gram38_left_eq box34449_10_gram38_right_eq box34449_10_gram39_checked box34449_10_gram40_checked

def box34449_10_gram36 : Tree 11 := .split 5 0x85737681879392739043 1 9 (73693011649733) box34449_10_gram37 box34449_10_gram38
private theorem box34449_10_gram36_checked : box34449_10_gram36.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram36_run box34449_10_gram36_left_eq box34449_10_gram36_right_eq box34449_10_gram37_checked box34449_10_gram38_checked

private def box34449_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram35_right.bind (run row34449Orientation.signs 8 0x973232909270923090747093907394319031))).map Grid.toRows)
private def box34449_10_gram41_run0 : Option (Grid 11) := box34449_10_gram41_run0Rows.map Grid.ofRows
private theorem box34449_10_gram41_run0_eq : (box34449_10_gram35_right.bind (run row34449Orientation.signs 8 0x973232909270923090747093907394319031)) = box34449_10_gram41_run0 := by decide +kernel

private def box34449_10_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram41_run0.bind (run row34449Orientation.signs 1 0x9732))).map Grid.toRows)
private def box34449_10_gram41_run8 : Option (Grid 11) := box34449_10_gram41_run8Rows.map Grid.ofRows
private theorem box34449_10_gram41_run8_eq : (box34449_10_gram41_run0.bind (run row34449Orientation.signs 1 0x9732)) = box34449_10_gram41_run8 := by decide +kernel

private theorem box34449_10_gram41_run : box34449_10_gram35_right.bind (run row34449Orientation.signs 9 0x973232909270923090747093907394319031) = box34449_10_gram41_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x973232909270923090747093907394319031 box34449_10_gram41_run0_eq (box34449_10_gram41_run8_eq)

def box34449_10_gram41 : Tree 11 := .close 9 0x973232909270923090747093907394319031
private theorem box34449_10_gram41_checked : box34449_10_gram41.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram41_run (by decide +kernel)

def box34449_10_gram35 : Tree 11 := .split 2 0x90519431 3 9 (-48642364048421) box34449_10_gram36 box34449_10_gram41
private theorem box34449_10_gram35_checked : box34449_10_gram35.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram35_run box34449_10_gram35_left_eq box34449_10_gram35_right_eq box34449_10_gram36_checked box34449_10_gram41_checked

def box34449_10_gram33 : Tree 11 := .split 3 0x719575939073 1 9 (48642364048420) box34449_10_gram34 box34449_10_gram35
private theorem box34449_10_gram33_checked : box34449_10_gram33.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram33_run box34449_10_gram33_left_eq box34449_10_gram33_right_eq box34449_10_gram34_checked box34449_10_gram35_checked

def box34449_10_gram1 : Tree 11 := .split 0 0x0 3 9 (-98743659251047) box34449_10_gram2 box34449_10_gram33
private theorem box34449_10_gram1_checked : box34449_10_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram1_run box34449_10_gram1_left_eq box34449_10_gram1_right_eq box34449_10_gram2_checked box34449_10_gram33_checked

private theorem box34449_10_gram42_run : box34449_10_gram0_right.bind (run row34449Orientation.signs 0 0x0) = box34449_10_gram0_right :=
  run_from_zero row34449Orientation.signs 0 box34449_10_gram0_right

private def box34449_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram0_right 0 0 3 9 (-79789092548930) false).map Grid.toRows)
private def box34449_10_gram42_left : Option (Grid 11) := box34449_10_gram42_leftRows.map Grid.ofRows
private theorem box34449_10_gram42_left_eq : splitChild? row34449Orientation.signs box34449_10_gram0_right 0 0 3 9 (-79789092548930) false = box34449_10_gram42_left := by decide +kernel

private def box34449_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram0_right 0 0 3 9 (-79789092548930) true).map Grid.toRows)
private def box34449_10_gram42_right : Option (Grid 11) := box34449_10_gram42_rightRows.map Grid.ofRows
private theorem box34449_10_gram42_right_eq : splitChild? row34449Orientation.signs box34449_10_gram0_right 0 0 3 9 (-79789092548930) true = box34449_10_gram42_right := by decide +kernel

private theorem box34449_10_gram43_run : box34449_10_gram42_left.bind (run row34449Orientation.signs 0 0x0) = box34449_10_gram42_left :=
  run_from_zero row34449Orientation.signs 0 box34449_10_gram42_left

private def box34449_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram42_left 0 0 1 9 (141700810310925) false).map Grid.toRows)
private def box34449_10_gram43_left : Option (Grid 11) := box34449_10_gram43_leftRows.map Grid.ofRows
private theorem box34449_10_gram43_left_eq : splitChild? row34449Orientation.signs box34449_10_gram42_left 0 0 1 9 (141700810310925) false = box34449_10_gram43_left := by decide +kernel

private def box34449_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram42_left 0 0 1 9 (141700810310925) true).map Grid.toRows)
private def box34449_10_gram43_right : Option (Grid 11) := box34449_10_gram43_rightRows.map Grid.ofRows
private theorem box34449_10_gram43_right_eq : splitChild? row34449Orientation.signs box34449_10_gram42_left 0 0 1 9 (141700810310925) true = box34449_10_gram43_right := by decide +kernel

private theorem box34449_10_gram44_run : box34449_10_gram43_left.bind (run row34449Orientation.signs 0 0x0) = box34449_10_gram43_left :=
  run_from_zero row34449Orientation.signs 0 box34449_10_gram43_left

private def box34449_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram43_left 0 0 3 9 (-111948310546727) false).map Grid.toRows)
private def box34449_10_gram44_left : Option (Grid 11) := box34449_10_gram44_leftRows.map Grid.ofRows
private theorem box34449_10_gram44_left_eq : splitChild? row34449Orientation.signs box34449_10_gram43_left 0 0 3 9 (-111948310546727) false = box34449_10_gram44_left := by decide +kernel

private def box34449_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram43_left 0 0 3 9 (-111948310546727) true).map Grid.toRows)
private def box34449_10_gram44_right : Option (Grid 11) := box34449_10_gram44_rightRows.map Grid.ofRows
private theorem box34449_10_gram44_right_eq : splitChild? row34449Orientation.signs box34449_10_gram43_left 0 0 3 9 (-111948310546727) true = box34449_10_gram44_right := by decide +kernel

private def box34449_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram44_left.bind (run row34449Orientation.signs 8 0x9870876076406074807360727062768160818790704386a170417398a19571938093a9539043934190419431))).map Grid.toRows)
private def box34449_10_gram45_run0 : Option (Grid 11) := box34449_10_gram45_run0Rows.map Grid.ofRows
private theorem box34449_10_gram45_run0_eq : (box34449_10_gram44_left.bind (run row34449Orientation.signs 8 0x9870876076406074807360727062768160818790704386a170417398a19571938093a9539043934190419431)) = box34449_10_gram45_run0 := by decide +kernel

private def box34449_10_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram45_run0.bind (run row34449Orientation.signs 8 0x9870876076406074807360727062768160818790704386a170417398))).map Grid.toRows)
private def box34449_10_gram45_run8 : Option (Grid 11) := box34449_10_gram45_run8Rows.map Grid.ofRows
private theorem box34449_10_gram45_run8_eq : (box34449_10_gram45_run0.bind (run row34449Orientation.signs 8 0x9870876076406074807360727062768160818790704386a170417398)) = box34449_10_gram45_run8 := by decide +kernel

private def box34449_10_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram45_run8.bind (run row34449Orientation.signs 6 0x987087607640607480736072))).map Grid.toRows)
private def box34449_10_gram45_run16 : Option (Grid 11) := box34449_10_gram45_run16Rows.map Grid.ofRows
private theorem box34449_10_gram45_run16_eq : (box34449_10_gram45_run8.bind (run row34449Orientation.signs 6 0x987087607640607480736072)) = box34449_10_gram45_run16 := by decide +kernel

private theorem box34449_10_gram45_run : box34449_10_gram44_left.bind (run row34449Orientation.signs 22 0x9870876076406074807360727062768160818790704386a170417398a19571938093a9539043934190419431) = box34449_10_gram45_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x9870876076406074807360727062768160818790704386a170417398a19571938093a9539043934190419431 box34449_10_gram45_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x9870876076406074807360727062768160818790704386a170417398 box34449_10_gram45_run8_eq (box34449_10_gram45_run16_eq))

def box34449_10_gram45 : Tree 11 := .close 22 0x9870876076406074807360727062768160818790704386a170417398a19571938093a9539043934190419431
private theorem box34449_10_gram45_checked : box34449_10_gram45.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram45_run (by decide +kernel)

private def box34449_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram44_right.bind (run row34449Orientation.signs 3 0x857382738793))).map Grid.toRows)
private def box34449_10_gram46_run0 : Option (Grid 11) := box34449_10_gram46_run0Rows.map Grid.ofRows
private theorem box34449_10_gram46_run0_eq : (box34449_10_gram44_right.bind (run row34449Orientation.signs 3 0x857382738793)) = box34449_10_gram46_run0 := by decide +kernel

private theorem box34449_10_gram46_run : box34449_10_gram44_right.bind (run row34449Orientation.signs 3 0x857382738793) = box34449_10_gram46_run0 :=
  box34449_10_gram46_run0_eq

private def box34449_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram46_run0 0 0 1 9 (120222234780986) false).map Grid.toRows)
private def box34449_10_gram46_left : Option (Grid 11) := box34449_10_gram46_leftRows.map Grid.ofRows
private theorem box34449_10_gram46_left_eq : splitChild? row34449Orientation.signs box34449_10_gram46_run0 0 0 1 9 (120222234780986) false = box34449_10_gram46_left := by decide +kernel

private def box34449_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram46_run0 0 0 1 9 (120222234780986) true).map Grid.toRows)
private def box34449_10_gram46_right : Option (Grid 11) := box34449_10_gram46_rightRows.map Grid.ofRows
private theorem box34449_10_gram46_right_eq : splitChild? row34449Orientation.signs box34449_10_gram46_run0 0 0 1 9 (120222234780986) true = box34449_10_gram46_right := by decide +kernel

private def box34449_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram46_left.bind (run row34449Orientation.signs 6 0xa19565a1a981a195a9819431))).map Grid.toRows)
private def box34449_10_gram47_run0 : Option (Grid 11) := box34449_10_gram47_run0Rows.map Grid.ofRows
private theorem box34449_10_gram47_run0_eq : (box34449_10_gram46_left.bind (run row34449Orientation.signs 6 0xa19565a1a981a195a9819431)) = box34449_10_gram47_run0 := by decide +kernel

private theorem box34449_10_gram47_run : box34449_10_gram46_left.bind (run row34449Orientation.signs 6 0xa19565a1a981a195a9819431) = box34449_10_gram47_run0 :=
  box34449_10_gram47_run0_eq

private def box34449_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram47_run0 0 0 3 9 (-95868701547829) false).map Grid.toRows)
private def box34449_10_gram47_left : Option (Grid 11) := box34449_10_gram47_leftRows.map Grid.ofRows
private theorem box34449_10_gram47_left_eq : splitChild? row34449Orientation.signs box34449_10_gram47_run0 0 0 3 9 (-95868701547829) false = box34449_10_gram47_left := by decide +kernel

private def box34449_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram47_run0 0 0 3 9 (-95868701547829) true).map Grid.toRows)
private def box34449_10_gram47_right : Option (Grid 11) := box34449_10_gram47_rightRows.map Grid.ofRows
private theorem box34449_10_gram47_right_eq : splitChild? row34449Orientation.signs box34449_10_gram47_run0 0 0 3 9 (-95868701547829) true = box34449_10_gram47_right := by decide +kernel

private def box34449_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram47_left.bind (run row34449Orientation.signs 8 0x76818410a7988793809350435491904194319031))).map Grid.toRows)
private def box34449_10_gram48_run0 : Option (Grid 11) := box34449_10_gram48_run0Rows.map Grid.ofRows
private theorem box34449_10_gram48_run0_eq : (box34449_10_gram47_left.bind (run row34449Orientation.signs 8 0x76818410a7988793809350435491904194319031)) = box34449_10_gram48_run0 := by decide +kernel

private def box34449_10_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram48_run0.bind (run row34449Orientation.signs 2 0x76818410))).map Grid.toRows)
private def box34449_10_gram48_run8 : Option (Grid 11) := box34449_10_gram48_run8Rows.map Grid.ofRows
private theorem box34449_10_gram48_run8_eq : (box34449_10_gram48_run0.bind (run row34449Orientation.signs 2 0x76818410)) = box34449_10_gram48_run8 := by decide +kernel

private theorem box34449_10_gram48_run : box34449_10_gram47_left.bind (run row34449Orientation.signs 10 0x76818410a7988793809350435491904194319031) = box34449_10_gram48_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x76818410a7988793809350435491904194319031 box34449_10_gram48_run0_eq (box34449_10_gram48_run8_eq)

private def box34449_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram48_run8 0 0 1 9 (109482947016016) false).map Grid.toRows)
private def box34449_10_gram48_left : Option (Grid 11) := box34449_10_gram48_leftRows.map Grid.ofRows
private theorem box34449_10_gram48_left_eq : splitChild? row34449Orientation.signs box34449_10_gram48_run8 0 0 1 9 (109482947016016) false = box34449_10_gram48_left := by decide +kernel

private def box34449_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram48_run8 0 0 1 9 (109482947016016) true).map Grid.toRows)
private def box34449_10_gram48_right : Option (Grid 11) := box34449_10_gram48_rightRows.map Grid.ofRows
private theorem box34449_10_gram48_right_eq : splitChild? row34449Orientation.signs box34449_10_gram48_run8 0 0 1 9 (109482947016016) true = box34449_10_gram48_right := by decide +kernel

private def box34449_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram48_left.bind (run row34449Orientation.signs 1 0x9041))).map Grid.toRows)
private def box34449_10_gram49_run0 : Option (Grid 11) := box34449_10_gram49_run0Rows.map Grid.ofRows
private theorem box34449_10_gram49_run0_eq : (box34449_10_gram48_left.bind (run row34449Orientation.signs 1 0x9041)) = box34449_10_gram49_run0 := by decide +kernel

private theorem box34449_10_gram49_run : box34449_10_gram48_left.bind (run row34449Orientation.signs 1 0x9041) = box34449_10_gram49_run0 :=
  box34449_10_gram49_run0_eq

private def box34449_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram49_run0 0 0 3 9 (-103908506047278) false).map Grid.toRows)
private def box34449_10_gram49_left : Option (Grid 11) := box34449_10_gram49_leftRows.map Grid.ofRows
private theorem box34449_10_gram49_left_eq : splitChild? row34449Orientation.signs box34449_10_gram49_run0 0 0 3 9 (-103908506047278) false = box34449_10_gram49_left := by decide +kernel

private def box34449_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram49_run0 0 0 3 9 (-103908506047278) true).map Grid.toRows)
private def box34449_10_gram49_right : Option (Grid 11) := box34449_10_gram49_rightRows.map Grid.ofRows
private theorem box34449_10_gram49_right_eq : splitChild? row34449Orientation.signs box34449_10_gram49_run0 0 0 3 9 (-103908506047278) true = box34449_10_gram49_right := by decide +kernel

private def box34449_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram49_left.bind (run row34449Orientation.signs 8 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8a38782a6a764a453864386a1a4917681a2612180a39886a5a195a985657487938593759384938093a953549190419431))).map Grid.toRows)
private def box34449_10_gram50_run0 : Option (Grid 11) := box34449_10_gram50_run0Rows.map Grid.ofRows
private theorem box34449_10_gram50_run0_eq : (box34449_10_gram49_left.bind (run row34449Orientation.signs 8 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8a38782a6a764a453864386a1a4917681a2612180a39886a5a195a985657487938593759384938093a953549190419431)) = box34449_10_gram50_run0 := by decide +kernel

private def box34449_10_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram50_run0.bind (run row34449Orientation.signs 8 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8a38782a6a764a453864386a1a4917681a2612180a39886a5a195a98565748793))).map Grid.toRows)
private def box34449_10_gram50_run8 : Option (Grid 11) := box34449_10_gram50_run8Rows.map Grid.ofRows
private theorem box34449_10_gram50_run8_eq : (box34449_10_gram50_run0.bind (run row34449Orientation.signs 8 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8a38782a6a764a453864386a1a4917681a2612180a39886a5a195a98565748793)) = box34449_10_gram50_run8 := by decide +kernel

private def box34449_10_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram50_run8.bind (run row34449Orientation.signs 8 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8a38782a6a764a453864386a1a4917681))).map Grid.toRows)
private def box34449_10_gram50_run16 : Option (Grid 11) := box34449_10_gram50_run16Rows.map Grid.ofRows
private theorem box34449_10_gram50_run16_eq : (box34449_10_gram50_run8.bind (run row34449Orientation.signs 8 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8a38782a6a764a453864386a1a4917681)) = box34449_10_gram50_run16 := by decide +kernel

private def box34449_10_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram50_run16.bind (run row34449Orientation.signs 8 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8))).map Grid.toRows)
private def box34449_10_gram50_run24 : Option (Grid 11) := box34449_10_gram50_run24Rows.map Grid.ofRows
private theorem box34449_10_gram50_run24_eq : (box34449_10_gram50_run16.bind (run row34449Orientation.signs 8 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8)) = box34449_10_gram50_run24 := by decide +kernel

private def box34449_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram50_run24.bind (run row34449Orientation.signs 8 0x312032a7a38721a6a195a973a273a763))).map Grid.toRows)
private def box34449_10_gram50_run32 : Option (Grid 11) := box34449_10_gram50_run32Rows.map Grid.ofRows
private theorem box34449_10_gram50_run32_eq : (box34449_10_gram50_run24.bind (run row34449Orientation.signs 8 0x312032a7a38721a6a195a973a273a763)) = box34449_10_gram50_run32 := by decide +kernel

private theorem box34449_10_gram50_run : box34449_10_gram49_left.bind (run row34449Orientation.signs 40 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8a38782a6a764a453864386a1a4917681a2612180a39886a5a195a985657487938593759384938093a953549190419431) = box34449_10_gram50_run32 :=
  run_from_eq row34449Orientation.signs 8 32 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8a38782a6a764a453864386a1a4917681a2612180a39886a5a195a985657487938593759384938093a953549190419431 box34449_10_gram50_run0_eq (run_from_eq row34449Orientation.signs 8 24 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8a38782a6a764a453864386a1a4917681a2612180a39886a5a195a98565748793 box34449_10_gram50_run8_eq (run_from_eq row34449Orientation.signs 8 16 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8a38782a6a764a453864386a1a4917681 box34449_10_gram50_run16_eq (run_from_eq row34449Orientation.signs 8 8 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8 box34449_10_gram50_run24_eq (box34449_10_gram50_run32_eq))))

def box34449_10_gram50 : Tree 11 := .close 40 0x312032a7a38721a6a195a973a273a763a753639196817681a2612180321096a8a38782a6a764a453864386a1a4917681a2612180a39886a5a195a985657487938593759384938093a953549190419431
private theorem box34449_10_gram50_checked : box34449_10_gram50.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram50_run (by decide +kernel)

private def box34449_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram49_right.bind (run row34449Orientation.signs 8 0x7064607270627681608186a571946574879385937593819370935491539194319031))).map Grid.toRows)
private def box34449_10_gram51_run0 : Option (Grid 11) := box34449_10_gram51_run0Rows.map Grid.ofRows
private theorem box34449_10_gram51_run0_eq : (box34449_10_gram49_right.bind (run row34449Orientation.signs 8 0x7064607270627681608186a571946574879385937593819370935491539194319031)) = box34449_10_gram51_run0 := by decide +kernel

private def box34449_10_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram51_run0.bind (run row34449Orientation.signs 8 0x7064607270627681608186a5719465748793))).map Grid.toRows)
private def box34449_10_gram51_run8 : Option (Grid 11) := box34449_10_gram51_run8Rows.map Grid.ofRows
private theorem box34449_10_gram51_run8_eq : (box34449_10_gram51_run0.bind (run row34449Orientation.signs 8 0x7064607270627681608186a5719465748793)) = box34449_10_gram51_run8 := by decide +kernel

private def box34449_10_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram51_run8.bind (run row34449Orientation.signs 1 0x7064))).map Grid.toRows)
private def box34449_10_gram51_run16 : Option (Grid 11) := box34449_10_gram51_run16Rows.map Grid.ofRows
private theorem box34449_10_gram51_run16_eq : (box34449_10_gram51_run8.bind (run row34449Orientation.signs 1 0x7064)) = box34449_10_gram51_run16 := by decide +kernel

private theorem box34449_10_gram51_run : box34449_10_gram49_right.bind (run row34449Orientation.signs 17 0x7064607270627681608186a571946574879385937593819370935491539194319031) = box34449_10_gram51_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x7064607270627681608186a571946574879385937593819370935491539194319031 box34449_10_gram51_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x7064607270627681608186a5719465748793 box34449_10_gram51_run8_eq (box34449_10_gram51_run16_eq))

def box34449_10_gram51 : Tree 11 := .close 17 0x7064607270627681608186a571946574879385937593819370935491539194319031
private theorem box34449_10_gram51_checked : box34449_10_gram51.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram51_run (by decide +kernel)

def box34449_10_gram49 : Tree 11 := .split 1 0x9041 3 9 (-103908506047278) box34449_10_gram50 box34449_10_gram51
private theorem box34449_10_gram49_checked : box34449_10_gram49.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram49_run box34449_10_gram49_left_eq box34449_10_gram49_right_eq box34449_10_gram50_checked box34449_10_gram51_checked

private def box34449_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram48_right.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a686a1a2612180a1958093a981905190419431))).map Grid.toRows)
private def box34449_10_gram52_run0 : Option (Grid 11) := box34449_10_gram52_run0Rows.map Grid.ofRows
private theorem box34449_10_gram52_run0_eq : (box34449_10_gram48_right.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a686a1a2612180a1958093a981905190419431)) = box34449_10_gram52_run0 := by decide +kernel

private def box34449_10_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram52_run0.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a686a1))).map Grid.toRows)
private def box34449_10_gram52_run8 : Option (Grid 11) := box34449_10_gram52_run8Rows.map Grid.ofRows
private theorem box34449_10_gram52_run8_eq : (box34449_10_gram52_run0.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a686a1)) = box34449_10_gram52_run8 := by decide +kernel

private def box34449_10_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram52_run8.bind (run row34449Orientation.signs 3 0x908390738072))).map Grid.toRows)
private def box34449_10_gram52_run16 : Option (Grid 11) := box34449_10_gram52_run16Rows.map Grid.ofRows
private theorem box34449_10_gram52_run16_eq : (box34449_10_gram52_run8.bind (run row34449Orientation.signs 3 0x908390738072)) = box34449_10_gram52_run16 := by decide +kernel

private theorem box34449_10_gram52_run : box34449_10_gram48_right.bind (run row34449Orientation.signs 19 0x90839073807270627681608182616021218082a686a1a2612180a1958093a981905190419431) = box34449_10_gram52_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x90839073807270627681608182616021218082a686a1a2612180a1958093a981905190419431 box34449_10_gram52_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x90839073807270627681608182616021218082a686a1 box34449_10_gram52_run8_eq (box34449_10_gram52_run16_eq))

def box34449_10_gram52 : Tree 11 := .close 19 0x90839073807270627681608182616021218082a686a1a2612180a1958093a981905190419431
private theorem box34449_10_gram52_checked : box34449_10_gram52.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram52_run (by decide +kernel)

def box34449_10_gram48 : Tree 11 := .split 10 0x76818410a7988793809350435491904194319031 1 9 (109482947016016) box34449_10_gram49 box34449_10_gram52
private theorem box34449_10_gram48_checked : box34449_10_gram48.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram47_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram48_run box34449_10_gram48_left_eq box34449_10_gram48_right_eq box34449_10_gram49_checked box34449_10_gram52_checked

private def box34449_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram47_right.bind (run row34449Orientation.signs 8 0x98708760762086a56574607490547054549390738073607270627681879094706074507480939073607270627681608190515041809386a154919051504186a5657494535491768171958793859375939031))).map Grid.toRows)
private def box34449_10_gram53_run0 : Option (Grid 11) := box34449_10_gram53_run0Rows.map Grid.ofRows
private theorem box34449_10_gram53_run0_eq : (box34449_10_gram47_right.bind (run row34449Orientation.signs 8 0x98708760762086a56574607490547054549390738073607270627681879094706074507480939073607270627681608190515041809386a154919051504186a5657494535491768171958793859375939031)) = box34449_10_gram53_run0 := by decide +kernel

private def box34449_10_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram53_run0.bind (run row34449Orientation.signs 8 0x98708760762086a56574607490547054549390738073607270627681879094706074507480939073607270627681608190515041809386a154919051504186a56574))).map Grid.toRows)
private def box34449_10_gram53_run8 : Option (Grid 11) := box34449_10_gram53_run8Rows.map Grid.ofRows
private theorem box34449_10_gram53_run8_eq : (box34449_10_gram53_run0.bind (run row34449Orientation.signs 8 0x98708760762086a56574607490547054549390738073607270627681879094706074507480939073607270627681608190515041809386a154919051504186a56574)) = box34449_10_gram53_run8 := by decide +kernel

private def box34449_10_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram53_run8.bind (run row34449Orientation.signs 8 0x98708760762086a5657460749054705454939073807360727062768187909470607450748093907360727062768160819051))).map Grid.toRows)
private def box34449_10_gram53_run16 : Option (Grid 11) := box34449_10_gram53_run16Rows.map Grid.ofRows
private theorem box34449_10_gram53_run16_eq : (box34449_10_gram53_run8.bind (run row34449Orientation.signs 8 0x98708760762086a5657460749054705454939073807360727062768187909470607450748093907360727062768160819051)) = box34449_10_gram53_run16 := by decide +kernel

private def box34449_10_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram53_run16.bind (run row34449Orientation.signs 8 0x98708760762086a56574607490547054549390738073607270627681879094706074))).map Grid.toRows)
private def box34449_10_gram53_run24 : Option (Grid 11) := box34449_10_gram53_run24Rows.map Grid.ofRows
private theorem box34449_10_gram53_run24_eq : (box34449_10_gram53_run16.bind (run row34449Orientation.signs 8 0x98708760762086a56574607490547054549390738073607270627681879094706074)) = box34449_10_gram53_run24 := by decide +kernel

private def box34449_10_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram53_run24.bind (run row34449Orientation.signs 8 0x98708760762086a565746074905470545493))).map Grid.toRows)
private def box34449_10_gram53_run32 : Option (Grid 11) := box34449_10_gram53_run32Rows.map Grid.ofRows
private theorem box34449_10_gram53_run32_eq : (box34449_10_gram53_run24.bind (run row34449Orientation.signs 8 0x98708760762086a565746074905470545493)) = box34449_10_gram53_run32 := by decide +kernel

private def box34449_10_gram53_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram53_run32.bind (run row34449Orientation.signs 1 0x9870))).map Grid.toRows)
private def box34449_10_gram53_run40 : Option (Grid 11) := box34449_10_gram53_run40Rows.map Grid.ofRows
private theorem box34449_10_gram53_run40_eq : (box34449_10_gram53_run32.bind (run row34449Orientation.signs 1 0x9870)) = box34449_10_gram53_run40 := by decide +kernel

private theorem box34449_10_gram53_run : box34449_10_gram47_right.bind (run row34449Orientation.signs 41 0x98708760762086a56574607490547054549390738073607270627681879094706074507480939073607270627681608190515041809386a154919051504186a5657494535491768171958793859375939031) = box34449_10_gram53_run40 :=
  run_from_eq row34449Orientation.signs 8 33 0x98708760762086a56574607490547054549390738073607270627681879094706074507480939073607270627681608190515041809386a154919051504186a5657494535491768171958793859375939031 box34449_10_gram53_run0_eq (run_from_eq row34449Orientation.signs 8 25 0x98708760762086a56574607490547054549390738073607270627681879094706074507480939073607270627681608190515041809386a154919051504186a56574 box34449_10_gram53_run8_eq (run_from_eq row34449Orientation.signs 8 17 0x98708760762086a5657460749054705454939073807360727062768187909470607450748093907360727062768160819051 box34449_10_gram53_run16_eq (run_from_eq row34449Orientation.signs 8 9 0x98708760762086a56574607490547054549390738073607270627681879094706074 box34449_10_gram53_run24_eq (run_from_eq row34449Orientation.signs 8 1 0x98708760762086a565746074905470545493 box34449_10_gram53_run32_eq (box34449_10_gram53_run40_eq)))))

def box34449_10_gram53 : Tree 11 := .close 41 0x98708760762086a56574607490547054549390738073607270627681879094706074507480939073607270627681608190515041809386a154919051504186a5657494535491768171958793859375939031
private theorem box34449_10_gram53_checked : box34449_10_gram53.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram53_run (by decide +kernel)

def box34449_10_gram47 : Tree 11 := .split 6 0xa19565a1a981a195a9819431 3 9 (-95868701547829) box34449_10_gram48 box34449_10_gram53
private theorem box34449_10_gram47_checked : box34449_10_gram47.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram47_run box34449_10_gram47_left_eq box34449_10_gram47_right_eq box34449_10_gram48_checked box34449_10_gram53_checked

private def box34449_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram46_right.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a6809386a1a2619051a19550435491a98190419431))).map Grid.toRows)
private def box34449_10_gram54_run0 : Option (Grid 11) := box34449_10_gram54_run0Rows.map Grid.ofRows
private theorem box34449_10_gram54_run0_eq : (box34449_10_gram46_right.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a6809386a1a2619051a19550435491a98190419431)) = box34449_10_gram54_run0 := by decide +kernel

private def box34449_10_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram54_run0.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a6809386a1))).map Grid.toRows)
private def box34449_10_gram54_run8 : Option (Grid 11) := box34449_10_gram54_run8Rows.map Grid.ofRows
private theorem box34449_10_gram54_run8_eq : (box34449_10_gram54_run0.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a6809386a1)) = box34449_10_gram54_run8 := by decide +kernel

private def box34449_10_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram54_run8.bind (run row34449Orientation.signs 4 0x9083907380727062))).map Grid.toRows)
private def box34449_10_gram54_run16 : Option (Grid 11) := box34449_10_gram54_run16Rows.map Grid.ofRows
private theorem box34449_10_gram54_run16_eq : (box34449_10_gram54_run8.bind (run row34449Orientation.signs 4 0x9083907380727062)) = box34449_10_gram54_run16 := by decide +kernel

private theorem box34449_10_gram54_run : box34449_10_gram46_right.bind (run row34449Orientation.signs 20 0x90839073807270627681608182616021218082a6809386a1a2619051a19550435491a98190419431) = box34449_10_gram54_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x90839073807270627681608182616021218082a6809386a1a2619051a19550435491a98190419431 box34449_10_gram54_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x90839073807270627681608182616021218082a6809386a1 box34449_10_gram54_run8_eq (box34449_10_gram54_run16_eq))

def box34449_10_gram54 : Tree 11 := .close 20 0x90839073807270627681608182616021218082a6809386a1a2619051a19550435491a98190419431
private theorem box34449_10_gram54_checked : box34449_10_gram54.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram54_run (by decide +kernel)

def box34449_10_gram46 : Tree 11 := .split 3 0x857382738793 1 9 (120222234780986) box34449_10_gram47 box34449_10_gram54
private theorem box34449_10_gram46_checked : box34449_10_gram46.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram46_run box34449_10_gram46_left_eq box34449_10_gram46_right_eq box34449_10_gram47_checked box34449_10_gram54_checked

def box34449_10_gram44 : Tree 11 := .split 0 0x0 3 9 (-111948310546727) box34449_10_gram45 box34449_10_gram46
private theorem box34449_10_gram44_checked : box34449_10_gram44.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram44_run box34449_10_gram44_left_eq box34449_10_gram44_right_eq box34449_10_gram45_checked box34449_10_gram46_checked

private def box34449_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram43_right.bind (run row34449Orientation.signs 1 0x9031))).map Grid.toRows)
private def box34449_10_gram55_run0 : Option (Grid 11) := box34449_10_gram55_run0Rows.map Grid.ofRows
private theorem box34449_10_gram55_run0_eq : (box34449_10_gram43_right.bind (run row34449Orientation.signs 1 0x9031)) = box34449_10_gram55_run0 := by decide +kernel

private theorem box34449_10_gram55_run : box34449_10_gram43_right.bind (run row34449Orientation.signs 1 0x9031) = box34449_10_gram55_run0 :=
  box34449_10_gram55_run0_eq

def box34449_10_gram55 : Tree 11 := .close 1 0x9031
private theorem box34449_10_gram55_checked : box34449_10_gram55.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram55_run (by decide +kernel)

def box34449_10_gram43 : Tree 11 := .split 0 0x0 1 9 (141700810310925) box34449_10_gram44 box34449_10_gram55
private theorem box34449_10_gram43_checked : box34449_10_gram43.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram43_run box34449_10_gram43_left_eq box34449_10_gram43_right_eq box34449_10_gram44_checked box34449_10_gram55_checked

private def box34449_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram42_right.bind (run row34449Orientation.signs 3 0x507352977593))).map Grid.toRows)
private def box34449_10_gram56_run0 : Option (Grid 11) := box34449_10_gram56_run0Rows.map Grid.ofRows
private theorem box34449_10_gram56_run0_eq : (box34449_10_gram42_right.bind (run row34449Orientation.signs 3 0x507352977593)) = box34449_10_gram56_run0 := by decide +kernel

private theorem box34449_10_gram56_run : box34449_10_gram42_right.bind (run row34449Orientation.signs 3 0x507352977593) = box34449_10_gram56_run0 :=
  box34449_10_gram56_run0_eq

private def box34449_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram56_run0 0 0 1 9 (148844954453673) false).map Grid.toRows)
private def box34449_10_gram56_left : Option (Grid 11) := box34449_10_gram56_leftRows.map Grid.ofRows
private theorem box34449_10_gram56_left_eq : splitChild? row34449Orientation.signs box34449_10_gram56_run0 0 0 1 9 (148844954453673) false = box34449_10_gram56_left := by decide +kernel

private def box34449_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram56_run0 0 0 1 9 (148844954453673) true).map Grid.toRows)
private def box34449_10_gram56_right : Option (Grid 11) := box34449_10_gram56_rightRows.map Grid.ofRows
private theorem box34449_10_gram56_right_eq : splitChild? row34449Orientation.signs box34449_10_gram56_run0 0 0 1 9 (148844954453673) true = box34449_10_gram56_right := by decide +kernel

private def box34449_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram56_left.bind (run row34449Orientation.signs 2 0xa9819051))).map Grid.toRows)
private def box34449_10_gram57_run0 : Option (Grid 11) := box34449_10_gram57_run0Rows.map Grid.ofRows
private theorem box34449_10_gram57_run0_eq : (box34449_10_gram56_left.bind (run row34449Orientation.signs 2 0xa9819051)) = box34449_10_gram57_run0 := by decide +kernel

private theorem box34449_10_gram57_run : box34449_10_gram56_left.bind (run row34449Orientation.signs 2 0xa9819051) = box34449_10_gram57_run0 :=
  box34449_10_gram57_run0_eq

private def box34449_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram57_run0 0 0 3 9 (-39165080697362) false).map Grid.toRows)
private def box34449_10_gram57_left : Option (Grid 11) := box34449_10_gram57_leftRows.map Grid.ofRows
private theorem box34449_10_gram57_left_eq : splitChild? row34449Orientation.signs box34449_10_gram57_run0 0 0 3 9 (-39165080697362) false = box34449_10_gram57_left := by decide +kernel

private def box34449_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram57_run0 0 0 3 9 (-39165080697362) true).map Grid.toRows)
private def box34449_10_gram57_right : Option (Grid 11) := box34449_10_gram57_rightRows.map Grid.ofRows
private theorem box34449_10_gram57_right_eq : splitChild? row34449Orientation.signs box34449_10_gram57_run0 0 0 3 9 (-39165080697362) true = box34449_10_gram57_right := by decide +kernel

private def box34449_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram57_left.bind (run row34449Orientation.signs 5 0xa9858593857387937593))).map Grid.toRows)
private def box34449_10_gram58_run0 : Option (Grid 11) := box34449_10_gram58_run0Rows.map Grid.ofRows
private theorem box34449_10_gram58_run0_eq : (box34449_10_gram57_left.bind (run row34449Orientation.signs 5 0xa9858593857387937593)) = box34449_10_gram58_run0 := by decide +kernel

private theorem box34449_10_gram58_run : box34449_10_gram57_left.bind (run row34449Orientation.signs 5 0xa9858593857387937593) = box34449_10_gram58_run0 :=
  box34449_10_gram58_run0_eq

private def box34449_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram58_run0 0 0 1 9 (123794306852360) false).map Grid.toRows)
private def box34449_10_gram58_left : Option (Grid 11) := box34449_10_gram58_leftRows.map Grid.ofRows
private theorem box34449_10_gram58_left_eq : splitChild? row34449Orientation.signs box34449_10_gram58_run0 0 0 1 9 (123794306852360) false = box34449_10_gram58_left := by decide +kernel

private def box34449_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram58_run0 0 0 1 9 (123794306852360) true).map Grid.toRows)
private def box34449_10_gram58_right : Option (Grid 11) := box34449_10_gram58_rightRows.map Grid.ofRows
private theorem box34449_10_gram58_right_eq : splitChild? row34449Orientation.signs box34449_10_gram58_run0 0 0 1 9 (123794306852360) true = box34449_10_gram58_right := by decide +kernel

private def box34449_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram58_left.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a921329021309273a26132902130927332909273329092733290a1959273a9813290927390313270a19571957093904194319031))).map Grid.toRows)
private def box34449_10_gram59_run0 : Option (Grid 11) := box34449_10_gram59_run0Rows.map Grid.ofRows
private theorem box34449_10_gram59_run0_eq : (box34449_10_gram58_left.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a921329021309273a26132902130927332909273329092733290a1959273a9813290927390313270a19571957093904194319031)) = box34449_10_gram59_run0 := by decide +kernel

private def box34449_10_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram59_run0.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a921329021309273a26132902130927332909273329092733290a1959273a98132909273))).map Grid.toRows)
private def box34449_10_gram59_run8 : Option (Grid 11) := box34449_10_gram59_run8Rows.map Grid.ofRows
private theorem box34449_10_gram59_run8_eq : (box34449_10_gram59_run0.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a921329021309273a26132902130927332909273329092733290a1959273a98132909273)) = box34449_10_gram59_run8 := by decide +kernel

private def box34449_10_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram59_run8.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a921329021309273a26132902130927332909273))).map Grid.toRows)
private def box34449_10_gram59_run16 : Option (Grid 11) := box34449_10_gram59_run16Rows.map Grid.ofRows
private theorem box34449_10_gram59_run16_eq : (box34449_10_gram59_run8.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a921329021309273a26132902130927332909273)) = box34449_10_gram59_run16 := by decide +kernel

private def box34449_10_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram59_run16.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a9213290))).map Grid.toRows)
private def box34449_10_gram59_run24 : Option (Grid 11) := box34449_10_gram59_run24Rows.map Grid.ofRows
private theorem box34449_10_gram59_run24_eq : (box34449_10_gram59_run16.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a9213290)) = box34449_10_gram59_run24 := by decide +kernel

private def box34449_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram59_run24.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261))).map Grid.toRows)
private def box34449_10_gram59_run32 : Option (Grid 11) := box34449_10_gram59_run32Rows.map Grid.ofRows
private theorem box34449_10_gram59_run32_eq : (box34449_10_gram59_run24.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261)) = box34449_10_gram59_run32 := by decide +kernel

private def box34449_10_gram59_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram59_run32.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195))).map Grid.toRows)
private def box34449_10_gram59_run40 : Option (Grid 11) := box34449_10_gram59_run40Rows.map Grid.ofRows
private theorem box34449_10_gram59_run40_eq : (box34449_10_gram59_run32.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195)) = box34449_10_gram59_run40 := by decide +kernel

private def box34449_10_gram59_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram59_run40.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981))).map Grid.toRows)
private def box34449_10_gram59_run48 : Option (Grid 11) := box34449_10_gram59_run48Rows.map Grid.ofRows
private theorem box34449_10_gram59_run48_eq : (box34449_10_gram59_run40.bind (run row34449Orientation.signs 8 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981)) = box34449_10_gram59_run48 := by decide +kernel

private def box34449_10_gram59_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram59_run48.bind (run row34449Orientation.signs 6 0x816286a182a12130321082a6))).map Grid.toRows)
private def box34449_10_gram59_run56 : Option (Grid 11) := box34449_10_gram59_run56Rows.map Grid.ofRows
private theorem box34449_10_gram59_run56_eq : (box34449_10_gram59_run48.bind (run row34449Orientation.signs 6 0x816286a182a12130321082a6)) = box34449_10_gram59_run56 := by decide +kernel

private theorem box34449_10_gram59_run : box34449_10_gram58_left.bind (run row34449Orientation.signs 62 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a921329021309273a26132902130927332909273329092733290a1959273a9813290927390313270a19571957093904194319031) = box34449_10_gram59_run56 :=
  run_from_eq row34449Orientation.signs 8 54 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a921329021309273a26132902130927332909273329092733290a1959273a9813290927390313270a19571957093904194319031 box34449_10_gram59_run0_eq (run_from_eq row34449Orientation.signs 8 46 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a921329021309273a26132902130927332909273329092733290a1959273a98132909273 box34449_10_gram59_run8_eq (run_from_eq row34449Orientation.signs 8 38 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a921329021309273a26132902130927332909273 box34449_10_gram59_run16_eq (run_from_eq row34449Orientation.signs 8 30 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a9213290 box34449_10_gram59_run24_eq (run_from_eq row34449Orientation.signs 8 22 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261 box34449_10_gram59_run32_eq (run_from_eq row34449Orientation.signs 8 14 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195 box34449_10_gram59_run40_eq (run_from_eq row34449Orientation.signs 8 6 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981 box34449_10_gram59_run48_eq (box34449_10_gram59_run56_eq)))))))

def box34449_10_gram59 : Tree 11 := .close 62 0x816286a182a12130321082a62186a195a9738273a76286a1a291a981a7817681a261a921a39882a6a795a195927386a1a981a261a9212130a195a261a92132902130a1959273a261a921329021309273a26132902130927332909273329092733290a1959273a9813290927390313270a19571957093904194319031
private theorem box34449_10_gram59_checked : box34449_10_gram59.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram59_run (by decide +kernel)

private def box34449_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram58_right.bind (run row34449Orientation.signs 8 0x708670648073607270627681608186a1a195705480935491a981945194319031))).map Grid.toRows)
private def box34449_10_gram60_run0 : Option (Grid 11) := box34449_10_gram60_run0Rows.map Grid.ofRows
private theorem box34449_10_gram60_run0_eq : (box34449_10_gram58_right.bind (run row34449Orientation.signs 8 0x708670648073607270627681608186a1a195705480935491a981945194319031)) = box34449_10_gram60_run0 := by decide +kernel

private def box34449_10_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram60_run0.bind (run row34449Orientation.signs 8 0x708670648073607270627681608186a1))).map Grid.toRows)
private def box34449_10_gram60_run8 : Option (Grid 11) := box34449_10_gram60_run8Rows.map Grid.ofRows
private theorem box34449_10_gram60_run8_eq : (box34449_10_gram60_run0.bind (run row34449Orientation.signs 8 0x708670648073607270627681608186a1)) = box34449_10_gram60_run8 := by decide +kernel

private theorem box34449_10_gram60_run : box34449_10_gram58_right.bind (run row34449Orientation.signs 16 0x708670648073607270627681608186a1a195705480935491a981945194319031) = box34449_10_gram60_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x708670648073607270627681608186a1a195705480935491a981945194319031 box34449_10_gram60_run0_eq (box34449_10_gram60_run8_eq)

def box34449_10_gram60 : Tree 11 := .close 16 0x708670648073607270627681608186a1a195705480935491a981945194319031
private theorem box34449_10_gram60_checked : box34449_10_gram60.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram60_run (by decide +kernel)

def box34449_10_gram58 : Tree 11 := .split 5 0xa9858593857387937593 1 9 (123794306852360) box34449_10_gram59 box34449_10_gram60
private theorem box34449_10_gram58_checked : box34449_10_gram58.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram57_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram58_run box34449_10_gram58_left_eq box34449_10_gram58_right_eq box34449_10_gram59_checked box34449_10_gram60_checked

private def box34449_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram57_right.bind (run row34449Orientation.signs 8 0x21a552939273a162a261a25121303210a195529321939273913221303210219392733290927390739031))).map Grid.toRows)
private def box34449_10_gram61_run0 : Option (Grid 11) := box34449_10_gram61_run0Rows.map Grid.ofRows
private theorem box34449_10_gram61_run0_eq : (box34449_10_gram57_right.bind (run row34449Orientation.signs 8 0x21a552939273a162a261a25121303210a195529321939273913221303210219392733290927390739031)) = box34449_10_gram61_run0 := by decide +kernel

private def box34449_10_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram61_run0.bind (run row34449Orientation.signs 8 0x21a552939273a162a261a25121303210a1955293219392739132))).map Grid.toRows)
private def box34449_10_gram61_run8 : Option (Grid 11) := box34449_10_gram61_run8Rows.map Grid.ofRows
private theorem box34449_10_gram61_run8_eq : (box34449_10_gram61_run0.bind (run row34449Orientation.signs 8 0x21a552939273a162a261a25121303210a1955293219392739132)) = box34449_10_gram61_run8 := by decide +kernel

private def box34449_10_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram61_run8.bind (run row34449Orientation.signs 5 0x21a552939273a162a261))).map Grid.toRows)
private def box34449_10_gram61_run16 : Option (Grid 11) := box34449_10_gram61_run16Rows.map Grid.ofRows
private theorem box34449_10_gram61_run16_eq : (box34449_10_gram61_run8.bind (run row34449Orientation.signs 5 0x21a552939273a162a261)) = box34449_10_gram61_run16 := by decide +kernel

private theorem box34449_10_gram61_run : box34449_10_gram57_right.bind (run row34449Orientation.signs 21 0x21a552939273a162a261a25121303210a195529321939273913221303210219392733290927390739031) = box34449_10_gram61_run16 :=
  run_from_eq row34449Orientation.signs 8 13 0x21a552939273a162a261a25121303210a195529321939273913221303210219392733290927390739031 box34449_10_gram61_run0_eq (run_from_eq row34449Orientation.signs 8 5 0x21a552939273a162a261a25121303210a1955293219392739132 box34449_10_gram61_run8_eq (box34449_10_gram61_run16_eq))

def box34449_10_gram61 : Tree 11 := .close 21 0x21a552939273a162a261a25121303210a195529321939273913221303210219392733290927390739031
private theorem box34449_10_gram61_checked : box34449_10_gram61.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram61_run (by decide +kernel)

def box34449_10_gram57 : Tree 11 := .split 2 0xa9819051 3 9 (-39165080697362) box34449_10_gram58 box34449_10_gram61
private theorem box34449_10_gram57_checked : box34449_10_gram57.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box34449_10_gram57_run box34449_10_gram57_left_eq box34449_10_gram57_right_eq box34449_10_gram58_checked box34449_10_gram61_checked

private def box34449_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram56_right.bind (run row34449Orientation.signs 8 0xa195a951a195a981a951a1955491a9819451))).map Grid.toRows)
private def box34449_10_gram62_run0 : Option (Grid 11) := box34449_10_gram62_run0Rows.map Grid.ofRows
private theorem box34449_10_gram62_run0_eq : (box34449_10_gram56_right.bind (run row34449Orientation.signs 8 0xa195a951a195a981a951a1955491a9819451)) = box34449_10_gram62_run0 := by decide +kernel

private def box34449_10_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram62_run0.bind (run row34449Orientation.signs 1 0xa195))).map Grid.toRows)
private def box34449_10_gram62_run8 : Option (Grid 11) := box34449_10_gram62_run8Rows.map Grid.ofRows
private theorem box34449_10_gram62_run8_eq : (box34449_10_gram62_run0.bind (run row34449Orientation.signs 1 0xa195)) = box34449_10_gram62_run8 := by decide +kernel

private theorem box34449_10_gram62_run : box34449_10_gram56_right.bind (run row34449Orientation.signs 9 0xa195a951a195a981a951a1955491a9819451) = box34449_10_gram62_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0xa195a951a195a981a951a1955491a9819451 box34449_10_gram62_run0_eq (box34449_10_gram62_run8_eq)

private def box34449_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram62_run8 0 0 3 9 (-39165080697362) false).map Grid.toRows)
private def box34449_10_gram62_left : Option (Grid 11) := box34449_10_gram62_leftRows.map Grid.ofRows
private theorem box34449_10_gram62_left_eq : splitChild? row34449Orientation.signs box34449_10_gram62_run8 0 0 3 9 (-39165080697362) false = box34449_10_gram62_left := by decide +kernel

private def box34449_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_10_gram62_run8 0 0 3 9 (-39165080697362) true).map Grid.toRows)
private def box34449_10_gram62_right : Option (Grid 11) := box34449_10_gram62_rightRows.map Grid.ofRows
private theorem box34449_10_gram62_right_eq : splitChild? row34449Orientation.signs box34449_10_gram62_run8 0 0 3 9 (-39165080697362) true = box34449_10_gram62_right := by decide +kernel

private def box34449_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram62_left.bind (run row34449Orientation.signs 8 0x70646072706276816081705487938093904386a1549190419431))).map Grid.toRows)
private def box34449_10_gram63_run0 : Option (Grid 11) := box34449_10_gram63_run0Rows.map Grid.ofRows
private theorem box34449_10_gram63_run0_eq : (box34449_10_gram62_left.bind (run row34449Orientation.signs 8 0x70646072706276816081705487938093904386a1549190419431)) = box34449_10_gram63_run0 := by decide +kernel

private def box34449_10_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram63_run0.bind (run row34449Orientation.signs 5 0x70646072706276816081))).map Grid.toRows)
private def box34449_10_gram63_run8 : Option (Grid 11) := box34449_10_gram63_run8Rows.map Grid.ofRows
private theorem box34449_10_gram63_run8_eq : (box34449_10_gram63_run0.bind (run row34449Orientation.signs 5 0x70646072706276816081)) = box34449_10_gram63_run8 := by decide +kernel

private theorem box34449_10_gram63_run : box34449_10_gram62_left.bind (run row34449Orientation.signs 13 0x70646072706276816081705487938093904386a1549190419431) = box34449_10_gram63_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x70646072706276816081705487938093904386a1549190419431 box34449_10_gram63_run0_eq (box34449_10_gram63_run8_eq)

def box34449_10_gram63 : Tree 11 := .close 13 0x70646072706276816081705487938093904386a1549190419431
private theorem box34449_10_gram63_checked : box34449_10_gram63.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box34449_10_gram63_run (by decide +kernel)

private def box34449_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram62_right.bind (run row34449Orientation.signs 8 0x70647693968396736072706276a1a7517640634071407186637560849674a764705480939073706276408430541060848093907350737062a4816084806184308410607286a176818061a195607286a165a17681a951a195715470548793759386a1a951))).map Grid.toRows)
private def box34449_10_gram64_run0 : Option (Grid 11) := box34449_10_gram64_run0Rows.map Grid.ofRows
private theorem box34449_10_gram64_run0_eq : (box34449_10_gram62_right.bind (run row34449Orientation.signs 8 0x70647693968396736072706276a1a7517640634071407186637560849674a764705480939073706276408430541060848093907350737062a4816084806184308410607286a176818061a195607286a165a17681a951a195715470548793759386a1a951)) = box34449_10_gram64_run0 := by decide +kernel

private def box34449_10_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram64_run0.bind (run row34449Orientation.signs 8 0x70647693968396736072706276a1a7517640634071407186637560849674a764705480939073706276408430541060848093907350737062a4816084806184308410607286a176818061a195607286a165a17681))).map Grid.toRows)
private def box34449_10_gram64_run8 : Option (Grid 11) := box34449_10_gram64_run8Rows.map Grid.ofRows
private theorem box34449_10_gram64_run8_eq : (box34449_10_gram64_run0.bind (run row34449Orientation.signs 8 0x70647693968396736072706276a1a7517640634071407186637560849674a764705480939073706276408430541060848093907350737062a4816084806184308410607286a176818061a195607286a165a17681)) = box34449_10_gram64_run8 := by decide +kernel

private def box34449_10_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram64_run8.bind (run row34449Orientation.signs 8 0x70647693968396736072706276a1a7517640634071407186637560849674a764705480939073706276408430541060848093907350737062a48160848061843084106072))).map Grid.toRows)
private def box34449_10_gram64_run16 : Option (Grid 11) := box34449_10_gram64_run16Rows.map Grid.ofRows
private theorem box34449_10_gram64_run16_eq : (box34449_10_gram64_run8.bind (run row34449Orientation.signs 8 0x70647693968396736072706276a1a7517640634071407186637560849674a764705480939073706276408430541060848093907350737062a48160848061843084106072)) = box34449_10_gram64_run16 := by decide +kernel

private def box34449_10_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram64_run16.bind (run row34449Orientation.signs 8 0x70647693968396736072706276a1a7517640634071407186637560849674a7647054809390737062764084305410608480939073))).map Grid.toRows)
private def box34449_10_gram64_run24 : Option (Grid 11) := box34449_10_gram64_run24Rows.map Grid.ofRows
private theorem box34449_10_gram64_run24_eq : (box34449_10_gram64_run16.bind (run row34449Orientation.signs 8 0x70647693968396736072706276a1a7517640634071407186637560849674a7647054809390737062764084305410608480939073)) = box34449_10_gram64_run24 := by decide +kernel

private def box34449_10_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram64_run24.bind (run row34449Orientation.signs 8 0x70647693968396736072706276a1a7517640634071407186637560849674a76470548093))).map Grid.toRows)
private def box34449_10_gram64_run32 : Option (Grid 11) := box34449_10_gram64_run32Rows.map Grid.ofRows
private theorem box34449_10_gram64_run32_eq : (box34449_10_gram64_run24.bind (run row34449Orientation.signs 8 0x70647693968396736072706276a1a7517640634071407186637560849674a76470548093)) = box34449_10_gram64_run32 := by decide +kernel

private def box34449_10_gram64_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram64_run32.bind (run row34449Orientation.signs 8 0x70647693968396736072706276a1a75176406340))).map Grid.toRows)
private def box34449_10_gram64_run40 : Option (Grid 11) := box34449_10_gram64_run40Rows.map Grid.ofRows
private theorem box34449_10_gram64_run40_eq : (box34449_10_gram64_run32.bind (run row34449Orientation.signs 8 0x70647693968396736072706276a1a75176406340)) = box34449_10_gram64_run40 := by decide +kernel

private def box34449_10_gram64_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_10_gram64_run40.bind (run row34449Orientation.signs 2 0x70647693))).map Grid.toRows)
private def box34449_10_gram64_run48 : Option (Grid 11) := box34449_10_gram64_run48Rows.map Grid.ofRows
private theorem box34449_10_gram64_run48_eq : (box34449_10_gram64_run40.bind (run row34449Orientation.signs 2 0x70647693)) = box34449_10_gram64_run48 := by decide +kernel

private theorem box34449_10_gram64_run : box34449_10_gram62_right.bind (run row34449Orientation.signs 50 0x70647693968396736072706276a1a7517640634071407186637560849674a764705480939073706276408430541060848093907350737062a4816084806184308410607286a176818061a195607286a165a17681a951a195715470548793759386a1a951) = box34449_10_gram64_run48 :=
  run_from_eq row34449Orientation.signs 8 42 0x70647693968396736072706276a1a7517640634071407186637560849674a764705480939073706276408430541060848093907350737062a4816084806184308410607286a176818061a195607286a165a17681a951a195715470548793759386a1a951 box34449_10_gram64_run0_eq (run_from_eq row34449Orientation.signs 8 34 0x70647693968396736072706276a1a7517640634071407186637560849674a764705480939073706276408430541060848093907350737062a4816084806184308410607286a176818061a195607286a165a17681 box34449_10_gram64_run8_eq (run_from_eq row34449Orientation.signs 8 26 0x70647693968396736072706276a1a7517640634071407186637560849674a764705480939073706276408430541060848093907350737062a48160848061843084106072 box34449_10_gram64_run16_eq (run_from_eq row34449Orientation.signs 8 18 0x70647693968396736072706276a1a7517640634071407186637560849674a7647054809390737062764084305410608480939073 box34449_10_gram64_run24_eq (run_from_eq row34449Orientation.signs 8 10 0x70647693968396736072706276a1a7517640634071407186637560849674a76470548093 box34449_10_gram64_run32_eq (run_from_eq row34449Orientation.signs 8 2 0x70647693968396736072706276a1a75176406340 box34449_10_gram64_run40_eq (box34449_10_gram64_run48_eq))))))

def box34449_10_gram64 : Tree 11 := .close 50 0x70647693968396736072706276a1a7517640634071407186637560849674a764705480939073706276408430541060848093907350737062a4816084806184308410607286a176818061a195607286a165a17681a951a195715470548793759386a1a951
private theorem box34449_10_gram64_checked : box34449_10_gram64.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box34449_10_gram64_run (by decide +kernel)

def box34449_10_gram62 : Tree 11 := .split 9 0xa195a951a195a981a951a1955491a9819451 3 9 (-39165080697362) box34449_10_gram63 box34449_10_gram64
private theorem box34449_10_gram62_checked : box34449_10_gram62.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram62_run box34449_10_gram62_left_eq box34449_10_gram62_right_eq box34449_10_gram63_checked box34449_10_gram64_checked

def box34449_10_gram56 : Tree 11 := .split 3 0x507352977593 1 9 (148844954453673) box34449_10_gram57 box34449_10_gram62
private theorem box34449_10_gram56_checked : box34449_10_gram56.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram56_run box34449_10_gram56_left_eq box34449_10_gram56_right_eq box34449_10_gram57_checked box34449_10_gram62_checked

def box34449_10_gram42 : Tree 11 := .split 0 0x0 3 9 (-79789092548930) box34449_10_gram43 box34449_10_gram56
private theorem box34449_10_gram42_checked : box34449_10_gram42.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_10_gram42_run box34449_10_gram42_left_eq box34449_10_gram42_right_eq box34449_10_gram43_checked box34449_10_gram56_checked

def box34449_10_gram0 : Tree 11 := .split 4 0x2130703260313270 1 9 (98743659251047) box34449_10_gram1 box34449_10_gram42
private theorem box34449_10_gram0_checked : box34449_10_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_10_start = true :=
  Tree.checkToFrom_split_eq box34449_10_gram0_run box34449_10_gram0_left_eq box34449_10_gram0_right_eq box34449_10_gram1_checked box34449_10_gram42_checked

def box34449_10 : CoherenceTree 11 := .box box34449_10_gram0

theorem box34449_10_checked : box34449_10.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (198516384590305, 198946249656300) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (198516384590305, 198946249656300)) (t := box34449_10_gram0)
    box34449_10_start_eq box34449_10_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
