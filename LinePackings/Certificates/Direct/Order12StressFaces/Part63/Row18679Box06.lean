module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box18679_6_start : Option (Grid 12) := box18679_6_startRows.map Grid.ofRows
private theorem box18679_6_start_eq : (some (angleStart row18679Pattern row18679Cuts (206004498580110, 206373934487043))) = box18679_6_start := by decide +kernel

private def box18679_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_start.bind (run row18679Orientation.signs 7 0x215321303210b498215363514380))).map Grid.toRows)
private def box18679_6_gram0_run0 : Option (Grid 12) := box18679_6_gram0_run0Rows.map Grid.ofRows
private theorem box18679_6_gram0_run0_eq : (box18679_6_start.bind (run row18679Orientation.signs 7 0x215321303210b498215363514380)) = box18679_6_gram0_run0 := by decide +kernel

private theorem box18679_6_gram0_run : box18679_6_start.bind (run row18679Orientation.signs 7 0x215321303210b498215363514380) = box18679_6_gram0_run0 :=
  box18679_6_gram0_run0_eq

private def box18679_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram0_run0 0 0 3 9 (-113219021286511) false).map Grid.toRows)
private def box18679_6_gram0_left : Option (Grid 12) := box18679_6_gram0_leftRows.map Grid.ofRows
private theorem box18679_6_gram0_left_eq : splitChild? row18679Orientation.signs box18679_6_gram0_run0 0 0 3 9 (-113219021286511) false = box18679_6_gram0_left := by decide +kernel

private def box18679_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram0_run0 0 0 3 9 (-113219021286511) true).map Grid.toRows)
private def box18679_6_gram0_right : Option (Grid 12) := box18679_6_gram0_rightRows.map Grid.ofRows
private theorem box18679_6_gram0_right_eq : splitChild? row18679Orientation.signs box18679_6_gram0_run0 0 0 3 9 (-113219021286511) true = box18679_6_gram0_right := by decide +kernel

private def box18679_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram0_left.bind (run row18679Orientation.signs 16 0x2130321021532130321082318230213032104398639781939083215395313210))).map Grid.toRows)
private def box18679_6_gram1_run0 : Option (Grid 12) := box18679_6_gram1_run0Rows.map Grid.ofRows
private theorem box18679_6_gram1_run0_eq : (box18679_6_gram0_left.bind (run row18679Orientation.signs 16 0x2130321021532130321082318230213032104398639781939083215395313210)) = box18679_6_gram1_run0 := by decide +kernel

private theorem box18679_6_gram1_run : box18679_6_gram0_left.bind (run row18679Orientation.signs 16 0x2130321021532130321082318230213032104398639781939083215395313210) = box18679_6_gram1_run0 :=
  box18679_6_gram1_run0_eq

private def box18679_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram1_run0 0 0 3 9 (-159796477886777) false).map Grid.toRows)
private def box18679_6_gram1_left : Option (Grid 12) := box18679_6_gram1_leftRows.map Grid.ofRows
private theorem box18679_6_gram1_left_eq : splitChild? row18679Orientation.signs box18679_6_gram1_run0 0 0 3 9 (-159796477886777) false = box18679_6_gram1_left := by decide +kernel

private def box18679_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram1_run0 0 0 3 9 (-159796477886777) true).map Grid.toRows)
private def box18679_6_gram1_right : Option (Grid 12) := box18679_6_gram1_rightRows.map Grid.ofRows
private theorem box18679_6_gram1_right_eq : splitChild? row18679Orientation.signs box18679_6_gram1_run0 0 0 3 9 (-159796477886777) true = box18679_6_gram1_right := by decide +kernel

private def box18679_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram1_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_6_gram2_run0 : Option (Grid 12) := box18679_6_gram2_run0Rows.map Grid.ofRows
private theorem box18679_6_gram2_run0_eq : (box18679_6_gram1_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_6_gram2_run0 := by decide +kernel

private theorem box18679_6_gram2_run : box18679_6_gram1_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_6_gram2_run0 :=
  box18679_6_gram2_run0_eq

def box18679_6_gram2 : Tree 12 := .close 1 0x9043
private theorem box18679_6_gram2_checked : box18679_6_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box18679_6_gram2_run (by decide +kernel)

private theorem box18679_6_gram3_run : box18679_6_gram1_right.bind (run row18679Orientation.signs 0 0x0) = box18679_6_gram1_right :=
  run_from_zero row18679Orientation.signs 0 box18679_6_gram1_right

private def box18679_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram1_right 0 0 3 4 (90594120377189) false).map Grid.toRows)
private def box18679_6_gram3_left : Option (Grid 12) := box18679_6_gram3_leftRows.map Grid.ofRows
private theorem box18679_6_gram3_left_eq : splitChild? row18679Orientation.signs box18679_6_gram1_right 0 0 3 4 (90594120377189) false = box18679_6_gram3_left := by decide +kernel

private def box18679_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram1_right 0 0 3 4 (90594120377189) true).map Grid.toRows)
private def box18679_6_gram3_right : Option (Grid 12) := box18679_6_gram3_rightRows.map Grid.ofRows
private theorem box18679_6_gram3_right_eq : splitChild? row18679Orientation.signs box18679_6_gram1_right 0 0 3 4 (90594120377189) true = box18679_6_gram3_right := by decide +kernel

private def box18679_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram3_left.bind (run row18679Orientation.signs 23 0xb19882b6b26592846052864285414031502143808240213065325432403143803240b18490848143804391324031))).map Grid.toRows)
private def box18679_6_gram4_run0 : Option (Grid 12) := box18679_6_gram4_run0Rows.map Grid.ofRows
private theorem box18679_6_gram4_run0_eq : (box18679_6_gram3_left.bind (run row18679Orientation.signs 23 0xb19882b6b26592846052864285414031502143808240213065325432403143803240b18490848143804391324031)) = box18679_6_gram4_run0 := by decide +kernel

private theorem box18679_6_gram4_run : box18679_6_gram3_left.bind (run row18679Orientation.signs 23 0xb19882b6b26592846052864285414031502143808240213065325432403143803240b18490848143804391324031) = box18679_6_gram4_run0 :=
  box18679_6_gram4_run0_eq

private def box18679_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram4_run0 0 0 3 9 (-136507749586644) false).map Grid.toRows)
private def box18679_6_gram4_left : Option (Grid 12) := box18679_6_gram4_leftRows.map Grid.ofRows
private theorem box18679_6_gram4_left_eq : splitChild? row18679Orientation.signs box18679_6_gram4_run0 0 0 3 9 (-136507749586644) false = box18679_6_gram4_left := by decide +kernel

private def box18679_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram4_run0 0 0 3 9 (-136507749586644) true).map Grid.toRows)
private def box18679_6_gram4_right : Option (Grid 12) := box18679_6_gram4_rightRows.map Grid.ofRows
private theorem box18679_6_gram4_right_eq : splitChild? row18679Orientation.signs box18679_6_gram4_run0 0 0 3 9 (-136507749586644) true = box18679_6_gram4_right := by decide +kernel

private def box18679_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram4_left.bind (run row18679Orientation.signs 30 0x9083906398b263926092b29192619031913092b890b8b298b19882b692767263b0627691b291b06190319130b1986397608476939183908386426391))).map Grid.toRows)
private def box18679_6_gram5_run0 : Option (Grid 12) := box18679_6_gram5_run0Rows.map Grid.ofRows
private theorem box18679_6_gram5_run0_eq : (box18679_6_gram4_left.bind (run row18679Orientation.signs 30 0x9083906398b263926092b29192619031913092b890b8b298b19882b692767263b0627691b291b06190319130b1986397608476939183908386426391)) = box18679_6_gram5_run0 := by decide +kernel

private theorem box18679_6_gram5_run : box18679_6_gram4_left.bind (run row18679Orientation.signs 30 0x9083906398b263926092b29192619031913092b890b8b298b19882b692767263b0627691b291b06190319130b1986397608476939183908386426391) = box18679_6_gram5_run0 :=
  box18679_6_gram5_run0_eq

def box18679_6_gram5 : Tree 12 := .close 30 0x9083906398b263926092b29192619031913092b890b8b298b19882b692767263b0627691b291b06190319130b1986397608476939183908386426391
private theorem box18679_6_gram5_checked : box18679_6_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box18679_6_gram5_run (by decide +kernel)

private def box18679_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram4_right.bind (run row18679Orientation.signs 9 0x864282b6b265b061b5986084769370939532))).map Grid.toRows)
private def box18679_6_gram6_run0 : Option (Grid 12) := box18679_6_gram6_run0Rows.map Grid.ofRows
private theorem box18679_6_gram6_run0_eq : (box18679_6_gram4_right.bind (run row18679Orientation.signs 9 0x864282b6b265b061b5986084769370939532)) = box18679_6_gram6_run0 := by decide +kernel

private theorem box18679_6_gram6_run : box18679_6_gram4_right.bind (run row18679Orientation.signs 9 0x864282b6b265b061b5986084769370939532) = box18679_6_gram6_run0 :=
  box18679_6_gram6_run0_eq

private def box18679_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram6_run0 0 0 3 4 (68910891583078) false).map Grid.toRows)
private def box18679_6_gram6_left : Option (Grid 12) := box18679_6_gram6_leftRows.map Grid.ofRows
private theorem box18679_6_gram6_left_eq : splitChild? row18679Orientation.signs box18679_6_gram6_run0 0 0 3 4 (68910891583078) false = box18679_6_gram6_left := by decide +kernel

private def box18679_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram6_run0 0 0 3 4 (68910891583078) true).map Grid.toRows)
private def box18679_6_gram6_right : Option (Grid 12) := box18679_6_gram6_rightRows.map Grid.ofRows
private theorem box18679_6_gram6_right_eq : splitChild? row18679Orientation.signs box18679_6_gram6_run0 0 0 3 4 (68910891583078) true = box18679_6_gram6_right := by decide +kernel

private def box18679_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram6_left.bind (run row18679Orientation.signs 24 0xb084b0626052b261502121402130b420b298b198b098b265b08490846084408392638243914381438043653263413240))).map Grid.toRows)
private def box18679_6_gram7_run0 : Option (Grid 12) := box18679_6_gram7_run0Rows.map Grid.ofRows
private theorem box18679_6_gram7_run0_eq : (box18679_6_gram6_left.bind (run row18679Orientation.signs 24 0xb084b0626052b261502121402130b420b298b198b098b265b08490846084408392638243914381438043653263413240)) = box18679_6_gram7_run0 := by decide +kernel

private theorem box18679_6_gram7_run : box18679_6_gram6_left.bind (run row18679Orientation.signs 24 0xb084b0626052b261502121402130b420b298b198b098b265b08490846084408392638243914381438043653263413240) = box18679_6_gram7_run0 :=
  box18679_6_gram7_run0_eq

def box18679_6_gram7 : Tree 12 := .close 24 0xb084b0626052b261502121402130b420b298b198b098b265b08490846084408392638243914381438043653263413240
private theorem box18679_6_gram7_checked : box18679_6_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box18679_6_gram7_run (by decide +kernel)

private def box18679_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram6_right.bind (run row18679Orientation.signs 28 0x90629261213092b8b29882b69276b265608472939263864263426532769182407240324074307230b59882b6b26591439532653240313240))).map Grid.toRows)
private def box18679_6_gram8_run0 : Option (Grid 12) := box18679_6_gram8_run0Rows.map Grid.ofRows
private theorem box18679_6_gram8_run0_eq : (box18679_6_gram6_right.bind (run row18679Orientation.signs 28 0x90629261213092b8b29882b69276b265608472939263864263426532769182407240324074307230b59882b6b26591439532653240313240)) = box18679_6_gram8_run0 := by decide +kernel

private theorem box18679_6_gram8_run : box18679_6_gram6_right.bind (run row18679Orientation.signs 28 0x90629261213092b8b29882b69276b265608472939263864263426532769182407240324074307230b59882b6b26591439532653240313240) = box18679_6_gram8_run0 :=
  box18679_6_gram8_run0_eq

def box18679_6_gram8 : Tree 12 := .close 28 0x90629261213092b8b29882b69276b265608472939263864263426532769182407240324074307230b59882b6b26591439532653240313240
private theorem box18679_6_gram8_checked : box18679_6_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_6_gram8_run (by decide +kernel)

def box18679_6_gram6 : Tree 12 := .split 9 0x864282b6b265b061b5986084769370939532 3 4 (68910891583078) box18679_6_gram7 box18679_6_gram8
private theorem box18679_6_gram6_checked : box18679_6_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box18679_6_gram6_run box18679_6_gram6_left_eq box18679_6_gram6_right_eq box18679_6_gram7_checked box18679_6_gram8_checked

def box18679_6_gram4 : Tree 12 := .split 23 0xb19882b6b26592846052864285414031502143808240213065325432403143803240b18490848143804391324031 3 9 (-136507749586644) box18679_6_gram5 box18679_6_gram6
private theorem box18679_6_gram4_checked : box18679_6_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box18679_6_gram4_run box18679_6_gram4_left_eq box18679_6_gram4_right_eq box18679_6_gram5_checked box18679_6_gram6_checked

private def box18679_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram3_right.bind (run row18679Orientation.signs 22 0x10939162906293429261213092b8b29882b6b265928460842153864265328240324091306394904342314031))).map Grid.toRows)
private def box18679_6_gram9_run0 : Option (Grid 12) := box18679_6_gram9_run0Rows.map Grid.ofRows
private theorem box18679_6_gram9_run0_eq : (box18679_6_gram3_right.bind (run row18679Orientation.signs 22 0x10939162906293429261213092b8b29882b6b265928460842153864265328240324091306394904342314031)) = box18679_6_gram9_run0 := by decide +kernel

private theorem box18679_6_gram9_run : box18679_6_gram3_right.bind (run row18679Orientation.signs 22 0x10939162906293429261213092b8b29882b6b265928460842153864265328240324091306394904342314031) = box18679_6_gram9_run0 :=
  box18679_6_gram9_run0_eq

def box18679_6_gram9 : Tree 12 := .close 22 0x10939162906293429261213092b8b29882b6b265928460842153864265328240324091306394904342314031
private theorem box18679_6_gram9_checked : box18679_6_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box18679_6_gram9_run (by decide +kernel)

def box18679_6_gram3 : Tree 12 := .split 0 0x0 3 4 (90594120377189) box18679_6_gram4 box18679_6_gram9
private theorem box18679_6_gram3_checked : box18679_6_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box18679_6_gram3_run box18679_6_gram3_left_eq box18679_6_gram3_right_eq box18679_6_gram4_checked box18679_6_gram9_checked

def box18679_6_gram1 : Tree 12 := .split 16 0x2130321021532130321082318230213032104398639781939083215395313210 3 9 (-159796477886777) box18679_6_gram2 box18679_6_gram3
private theorem box18679_6_gram1_checked : box18679_6_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_6_gram1_run box18679_6_gram1_left_eq box18679_6_gram1_right_eq box18679_6_gram2_checked box18679_6_gram3_checked

private def box18679_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram0_right.bind (run row18679Orientation.signs 15 0x823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18679_6_gram10_run0 : Option (Grid 12) := box18679_6_gram10_run0Rows.map Grid.ofRows
private theorem box18679_6_gram10_run0_eq : (box18679_6_gram0_right.bind (run row18679Orientation.signs 15 0x823021303210215321303210215321303210215321303210215321303210)) = box18679_6_gram10_run0 := by decide +kernel

private theorem box18679_6_gram10_run : box18679_6_gram0_right.bind (run row18679Orientation.signs 15 0x823021303210215321303210215321303210215321303210215321303210) = box18679_6_gram10_run0 :=
  box18679_6_gram10_run0_eq

private def box18679_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram10_run0 0 0 3 4 (125815610414990) false).map Grid.toRows)
private def box18679_6_gram10_left : Option (Grid 12) := box18679_6_gram10_leftRows.map Grid.ofRows
private theorem box18679_6_gram10_left_eq : splitChild? row18679Orientation.signs box18679_6_gram10_run0 0 0 3 4 (125815610414990) false = box18679_6_gram10_left := by decide +kernel

private def box18679_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram10_run0 0 0 3 4 (125815610414990) true).map Grid.toRows)
private def box18679_6_gram10_right : Option (Grid 12) := box18679_6_gram10_rightRows.map Grid.ofRows
private theorem box18679_6_gram10_right_eq : splitChild? row18679Orientation.signs box18679_6_gram10_run0 0 0 3 4 (125815610414990) true = box18679_6_gram10_right := by decide +kernel

private def box18679_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143))).map Grid.toRows)
private def box18679_6_gram11_run0 : Option (Grid 12) := box18679_6_gram11_run0Rows.map Grid.ofRows
private theorem box18679_6_gram11_run0_eq : (box18679_6_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143)) = box18679_6_gram11_run0 := by decide +kernel

private theorem box18679_6_gram11_run : box18679_6_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143) = box18679_6_gram11_run0 :=
  box18679_6_gram11_run0_eq

private def box18679_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram11_run0 0 0 3 9 (-66641564686245) false).map Grid.toRows)
private def box18679_6_gram11_left : Option (Grid 12) := box18679_6_gram11_leftRows.map Grid.ofRows
private theorem box18679_6_gram11_left_eq : splitChild? row18679Orientation.signs box18679_6_gram11_run0 0 0 3 9 (-66641564686245) false = box18679_6_gram11_left := by decide +kernel

private def box18679_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram11_run0 0 0 3 9 (-66641564686245) true).map Grid.toRows)
private def box18679_6_gram11_right : Option (Grid 12) := box18679_6_gram11_rightRows.map Grid.ofRows
private theorem box18679_6_gram11_right_eq : splitChild? row18679Orientation.signs box18679_6_gram11_run0 0 0 3 9 (-66641564686245) true = box18679_6_gram11_right := by decide +kernel

private theorem box18679_6_gram12_run : box18679_6_gram11_left.bind (run row18679Orientation.signs 0 0x0) = box18679_6_gram11_left :=
  run_from_zero row18679Orientation.signs 0 box18679_6_gram11_left

private def box18679_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram11_left 0 0 3 4 (85536448378964) false).map Grid.toRows)
private def box18679_6_gram12_left : Option (Grid 12) := box18679_6_gram12_leftRows.map Grid.ofRows
private theorem box18679_6_gram12_left_eq : splitChild? row18679Orientation.signs box18679_6_gram11_left 0 0 3 4 (85536448378964) false = box18679_6_gram12_left := by decide +kernel

private def box18679_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram11_left 0 0 3 4 (85536448378964) true).map Grid.toRows)
private def box18679_6_gram12_right : Option (Grid 12) := box18679_6_gram12_rightRows.map Grid.ofRows
private theorem box18679_6_gram12_right_eq : splitChild? row18679Orientation.signs box18679_6_gram11_left 0 0 3 4 (85536448378964) true = box18679_6_gram12_right := by decide +kernel

private def box18679_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram12_left.bind (run row18679Orientation.signs 20 0x6052653285414031502143802130543282403240954140314380b184908481438043634154314031))).map Grid.toRows)
private def box18679_6_gram13_run0 : Option (Grid 12) := box18679_6_gram13_run0Rows.map Grid.ofRows
private theorem box18679_6_gram13_run0_eq : (box18679_6_gram12_left.bind (run row18679Orientation.signs 20 0x6052653285414031502143802130543282403240954140314380b184908481438043634154314031)) = box18679_6_gram13_run0 := by decide +kernel

private theorem box18679_6_gram13_run : box18679_6_gram12_left.bind (run row18679Orientation.signs 20 0x6052653285414031502143802130543282403240954140314380b184908481438043634154314031) = box18679_6_gram13_run0 :=
  box18679_6_gram13_run0_eq

private def box18679_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram13_run0 0 0 3 9 (-89930292986378) false).map Grid.toRows)
private def box18679_6_gram13_left : Option (Grid 12) := box18679_6_gram13_leftRows.map Grid.ofRows
private theorem box18679_6_gram13_left_eq : splitChild? row18679Orientation.signs box18679_6_gram13_run0 0 0 3 9 (-89930292986378) false = box18679_6_gram13_left := by decide +kernel

private def box18679_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram13_run0 0 0 3 9 (-89930292986378) true).map Grid.toRows)
private def box18679_6_gram13_right : Option (Grid 12) := box18679_6_gram13_rightRows.map Grid.ofRows
private theorem box18679_6_gram13_right_eq : splitChild? row18679Orientation.signs box18679_6_gram13_run0 0 0 3 9 (-89930292986378) true = box18679_6_gram13_right := by decide +kernel

private def box18679_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram13_left.bind (run row18679Orientation.signs 17 0x90b8b06260848642b061b19882b660849174864282b6b2657430b598908386429532))).map Grid.toRows)
private def box18679_6_gram14_run0 : Option (Grid 12) := box18679_6_gram14_run0Rows.map Grid.ofRows
private theorem box18679_6_gram14_run0_eq : (box18679_6_gram13_left.bind (run row18679Orientation.signs 17 0x90b8b06260848642b061b19882b660849174864282b6b2657430b598908386429532)) = box18679_6_gram14_run0 := by decide +kernel

private theorem box18679_6_gram14_run : box18679_6_gram13_left.bind (run row18679Orientation.signs 17 0x90b8b06260848642b061b19882b660849174864282b6b2657430b598908386429532) = box18679_6_gram14_run0 :=
  box18679_6_gram14_run0_eq

private def box18679_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram14_run0 0 0 3 4 (67137756270201) false).map Grid.toRows)
private def box18679_6_gram14_left : Option (Grid 12) := box18679_6_gram14_leftRows.map Grid.ofRows
private theorem box18679_6_gram14_left_eq : splitChild? row18679Orientation.signs box18679_6_gram14_run0 0 0 3 4 (67137756270201) false = box18679_6_gram14_left := by decide +kernel

private def box18679_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram14_run0 0 0 3 4 (67137756270201) true).map Grid.toRows)
private def box18679_6_gram14_right : Option (Grid 12) := box18679_6_gram14_rightRows.map Grid.ofRows
private theorem box18679_6_gram14_right_eq : splitChild? row18679Orientation.signs box18679_6_gram14_run0 0 0 3 4 (67137756270201) true = box18679_6_gram14_right := by decide +kernel

private def box18679_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram14_left.bind (run row18679Orientation.signs 5 0x90839843904380434031))).map Grid.toRows)
private def box18679_6_gram15_run0 : Option (Grid 12) := box18679_6_gram15_run0Rows.map Grid.ofRows
private theorem box18679_6_gram15_run0_eq : (box18679_6_gram14_left.bind (run row18679Orientation.signs 5 0x90839843904380434031)) = box18679_6_gram15_run0 := by decide +kernel

private theorem box18679_6_gram15_run : box18679_6_gram14_left.bind (run row18679Orientation.signs 5 0x90839843904380434031) = box18679_6_gram15_run0 :=
  box18679_6_gram15_run0_eq

def box18679_6_gram15 : Tree 12 := .close 5 0x90839843904380434031
private theorem box18679_6_gram15_checked : box18679_6_gram15.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box18679_6_gram15_run (by decide +kernel)

private def box18679_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram14_right.bind (run row18679Orientation.signs 23 0x9261928091302130982082b992b890b8b2989263b062605263426321502182403240213060842143804340313240))).map Grid.toRows)
private def box18679_6_gram16_run0 : Option (Grid 12) := box18679_6_gram16_run0Rows.map Grid.ofRows
private theorem box18679_6_gram16_run0_eq : (box18679_6_gram14_right.bind (run row18679Orientation.signs 23 0x9261928091302130982082b992b890b8b2989263b062605263426321502182403240213060842143804340313240)) = box18679_6_gram16_run0 := by decide +kernel

private theorem box18679_6_gram16_run : box18679_6_gram14_right.bind (run row18679Orientation.signs 23 0x9261928091302130982082b992b890b8b2989263b062605263426321502182403240213060842143804340313240) = box18679_6_gram16_run0 :=
  box18679_6_gram16_run0_eq

def box18679_6_gram16 : Tree 12 := .close 23 0x9261928091302130982082b992b890b8b2989263b062605263426321502182403240213060842143804340313240
private theorem box18679_6_gram16_checked : box18679_6_gram16.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box18679_6_gram16_run (by decide +kernel)

def box18679_6_gram14 : Tree 12 := .split 17 0x90b8b06260848642b061b19882b660849174864282b6b2657430b598908386429532 3 4 (67137756270201) box18679_6_gram15 box18679_6_gram16
private theorem box18679_6_gram14_checked : box18679_6_gram14.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box18679_6_gram14_run box18679_6_gram14_left_eq box18679_6_gram14_right_eq box18679_6_gram15_checked box18679_6_gram16_checked

private def box18679_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram13_right.bind (run row18679Orientation.signs 3 0x329663949243))).map Grid.toRows)
private def box18679_6_gram17_run0 : Option (Grid 12) := box18679_6_gram17_run0Rows.map Grid.ofRows
private theorem box18679_6_gram17_run0_eq : (box18679_6_gram13_right.bind (run row18679Orientation.signs 3 0x329663949243)) = box18679_6_gram17_run0 := by decide +kernel

private theorem box18679_6_gram17_run : box18679_6_gram13_right.bind (run row18679Orientation.signs 3 0x329663949243) = box18679_6_gram17_run0 :=
  box18679_6_gram17_run0_eq

def box18679_6_gram17 : Tree 12 := .close 3 0x329663949243
private theorem box18679_6_gram17_checked : box18679_6_gram17.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box18679_6_gram17_run (by decide +kernel)

def box18679_6_gram13 : Tree 12 := .split 20 0x6052653285414031502143802130543282403240954140314380b184908481438043634154314031 3 9 (-89930292986378) box18679_6_gram14 box18679_6_gram17
private theorem box18679_6_gram13_checked : box18679_6_gram13.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box18679_6_gram13_run box18679_6_gram13_left_eq box18679_6_gram13_right_eq box18679_6_gram14_checked box18679_6_gram17_checked

private def box18679_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram12_right.bind (run row18679Orientation.signs 31 0x40323241403143214280213082b992b8b29882b6b29692636342632132406320608486424231213082b6b296928421538642824032404231213032404031))).map Grid.toRows)
private def box18679_6_gram18_run0 : Option (Grid 12) := box18679_6_gram18_run0Rows.map Grid.ofRows
private theorem box18679_6_gram18_run0_eq : (box18679_6_gram12_right.bind (run row18679Orientation.signs 31 0x40323241403143214280213082b992b8b29882b6b29692636342632132406320608486424231213082b6b296928421538642824032404231213032404031)) = box18679_6_gram18_run0 := by decide +kernel

private theorem box18679_6_gram18_run : box18679_6_gram12_right.bind (run row18679Orientation.signs 31 0x40323241403143214280213082b992b8b29882b6b29692636342632132406320608486424231213082b6b296928421538642824032404231213032404031) = box18679_6_gram18_run0 :=
  box18679_6_gram18_run0_eq

def box18679_6_gram18 : Tree 12 := .close 31 0x40323241403143214280213082b992b8b29882b6b29692636342632132406320608486424231213082b6b296928421538642824032404231213032404031
private theorem box18679_6_gram18_checked : box18679_6_gram18.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box18679_6_gram18_run (by decide +kernel)

def box18679_6_gram12 : Tree 12 := .split 0 0x0 3 4 (85536448378964) box18679_6_gram13 box18679_6_gram18
private theorem box18679_6_gram12_checked : box18679_6_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box18679_6_gram12_run box18679_6_gram12_left_eq box18679_6_gram12_right_eq box18679_6_gram13_checked box18679_6_gram18_checked

private def box18679_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram11_right.bind (run row18679Orientation.signs 18 0xb542b532b43254324321213032b942b8b398b496829492b3b593b293b932b432b3989532))).map Grid.toRows)
private def box18679_6_gram19_run0 : Option (Grid 12) := box18679_6_gram19_run0Rows.map Grid.ofRows
private theorem box18679_6_gram19_run0_eq : (box18679_6_gram11_right.bind (run row18679Orientation.signs 18 0xb542b532b43254324321213032b942b8b398b496829492b3b593b293b932b432b3989532)) = box18679_6_gram19_run0 := by decide +kernel

private theorem box18679_6_gram19_run : box18679_6_gram11_right.bind (run row18679Orientation.signs 18 0xb542b532b43254324321213032b942b8b398b496829492b3b593b293b932b432b3989532) = box18679_6_gram19_run0 :=
  box18679_6_gram19_run0_eq

def box18679_6_gram19 : Tree 12 := .close 18 0xb542b532b43254324321213032b942b8b398b496829492b3b593b293b932b432b3989532
private theorem box18679_6_gram19_checked : box18679_6_gram19.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box18679_6_gram19_run (by decide +kernel)

def box18679_6_gram11 : Tree 12 := .split 4 0x9284824082318143 3 9 (-66641564686245) box18679_6_gram12 box18679_6_gram19
private theorem box18679_6_gram11_checked : box18679_6_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box18679_6_gram11_run box18679_6_gram11_left_eq box18679_6_gram11_right_eq box18679_6_gram12_checked box18679_6_gram19_checked

private def box18679_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram10_right.bind (run row18679Orientation.signs 8 0x92848642824082318194917474314231))).map Grid.toRows)
private def box18679_6_gram20_run0 : Option (Grid 12) := box18679_6_gram20_run0Rows.map Grid.ofRows
private theorem box18679_6_gram20_run0_eq : (box18679_6_gram10_right.bind (run row18679Orientation.signs 8 0x92848642824082318194917474314231)) = box18679_6_gram20_run0 := by decide +kernel

private theorem box18679_6_gram20_run : box18679_6_gram10_right.bind (run row18679Orientation.signs 8 0x92848642824082318194917474314231) = box18679_6_gram20_run0 :=
  box18679_6_gram20_run0_eq

private def box18679_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram20_run0 0 0 3 9 (-66641564686245) false).map Grid.toRows)
private def box18679_6_gram20_left : Option (Grid 12) := box18679_6_gram20_leftRows.map Grid.ofRows
private theorem box18679_6_gram20_left_eq : splitChild? row18679Orientation.signs box18679_6_gram20_run0 0 0 3 9 (-66641564686245) false = box18679_6_gram20_left := by decide +kernel

private def box18679_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_6_gram20_run0 0 0 3 9 (-66641564686245) true).map Grid.toRows)
private def box18679_6_gram20_right : Option (Grid 12) := box18679_6_gram20_rightRows.map Grid.ofRows
private theorem box18679_6_gram20_right_eq : splitChild? row18679Orientation.signs box18679_6_gram20_run0 0 0 3 9 (-66641564686245) true = box18679_6_gram20_right := by decide +kernel

private def box18679_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram20_left.bind (run row18679Orientation.signs 8 0x82b6b296926482433241423143214398))).map Grid.toRows)
private def box18679_6_gram21_run0 : Option (Grid 12) := box18679_6_gram21_run0Rows.map Grid.ofRows
private theorem box18679_6_gram21_run0_eq : (box18679_6_gram20_left.bind (run row18679Orientation.signs 8 0x82b6b296926482433241423143214398)) = box18679_6_gram21_run0 := by decide +kernel

private theorem box18679_6_gram21_run : box18679_6_gram20_left.bind (run row18679Orientation.signs 8 0x82b6b296926482433241423143214398) = box18679_6_gram21_run0 :=
  box18679_6_gram21_run0_eq

def box18679_6_gram21 : Tree 12 := .close 8 0x82b6b296926482433241423143214398
private theorem box18679_6_gram21_checked : box18679_6_gram21.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box18679_6_gram21_run (by decide +kernel)

private def box18679_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_6_gram20_right.bind (run row18679Orientation.signs 8 0x4321213032b992b8b398b29882b6b293))).map Grid.toRows)
private def box18679_6_gram22_run0 : Option (Grid 12) := box18679_6_gram22_run0Rows.map Grid.ofRows
private theorem box18679_6_gram22_run0_eq : (box18679_6_gram20_right.bind (run row18679Orientation.signs 8 0x4321213032b992b8b398b29882b6b293)) = box18679_6_gram22_run0 := by decide +kernel

private theorem box18679_6_gram22_run : box18679_6_gram20_right.bind (run row18679Orientation.signs 8 0x4321213032b992b8b398b29882b6b293) = box18679_6_gram22_run0 :=
  box18679_6_gram22_run0_eq

def box18679_6_gram22 : Tree 12 := .close 8 0x4321213032b992b8b398b29882b6b293
private theorem box18679_6_gram22_checked : box18679_6_gram22.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box18679_6_gram22_run (by decide +kernel)

def box18679_6_gram20 : Tree 12 := .split 8 0x92848642824082318194917474314231 3 9 (-66641564686245) box18679_6_gram21 box18679_6_gram22
private theorem box18679_6_gram20_checked : box18679_6_gram20.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box18679_6_gram20_run box18679_6_gram20_left_eq box18679_6_gram20_right_eq box18679_6_gram21_checked box18679_6_gram22_checked

def box18679_6_gram10 : Tree 12 := .split 15 0x823021303210215321303210215321303210215321303210215321303210 3 4 (125815610414990) box18679_6_gram11 box18679_6_gram20
private theorem box18679_6_gram10_checked : box18679_6_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_6_gram10_run box18679_6_gram10_left_eq box18679_6_gram10_right_eq box18679_6_gram11_checked box18679_6_gram20_checked

def box18679_6_gram0 : Tree 12 := .split 7 0x215321303210b498215363514380 3 9 (-113219021286511) box18679_6_gram1 box18679_6_gram10
private theorem box18679_6_gram0_checked : box18679_6_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_6_start = true :=
  Tree.checkToFrom_split_eq box18679_6_gram0_run box18679_6_gram0_left_eq box18679_6_gram0_right_eq box18679_6_gram1_checked box18679_6_gram10_checked

def box18679_6 : CoherenceTree 12 := .box box18679_6_gram0

theorem box18679_6_checked : box18679_6.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box18679_6_gram0)
    box18679_6_start_eq box18679_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
