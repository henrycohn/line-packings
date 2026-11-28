module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12107_5_start : Option (Grid 12) := box12107_5_startRows.map Grid.ofRows
private theorem box12107_5_start_eq : (some (angleStart row12107Pattern row12107Cuts (205635062673177, 206004498580110))) = box12107_5_start := by decide +kernel

private def box12107_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_start.bind (run row12107Orientation.signs 24 0xb098b3a7b2969041a3b7b3a792b6b296403121303210a3b7b3a792b6b296439121303210a3b7b3a792b6619491742130))).map Grid.toRows)
private def box12107_5_gram0_run0 : Option (Grid 12) := box12107_5_gram0_run0Rows.map Grid.ofRows
private theorem box12107_5_gram0_run0_eq : (box12107_5_start.bind (run row12107Orientation.signs 24 0xb098b3a7b2969041a3b7b3a792b6b296403121303210a3b7b3a792b6b296439121303210a3b7b3a792b6619491742130)) = box12107_5_gram0_run0 := by decide +kernel

private theorem box12107_5_gram0_run : box12107_5_start.bind (run row12107Orientation.signs 24 0xb098b3a7b2969041a3b7b3a792b6b296403121303210a3b7b3a792b6b296439121303210a3b7b3a792b6619491742130) = box12107_5_gram0_run0 :=
  box12107_5_gram0_run0_eq

private def box12107_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram0_run0 0 0 4 8 (119469033648264) false).map Grid.toRows)
private def box12107_5_gram0_left : Option (Grid 12) := box12107_5_gram0_leftRows.map Grid.ofRows
private theorem box12107_5_gram0_left_eq : splitChild? row12107Orientation.signs box12107_5_gram0_run0 0 0 4 8 (119469033648264) false = box12107_5_gram0_left := by decide +kernel

private def box12107_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram0_run0 0 0 4 8 (119469033648264) true).map Grid.toRows)
private def box12107_5_gram0_right : Option (Grid 12) := box12107_5_gram0_rightRows.map Grid.ofRows
private theorem box12107_5_gram0_right_eq : splitChild? row12107Orientation.signs box12107_5_gram0_run0 0 0 4 8 (119469033648264) true = box12107_5_gram0_right := by decide +kernel

private def box12107_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram0_left.bind (run row12107Orientation.signs 11 0x4031b480431040317230431084917081403143108194))).map Grid.toRows)
private def box12107_5_gram1_run0 : Option (Grid 12) := box12107_5_gram1_run0Rows.map Grid.ofRows
private theorem box12107_5_gram1_run0_eq : (box12107_5_gram0_left.bind (run row12107Orientation.signs 11 0x4031b480431040317230431084917081403143108194)) = box12107_5_gram1_run0 := by decide +kernel

private theorem box12107_5_gram1_run : box12107_5_gram0_left.bind (run row12107Orientation.signs 11 0x4031b480431040317230431084917081403143108194) = box12107_5_gram1_run0 :=
  box12107_5_gram1_run0_eq

private def box12107_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram1_run0 0 0 4 11 (-136862514034921) false).map Grid.toRows)
private def box12107_5_gram1_left : Option (Grid 12) := box12107_5_gram1_leftRows.map Grid.ofRows
private theorem box12107_5_gram1_left_eq : splitChild? row12107Orientation.signs box12107_5_gram1_run0 0 0 4 11 (-136862514034921) false = box12107_5_gram1_left := by decide +kernel

private def box12107_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram1_run0 0 0 4 11 (-136862514034921) true).map Grid.toRows)
private def box12107_5_gram1_right : Option (Grid 12) := box12107_5_gram1_rightRows.map Grid.ofRows
private theorem box12107_5_gram1_right_eq : splitChild? row12107Orientation.signs box12107_5_gram1_run0 0 0 4 11 (-136862514034921) true = box12107_5_gram1_right := by decide +kernel

private def box12107_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram1_left.bind (run row12107Orientation.signs 9 0x403143104031849143918194917474ba64b9))).map Grid.toRows)
private def box12107_5_gram2_run0 : Option (Grid 12) := box12107_5_gram2_run0Rows.map Grid.ofRows
private theorem box12107_5_gram2_run0_eq : (box12107_5_gram1_left.bind (run row12107Orientation.signs 9 0x403143104031849143918194917474ba64b9)) = box12107_5_gram2_run0 := by decide +kernel

private theorem box12107_5_gram2_run : box12107_5_gram1_left.bind (run row12107Orientation.signs 9 0x403143104031849143918194917474ba64b9) = box12107_5_gram2_run0 :=
  box12107_5_gram2_run0_eq

private def box12107_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram2_run0 0 0 4 8 (78863158398224) false).map Grid.toRows)
private def box12107_5_gram2_left : Option (Grid 12) := box12107_5_gram2_leftRows.map Grid.ofRows
private theorem box12107_5_gram2_left_eq : splitChild? row12107Orientation.signs box12107_5_gram2_run0 0 0 4 8 (78863158398224) false = box12107_5_gram2_left := by decide +kernel

private def box12107_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram2_run0 0 0 4 8 (78863158398224) true).map Grid.toRows)
private def box12107_5_gram2_right : Option (Grid 12) := box12107_5_gram2_rightRows.map Grid.ofRows
private theorem box12107_5_gram2_right_eq : splitChild? row12107Orientation.signs box12107_5_gram2_run0 0 0 4 8 (78863158398224) true = box12107_5_gram2_right := by decide +kernel

private def box12107_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram2_left.bind (run row12107Orientation.signs 13 0x74617641612021b8619886948194b18491846084817440818741))).map Grid.toRows)
private def box12107_5_gram3_run0 : Option (Grid 12) := box12107_5_gram3_run0Rows.map Grid.ofRows
private theorem box12107_5_gram3_run0_eq : (box12107_5_gram2_left.bind (run row12107Orientation.signs 13 0x74617641612021b8619886948194b18491846084817440818741)) = box12107_5_gram3_run0 := by decide +kernel

private theorem box12107_5_gram3_run : box12107_5_gram2_left.bind (run row12107Orientation.signs 13 0x74617641612021b8619886948194b18491846084817440818741) = box12107_5_gram3_run0 :=
  box12107_5_gram3_run0_eq

def box12107_5_gram3 : Tree 12 := .close 13 0x74617641612021b8619886948194b18491846084817440818741
private theorem box12107_5_gram3_checked : box12107_5_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box12107_5_gram3_run (by decide +kernel)

private def box12107_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram2_right.bind (run row12107Orientation.signs 6 0x403143104031431040314310))).map Grid.toRows)
private def box12107_5_gram4_run0 : Option (Grid 12) := box12107_5_gram4_run0Rows.map Grid.ofRows
private theorem box12107_5_gram4_run0_eq : (box12107_5_gram2_right.bind (run row12107Orientation.signs 6 0x403143104031431040314310)) = box12107_5_gram4_run0 := by decide +kernel

private theorem box12107_5_gram4_run : box12107_5_gram2_right.bind (run row12107Orientation.signs 6 0x403143104031431040314310) = box12107_5_gram4_run0 :=
  box12107_5_gram4_run0_eq

private def box12107_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram4_run0 0 0 4 11 (-171433506307516) false).map Grid.toRows)
private def box12107_5_gram4_left : Option (Grid 12) := box12107_5_gram4_leftRows.map Grid.ofRows
private theorem box12107_5_gram4_left_eq : splitChild? row12107Orientation.signs box12107_5_gram4_run0 0 0 4 11 (-171433506307516) false = box12107_5_gram4_left := by decide +kernel

private def box12107_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram4_run0 0 0 4 11 (-171433506307516) true).map Grid.toRows)
private def box12107_5_gram4_right : Option (Grid 12) := box12107_5_gram4_rightRows.map Grid.ofRows
private theorem box12107_5_gram4_right_eq : splitChild? row12107Orientation.signs box12107_5_gram4_run0 0 0 4 11 (-171433506307516) true = box12107_5_gram4_right := by decide +kernel

private def box12107_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram4_left.bind (run row12107Orientation.signs 21 0x612021b992b6b296927121606120b1a461a46084a19772b686947694a1749174a964864074ba64b9a9b4))).map Grid.toRows)
private def box12107_5_gram5_run0 : Option (Grid 12) := box12107_5_gram5_run0Rows.map Grid.ofRows
private theorem box12107_5_gram5_run0_eq : (box12107_5_gram4_left.bind (run row12107Orientation.signs 21 0x612021b992b6b296927121606120b1a461a46084a19772b686947694a1749174a964864074ba64b9a9b4)) = box12107_5_gram5_run0 := by decide +kernel

private theorem box12107_5_gram5_run : box12107_5_gram4_left.bind (run row12107Orientation.signs 21 0x612021b992b6b296927121606120b1a461a46084a19772b686947694a1749174a964864074ba64b9a9b4) = box12107_5_gram5_run0 :=
  box12107_5_gram5_run0_eq

def box12107_5_gram5 : Tree 12 := .close 21 0x612021b992b6b296927121606120b1a461a46084a19772b686947694a1749174a964864074ba64b9a9b4
private theorem box12107_5_gram5_checked : box12107_5_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box12107_5_gram5_run (by decide +kernel)

private def box12107_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram4_right.bind (run row12107Orientation.signs 9 0x312021b992b6b1749174b23074bab184b084))).map Grid.toRows)
private def box12107_5_gram6_run0 : Option (Grid 12) := box12107_5_gram6_run0Rows.map Grid.ofRows
private theorem box12107_5_gram6_run0_eq : (box12107_5_gram4_right.bind (run row12107Orientation.signs 9 0x312021b992b6b1749174b23074bab184b084)) = box12107_5_gram6_run0 := by decide +kernel

private theorem box12107_5_gram6_run : box12107_5_gram4_right.bind (run row12107Orientation.signs 9 0x312021b992b6b1749174b23074bab184b084) = box12107_5_gram6_run0 :=
  box12107_5_gram6_run0_eq

def box12107_5_gram6 : Tree 12 := .close 9 0x312021b992b6b1749174b23074bab184b084
private theorem box12107_5_gram6_checked : box12107_5_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box12107_5_gram6_run (by decide +kernel)

def box12107_5_gram4 : Tree 12 := .split 6 0x403143104031431040314310 4 11 (-171433506307516) box12107_5_gram5 box12107_5_gram6
private theorem box12107_5_gram4_checked : box12107_5_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12107_5_gram4_run box12107_5_gram4_left_eq box12107_5_gram4_right_eq box12107_5_gram5_checked box12107_5_gram6_checked

def box12107_5_gram2 : Tree 12 := .split 9 0x403143104031849143918194917474ba64b9 4 8 (78863158398224) box12107_5_gram3 box12107_5_gram4
private theorem box12107_5_gram2_checked : box12107_5_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12107_5_gram2_run box12107_5_gram2_left_eq box12107_5_gram2_right_eq box12107_5_gram3_checked box12107_5_gram4_checked

private def box12107_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram1_right.bind (run row12107Orientation.signs 11 0x21b992b6b296b184927172b0b180b230b130b320b084))).map Grid.toRows)
private def box12107_5_gram7_run0 : Option (Grid 12) := box12107_5_gram7_run0Rows.map Grid.ofRows
private theorem box12107_5_gram7_run0_eq : (box12107_5_gram1_right.bind (run row12107Orientation.signs 11 0x21b992b6b296b184927172b0b180b230b130b320b084)) = box12107_5_gram7_run0 := by decide +kernel

private theorem box12107_5_gram7_run : box12107_5_gram1_right.bind (run row12107Orientation.signs 11 0x21b992b6b296b184927172b0b180b230b130b320b084) = box12107_5_gram7_run0 :=
  box12107_5_gram7_run0_eq

def box12107_5_gram7 : Tree 12 := .close 11 0x21b992b6b296b184927172b0b180b230b130b320b084
private theorem box12107_5_gram7_checked : box12107_5_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box12107_5_gram7_run (by decide +kernel)

def box12107_5_gram1 : Tree 12 := .split 11 0x4031b480431040317230431084917081403143108194 4 11 (-136862514034921) box12107_5_gram2 box12107_5_gram7
private theorem box12107_5_gram1_checked : box12107_5_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12107_5_gram1_run box12107_5_gram1_left_eq box12107_5_gram1_right_eq box12107_5_gram2_checked box12107_5_gram7_checked

private def box12107_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram0_right.bind (run row12107Orientation.signs 8 0x4310403143104031431040314310b4a8))).map Grid.toRows)
private def box12107_5_gram8_run0 : Option (Grid 12) := box12107_5_gram8_run0Rows.map Grid.ofRows
private theorem box12107_5_gram8_run0_eq : (box12107_5_gram0_right.bind (run row12107Orientation.signs 8 0x4310403143104031431040314310b4a8)) = box12107_5_gram8_run0 := by decide +kernel

private theorem box12107_5_gram8_run : box12107_5_gram0_right.bind (run row12107Orientation.signs 8 0x4310403143104031431040314310b4a8) = box12107_5_gram8_run0 :=
  box12107_5_gram8_run0_eq

private def box12107_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram8_run0 0 0 4 11 (-139467309877458) false).map Grid.toRows)
private def box12107_5_gram8_left : Option (Grid 12) := box12107_5_gram8_leftRows.map Grid.ofRows
private theorem box12107_5_gram8_left_eq : splitChild? row12107Orientation.signs box12107_5_gram8_run0 0 0 4 11 (-139467309877458) false = box12107_5_gram8_left := by decide +kernel

private def box12107_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram8_run0 0 0 4 11 (-139467309877458) true).map Grid.toRows)
private def box12107_5_gram8_right : Option (Grid 12) := box12107_5_gram8_rightRows.map Grid.ofRows
private theorem box12107_5_gram8_right_eq : splitChild? row12107Orientation.signs box12107_5_gram8_run0 0 0 4 11 (-139467309877458) true = box12107_5_gram8_right := by decide +kernel

private def box12107_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram8_left.bind (run row12107Orientation.signs 5 0x43914296917474ba64b9))).map Grid.toRows)
private def box12107_5_gram9_run0 : Option (Grid 12) := box12107_5_gram9_run0Rows.map Grid.ofRows
private theorem box12107_5_gram9_run0_eq : (box12107_5_gram8_left.bind (run row12107Orientation.signs 5 0x43914296917474ba64b9)) = box12107_5_gram9_run0 := by decide +kernel

private theorem box12107_5_gram9_run : box12107_5_gram8_left.bind (run row12107Orientation.signs 5 0x43914296917474ba64b9) = box12107_5_gram9_run0 :=
  box12107_5_gram9_run0_eq

private def box12107_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram9_run0 0 0 4 8 (162736766114187) false).map Grid.toRows)
private def box12107_5_gram9_left : Option (Grid 12) := box12107_5_gram9_leftRows.map Grid.ofRows
private theorem box12107_5_gram9_left_eq : splitChild? row12107Orientation.signs box12107_5_gram9_run0 0 0 4 8 (162736766114187) false = box12107_5_gram9_left := by decide +kernel

private def box12107_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram9_run0 0 0 4 8 (162736766114187) true).map Grid.toRows)
private def box12107_5_gram9_right : Option (Grid 12) := box12107_5_gram9_rightRows.map Grid.ofRows
private theorem box12107_5_gram9_right_eq : splitChild? row12107Orientation.signs box12107_5_gram9_run0 0 0 4 8 (162736766114187) true = box12107_5_gram9_right := by decide +kernel

private def box12107_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram9_left.bind (run row12107Orientation.signs 5 0x40314310b09890414031))).map Grid.toRows)
private def box12107_5_gram10_run0 : Option (Grid 12) := box12107_5_gram10_run0Rows.map Grid.ofRows
private theorem box12107_5_gram10_run0_eq : (box12107_5_gram9_left.bind (run row12107Orientation.signs 5 0x40314310b09890414031)) = box12107_5_gram10_run0 := by decide +kernel

private theorem box12107_5_gram10_run : box12107_5_gram9_left.bind (run row12107Orientation.signs 5 0x40314310b09890414031) = box12107_5_gram10_run0 :=
  box12107_5_gram10_run0_eq

private def box12107_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram10_run0 0 0 4 11 (-172735904228784) false).map Grid.toRows)
private def box12107_5_gram10_left : Option (Grid 12) := box12107_5_gram10_leftRows.map Grid.ofRows
private theorem box12107_5_gram10_left_eq : splitChild? row12107Orientation.signs box12107_5_gram10_run0 0 0 4 11 (-172735904228784) false = box12107_5_gram10_left := by decide +kernel

private def box12107_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram10_run0 0 0 4 11 (-172735904228784) true).map Grid.toRows)
private def box12107_5_gram10_right : Option (Grid 12) := box12107_5_gram10_rightRows.map Grid.ofRows
private theorem box12107_5_gram10_right_eq : splitChild? row12107Orientation.signs box12107_5_gram10_run0 0 0 4 11 (-172735904228784) true = box12107_5_gram10_right := by decide +kernel

private def box12107_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram10_left.bind (run row12107Orientation.signs 23 0x612021b9b29692712160612060a4a074403143104031b1a461a44391a041a19772b676949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_5_gram11_run0 : Option (Grid 12) := box12107_5_gram11_run0Rows.map Grid.ofRows
private theorem box12107_5_gram11_run0_eq : (box12107_5_gram10_left.bind (run row12107Orientation.signs 23 0x612021b9b29692712160612060a4a074403143104031b1a461a44391a041a19772b676949174a96474ba64b9a9b4)) = box12107_5_gram11_run0 := by decide +kernel

private theorem box12107_5_gram11_run : box12107_5_gram10_left.bind (run row12107Orientation.signs 23 0x612021b9b29692712160612060a4a074403143104031b1a461a44391a041a19772b676949174a96474ba64b9a9b4) = box12107_5_gram11_run0 :=
  box12107_5_gram11_run0_eq

def box12107_5_gram11 : Tree 12 := .close 23 0x612021b9b29692712160612060a4a074403143104031b1a461a44391a041a19772b676949174a96474ba64b9a9b4
private theorem box12107_5_gram11_checked : box12107_5_gram11.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box12107_5_gram11_run (by decide +kernel)

private def box12107_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram10_right.bind (run row12107Orientation.signs 23 0x972172b02160b23072306120b0966174b074607470649041903176b460a49174a04174ba64b9a0b8a197a9b4b084))).map Grid.toRows)
private def box12107_5_gram12_run0 : Option (Grid 12) := box12107_5_gram12_run0Rows.map Grid.ofRows
private theorem box12107_5_gram12_run0_eq : (box12107_5_gram10_right.bind (run row12107Orientation.signs 23 0x972172b02160b23072306120b0966174b074607470649041903176b460a49174a04174ba64b9a0b8a197a9b4b084)) = box12107_5_gram12_run0 := by decide +kernel

private theorem box12107_5_gram12_run : box12107_5_gram10_right.bind (run row12107Orientation.signs 23 0x972172b02160b23072306120b0966174b074607470649041903176b460a49174a04174ba64b9a0b8a197a9b4b084) = box12107_5_gram12_run0 :=
  box12107_5_gram12_run0_eq

def box12107_5_gram12 : Tree 12 := .close 23 0x972172b02160b23072306120b0966174b074607470649041903176b460a49174a04174ba64b9a0b8a197a9b4b084
private theorem box12107_5_gram12_checked : box12107_5_gram12.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box12107_5_gram12_run (by decide +kernel)

def box12107_5_gram10 : Tree 12 := .split 5 0x40314310b09890414031 4 11 (-172735904228784) box12107_5_gram11 box12107_5_gram12
private theorem box12107_5_gram10_checked : box12107_5_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box12107_5_gram10_run box12107_5_gram10_left_eq box12107_5_gram10_right_eq box12107_5_gram11_checked box12107_5_gram12_checked

private def box12107_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram9_right.bind (run row12107Orientation.signs 14 0x725475a860a487baa085a8645498b098a07495804210879490414031))).map Grid.toRows)
private def box12107_5_gram13_run0 : Option (Grid 12) := box12107_5_gram13_run0Rows.map Grid.ofRows
private theorem box12107_5_gram13_run0_eq : (box12107_5_gram9_right.bind (run row12107Orientation.signs 14 0x725475a860a487baa085a8645498b098a07495804210879490414031)) = box12107_5_gram13_run0 := by decide +kernel

private theorem box12107_5_gram13_run : box12107_5_gram9_right.bind (run row12107Orientation.signs 14 0x725475a860a487baa085a8645498b098a07495804210879490414031) = box12107_5_gram13_run0 :=
  box12107_5_gram13_run0_eq

private def box12107_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram13_run0 0 0 4 11 (-172735904228784) false).map Grid.toRows)
private def box12107_5_gram13_left : Option (Grid 12) := box12107_5_gram13_leftRows.map Grid.ofRows
private theorem box12107_5_gram13_left_eq : splitChild? row12107Orientation.signs box12107_5_gram13_run0 0 0 4 11 (-172735904228784) false = box12107_5_gram13_left := by decide +kernel

private def box12107_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_5_gram13_run0 0 0 4 11 (-172735904228784) true).map Grid.toRows)
private def box12107_5_gram13_right : Option (Grid 12) := box12107_5_gram13_rightRows.map Grid.ofRows
private theorem box12107_5_gram13_right_eq : splitChild? row12107Orientation.signs box12107_5_gram13_run0 0 0 4 11 (-172735904228784) true = box12107_5_gram13_right := by decide +kernel

private def box12107_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram13_left.bind (run row12107Orientation.signs 23 0x21b992b6b296b196b1a461a49271213061203210a197219772b660a47694a1749174a964a04174ba64b9a197a9b4))).map Grid.toRows)
private def box12107_5_gram14_run0 : Option (Grid 12) := box12107_5_gram14_run0Rows.map Grid.ofRows
private theorem box12107_5_gram14_run0_eq : (box12107_5_gram13_left.bind (run row12107Orientation.signs 23 0x21b992b6b296b196b1a461a49271213061203210a197219772b660a47694a1749174a964a04174ba64b9a197a9b4)) = box12107_5_gram14_run0 := by decide +kernel

private theorem box12107_5_gram14_run : box12107_5_gram13_left.bind (run row12107Orientation.signs 23 0x21b992b6b296b196b1a461a49271213061203210a197219772b660a47694a1749174a964a04174ba64b9a197a9b4) = box12107_5_gram14_run0 :=
  box12107_5_gram14_run0_eq

def box12107_5_gram14 : Tree 12 := .close 23 0x21b992b6b296b196b1a461a49271213061203210a197219772b660a47694a1749174a964a04174ba64b9a197a9b4
private theorem box12107_5_gram14_checked : box12107_5_gram14.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box12107_5_gram14_run (by decide +kernel)

private def box12107_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram13_right.bind (run row12107Orientation.signs 19 0x6120219772b661a47694a1749174725460545062654074ba54ba64b950b8a197a9b465b4b054))).map Grid.toRows)
private def box12107_5_gram15_run0 : Option (Grid 12) := box12107_5_gram15_run0Rows.map Grid.ofRows
private theorem box12107_5_gram15_run0_eq : (box12107_5_gram13_right.bind (run row12107Orientation.signs 19 0x6120219772b661a47694a1749174725460545062654074ba54ba64b950b8a197a9b465b4b054)) = box12107_5_gram15_run0 := by decide +kernel

private theorem box12107_5_gram15_run : box12107_5_gram13_right.bind (run row12107Orientation.signs 19 0x6120219772b661a47694a1749174725460545062654074ba54ba64b950b8a197a9b465b4b054) = box12107_5_gram15_run0 :=
  box12107_5_gram15_run0_eq

def box12107_5_gram15 : Tree 12 := .close 19 0x6120219772b661a47694a1749174725460545062654074ba54ba64b950b8a197a9b465b4b054
private theorem box12107_5_gram15_checked : box12107_5_gram15.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box12107_5_gram15_run (by decide +kernel)

def box12107_5_gram13 : Tree 12 := .split 14 0x725475a860a487baa085a8645498b098a07495804210879490414031 4 11 (-172735904228784) box12107_5_gram14 box12107_5_gram15
private theorem box12107_5_gram13_checked : box12107_5_gram13.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box12107_5_gram13_run box12107_5_gram13_left_eq box12107_5_gram13_right_eq box12107_5_gram14_checked box12107_5_gram15_checked

def box12107_5_gram9 : Tree 12 := .split 5 0x43914296917474ba64b9 4 8 (162736766114187) box12107_5_gram10 box12107_5_gram13
private theorem box12107_5_gram9_checked : box12107_5_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box12107_5_gram9_run box12107_5_gram9_left_eq box12107_5_gram9_right_eq box12107_5_gram10_checked box12107_5_gram13_checked

private def box12107_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_5_gram8_right.bind (run row12107Orientation.signs 16 0x61206197219792b672b676b46084b480b230b08440314391917484ba74ba64b9))).map Grid.toRows)
private def box12107_5_gram16_run0 : Option (Grid 12) := box12107_5_gram16_run0Rows.map Grid.ofRows
private theorem box12107_5_gram16_run0_eq : (box12107_5_gram8_right.bind (run row12107Orientation.signs 16 0x61206197219792b672b676b46084b480b230b08440314391917484ba74ba64b9)) = box12107_5_gram16_run0 := by decide +kernel

private theorem box12107_5_gram16_run : box12107_5_gram8_right.bind (run row12107Orientation.signs 16 0x61206197219792b672b676b46084b480b230b08440314391917484ba74ba64b9) = box12107_5_gram16_run0 :=
  box12107_5_gram16_run0_eq

def box12107_5_gram16 : Tree 12 := .close 16 0x61206197219792b672b676b46084b480b230b08440314391917484ba74ba64b9
private theorem box12107_5_gram16_checked : box12107_5_gram16.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box12107_5_gram16_run (by decide +kernel)

def box12107_5_gram8 : Tree 12 := .split 8 0x4310403143104031431040314310b4a8 4 11 (-139467309877458) box12107_5_gram9 box12107_5_gram16
private theorem box12107_5_gram8_checked : box12107_5_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_5_gram8_run box12107_5_gram8_left_eq box12107_5_gram8_right_eq box12107_5_gram9_checked box12107_5_gram16_checked

def box12107_5_gram0 : Tree 12 := .split 24 0xb098b3a7b2969041a3b7b3a792b6b296403121303210a3b7b3a792b6b296439121303210a3b7b3a792b6619491742130 4 8 (119469033648264) box12107_5_gram1 box12107_5_gram8
private theorem box12107_5_gram0_checked : box12107_5_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_5_start = true :=
  Tree.checkToFrom_split_eq box12107_5_gram0_run box12107_5_gram0_left_eq box12107_5_gram0_right_eq box12107_5_gram1_checked box12107_5_gram8_checked

def box12107_5 : CoherenceTree 12 := .box box12107_5_gram0

theorem box12107_5_checked : box12107_5.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12107_5_gram0)
    box12107_5_start_eq box12107_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
