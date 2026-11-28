module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23107 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23107_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23107Pattern row23107Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box23107_4_start : Option (Grid 12) := box23107_4_startRows.map Grid.ofRows
private theorem box23107_4_start_eq : (some (angleStart row23107Pattern row23107Cuts (205265626766245, 205635062673177))) = box23107_4_start := by decide +kernel

private def box23107_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_4_start.bind (run row23107Orientation.signs 1 0x7385))).map Grid.toRows)
private def box23107_4_gram0_run0 : Option (Grid 12) := box23107_4_gram0_run0Rows.map Grid.ofRows
private theorem box23107_4_gram0_run0_eq : (box23107_4_start.bind (run row23107Orientation.signs 1 0x7385)) = box23107_4_gram0_run0 := by decide +kernel

private theorem box23107_4_gram0_run : box23107_4_start.bind (run row23107Orientation.signs 1 0x7385) = box23107_4_gram0_run0 :=
  box23107_4_gram0_run0_eq

private def box23107_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_4_gram0_run0 0 0 0 7 (133035623199711) false).map Grid.toRows)
private def box23107_4_gram0_left : Option (Grid 12) := box23107_4_gram0_leftRows.map Grid.ofRows
private theorem box23107_4_gram0_left_eq : splitChild? row23107Orientation.signs box23107_4_gram0_run0 0 0 0 7 (133035623199711) false = box23107_4_gram0_left := by decide +kernel

private def box23107_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_4_gram0_run0 0 0 0 7 (133035623199711) true).map Grid.toRows)
private def box23107_4_gram0_right : Option (Grid 12) := box23107_4_gram0_rightRows.map Grid.ofRows
private theorem box23107_4_gram0_right_eq : splitChild? row23107Orientation.signs box23107_4_gram0_run0 0 0 0 7 (133035623199711) true = box23107_4_gram0_right := by decide +kernel

private def box23107_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_4_gram0_left.bind (run row23107Orientation.signs 7 0x3210703221303210216021303210))).map Grid.toRows)
private def box23107_4_gram1_run0 : Option (Grid 12) := box23107_4_gram1_run0Rows.map Grid.ofRows
private theorem box23107_4_gram1_run0_eq : (box23107_4_gram0_left.bind (run row23107Orientation.signs 7 0x3210703221303210216021303210)) = box23107_4_gram1_run0 := by decide +kernel

private theorem box23107_4_gram1_run : box23107_4_gram0_left.bind (run row23107Orientation.signs 7 0x3210703221303210216021303210) = box23107_4_gram1_run0 :=
  box23107_4_gram1_run0_eq

private def box23107_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_4_gram1_run0 0 0 0 7 (96735970311587) false).map Grid.toRows)
private def box23107_4_gram1_left : Option (Grid 12) := box23107_4_gram1_leftRows.map Grid.ofRows
private theorem box23107_4_gram1_left_eq : splitChild? row23107Orientation.signs box23107_4_gram1_run0 0 0 0 7 (96735970311587) false = box23107_4_gram1_left := by decide +kernel

private def box23107_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_4_gram1_run0 0 0 0 7 (96735970311587) true).map Grid.toRows)
private def box23107_4_gram1_right : Option (Grid 12) := box23107_4_gram1_rightRows.map Grid.ofRows
private theorem box23107_4_gram1_right_eq : splitChild? row23107Orientation.signs box23107_4_gram1_run0 0 0 0 7 (96735970311587) true = box23107_4_gram1_right := by decide +kernel

private def box23107_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_4_gram1_left.bind (run row23107Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23107_4_gram2_run0 : Option (Grid 12) := box23107_4_gram2_run0Rows.map Grid.ofRows
private theorem box23107_4_gram2_run0_eq : (box23107_4_gram1_left.bind (run row23107Orientation.signs 4 0x7531537071307320)) = box23107_4_gram2_run0 := by decide +kernel

private theorem box23107_4_gram2_run : box23107_4_gram1_left.bind (run row23107Orientation.signs 4 0x7531537071307320) = box23107_4_gram2_run0 :=
  box23107_4_gram2_run0_eq

def box23107_4_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23107_4_gram2_checked : box23107_4_gram2.checkToFrom row23107Orientation.signs (fun _ => false) box23107_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box23107_4_gram2_run (by decide +kernel)

private def box23107_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_4_gram1_right.bind (run row23107Orientation.signs 32 0x5396715363527351763171302130321053966352216021303210605221602130321050736052753273512160713021303210507360527532735171305073735171302130735171307351713073517120))).map Grid.toRows)
private def box23107_4_gram3_run0 : Option (Grid 12) := box23107_4_gram3_run0Rows.map Grid.ofRows
private theorem box23107_4_gram3_run0_eq : (box23107_4_gram1_right.bind (run row23107Orientation.signs 32 0x5396715363527351763171302130321053966352216021303210605221602130321050736052753273512160713021303210507360527532735171305073735171302130735171307351713073517120)) = box23107_4_gram3_run0 := by decide +kernel

private def box23107_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_4_gram3_run0.bind (run row23107Orientation.signs 8 0x53967153635273517631713021303210))).map Grid.toRows)
private def box23107_4_gram3_run32 : Option (Grid 12) := box23107_4_gram3_run32Rows.map Grid.ofRows
private theorem box23107_4_gram3_run32_eq : (box23107_4_gram3_run0.bind (run row23107Orientation.signs 8 0x53967153635273517631713021303210)) = box23107_4_gram3_run32 := by decide +kernel

private theorem box23107_4_gram3_run : box23107_4_gram1_right.bind (run row23107Orientation.signs 40 0x5396715363527351763171302130321053966352216021303210605221602130321050736052753273512160713021303210507360527532735171305073735171302130735171307351713073517120) = box23107_4_gram3_run32 :=
  run_from_eq row23107Orientation.signs 32 8 0x5396715363527351763171302130321053966352216021303210605221602130321050736052753273512160713021303210507360527532735171305073735171302130735171307351713073517120 box23107_4_gram3_run0_eq (box23107_4_gram3_run32_eq)

private def box23107_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_4_gram3_run32 0 0 1 2 (80760248557114) false).map Grid.toRows)
private def box23107_4_gram3_left : Option (Grid 12) := box23107_4_gram3_leftRows.map Grid.ofRows
private theorem box23107_4_gram3_left_eq : splitChild? row23107Orientation.signs box23107_4_gram3_run32 0 0 1 2 (80760248557114) false = box23107_4_gram3_left := by decide +kernel

private def box23107_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_4_gram3_run32 0 0 1 2 (80760248557114) true).map Grid.toRows)
private def box23107_4_gram3_right : Option (Grid 12) := box23107_4_gram3_rightRows.map Grid.ofRows
private theorem box23107_4_gram3_right_eq : splitChild? row23107Orientation.signs box23107_4_gram3_run32 0 0 1 2 (80760248557114) true = box23107_4_gram3_right := by decide +kernel

private def box23107_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_4_gram3_left.bind (run row23107Orientation.signs 10 0x7621764076207164746140617621602164906120))).map Grid.toRows)
private def box23107_4_gram4_run0 : Option (Grid 12) := box23107_4_gram4_run0Rows.map Grid.ofRows
private theorem box23107_4_gram4_run0_eq : (box23107_4_gram3_left.bind (run row23107Orientation.signs 10 0x7621764076207164746140617621602164906120)) = box23107_4_gram4_run0 := by decide +kernel

private theorem box23107_4_gram4_run : box23107_4_gram3_left.bind (run row23107Orientation.signs 10 0x7621764076207164746140617621602164906120) = box23107_4_gram4_run0 :=
  box23107_4_gram4_run0_eq

def box23107_4_gram4 : Tree 12 := .close 10 0x7621764076207164746140617621602164906120
private theorem box23107_4_gram4_checked : box23107_4_gram4.checkToFrom row23107Orientation.signs (fun _ => false) box23107_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box23107_4_gram4_run (by decide +kernel)

private def box23107_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_4_gram3_right.bind (run row23107Orientation.signs 12 0x503153965073635275327032537173217130213073203210))).map Grid.toRows)
private def box23107_4_gram5_run0 : Option (Grid 12) := box23107_4_gram5_run0Rows.map Grid.ofRows
private theorem box23107_4_gram5_run0_eq : (box23107_4_gram3_right.bind (run row23107Orientation.signs 12 0x503153965073635275327032537173217130213073203210)) = box23107_4_gram5_run0 := by decide +kernel

private theorem box23107_4_gram5_run : box23107_4_gram3_right.bind (run row23107Orientation.signs 12 0x503153965073635275327032537173217130213073203210) = box23107_4_gram5_run0 :=
  box23107_4_gram5_run0_eq

def box23107_4_gram5 : Tree 12 := .close 12 0x503153965073635275327032537173217130213073203210
private theorem box23107_4_gram5_checked : box23107_4_gram5.checkToFrom row23107Orientation.signs (fun _ => false) box23107_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box23107_4_gram5_run (by decide +kernel)

def box23107_4_gram3 : Tree 12 := .split 40 0x5396715363527351763171302130321053966352216021303210605221602130321050736052753273512160713021303210507360527532735171305073735171302130735171307351713073517120 1 2 (80760248557114) box23107_4_gram4 box23107_4_gram5
private theorem box23107_4_gram3_checked : box23107_4_gram3.checkToFrom row23107Orientation.signs (fun _ => false) box23107_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box23107_4_gram3_run box23107_4_gram3_left_eq box23107_4_gram3_right_eq box23107_4_gram4_checked box23107_4_gram5_checked

def box23107_4_gram1 : Tree 12 := .split 7 0x3210703221303210216021303210 0 7 (96735970311587) box23107_4_gram2 box23107_4_gram3
private theorem box23107_4_gram1_checked : box23107_4_gram1.checkToFrom row23107Orientation.signs (fun _ => false) box23107_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box23107_4_gram1_run box23107_4_gram1_left_eq box23107_4_gram1_right_eq box23107_4_gram2_checked box23107_4_gram3_checked

private def box23107_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_4_gram0_right.bind (run row23107Orientation.signs 7 0x2130321021303210216021303210))).map Grid.toRows)
private def box23107_4_gram6_run0 : Option (Grid 12) := box23107_4_gram6_run0Rows.map Grid.ofRows
private theorem box23107_4_gram6_run0_eq : (box23107_4_gram0_right.bind (run row23107Orientation.signs 7 0x2130321021303210216021303210)) = box23107_4_gram6_run0 := by decide +kernel

private theorem box23107_4_gram6_run : box23107_4_gram0_right.bind (run row23107Orientation.signs 7 0x2130321021303210216021303210) = box23107_4_gram6_run0 :=
  box23107_4_gram6_run0_eq

private def box23107_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_4_gram6_run0 0 0 0 7 (169335342936444) false).map Grid.toRows)
private def box23107_4_gram6_left : Option (Grid 12) := box23107_4_gram6_leftRows.map Grid.ofRows
private theorem box23107_4_gram6_left_eq : splitChild? row23107Orientation.signs box23107_4_gram6_run0 0 0 0 7 (169335342936444) false = box23107_4_gram6_left := by decide +kernel

private def box23107_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_4_gram6_run0 0 0 0 7 (169335342936444) true).map Grid.toRows)
private def box23107_4_gram6_right : Option (Grid 12) := box23107_4_gram6_rightRows.map Grid.ofRows
private theorem box23107_4_gram6_right_eq : splitChild? row23107Orientation.signs box23107_4_gram6_run0 0 0 0 7 (169335342936444) true = box23107_4_gram6_right := by decide +kernel

private theorem box23107_4_gram7_run : box23107_4_gram6_left.bind (run row23107Orientation.signs 0 0x0) = box23107_4_gram6_left :=
  run_from_zero row23107Orientation.signs 0 box23107_4_gram6_left

private def box23107_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_4_gram6_left 0 0 1 2 (80579323767008) false).map Grid.toRows)
private def box23107_4_gram7_left : Option (Grid 12) := box23107_4_gram7_leftRows.map Grid.ofRows
private theorem box23107_4_gram7_left_eq : splitChild? row23107Orientation.signs box23107_4_gram6_left 0 0 1 2 (80579323767008) false = box23107_4_gram7_left := by decide +kernel

private def box23107_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_4_gram6_left 0 0 1 2 (80579323767008) true).map Grid.toRows)
private def box23107_4_gram7_right : Option (Grid 12) := box23107_4_gram7_rightRows.map Grid.ofRows
private theorem box23107_4_gram7_right_eq : splitChild? row23107Orientation.signs box23107_4_gram6_left 0 0 1 2 (80579323767008) true = box23107_4_gram7_right := by decide +kernel

private def box23107_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_4_gram7_left.bind (run row23107Orientation.signs 4 0x3251539663523210))).map Grid.toRows)
private def box23107_4_gram8_run0 : Option (Grid 12) := box23107_4_gram8_run0Rows.map Grid.ofRows
private theorem box23107_4_gram8_run0_eq : (box23107_4_gram7_left.bind (run row23107Orientation.signs 4 0x3251539663523210)) = box23107_4_gram8_run0 := by decide +kernel

private theorem box23107_4_gram8_run : box23107_4_gram7_left.bind (run row23107Orientation.signs 4 0x3251539663523210) = box23107_4_gram8_run0 :=
  box23107_4_gram8_run0_eq

def box23107_4_gram8 : Tree 12 := .close 4 0x3251539663523210
private theorem box23107_4_gram8_checked : box23107_4_gram8.checkToFrom row23107Orientation.signs (fun _ => false) box23107_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box23107_4_gram8_run (by decide +kernel)

private def box23107_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_4_gram7_right.bind (run row23107Orientation.signs 7 0x3251213032105396635221303210))).map Grid.toRows)
private def box23107_4_gram9_run0 : Option (Grid 12) := box23107_4_gram9_run0Rows.map Grid.ofRows
private theorem box23107_4_gram9_run0_eq : (box23107_4_gram7_right.bind (run row23107Orientation.signs 7 0x3251213032105396635221303210)) = box23107_4_gram9_run0 := by decide +kernel

private theorem box23107_4_gram9_run : box23107_4_gram7_right.bind (run row23107Orientation.signs 7 0x3251213032105396635221303210) = box23107_4_gram9_run0 :=
  box23107_4_gram9_run0_eq

def box23107_4_gram9 : Tree 12 := .close 7 0x3251213032105396635221303210
private theorem box23107_4_gram9_checked : box23107_4_gram9.checkToFrom row23107Orientation.signs (fun _ => false) box23107_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box23107_4_gram9_run (by decide +kernel)

def box23107_4_gram7 : Tree 12 := .split 0 0x0 1 2 (80579323767008) box23107_4_gram8 box23107_4_gram9
private theorem box23107_4_gram7_checked : box23107_4_gram7.checkToFrom row23107Orientation.signs (fun _ => false) box23107_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box23107_4_gram7_run box23107_4_gram7_left_eq box23107_4_gram7_right_eq box23107_4_gram8_checked box23107_4_gram9_checked

private theorem box23107_4_gram10_run : box23107_4_gram6_right.bind (run row23107Orientation.signs 0 0x0) = box23107_4_gram6_right :=
  run_from_zero row23107Orientation.signs 0 box23107_4_gram6_right

private def box23107_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_4_gram6_right 0 0 1 2 (80579323767008) false).map Grid.toRows)
private def box23107_4_gram10_left : Option (Grid 12) := box23107_4_gram10_leftRows.map Grid.ofRows
private theorem box23107_4_gram10_left_eq : splitChild? row23107Orientation.signs box23107_4_gram6_right 0 0 1 2 (80579323767008) false = box23107_4_gram10_left := by decide +kernel

private def box23107_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_4_gram6_right 0 0 1 2 (80579323767008) true).map Grid.toRows)
private def box23107_4_gram10_right : Option (Grid 12) := box23107_4_gram10_rightRows.map Grid.ofRows
private theorem box23107_4_gram10_right_eq : splitChild? row23107Orientation.signs box23107_4_gram6_right 0 0 1 2 (80579323767008) true = box23107_4_gram10_right := by decide +kernel

private def box23107_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_4_gram10_left.bind (run row23107Orientation.signs 4 0x3251539663523210))).map Grid.toRows)
private def box23107_4_gram11_run0 : Option (Grid 12) := box23107_4_gram11_run0Rows.map Grid.ofRows
private theorem box23107_4_gram11_run0_eq : (box23107_4_gram10_left.bind (run row23107Orientation.signs 4 0x3251539663523210)) = box23107_4_gram11_run0 := by decide +kernel

private theorem box23107_4_gram11_run : box23107_4_gram10_left.bind (run row23107Orientation.signs 4 0x3251539663523210) = box23107_4_gram11_run0 :=
  box23107_4_gram11_run0_eq

def box23107_4_gram11 : Tree 12 := .close 4 0x3251539663523210
private theorem box23107_4_gram11_checked : box23107_4_gram11.checkToFrom row23107Orientation.signs (fun _ => false) box23107_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box23107_4_gram11_run (by decide +kernel)

private def box23107_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_4_gram10_right.bind (run row23107Orientation.signs 7 0x3251213032105396635221303210))).map Grid.toRows)
private def box23107_4_gram12_run0 : Option (Grid 12) := box23107_4_gram12_run0Rows.map Grid.ofRows
private theorem box23107_4_gram12_run0_eq : (box23107_4_gram10_right.bind (run row23107Orientation.signs 7 0x3251213032105396635221303210)) = box23107_4_gram12_run0 := by decide +kernel

private theorem box23107_4_gram12_run : box23107_4_gram10_right.bind (run row23107Orientation.signs 7 0x3251213032105396635221303210) = box23107_4_gram12_run0 :=
  box23107_4_gram12_run0_eq

def box23107_4_gram12 : Tree 12 := .close 7 0x3251213032105396635221303210
private theorem box23107_4_gram12_checked : box23107_4_gram12.checkToFrom row23107Orientation.signs (fun _ => false) box23107_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box23107_4_gram12_run (by decide +kernel)

def box23107_4_gram10 : Tree 12 := .split 0 0x0 1 2 (80579323767008) box23107_4_gram11 box23107_4_gram12
private theorem box23107_4_gram10_checked : box23107_4_gram10.checkToFrom row23107Orientation.signs (fun _ => false) box23107_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box23107_4_gram10_run box23107_4_gram10_left_eq box23107_4_gram10_right_eq box23107_4_gram11_checked box23107_4_gram12_checked

def box23107_4_gram6 : Tree 12 := .split 7 0x2130321021303210216021303210 0 7 (169335342936444) box23107_4_gram7 box23107_4_gram10
private theorem box23107_4_gram6_checked : box23107_4_gram6.checkToFrom row23107Orientation.signs (fun _ => false) box23107_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box23107_4_gram6_run box23107_4_gram6_left_eq box23107_4_gram6_right_eq box23107_4_gram7_checked box23107_4_gram10_checked

def box23107_4_gram0 : Tree 12 := .split 1 0x7385 0 7 (133035623199711) box23107_4_gram1 box23107_4_gram6
private theorem box23107_4_gram0_checked : box23107_4_gram0.checkToFrom row23107Orientation.signs (fun _ => false) box23107_4_start = true :=
  Tree.checkToFrom_split_eq box23107_4_gram0_run box23107_4_gram0_left_eq box23107_4_gram0_right_eq box23107_4_gram1_checked box23107_4_gram6_checked

def box23107_4 : CoherenceTree 12 := .box box23107_4_gram0

theorem box23107_4_checked : box23107_4.withAngles row23107Pattern row23107Orientation.signs row23107Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23107Pattern) (s := row23107Orientation.signs) (cuts := row23107Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box23107_4_gram0)
    box23107_4_start_eq box23107_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
