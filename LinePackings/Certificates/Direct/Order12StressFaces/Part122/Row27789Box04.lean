module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27789_4_start : Option (Grid 12) := box27789_4_startRows.map Grid.ofRows
private theorem box27789_4_start_eq : (some (angleStart row27789Pattern row27789Cuts (205265626766245, 205635062673177))) = box27789_4_start := by decide +kernel

private def box27789_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_start.bind (run row27789Orientation.signs 5 0x61b8a395a1756184b041))).map Grid.toRows)
private def box27789_4_gram0_run0 : Option (Grid 12) := box27789_4_gram0_run0Rows.map Grid.ofRows
private theorem box27789_4_gram0_run0_eq : (box27789_4_start.bind (run row27789Orientation.signs 5 0x61b8a395a1756184b041)) = box27789_4_gram0_run0 := by decide +kernel

private theorem box27789_4_gram0_run : box27789_4_start.bind (run row27789Orientation.signs 5 0x61b8a395a1756184b041) = box27789_4_gram0_run0 :=
  box27789_4_gram0_run0_eq

private def box27789_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram0_run0 0 0 1 10 (126825762067798) false).map Grid.toRows)
private def box27789_4_gram0_left : Option (Grid 12) := box27789_4_gram0_leftRows.map Grid.ofRows
private theorem box27789_4_gram0_left_eq : splitChild? row27789Orientation.signs box27789_4_gram0_run0 0 0 1 10 (126825762067798) false = box27789_4_gram0_left := by decide +kernel

private def box27789_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram0_run0 0 0 1 10 (126825762067798) true).map Grid.toRows)
private def box27789_4_gram0_right : Option (Grid 12) := box27789_4_gram0_rightRows.map Grid.ofRows
private theorem box27789_4_gram0_right_eq : splitChild? row27789Orientation.signs box27789_4_gram0_run0 0 0 1 10 (126825762067798) true = box27789_4_gram0_right := by decide +kernel

private def box27789_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram0_left.bind (run row27789Orientation.signs 5 0xa072709497a191a591a4))).map Grid.toRows)
private def box27789_4_gram1_run0 : Option (Grid 12) := box27789_4_gram1_run0Rows.map Grid.ofRows
private theorem box27789_4_gram1_run0_eq : (box27789_4_gram0_left.bind (run row27789Orientation.signs 5 0xa072709497a191a591a4)) = box27789_4_gram1_run0 := by decide +kernel

private theorem box27789_4_gram1_run : box27789_4_gram0_left.bind (run row27789Orientation.signs 5 0xa072709497a191a591a4) = box27789_4_gram1_run0 :=
  box27789_4_gram1_run0_eq

private def box27789_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram1_run0 0 0 3 10 (-58029984667680) false).map Grid.toRows)
private def box27789_4_gram1_left : Option (Grid 12) := box27789_4_gram1_leftRows.map Grid.ofRows
private theorem box27789_4_gram1_left_eq : splitChild? row27789Orientation.signs box27789_4_gram1_run0 0 0 3 10 (-58029984667680) false = box27789_4_gram1_left := by decide +kernel

private def box27789_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram1_run0 0 0 3 10 (-58029984667680) true).map Grid.toRows)
private def box27789_4_gram1_right : Option (Grid 12) := box27789_4_gram1_rightRows.map Grid.ofRows
private theorem box27789_4_gram1_right_eq : splitChild? row27789Orientation.signs box27789_4_gram1_run0 0 0 3 10 (-58029984667680) true = box27789_4_gram1_right := by decide +kernel

private def box27789_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram1_left.bind (run row27789Orientation.signs 11 0x6194a953765364a953a973a5739565a3a683a693a093))).map Grid.toRows)
private def box27789_4_gram2_run0 : Option (Grid 12) := box27789_4_gram2_run0Rows.map Grid.ofRows
private theorem box27789_4_gram2_run0_eq : (box27789_4_gram1_left.bind (run row27789Orientation.signs 11 0x6194a953765364a953a973a5739565a3a683a693a093)) = box27789_4_gram2_run0 := by decide +kernel

private theorem box27789_4_gram2_run : box27789_4_gram1_left.bind (run row27789Orientation.signs 11 0x6194a953765364a953a973a5739565a3a683a693a093) = box27789_4_gram2_run0 :=
  box27789_4_gram2_run0_eq

private def box27789_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram2_run0 0 0 1 10 (87421111765109) false).map Grid.toRows)
private def box27789_4_gram2_left : Option (Grid 12) := box27789_4_gram2_leftRows.map Grid.ofRows
private theorem box27789_4_gram2_left_eq : splitChild? row27789Orientation.signs box27789_4_gram2_run0 0 0 1 10 (87421111765109) false = box27789_4_gram2_left := by decide +kernel

private def box27789_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram2_run0 0 0 1 10 (87421111765109) true).map Grid.toRows)
private def box27789_4_gram2_right : Option (Grid 12) := box27789_4_gram2_rightRows.map Grid.ofRows
private theorem box27789_4_gram2_right_eq : splitChild? row27789Orientation.signs box27789_4_gram2_run0 0 0 1 10 (87421111765109) true = box27789_4_gram2_right := by decide +kernel

private def box27789_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram2_left.bind (run row27789Orientation.signs 10 0x70627681603161a9618791a471a4709497a187a1))).map Grid.toRows)
private def box27789_4_gram3_run0 : Option (Grid 12) := box27789_4_gram3_run0Rows.map Grid.ofRows
private theorem box27789_4_gram3_run0_eq : (box27789_4_gram2_left.bind (run row27789Orientation.signs 10 0x70627681603161a9618791a471a4709497a187a1)) = box27789_4_gram3_run0 := by decide +kernel

private theorem box27789_4_gram3_run : box27789_4_gram2_left.bind (run row27789Orientation.signs 10 0x70627681603161a9618791a471a4709497a187a1) = box27789_4_gram3_run0 :=
  box27789_4_gram3_run0_eq

def box27789_4_gram3 : Tree 12 := .close 10 0x70627681603161a9618791a471a4709497a187a1
private theorem box27789_4_gram3_checked : box27789_4_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27789_4_gram3_run (by decide +kernel)

private def box27789_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram2_right.bind (run row27789Orientation.signs 17 0x706276816031618087a38063607273a1739571a46194709491a361a380a397a1a031))).map Grid.toRows)
private def box27789_4_gram4_run0 : Option (Grid 12) := box27789_4_gram4_run0Rows.map Grid.ofRows
private theorem box27789_4_gram4_run0_eq : (box27789_4_gram2_right.bind (run row27789Orientation.signs 17 0x706276816031618087a38063607273a1739571a46194709491a361a380a397a1a031)) = box27789_4_gram4_run0 := by decide +kernel

private theorem box27789_4_gram4_run : box27789_4_gram2_right.bind (run row27789Orientation.signs 17 0x706276816031618087a38063607273a1739571a46194709491a361a380a397a1a031) = box27789_4_gram4_run0 :=
  box27789_4_gram4_run0_eq

def box27789_4_gram4 : Tree 12 := .close 17 0x706276816031618087a38063607273a1739571a46194709491a361a380a397a1a031
private theorem box27789_4_gram4_checked : box27789_4_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box27789_4_gram4_run (by decide +kernel)

def box27789_4_gram2 : Tree 12 := .split 11 0x6194a953765364a953a973a5739565a3a683a693a093 1 10 (87421111765109) box27789_4_gram3 box27789_4_gram4
private theorem box27789_4_gram2_checked : box27789_4_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27789_4_gram2_run box27789_4_gram2_left_eq box27789_4_gram2_right_eq box27789_4_gram3_checked box27789_4_gram4_checked

private theorem box27789_4_gram5_run : box27789_4_gram1_right.bind (run row27789Orientation.signs 0 0x0) = box27789_4_gram1_right :=
  run_from_zero row27789Orientation.signs 0 box27789_4_gram1_right

private def box27789_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram1_right 0 0 1 10 (87421111765109) false).map Grid.toRows)
private def box27789_4_gram5_left : Option (Grid 12) := box27789_4_gram5_leftRows.map Grid.ofRows
private theorem box27789_4_gram5_left_eq : splitChild? row27789Orientation.signs box27789_4_gram1_right 0 0 1 10 (87421111765109) false = box27789_4_gram5_left := by decide +kernel

private def box27789_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram1_right 0 0 1 10 (87421111765109) true).map Grid.toRows)
private def box27789_4_gram5_right : Option (Grid 12) := box27789_4_gram5_rightRows.map Grid.ofRows
private theorem box27789_4_gram5_right_eq : splitChild? row27789Orientation.signs box27789_4_gram1_right 0 0 1 10 (87421111765109) true = box27789_4_gram5_right := by decide +kernel

private def box27789_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram5_left.bind (run row27789Orientation.signs 9 0x80636072768171a4709480a397a187a1a031))).map Grid.toRows)
private def box27789_4_gram6_run0 : Option (Grid 12) := box27789_4_gram6_run0Rows.map Grid.ofRows
private theorem box27789_4_gram6_run0_eq : (box27789_4_gram5_left.bind (run row27789Orientation.signs 9 0x80636072768171a4709480a397a187a1a031)) = box27789_4_gram6_run0 := by decide +kernel

private theorem box27789_4_gram6_run : box27789_4_gram5_left.bind (run row27789Orientation.signs 9 0x80636072768171a4709480a397a187a1a031) = box27789_4_gram6_run0 :=
  box27789_4_gram6_run0_eq

def box27789_4_gram6 : Tree 12 := .close 9 0x80636072768171a4709480a397a187a1a031
private theorem box27789_4_gram6_checked : box27789_4_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27789_4_gram6_run (by decide +kernel)

private def box27789_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram5_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091))).map Grid.toRows)
private def box27789_4_gram7_run0 : Option (Grid 12) := box27789_4_gram7_run0Rows.map Grid.ofRows
private theorem box27789_4_gram7_run0_eq : (box27789_4_gram5_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091)) = box27789_4_gram7_run0 := by decide +kernel

private theorem box27789_4_gram7_run : box27789_4_gram5_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091) = box27789_4_gram7_run0 :=
  box27789_4_gram7_run0_eq

private def box27789_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram7_run0 0 0 3 10 (-37967462297795) false).map Grid.toRows)
private def box27789_4_gram7_left : Option (Grid 12) := box27789_4_gram7_leftRows.map Grid.ofRows
private theorem box27789_4_gram7_left_eq : splitChild? row27789Orientation.signs box27789_4_gram7_run0 0 0 3 10 (-37967462297795) false = box27789_4_gram7_left := by decide +kernel

private def box27789_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram7_run0 0 0 3 10 (-37967462297795) true).map Grid.toRows)
private def box27789_4_gram7_right : Option (Grid 12) := box27789_4_gram7_rightRows.map Grid.ofRows
private theorem box27789_4_gram7_right_eq : splitChild? row27789Orientation.signs box27789_4_gram7_run0 0 0 3 10 (-37967462297795) true = box27789_4_gram7_right := by decide +kernel

private def box27789_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031))).map Grid.toRows)
private def box27789_4_gram8_run0 : Option (Grid 12) := box27789_4_gram8_run0Rows.map Grid.ofRows
private theorem box27789_4_gram8_run0_eq : (box27789_4_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031)) = box27789_4_gram8_run0 := by decide +kernel

private theorem box27789_4_gram8_run : box27789_4_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031) = box27789_4_gram8_run0 :=
  box27789_4_gram8_run0_eq

private def box27789_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram8_run0 0 0 1 10 (107123436916453) false).map Grid.toRows)
private def box27789_4_gram8_left : Option (Grid 12) := box27789_4_gram8_leftRows.map Grid.ofRows
private theorem box27789_4_gram8_left_eq : splitChild? row27789Orientation.signs box27789_4_gram8_run0 0 0 1 10 (107123436916453) false = box27789_4_gram8_left := by decide +kernel

private def box27789_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram8_run0 0 0 1 10 (107123436916453) true).map Grid.toRows)
private def box27789_4_gram8_right : Option (Grid 12) := box27789_4_gram8_rightRows.map Grid.ofRows
private theorem box27789_4_gram8_right_eq : splitChild? row27789Orientation.signs box27789_4_gram8_run0 0 0 1 10 (107123436916453) true = box27789_4_gram8_right := by decide +kernel

private def box27789_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram8_left.bind (run row27789Orientation.signs 7 0x7062768171a4709481a397a187a1))).map Grid.toRows)
private def box27789_4_gram9_run0 : Option (Grid 12) := box27789_4_gram9_run0Rows.map Grid.ofRows
private theorem box27789_4_gram9_run0_eq : (box27789_4_gram8_left.bind (run row27789Orientation.signs 7 0x7062768171a4709481a397a187a1)) = box27789_4_gram9_run0 := by decide +kernel

private theorem box27789_4_gram9_run : box27789_4_gram8_left.bind (run row27789Orientation.signs 7 0x7062768171a4709481a397a187a1) = box27789_4_gram9_run0 :=
  box27789_4_gram9_run0_eq

def box27789_4_gram9 : Tree 12 := .close 7 0x7062768171a4709481a397a187a1
private theorem box27789_4_gram9_checked : box27789_4_gram9.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27789_4_gram9_run (by decide +kernel)

private def box27789_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram8_right.bind (run row27789Orientation.signs 8 0x70627031765373a17341534171a443a1))).map Grid.toRows)
private def box27789_4_gram10_run0 : Option (Grid 12) := box27789_4_gram10_run0Rows.map Grid.ofRows
private theorem box27789_4_gram10_run0_eq : (box27789_4_gram8_right.bind (run row27789Orientation.signs 8 0x70627031765373a17341534171a443a1)) = box27789_4_gram10_run0 := by decide +kernel

private theorem box27789_4_gram10_run : box27789_4_gram8_right.bind (run row27789Orientation.signs 8 0x70627031765373a17341534171a443a1) = box27789_4_gram10_run0 :=
  box27789_4_gram10_run0_eq

def box27789_4_gram10 : Tree 12 := .close 8 0x70627031765373a17341534171a443a1
private theorem box27789_4_gram10_checked : box27789_4_gram10.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27789_4_gram10_run (by decide +kernel)

def box27789_4_gram8 : Tree 12 := .split 3 0x608380a3a031 1 10 (107123436916453) box27789_4_gram9 box27789_4_gram10
private theorem box27789_4_gram8_checked : box27789_4_gram8.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box27789_4_gram8_run box27789_4_gram8_left_eq box27789_4_gram8_right_eq box27789_4_gram9_checked box27789_4_gram10_checked

private def box27789_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram7_right.bind (run row27789Orientation.signs 12 0x70627031765373a17394608397a143a1439191a380a3a031))).map Grid.toRows)
private def box27789_4_gram11_run0 : Option (Grid 12) := box27789_4_gram11_run0Rows.map Grid.ofRows
private theorem box27789_4_gram11_run0_eq : (box27789_4_gram7_right.bind (run row27789Orientation.signs 12 0x70627031765373a17394608397a143a1439191a380a3a031)) = box27789_4_gram11_run0 := by decide +kernel

private theorem box27789_4_gram11_run : box27789_4_gram7_right.bind (run row27789Orientation.signs 12 0x70627031765373a17394608397a143a1439191a380a3a031) = box27789_4_gram11_run0 :=
  box27789_4_gram11_run0_eq

def box27789_4_gram11 : Tree 12 := .close 12 0x70627031765373a17394608397a143a1439191a380a3a031
private theorem box27789_4_gram11_checked : box27789_4_gram11.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box27789_4_gram11_run (by decide +kernel)

def box27789_4_gram7 : Tree 12 := .split 4 0x439571a454a1a091 3 10 (-37967462297795) box27789_4_gram8 box27789_4_gram11
private theorem box27789_4_gram7_checked : box27789_4_gram7.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box27789_4_gram7_run box27789_4_gram7_left_eq box27789_4_gram7_right_eq box27789_4_gram8_checked box27789_4_gram11_checked

def box27789_4_gram5 : Tree 12 := .split 0 0x0 1 10 (87421111765109) box27789_4_gram6 box27789_4_gram7
private theorem box27789_4_gram5_checked : box27789_4_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27789_4_gram5_run box27789_4_gram5_left_eq box27789_4_gram5_right_eq box27789_4_gram6_checked box27789_4_gram7_checked

def box27789_4_gram1 : Tree 12 := .split 5 0xa072709497a191a591a4 3 10 (-58029984667680) box27789_4_gram2 box27789_4_gram5
private theorem box27789_4_gram1_checked : box27789_4_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27789_4_gram1_run box27789_4_gram1_left_eq box27789_4_gram1_right_eq box27789_4_gram2_checked box27789_4_gram5_checked

private def box27789_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram0_right.bind (run row27789Orientation.signs 1 0xba81))).map Grid.toRows)
private def box27789_4_gram12_run0 : Option (Grid 12) := box27789_4_gram12_run0Rows.map Grid.ofRows
private theorem box27789_4_gram12_run0_eq : (box27789_4_gram0_right.bind (run row27789Orientation.signs 1 0xba81)) = box27789_4_gram12_run0 := by decide +kernel

private theorem box27789_4_gram12_run : box27789_4_gram0_right.bind (run row27789Orientation.signs 1 0xba81) = box27789_4_gram12_run0 :=
  box27789_4_gram12_run0_eq

private def box27789_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram12_run0 0 0 3 10 (-58029984667680) false).map Grid.toRows)
private def box27789_4_gram12_left : Option (Grid 12) := box27789_4_gram12_leftRows.map Grid.ofRows
private theorem box27789_4_gram12_left_eq : splitChild? row27789Orientation.signs box27789_4_gram12_run0 0 0 3 10 (-58029984667680) false = box27789_4_gram12_left := by decide +kernel

private def box27789_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram12_run0 0 0 3 10 (-58029984667680) true).map Grid.toRows)
private def box27789_4_gram12_right : Option (Grid 12) := box27789_4_gram12_rightRows.map Grid.ofRows
private theorem box27789_4_gram12_right_eq : splitChild? row27789Orientation.signs box27789_4_gram12_run0 0 0 3 10 (-58029984667680) true = box27789_4_gram12_right := by decide +kernel

private def box27789_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram12_left.bind (run row27789Orientation.signs 32 0x608480636072706286b176817051613071a461945063a15391536072705164a971a4609465b376a3a68350b173a176817351b0315031a6b963b964a9b3a953a9b1a565a391a361a3ba93a683a953a15353a9b3a8a39571a4b08495a380a3a693a193a093a953a031))).map Grid.toRows)
private def box27789_4_gram13_run0 : Option (Grid 12) := box27789_4_gram13_run0Rows.map Grid.ofRows
private theorem box27789_4_gram13_run0_eq : (box27789_4_gram12_left.bind (run row27789Orientation.signs 32 0x608480636072706286b176817051613071a461945063a15391536072705164a971a4609465b376a3a68350b173a176817351b0315031a6b963b964a9b3a953a9b1a565a391a361a3ba93a683a953a15353a9b3a8a39571a4b08495a380a3a693a193a093a953a031)) = box27789_4_gram13_run0 := by decide +kernel

private def box27789_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram13_run0.bind (run row27789Orientation.signs 20 0x608480636072706286b176817051613071a461945063a15391536072705164a971a4609465b376a3))).map Grid.toRows)
private def box27789_4_gram13_run32 : Option (Grid 12) := box27789_4_gram13_run32Rows.map Grid.ofRows
private theorem box27789_4_gram13_run32_eq : (box27789_4_gram13_run0.bind (run row27789Orientation.signs 20 0x608480636072706286b176817051613071a461945063a15391536072705164a971a4609465b376a3)) = box27789_4_gram13_run32 := by decide +kernel

private theorem box27789_4_gram13_run : box27789_4_gram12_left.bind (run row27789Orientation.signs 52 0x608480636072706286b176817051613071a461945063a15391536072705164a971a4609465b376a3a68350b173a176817351b0315031a6b963b964a9b3a953a9b1a565a391a361a3ba93a683a953a15353a9b3a8a39571a4b08495a380a3a693a193a093a953a031) = box27789_4_gram13_run32 :=
  run_from_eq row27789Orientation.signs 32 20 0x608480636072706286b176817051613071a461945063a15391536072705164a971a4609465b376a3a68350b173a176817351b0315031a6b963b964a9b3a953a9b1a565a391a361a3ba93a683a953a15353a9b3a8a39571a4b08495a380a3a693a193a093a953a031 box27789_4_gram13_run0_eq (box27789_4_gram13_run32_eq)

def box27789_4_gram13 : Tree 12 := .close 52 0x608480636072706286b176817051613071a461945063a15391536072705164a971a4609465b376a3a68350b173a176817351b0315031a6b963b964a9b3a953a9b1a565a391a361a3ba93a683a953a15353a9b3a8a39571a4b08495a380a3a693a193a093a953a031
private theorem box27789_4_gram13_checked : box27789_4_gram13.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box27789_4_gram13_run (by decide +kernel)

private theorem box27789_4_gram14_run : box27789_4_gram12_right.bind (run row27789Orientation.signs 0 0x0) = box27789_4_gram12_right :=
  run_from_zero row27789Orientation.signs 0 box27789_4_gram12_right

private def box27789_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram12_right 0 0 1 10 (166230412370487) false).map Grid.toRows)
private def box27789_4_gram14_left : Option (Grid 12) := box27789_4_gram14_leftRows.map Grid.ofRows
private theorem box27789_4_gram14_left_eq : splitChild? row27789Orientation.signs box27789_4_gram12_right 0 0 1 10 (166230412370487) false = box27789_4_gram14_left := by decide +kernel

private def box27789_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram12_right 0 0 1 10 (166230412370487) true).map Grid.toRows)
private def box27789_4_gram14_right : Option (Grid 12) := box27789_4_gram14_rightRows.map Grid.ofRows
private theorem box27789_4_gram14_right_eq : splitChild? row27789Orientation.signs box27789_4_gram12_right 0 0 1 10 (166230412370487) true = box27789_4_gram14_right := by decide +kernel

private def box27789_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram14_left.bind (run row27789Orientation.signs 7 0x439554715041b1a591a571a454a1))).map Grid.toRows)
private def box27789_4_gram15_run0 : Option (Grid 12) := box27789_4_gram15_run0Rows.map Grid.ofRows
private theorem box27789_4_gram15_run0_eq : (box27789_4_gram14_left.bind (run row27789Orientation.signs 7 0x439554715041b1a591a571a454a1)) = box27789_4_gram15_run0 := by decide +kernel

private theorem box27789_4_gram15_run : box27789_4_gram14_left.bind (run row27789Orientation.signs 7 0x439554715041b1a591a571a454a1) = box27789_4_gram15_run0 :=
  box27789_4_gram15_run0_eq

private def box27789_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram15_run0 0 0 3 10 (-37967462297795) false).map Grid.toRows)
private def box27789_4_gram15_left : Option (Grid 12) := box27789_4_gram15_leftRows.map Grid.ofRows
private theorem box27789_4_gram15_left_eq : splitChild? row27789Orientation.signs box27789_4_gram15_run0 0 0 3 10 (-37967462297795) false = box27789_4_gram15_left := by decide +kernel

private def box27789_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram15_run0 0 0 3 10 (-37967462297795) true).map Grid.toRows)
private def box27789_4_gram15_right : Option (Grid 12) := box27789_4_gram15_rightRows.map Grid.ofRows
private theorem box27789_4_gram15_right_eq : splitChild? row27789Orientation.signs box27789_4_gram15_run0 0 0 3 10 (-37967462297795) true = box27789_4_gram15_right := by decide +kernel

private def box27789_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram15_left.bind (run row27789Orientation.signs 2 0xb3a8a693))).map Grid.toRows)
private def box27789_4_gram16_run0 : Option (Grid 12) := box27789_4_gram16_run0Rows.map Grid.ofRows
private theorem box27789_4_gram16_run0_eq : (box27789_4_gram15_left.bind (run row27789Orientation.signs 2 0xb3a8a693)) = box27789_4_gram16_run0 := by decide +kernel

private theorem box27789_4_gram16_run : box27789_4_gram15_left.bind (run row27789Orientation.signs 2 0xb3a8a693) = box27789_4_gram16_run0 :=
  box27789_4_gram16_run0_eq

private def box27789_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram16_run0 0 0 1 10 (146528087219142) false).map Grid.toRows)
private def box27789_4_gram16_left : Option (Grid 12) := box27789_4_gram16_leftRows.map Grid.ofRows
private theorem box27789_4_gram16_left_eq : splitChild? row27789Orientation.signs box27789_4_gram16_run0 0 0 1 10 (146528087219142) false = box27789_4_gram16_left := by decide +kernel

private def box27789_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram16_run0 0 0 1 10 (146528087219142) true).map Grid.toRows)
private def box27789_4_gram16_right : Option (Grid 12) := box27789_4_gram16_rightRows.map Grid.ofRows
private theorem box27789_4_gram16_right_eq : splitChild? row27789Orientation.signs box27789_4_gram16_run0 0 0 1 10 (146528087219142) true = box27789_4_gram16_right := by decide +kernel

private def box27789_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram16_left.bind (run row27789Orientation.signs 8 0x7395a0519741504191a575a471a454a1))).map Grid.toRows)
private def box27789_4_gram17_run0 : Option (Grid 12) := box27789_4_gram17_run0Rows.map Grid.ofRows
private theorem box27789_4_gram17_run0_eq : (box27789_4_gram16_left.bind (run row27789Orientation.signs 8 0x7395a0519741504191a575a471a454a1)) = box27789_4_gram17_run0 := by decide +kernel

private theorem box27789_4_gram17_run : box27789_4_gram16_left.bind (run row27789Orientation.signs 8 0x7395a0519741504191a575a471a454a1) = box27789_4_gram17_run0 :=
  box27789_4_gram17_run0_eq

private def box27789_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram17_run0 0 0 3 10 (-47998723482738) false).map Grid.toRows)
private def box27789_4_gram17_left : Option (Grid 12) := box27789_4_gram17_leftRows.map Grid.ofRows
private theorem box27789_4_gram17_left_eq : splitChild? row27789Orientation.signs box27789_4_gram17_run0 0 0 3 10 (-47998723482738) false = box27789_4_gram17_left := by decide +kernel

private def box27789_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram17_run0 0 0 3 10 (-47998723482738) true).map Grid.toRows)
private def box27789_4_gram17_right : Option (Grid 12) := box27789_4_gram17_rightRows.map Grid.ofRows
private theorem box27789_4_gram17_right_eq : splitChild? row27789Orientation.signs box27789_4_gram17_run0 0 0 3 10 (-47998723482738) true = box27789_4_gram17_right := by decide +kernel

private def box27789_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram17_left.bind (run row27789Orientation.signs 23 0xa641a690649064806180a630619464b38063a07260727681705161b9b3a887a391a380a350a3504373a143a1a031))).map Grid.toRows)
private def box27789_4_gram18_run0 : Option (Grid 12) := box27789_4_gram18_run0Rows.map Grid.ofRows
private theorem box27789_4_gram18_run0_eq : (box27789_4_gram17_left.bind (run row27789Orientation.signs 23 0xa641a690649064806180a630619464b38063a07260727681705161b9b3a887a391a380a350a3504373a143a1a031)) = box27789_4_gram18_run0 := by decide +kernel

private theorem box27789_4_gram18_run : box27789_4_gram17_left.bind (run row27789Orientation.signs 23 0xa641a690649064806180a630619464b38063a07260727681705161b9b3a887a391a380a350a3504373a143a1a031) = box27789_4_gram18_run0 :=
  box27789_4_gram18_run0_eq

def box27789_4_gram18 : Tree 12 := .close 23 0xa641a690649064806180a630619464b38063a07260727681705161b9b3a887a391a380a350a3504373a143a1a031
private theorem box27789_4_gram18_checked : box27789_4_gram18.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box27789_4_gram18_run (by decide +kernel)

private def box27789_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram17_right.bind (run row27789Orientation.signs 22 0x76a17681a690a680618076208063607270627681705161b950a9a6b391a390a380a360a350a3ba93a683a031))).map Grid.toRows)
private def box27789_4_gram19_run0 : Option (Grid 12) := box27789_4_gram19_run0Rows.map Grid.ofRows
private theorem box27789_4_gram19_run0_eq : (box27789_4_gram17_right.bind (run row27789Orientation.signs 22 0x76a17681a690a680618076208063607270627681705161b950a9a6b391a390a380a360a350a3ba93a683a031)) = box27789_4_gram19_run0 := by decide +kernel

private theorem box27789_4_gram19_run : box27789_4_gram17_right.bind (run row27789Orientation.signs 22 0x76a17681a690a680618076208063607270627681705161b950a9a6b391a390a380a360a350a3ba93a683a031) = box27789_4_gram19_run0 :=
  box27789_4_gram19_run0_eq

def box27789_4_gram19 : Tree 12 := .close 22 0x76a17681a690a680618076208063607270627681705161b950a9a6b391a390a380a360a350a3ba93a683a031
private theorem box27789_4_gram19_checked : box27789_4_gram19.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box27789_4_gram19_run (by decide +kernel)

def box27789_4_gram17 : Tree 12 := .split 8 0x7395a0519741504191a575a471a454a1 3 10 (-47998723482738) box27789_4_gram18 box27789_4_gram19
private theorem box27789_4_gram17_checked : box27789_4_gram17.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box27789_4_gram17_run box27789_4_gram17_left_eq box27789_4_gram17_right_eq box27789_4_gram18_checked box27789_4_gram19_checked

private def box27789_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram16_right.bind (run row27789Orientation.signs 30 0xa640a630643063b9b3a9b3a8a096a6b3a063a07260727681ba51a0517051ba41a6b963b961b9b3a9b3a8b1a575a471a491a3504354a143a1ba81ba51))).map Grid.toRows)
private def box27789_4_gram20_run0 : Option (Grid 12) := box27789_4_gram20_run0Rows.map Grid.ofRows
private theorem box27789_4_gram20_run0_eq : (box27789_4_gram16_right.bind (run row27789Orientation.signs 30 0xa640a630643063b9b3a9b3a8a096a6b3a063a07260727681ba51a0517051ba41a6b963b961b9b3a9b3a8b1a575a471a491a3504354a143a1ba81ba51)) = box27789_4_gram20_run0 := by decide +kernel

private theorem box27789_4_gram20_run : box27789_4_gram16_right.bind (run row27789Orientation.signs 30 0xa640a630643063b9b3a9b3a8a096a6b3a063a07260727681ba51a0517051ba41a6b963b961b9b3a9b3a8b1a575a471a491a3504354a143a1ba81ba51) = box27789_4_gram20_run0 :=
  box27789_4_gram20_run0_eq

def box27789_4_gram20 : Tree 12 := .close 30 0xa640a630643063b9b3a9b3a8a096a6b3a063a07260727681ba51a0517051ba41a6b963b961b9b3a9b3a8b1a575a471a491a3504354a143a1ba81ba51
private theorem box27789_4_gram20_checked : box27789_4_gram20.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27789_4_gram20_run (by decide +kernel)

def box27789_4_gram16 : Tree 12 := .split 2 0xb3a8a693 1 10 (146528087219142) box27789_4_gram17 box27789_4_gram20
private theorem box27789_4_gram16_checked : box27789_4_gram16.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box27789_4_gram16_run box27789_4_gram16_left_eq box27789_4_gram16_right_eq box27789_4_gram17_checked box27789_4_gram20_checked

private def box27789_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram15_right.bind (run row27789Orientation.signs 1 0xa693))).map Grid.toRows)
private def box27789_4_gram21_run0 : Option (Grid 12) := box27789_4_gram21_run0Rows.map Grid.ofRows
private theorem box27789_4_gram21_run0_eq : (box27789_4_gram15_right.bind (run row27789Orientation.signs 1 0xa693)) = box27789_4_gram21_run0 := by decide +kernel

private theorem box27789_4_gram21_run : box27789_4_gram15_right.bind (run row27789Orientation.signs 1 0xa693) = box27789_4_gram21_run0 :=
  box27789_4_gram21_run0_eq

private def box27789_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram21_run0 0 0 1 10 (146528087219142) false).map Grid.toRows)
private def box27789_4_gram21_left : Option (Grid 12) := box27789_4_gram21_leftRows.map Grid.ofRows
private theorem box27789_4_gram21_left_eq : splitChild? row27789Orientation.signs box27789_4_gram21_run0 0 0 1 10 (146528087219142) false = box27789_4_gram21_left := by decide +kernel

private def box27789_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_4_gram21_run0 0 0 1 10 (146528087219142) true).map Grid.toRows)
private def box27789_4_gram21_right : Option (Grid 12) := box27789_4_gram21_rightRows.map Grid.ofRows
private theorem box27789_4_gram21_right_eq : splitChild? row27789Orientation.signs box27789_4_gram21_run0 0 0 1 10 (146528087219142) true = box27789_4_gram21_right := by decide +kernel

private def box27789_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram21_left.bind (run row27789Orientation.signs 14 0x706270316083765373a1734180a375a143a1a03143a571a454a1a051))).map Grid.toRows)
private def box27789_4_gram22_run0 : Option (Grid 12) := box27789_4_gram22_run0Rows.map Grid.ofRows
private theorem box27789_4_gram22_run0_eq : (box27789_4_gram21_left.bind (run row27789Orientation.signs 14 0x706270316083765373a1734180a375a143a1a03143a571a454a1a051)) = box27789_4_gram22_run0 := by decide +kernel

private theorem box27789_4_gram22_run : box27789_4_gram21_left.bind (run row27789Orientation.signs 14 0x706270316083765373a1734180a375a143a1a03143a571a454a1a051) = box27789_4_gram22_run0 :=
  box27789_4_gram22_run0_eq

def box27789_4_gram22 : Tree 12 := .close 14 0x706270316083765373a1734180a375a143a1a03143a571a454a1a051
private theorem box27789_4_gram22_checked : box27789_4_gram22.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box27789_4_gram22_run (by decide +kernel)

private def box27789_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram21_right.bind (run row27789Orientation.signs 32 0x6490648090b6b09660a3b0838063a072607276b1b7a1ba517051ba41b741b031a6b961b9b3a5b1a575a480a350a35471ba51a051ba415041b1a591a571a454a1ba81ba51a031))).map Grid.toRows)
private def box27789_4_gram23_run0 : Option (Grid 12) := box27789_4_gram23_run0Rows.map Grid.ofRows
private theorem box27789_4_gram23_run0_eq : (box27789_4_gram21_right.bind (run row27789Orientation.signs 32 0x6490648090b6b09660a3b0838063a072607276b1b7a1ba517051ba41b741b031a6b961b9b3a5b1a575a480a350a35471ba51a051ba415041b1a591a571a454a1ba81ba51a031)) = box27789_4_gram23_run0 := by decide +kernel

private def box27789_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram23_run0.bind (run row27789Orientation.signs 3 0x6490648090b6))).map Grid.toRows)
private def box27789_4_gram23_run32 : Option (Grid 12) := box27789_4_gram23_run32Rows.map Grid.ofRows
private theorem box27789_4_gram23_run32_eq : (box27789_4_gram23_run0.bind (run row27789Orientation.signs 3 0x6490648090b6)) = box27789_4_gram23_run32 := by decide +kernel

private theorem box27789_4_gram23_run : box27789_4_gram21_right.bind (run row27789Orientation.signs 35 0x6490648090b6b09660a3b0838063a072607276b1b7a1ba517051ba41b741b031a6b961b9b3a5b1a575a480a350a35471ba51a051ba415041b1a591a571a454a1ba81ba51a031) = box27789_4_gram23_run32 :=
  run_from_eq row27789Orientation.signs 32 3 0x6490648090b6b09660a3b0838063a072607276b1b7a1ba517051ba41b741b031a6b961b9b3a5b1a575a480a350a35471ba51a051ba415041b1a591a571a454a1ba81ba51a031 box27789_4_gram23_run0_eq (box27789_4_gram23_run32_eq)

def box27789_4_gram23 : Tree 12 := .close 35 0x6490648090b6b09660a3b0838063a072607276b1b7a1ba517051ba41b741b031a6b961b9b3a5b1a575a480a350a35471ba51a051ba415041b1a591a571a454a1ba81ba51a031
private theorem box27789_4_gram23_checked : box27789_4_gram23.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box27789_4_gram23_run (by decide +kernel)

def box27789_4_gram21 : Tree 12 := .split 1 0xa693 1 10 (146528087219142) box27789_4_gram22 box27789_4_gram23
private theorem box27789_4_gram21_checked : box27789_4_gram21.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box27789_4_gram21_run box27789_4_gram21_left_eq box27789_4_gram21_right_eq box27789_4_gram22_checked box27789_4_gram23_checked

def box27789_4_gram15 : Tree 12 := .split 7 0x439554715041b1a591a571a454a1 3 10 (-37967462297795) box27789_4_gram16 box27789_4_gram21
private theorem box27789_4_gram15_checked : box27789_4_gram15.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box27789_4_gram15_run box27789_4_gram15_left_eq box27789_4_gram15_right_eq box27789_4_gram16_checked box27789_4_gram21_checked

private def box27789_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_4_gram14_right.bind (run row27789Orientation.signs 27 0xa063a072607276b1b7a1ba51705163b961b9b3a5b1a5917575a471a4975450a3a69354a1ba51a051a6b950a9b3a8a1b5b1a5ba81a031))).map Grid.toRows)
private def box27789_4_gram24_run0 : Option (Grid 12) := box27789_4_gram24_run0Rows.map Grid.ofRows
private theorem box27789_4_gram24_run0_eq : (box27789_4_gram14_right.bind (run row27789Orientation.signs 27 0xa063a072607276b1b7a1ba51705163b961b9b3a5b1a5917575a471a4975450a3a69354a1ba51a051a6b950a9b3a8a1b5b1a5ba81a031)) = box27789_4_gram24_run0 := by decide +kernel

private theorem box27789_4_gram24_run : box27789_4_gram14_right.bind (run row27789Orientation.signs 27 0xa063a072607276b1b7a1ba51705163b961b9b3a5b1a5917575a471a4975450a3a69354a1ba51a051a6b950a9b3a8a1b5b1a5ba81a031) = box27789_4_gram24_run0 :=
  box27789_4_gram24_run0_eq

def box27789_4_gram24 : Tree 12 := .close 27 0xa063a072607276b1b7a1ba51705163b961b9b3a5b1a5917575a471a4975450a3a69354a1ba51a051a6b950a9b3a8a1b5b1a5ba81a031
private theorem box27789_4_gram24_checked : box27789_4_gram24.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box27789_4_gram24_run (by decide +kernel)

def box27789_4_gram14 : Tree 12 := .split 0 0x0 1 10 (166230412370487) box27789_4_gram15 box27789_4_gram24
private theorem box27789_4_gram14_checked : box27789_4_gram14.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box27789_4_gram14_run box27789_4_gram14_left_eq box27789_4_gram14_right_eq box27789_4_gram15_checked box27789_4_gram24_checked

def box27789_4_gram12 : Tree 12 := .split 1 0xba81 3 10 (-58029984667680) box27789_4_gram13 box27789_4_gram14
private theorem box27789_4_gram12_checked : box27789_4_gram12.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_4_gram12_run box27789_4_gram12_left_eq box27789_4_gram12_right_eq box27789_4_gram13_checked box27789_4_gram14_checked

def box27789_4_gram0 : Tree 12 := .split 5 0x61b8a395a1756184b041 1 10 (126825762067798) box27789_4_gram1 box27789_4_gram12
private theorem box27789_4_gram0_checked : box27789_4_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_4_start = true :=
  Tree.checkToFrom_split_eq box27789_4_gram0_run box27789_4_gram0_left_eq box27789_4_gram0_right_eq box27789_4_gram1_checked box27789_4_gram12_checked

def box27789_4 : CoherenceTree 12 := .box box27789_4_gram0

theorem box27789_4_checked : box27789_4.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27789_4_gram0)
    box27789_4_start_eq box27789_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
