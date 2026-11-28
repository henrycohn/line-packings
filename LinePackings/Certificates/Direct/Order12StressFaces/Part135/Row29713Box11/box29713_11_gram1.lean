module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box11.Bounds

/-! # Gram checks for row 29713 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29713_11_gram1_run : box29713_11_gram0_left.bind (run row29713Orientation.signs 0 0x0) = box29713_11_gram0_left :=
  run_from_zero row29713Orientation.signs 0 box29713_11_gram0_left

private def box29713_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram0_left 0 0 5 10 (-97125488779450) false).map Grid.toRows)
private def box29713_11_gram1_left : Option (Grid 12) := box29713_11_gram1_leftRows.map Grid.ofRows
private theorem box29713_11_gram1_left_eq : splitChild? row29713Orientation.signs box29713_11_gram0_left 0 0 5 10 (-97125488779450) false = box29713_11_gram1_left := by decide +kernel

private def box29713_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram0_left 0 0 5 10 (-97125488779450) true).map Grid.toRows)
private def box29713_11_gram1_right : Option (Grid 12) := box29713_11_gram1_rightRows.map Grid.ofRows
private theorem box29713_11_gram1_right_eq : splitChild? row29713Orientation.signs box29713_11_gram0_left 0 0 5 10 (-97125488779450) true = box29713_11_gram1_right := by decide +kernel

private theorem box29713_11_gram2_run : box29713_11_gram1_left.bind (run row29713Orientation.signs 0 0x0) = box29713_11_gram1_left :=
  run_from_zero row29713Orientation.signs 0 box29713_11_gram1_left

private def box29713_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram1_left 0 0 1 10 (72656125637078) false).map Grid.toRows)
private def box29713_11_gram2_left : Option (Grid 12) := box29713_11_gram2_leftRows.map Grid.ofRows
private theorem box29713_11_gram2_left_eq : splitChild? row29713Orientation.signs box29713_11_gram1_left 0 0 1 10 (72656125637078) false = box29713_11_gram2_left := by decide +kernel

private def box29713_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram1_left 0 0 1 10 (72656125637078) true).map Grid.toRows)
private def box29713_11_gram2_right : Option (Grid 12) := box29713_11_gram2_rightRows.map Grid.ofRows
private theorem box29713_11_gram2_right_eq : splitChild? row29713Orientation.signs box29713_11_gram1_left 0 0 1 10 (72656125637078) true = box29713_11_gram2_right := by decide +kernel

private def box29713_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram2_left.bind (run row29713Orientation.signs 30 0x54919451948664b5b4a0a47096ba95bab0a9b6a5a093708287a1b0a180a140a1a891b091a4519451a541a931a031903171a095a391a3a193a9b190a1))).map Grid.toRows)
private def box29713_11_gram3_run0 : Option (Grid 12) := box29713_11_gram3_run0Rows.map Grid.ofRows
private theorem box29713_11_gram3_run0_eq : (box29713_11_gram2_left.bind (run row29713Orientation.signs 30 0x54919451948664b5b4a0a47096ba95bab0a9b6a5a093708287a1b0a180a140a1a891b091a4519451a541a931a031903171a095a391a3a193a9b190a1)) = box29713_11_gram3_run0 := by decide +kernel

private theorem box29713_11_gram3_run : box29713_11_gram2_left.bind (run row29713Orientation.signs 30 0x54919451948664b5b4a0a47096ba95bab0a9b6a5a093708287a1b0a180a140a1a891b091a4519451a541a931a031903171a095a391a3a193a9b190a1) = box29713_11_gram3_run0 :=
  box29713_11_gram3_run0_eq

def box29713_11_gram3 : Tree 12 := .close 30 0x54919451948664b5b4a0a47096ba95bab0a9b6a5a093708287a1b0a180a140a1a891b091a4519451a541a931a031903171a095a391a3a193a9b190a1
private theorem box29713_11_gram3_checked : box29713_11_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box29713_11_gram3_run (by decide +kernel)

private theorem box29713_11_gram4_run : box29713_11_gram2_right.bind (run row29713Orientation.signs 0 0x0) = box29713_11_gram2_right :=
  run_from_zero row29713Orientation.signs 0 box29713_11_gram2_right

private def box29713_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram2_right 0 0 1 10 (94172143994236) false).map Grid.toRows)
private def box29713_11_gram4_left : Option (Grid 12) := box29713_11_gram4_leftRows.map Grid.ofRows
private theorem box29713_11_gram4_left_eq : splitChild? row29713Orientation.signs box29713_11_gram2_right 0 0 1 10 (94172143994236) false = box29713_11_gram4_left := by decide +kernel

private def box29713_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram2_right 0 0 1 10 (94172143994236) true).map Grid.toRows)
private def box29713_11_gram4_right : Option (Grid 12) := box29713_11_gram4_rightRows.map Grid.ofRows
private theorem box29713_11_gram4_right_eq : splitChild? row29713Orientation.signs box29713_11_gram2_right 0 0 1 10 (94172143994236) true = box29713_11_gram4_right := by decide +kernel

private def box29713_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram4_left.bind (run row29713Orientation.signs 10 0xb075a8b187b15041a9b140a1a451a541a03171a0))).map Grid.toRows)
private def box29713_11_gram5_run0 : Option (Grid 12) := box29713_11_gram5_run0Rows.map Grid.ofRows
private theorem box29713_11_gram5_run0_eq : (box29713_11_gram4_left.bind (run row29713Orientation.signs 10 0xb075a8b187b15041a9b140a1a451a541a03171a0)) = box29713_11_gram5_run0 := by decide +kernel

private theorem box29713_11_gram5_run : box29713_11_gram4_left.bind (run row29713Orientation.signs 10 0xb075a8b187b15041a9b140a1a451a541a03171a0) = box29713_11_gram5_run0 :=
  box29713_11_gram5_run0_eq

private def box29713_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram5_run0 0 0 5 10 (-111741685379220) false).map Grid.toRows)
private def box29713_11_gram5_left : Option (Grid 12) := box29713_11_gram5_leftRows.map Grid.ofRows
private theorem box29713_11_gram5_left_eq : splitChild? row29713Orientation.signs box29713_11_gram5_run0 0 0 5 10 (-111741685379220) false = box29713_11_gram5_left := by decide +kernel

private def box29713_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram5_run0 0 0 5 10 (-111741685379220) true).map Grid.toRows)
private def box29713_11_gram5_right : Option (Grid 12) := box29713_11_gram5_rightRows.map Grid.ofRows
private theorem box29713_11_gram5_right_eq : splitChild? row29713Orientation.signs box29713_11_gram5_run0 0 0 5 10 (-111741685379220) true = box29713_11_gram5_right := by decide +kernel

private def box29713_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram5_left.bind (run row29713Orientation.signs 15 0x806286b1b89160bab186b6a561a5b0a581a480a450a4a87450a140a1a451))).map Grid.toRows)
private def box29713_11_gram6_run0 : Option (Grid 12) := box29713_11_gram6_run0Rows.map Grid.ofRows
private theorem box29713_11_gram6_run0_eq : (box29713_11_gram5_left.bind (run row29713Orientation.signs 15 0x806286b1b89160bab186b6a561a5b0a581a480a450a4a87450a140a1a451)) = box29713_11_gram6_run0 := by decide +kernel

private theorem box29713_11_gram6_run : box29713_11_gram5_left.bind (run row29713Orientation.signs 15 0x806286b1b89160bab186b6a561a5b0a581a480a450a4a87450a140a1a451) = box29713_11_gram6_run0 :=
  box29713_11_gram6_run0_eq

def box29713_11_gram6 : Tree 12 := .close 15 0x806286b1b89160bab186b6a561a5b0a581a480a450a4a87450a140a1a451
private theorem box29713_11_gram6_checked : box29713_11_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box29713_11_gram6_run (by decide +kernel)

private def box29713_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram5_right.bind (run row29713Orientation.signs 2 0x76b5b6a5))).map Grid.toRows)
private def box29713_11_gram7_run0 : Option (Grid 12) := box29713_11_gram7_run0Rows.map Grid.ofRows
private theorem box29713_11_gram7_run0_eq : (box29713_11_gram5_right.bind (run row29713Orientation.signs 2 0x76b5b6a5)) = box29713_11_gram7_run0 := by decide +kernel

private theorem box29713_11_gram7_run : box29713_11_gram5_right.bind (run row29713Orientation.signs 2 0x76b5b6a5) = box29713_11_gram7_run0 :=
  box29713_11_gram7_run0_eq

private def box29713_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram7_run0 0 0 1 10 (83414134815657) false).map Grid.toRows)
private def box29713_11_gram7_left : Option (Grid 12) := box29713_11_gram7_leftRows.map Grid.ofRows
private theorem box29713_11_gram7_left_eq : splitChild? row29713Orientation.signs box29713_11_gram7_run0 0 0 1 10 (83414134815657) false = box29713_11_gram7_left := by decide +kernel

private def box29713_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram7_run0 0 0 1 10 (83414134815657) true).map Grid.toRows)
private def box29713_11_gram7_right : Option (Grid 12) := box29713_11_gram7_rightRows.map Grid.ofRows
private theorem box29713_11_gram7_right_eq : splitChild? row29713Orientation.signs box29713_11_gram7_run0 0 0 1 10 (83414134815657) true = box29713_11_gram7_right := by decide +kernel

private def box29713_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram7_left.bind (run row29713Orientation.signs 30 0x9451954194a0a47095ba948664b591a386727062a9b187a1a891a93176a0b4a096ba60bab1a5b0a5a87491a3a9b1b0a150a140a1a451a931a03171a0))).map Grid.toRows)
private def box29713_11_gram8_run0 : Option (Grid 12) := box29713_11_gram8_run0Rows.map Grid.ofRows
private theorem box29713_11_gram8_run0_eq : (box29713_11_gram7_left.bind (run row29713Orientation.signs 30 0x9451954194a0a47095ba948664b591a386727062a9b187a1a891a93176a0b4a096ba60bab1a5b0a5a87491a3a9b1b0a150a140a1a451a931a03171a0)) = box29713_11_gram8_run0 := by decide +kernel

private theorem box29713_11_gram8_run : box29713_11_gram7_left.bind (run row29713Orientation.signs 30 0x9451954194a0a47095ba948664b591a386727062a9b187a1a891a93176a0b4a096ba60bab1a5b0a5a87491a3a9b1b0a150a140a1a451a931a03171a0) = box29713_11_gram8_run0 :=
  box29713_11_gram8_run0_eq

def box29713_11_gram8 : Tree 12 := .close 30 0x9451954194a0a47095ba948664b591a386727062a9b187a1a891a93176a0b4a096ba60bab1a5b0a5a87491a3a9b1b0a150a140a1a451a931a03171a0
private theorem box29713_11_gram8_checked : box29713_11_gram8.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box29713_11_gram8_run (by decide +kernel)

private def box29713_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram7_right.bind (run row29713Orientation.signs 27 0xa94343a1a941a4704396948664b58672706287a1968176a0b4a071a096ba60ba71a561a5b0a5a87491a3b0a150a140a1a451a931a031))).map Grid.toRows)
private def box29713_11_gram9_run0 : Option (Grid 12) := box29713_11_gram9_run0Rows.map Grid.ofRows
private theorem box29713_11_gram9_run0_eq : (box29713_11_gram7_right.bind (run row29713Orientation.signs 27 0xa94343a1a941a4704396948664b58672706287a1968176a0b4a071a096ba60ba71a561a5b0a5a87491a3b0a150a140a1a451a931a031)) = box29713_11_gram9_run0 := by decide +kernel

private theorem box29713_11_gram9_run : box29713_11_gram7_right.bind (run row29713Orientation.signs 27 0xa94343a1a941a4704396948664b58672706287a1968176a0b4a071a096ba60ba71a561a5b0a5a87491a3b0a150a140a1a451a931a031) = box29713_11_gram9_run0 :=
  box29713_11_gram9_run0_eq

def box29713_11_gram9 : Tree 12 := .close 27 0xa94343a1a941a4704396948664b58672706287a1968176a0b4a071a096ba60ba71a561a5b0a5a87491a3b0a150a140a1a451a931a031
private theorem box29713_11_gram9_checked : box29713_11_gram9.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box29713_11_gram9_run (by decide +kernel)

def box29713_11_gram7 : Tree 12 := .split 2 0x76b5b6a5 1 10 (83414134815657) box29713_11_gram8 box29713_11_gram9
private theorem box29713_11_gram7_checked : box29713_11_gram7.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box29713_11_gram7_run box29713_11_gram7_left_eq box29713_11_gram7_right_eq box29713_11_gram8_checked box29713_11_gram9_checked

def box29713_11_gram5 : Tree 12 := .split 10 0xb075a8b187b15041a9b140a1a451a541a03171a0 5 10 (-111741685379220) box29713_11_gram6 box29713_11_gram7
private theorem box29713_11_gram5_checked : box29713_11_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box29713_11_gram5_run box29713_11_gram5_left_eq box29713_11_gram5_right_eq box29713_11_gram6_checked box29713_11_gram7_checked

private def box29713_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram4_right.bind (run row29713Orientation.signs 28 0xb1868174867286b187a1b891a831839676a5a874817496b19681872176a075a071a096bab6a571a561a560a4a9b150a140a1a451a541a031))).map Grid.toRows)
private def box29713_11_gram10_run0 : Option (Grid 12) := box29713_11_gram10_run0Rows.map Grid.ofRows
private theorem box29713_11_gram10_run0_eq : (box29713_11_gram4_right.bind (run row29713Orientation.signs 28 0xb1868174867286b187a1b891a831839676a5a874817496b19681872176a075a071a096bab6a571a561a560a4a9b150a140a1a451a541a031)) = box29713_11_gram10_run0 := by decide +kernel

private theorem box29713_11_gram10_run : box29713_11_gram4_right.bind (run row29713Orientation.signs 28 0xb1868174867286b187a1b891a831839676a5a874817496b19681872176a075a071a096bab6a571a561a560a4a9b150a140a1a451a541a031) = box29713_11_gram10_run0 :=
  box29713_11_gram10_run0_eq

def box29713_11_gram10 : Tree 12 := .close 28 0xb1868174867286b187a1b891a831839676a5a874817496b19681872176a075a071a096bab6a571a561a560a4a9b150a140a1a451a541a031
private theorem box29713_11_gram10_checked : box29713_11_gram10.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box29713_11_gram10_run (by decide +kernel)

def box29713_11_gram4 : Tree 12 := .split 0 0x0 1 10 (94172143994236) box29713_11_gram5 box29713_11_gram10
private theorem box29713_11_gram4_checked : box29713_11_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box29713_11_gram4_run box29713_11_gram4_left_eq box29713_11_gram4_right_eq box29713_11_gram5_checked box29713_11_gram10_checked

def box29713_11_gram2 : Tree 12 := .split 0 0x0 1 10 (72656125637078) box29713_11_gram3 box29713_11_gram4
private theorem box29713_11_gram2_checked : box29713_11_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box29713_11_gram2_run box29713_11_gram2_left_eq box29713_11_gram2_right_eq box29713_11_gram3_checked box29713_11_gram4_checked

private theorem box29713_11_gram11_run : box29713_11_gram1_right.bind (run row29713Orientation.signs 0 0x0) = box29713_11_gram1_right :=
  run_from_zero row29713Orientation.signs 0 box29713_11_gram1_right

private def box29713_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram1_right 0 0 1 10 (72656125637078) false).map Grid.toRows)
private def box29713_11_gram11_left : Option (Grid 12) := box29713_11_gram11_leftRows.map Grid.ofRows
private theorem box29713_11_gram11_left_eq : splitChild? row29713Orientation.signs box29713_11_gram1_right 0 0 1 10 (72656125637078) false = box29713_11_gram11_left := by decide +kernel

private def box29713_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram1_right 0 0 1 10 (72656125637078) true).map Grid.toRows)
private def box29713_11_gram11_right : Option (Grid 12) := box29713_11_gram11_rightRows.map Grid.ofRows
private theorem box29713_11_gram11_right_eq : splitChild? row29713Orientation.signs box29713_11_gram1_right 0 0 1 10 (72656125637078) true = box29713_11_gram11_right := by decide +kernel

private def box29713_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram11_left.bind (run row29713Orientation.signs 23 0xa198a9b581a4a87495a395a1a541a470a093708287a180a140a1a891a451a931a031903171a091a3a193a9b190a1))).map Grid.toRows)
private def box29713_11_gram12_run0 : Option (Grid 12) := box29713_11_gram12_run0Rows.map Grid.ofRows
private theorem box29713_11_gram12_run0_eq : (box29713_11_gram11_left.bind (run row29713Orientation.signs 23 0xa198a9b581a4a87495a395a1a541a470a093708287a180a140a1a891a451a931a031903171a091a3a193a9b190a1)) = box29713_11_gram12_run0 := by decide +kernel

private theorem box29713_11_gram12_run : box29713_11_gram11_left.bind (run row29713Orientation.signs 23 0xa198a9b581a4a87495a395a1a541a470a093708287a180a140a1a891a451a931a031903171a091a3a193a9b190a1) = box29713_11_gram12_run0 :=
  box29713_11_gram12_run0_eq

def box29713_11_gram12 : Tree 12 := .close 23 0xa198a9b581a4a87495a395a1a541a470a093708287a180a140a1a891a451a931a031903171a091a3a193a9b190a1
private theorem box29713_11_gram12_checked : box29713_11_gram12.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box29713_11_gram12_run (by decide +kernel)

private theorem box29713_11_gram13_run : box29713_11_gram11_right.bind (run row29713Orientation.signs 0 0x0) = box29713_11_gram11_right :=
  run_from_zero row29713Orientation.signs 0 box29713_11_gram11_right

private def box29713_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram11_right 0 0 5 10 (-61310729592274) false).map Grid.toRows)
private def box29713_11_gram13_left : Option (Grid 12) := box29713_11_gram13_leftRows.map Grid.ofRows
private theorem box29713_11_gram13_left_eq : splitChild? row29713Orientation.signs box29713_11_gram11_right 0 0 5 10 (-61310729592274) false = box29713_11_gram13_left := by decide +kernel

private def box29713_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram11_right 0 0 5 10 (-61310729592274) true).map Grid.toRows)
private def box29713_11_gram13_right : Option (Grid 12) := box29713_11_gram13_rightRows.map Grid.ofRows
private theorem box29713_11_gram13_right_eq : splitChild? row29713Orientation.signs box29713_11_gram11_right 0 0 5 10 (-61310729592274) true = box29713_11_gram13_right := by decide +kernel

private theorem box29713_11_gram14_run : box29713_11_gram13_left.bind (run row29713Orientation.signs 0 0x0) = box29713_11_gram13_left :=
  run_from_zero row29713Orientation.signs 0 box29713_11_gram13_left

private def box29713_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram13_left 0 0 1 10 (94172143994236) false).map Grid.toRows)
private def box29713_11_gram14_left : Option (Grid 12) := box29713_11_gram14_leftRows.map Grid.ofRows
private theorem box29713_11_gram14_left_eq : splitChild? row29713Orientation.signs box29713_11_gram13_left 0 0 1 10 (94172143994236) false = box29713_11_gram14_left := by decide +kernel

private def box29713_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram13_left 0 0 1 10 (94172143994236) true).map Grid.toRows)
private def box29713_11_gram14_right : Option (Grid 12) := box29713_11_gram14_rightRows.map Grid.ofRows
private theorem box29713_11_gram14_right_eq : splitChild? row29713Orientation.signs box29713_11_gram13_left 0 0 1 10 (94172143994236) true = box29713_11_gram14_right := by decide +kernel

private def box29713_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram14_left.bind (run row29713Orientation.signs 8 0x40a1a47087b140a171a0a47040a1a031))).map Grid.toRows)
private def box29713_11_gram15_run0 : Option (Grid 12) := box29713_11_gram15_run0Rows.map Grid.ofRows
private theorem box29713_11_gram15_run0_eq : (box29713_11_gram14_left.bind (run row29713Orientation.signs 8 0x40a1a47087b140a171a0a47040a1a031)) = box29713_11_gram15_run0 := by decide +kernel

private theorem box29713_11_gram15_run : box29713_11_gram14_left.bind (run row29713Orientation.signs 8 0x40a1a47087b140a171a0a47040a1a031) = box29713_11_gram15_run0 :=
  box29713_11_gram15_run0_eq

private def box29713_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram15_run0 0 0 5 10 (-80020705002071) false).map Grid.toRows)
private def box29713_11_gram15_left : Option (Grid 12) := box29713_11_gram15_leftRows.map Grid.ofRows
private theorem box29713_11_gram15_left_eq : splitChild? row29713Orientation.signs box29713_11_gram15_run0 0 0 5 10 (-80020705002071) false = box29713_11_gram15_left := by decide +kernel

private def box29713_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram15_run0 0 0 5 10 (-80020705002071) true).map Grid.toRows)
private def box29713_11_gram15_right : Option (Grid 12) := box29713_11_gram15_rightRows.map Grid.ofRows
private theorem box29713_11_gram15_right_eq : splitChild? row29713Orientation.signs box29713_11_gram15_run0 0 0 5 10 (-80020705002071) true = box29713_11_gram15_right := by decide +kernel

private def box29713_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram15_left.bind (run row29713Orientation.signs 32 0x81a480a4a8747082a8b180a140a1b891a47081a480a4a8747082a8b140a1b891a47081a480a4a8747082a8b180a140a1b891a47081a480a4a874708280a140a1a47080a4a874708280a140a1a47080a4a8747082a47080a4a874708280a140a1a47080a4a874708280a1a47080a4a87440a1a4707082a8b180a1b891a87491a3a9b1a8b187b1b891b1a5))).map Grid.toRows)
private def box29713_11_gram16_run0 : Option (Grid 12) := box29713_11_gram16_run0Rows.map Grid.ofRows
private theorem box29713_11_gram16_run0_eq : (box29713_11_gram15_left.bind (run row29713Orientation.signs 32 0x81a480a4a8747082a8b180a140a1b891a47081a480a4a8747082a8b140a1b891a47081a480a4a8747082a8b180a140a1b891a47081a480a4a874708280a140a1a47080a4a874708280a140a1a47080a4a8747082a47080a4a874708280a140a1a47080a4a874708280a1a47080a4a87440a1a4707082a8b180a1b891a87491a3a9b1a8b187b1b891b1a5)) = box29713_11_gram16_run0 := by decide +kernel

private def box29713_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram16_run0.bind (run row29713Orientation.signs 32 0x81a480a4a8747082a8b180a140a1b891a47081a480a4a8747082a8b140a1b891a47081a480a4a8747082a8b180a140a1b891a47081a480a4a874708280a140a1a47080a4a874708280a1))).map Grid.toRows)
private def box29713_11_gram16_run32 : Option (Grid 12) := box29713_11_gram16_run32Rows.map Grid.ofRows
private theorem box29713_11_gram16_run32_eq : (box29713_11_gram16_run0.bind (run row29713Orientation.signs 32 0x81a480a4a8747082a8b180a140a1b891a47081a480a4a8747082a8b140a1b891a47081a480a4a8747082a8b180a140a1b891a47081a480a4a874708280a140a1a47080a4a874708280a1)) = box29713_11_gram16_run32 := by decide +kernel

private def box29713_11_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram16_run32.bind (run row29713Orientation.signs 5 0x81a480a4a8747082a8b1))).map Grid.toRows)
private def box29713_11_gram16_run64 : Option (Grid 12) := box29713_11_gram16_run64Rows.map Grid.ofRows
private theorem box29713_11_gram16_run64_eq : (box29713_11_gram16_run32.bind (run row29713Orientation.signs 5 0x81a480a4a8747082a8b1)) = box29713_11_gram16_run64 := by decide +kernel

private theorem box29713_11_gram16_run : box29713_11_gram15_left.bind (run row29713Orientation.signs 69 0x81a480a4a8747082a8b180a140a1b891a47081a480a4a8747082a8b140a1b891a47081a480a4a8747082a8b180a140a1b891a47081a480a4a874708280a140a1a47080a4a874708280a140a1a47080a4a8747082a47080a4a874708280a140a1a47080a4a874708280a1a47080a4a87440a1a4707082a8b180a1b891a87491a3a9b1a8b187b1b891b1a5) = box29713_11_gram16_run64 :=
  run_from_eq row29713Orientation.signs 32 37 0x81a480a4a8747082a8b180a140a1b891a47081a480a4a8747082a8b140a1b891a47081a480a4a8747082a8b180a140a1b891a47081a480a4a874708280a140a1a47080a4a874708280a140a1a47080a4a8747082a47080a4a874708280a140a1a47080a4a874708280a1a47080a4a87440a1a4707082a8b180a1b891a87491a3a9b1a8b187b1b891b1a5 box29713_11_gram16_run0_eq (run_from_eq row29713Orientation.signs 32 5 0x81a480a4a8747082a8b180a140a1b891a47081a480a4a8747082a8b140a1b891a47081a480a4a8747082a8b180a140a1b891a47081a480a4a874708280a140a1a47080a4a874708280a1 box29713_11_gram16_run32_eq (box29713_11_gram16_run64_eq))

private def box29713_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram16_run64 0 0 1 10 (83414134815657) false).map Grid.toRows)
private def box29713_11_gram16_left : Option (Grid 12) := box29713_11_gram16_leftRows.map Grid.ofRows
private theorem box29713_11_gram16_left_eq : splitChild? row29713Orientation.signs box29713_11_gram16_run64 0 0 1 10 (83414134815657) false = box29713_11_gram16_left := by decide +kernel

private def box29713_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram16_run64 0 0 1 10 (83414134815657) true).map Grid.toRows)
private def box29713_11_gram16_right : Option (Grid 12) := box29713_11_gram16_rightRows.map Grid.ofRows
private theorem box29713_11_gram16_right_eq : splitChild? row29713Orientation.signs box29713_11_gram16_run64 0 0 1 10 (83414134815657) true = box29713_11_gram16_right := by decide +kernel

private def box29713_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram16_left.bind (run row29713Orientation.signs 14 0xa874a8b1b8a1b891a470b1a581a4a87440a1a891a451a541a931a031))).map Grid.toRows)
private def box29713_11_gram17_run0 : Option (Grid 12) := box29713_11_gram17_run0Rows.map Grid.ofRows
private theorem box29713_11_gram17_run0_eq : (box29713_11_gram16_left.bind (run row29713Orientation.signs 14 0xa874a8b1b8a1b891a470b1a581a4a87440a1a891a451a541a931a031)) = box29713_11_gram17_run0 := by decide +kernel

private theorem box29713_11_gram17_run : box29713_11_gram16_left.bind (run row29713Orientation.signs 14 0xa874a8b1b8a1b891a470b1a581a4a87440a1a891a451a541a931a031) = box29713_11_gram17_run0 :=
  box29713_11_gram17_run0_eq

def box29713_11_gram17 : Tree 12 := .close 14 0xa874a8b1b8a1b891a470b1a581a4a87440a1a891a451a541a931a031
private theorem box29713_11_gram17_checked : box29713_11_gram17.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box29713_11_gram17_run (by decide +kernel)

private def box29713_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram16_right.bind (run row29713Orientation.signs 32 0x806286b180a1b891a89160bab8a6b6a5b1a561a5b0a581a480a4a87491a35043a9b1a8b143a1b0a1b891a541a47061a8b1a581a4a8747082a8b180a150a140a1b891a451a031a470))).map Grid.toRows)
private def box29713_11_gram18_run0 : Option (Grid 12) := box29713_11_gram18_run0Rows.map Grid.ofRows
private theorem box29713_11_gram18_run0_eq : (box29713_11_gram16_right.bind (run row29713Orientation.signs 32 0x806286b180a1b891a89160bab8a6b6a5b1a561a5b0a581a480a4a87491a35043a9b1a8b143a1b0a1b891a541a47061a8b1a581a4a8747082a8b180a150a140a1b891a451a031a470)) = box29713_11_gram18_run0 := by decide +kernel

private def box29713_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram18_run0.bind (run row29713Orientation.signs 4 0x806286b180a1b891))).map Grid.toRows)
private def box29713_11_gram18_run32 : Option (Grid 12) := box29713_11_gram18_run32Rows.map Grid.ofRows
private theorem box29713_11_gram18_run32_eq : (box29713_11_gram18_run0.bind (run row29713Orientation.signs 4 0x806286b180a1b891)) = box29713_11_gram18_run32 := by decide +kernel

private theorem box29713_11_gram18_run : box29713_11_gram16_right.bind (run row29713Orientation.signs 36 0x806286b180a1b891a89160bab8a6b6a5b1a561a5b0a581a480a4a87491a35043a9b1a8b143a1b0a1b891a541a47061a8b1a581a4a8747082a8b180a150a140a1b891a451a031a470) = box29713_11_gram18_run32 :=
  run_from_eq row29713Orientation.signs 32 4 0x806286b180a1b891a89160bab8a6b6a5b1a561a5b0a581a480a4a87491a35043a9b1a8b143a1b0a1b891a541a47061a8b1a581a4a8747082a8b180a150a140a1b891a451a031a470 box29713_11_gram18_run0_eq (box29713_11_gram18_run32_eq)

def box29713_11_gram18 : Tree 12 := .close 36 0x806286b180a1b891a89160bab8a6b6a5b1a561a5b0a581a480a4a87491a35043a9b1a8b143a1b0a1b891a541a47061a8b1a581a4a8747082a8b180a150a140a1b891a451a031a470
private theorem box29713_11_gram18_checked : box29713_11_gram18.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box29713_11_gram18_run (by decide +kernel)

def box29713_11_gram16 : Tree 12 := .split 69 0x81a480a4a8747082a8b180a140a1b891a47081a480a4a8747082a8b140a1b891a47081a480a4a8747082a8b180a140a1b891a47081a480a4a874708280a140a1a47080a4a874708280a140a1a47080a4a8747082a47080a4a874708280a140a1a47080a4a874708280a1a47080a4a87440a1a4707082a8b180a1b891a87491a3a9b1a8b187b1b891b1a5 1 10 (83414134815657) box29713_11_gram17 box29713_11_gram18
private theorem box29713_11_gram16_checked : box29713_11_gram16.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box29713_11_gram16_run box29713_11_gram16_left_eq box29713_11_gram16_right_eq box29713_11_gram17_checked box29713_11_gram18_checked

private def box29713_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram15_right.bind (run row29713Orientation.signs 19 0xa430431040a7a0747082807287b143a180a1b891a470b1a581a471a470a4a874a86440a1a451))).map Grid.toRows)
private def box29713_11_gram19_run0 : Option (Grid 12) := box29713_11_gram19_run0Rows.map Grid.ofRows
private theorem box29713_11_gram19_run0_eq : (box29713_11_gram15_right.bind (run row29713Orientation.signs 19 0xa430431040a7a0747082807287b143a180a1b891a470b1a581a471a470a4a874a86440a1a451)) = box29713_11_gram19_run0 := by decide +kernel

private theorem box29713_11_gram19_run : box29713_11_gram15_right.bind (run row29713Orientation.signs 19 0xa430431040a7a0747082807287b143a180a1b891a470b1a581a471a470a4a874a86440a1a451) = box29713_11_gram19_run0 :=
  box29713_11_gram19_run0_eq

def box29713_11_gram19 : Tree 12 := .close 19 0xa430431040a7a0747082807287b143a180a1b891a470b1a581a471a470a4a874a86440a1a451
private theorem box29713_11_gram19_checked : box29713_11_gram19.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box29713_11_gram19_run (by decide +kernel)

def box29713_11_gram15 : Tree 12 := .split 8 0x40a1a47087b140a171a0a47040a1a031 5 10 (-80020705002071) box29713_11_gram16 box29713_11_gram19
private theorem box29713_11_gram15_checked : box29713_11_gram15.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box29713_11_gram15_run box29713_11_gram15_left_eq box29713_11_gram15_right_eq box29713_11_gram16_checked box29713_11_gram19_checked

private def box29713_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram14_right.bind (run row29713Orientation.signs 4 0x504140a1a470a031))).map Grid.toRows)
private def box29713_11_gram20_run0 : Option (Grid 12) := box29713_11_gram20_run0Rows.map Grid.ofRows
private theorem box29713_11_gram20_run0_eq : (box29713_11_gram14_right.bind (run row29713Orientation.signs 4 0x504140a1a470a031)) = box29713_11_gram20_run0 := by decide +kernel

private theorem box29713_11_gram20_run : box29713_11_gram14_right.bind (run row29713Orientation.signs 4 0x504140a1a470a031) = box29713_11_gram20_run0 :=
  box29713_11_gram20_run0_eq

private def box29713_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram20_run0 0 0 5 10 (-79218109185862) false).map Grid.toRows)
private def box29713_11_gram20_left : Option (Grid 12) := box29713_11_gram20_leftRows.map Grid.ofRows
private theorem box29713_11_gram20_left_eq : splitChild? row29713Orientation.signs box29713_11_gram20_run0 0 0 5 10 (-79218109185862) false = box29713_11_gram20_left := by decide +kernel

private def box29713_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram20_run0 0 0 5 10 (-79218109185862) true).map Grid.toRows)
private def box29713_11_gram20_right : Option (Grid 12) := box29713_11_gram20_rightRows.map Grid.ofRows
private theorem box29713_11_gram20_right_eq : splitChild? row29713Orientation.signs box29713_11_gram20_run0 0 0 5 10 (-79218109185862) true = box29713_11_gram20_right := by decide +kernel

private def box29713_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram20_left.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_11_gram21_run0 : Option (Grid 12) := box29713_11_gram21_run0Rows.map Grid.ofRows
private theorem box29713_11_gram21_run0_eq : (box29713_11_gram20_left.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_11_gram21_run0 := by decide +kernel

private theorem box29713_11_gram21_run : box29713_11_gram20_left.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_11_gram21_run0 :=
  box29713_11_gram21_run0_eq

private def box29713_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram21_run0 0 0 1 10 (104930153172815) false).map Grid.toRows)
private def box29713_11_gram21_left : Option (Grid 12) := box29713_11_gram21_leftRows.map Grid.ofRows
private theorem box29713_11_gram21_left_eq : splitChild? row29713Orientation.signs box29713_11_gram21_run0 0 0 1 10 (104930153172815) false = box29713_11_gram21_left := by decide +kernel

private def box29713_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram21_run0 0 0 1 10 (104930153172815) true).map Grid.toRows)
private def box29713_11_gram21_right : Option (Grid 12) := box29713_11_gram21_rightRows.map Grid.ofRows
private theorem box29713_11_gram21_right_eq : splitChild? row29713Orientation.signs box29713_11_gram21_run0 0 0 1 10 (104930153172815) true = box29713_11_gram21_right := by decide +kernel

private def box29713_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram21_left.bind (run row29713Orientation.signs 32 0x817487b1b891817487b1b891817487b1b891b7a071a0a47061a481748672706287b196b1b891b7a071a081746043706287b164b5604343a1b7a0b4a071a0a470706260ba76a5b0a5504176a060bab0a150a140a1a451a031))).map Grid.toRows)
private def box29713_11_gram22_run0 : Option (Grid 12) := box29713_11_gram22_run0Rows.map Grid.ofRows
private theorem box29713_11_gram22_run0_eq : (box29713_11_gram21_left.bind (run row29713Orientation.signs 32 0x817487b1b891817487b1b891817487b1b891b7a071a0a47061a481748672706287b196b1b891b7a071a081746043706287b164b5604343a1b7a0b4a071a0a470706260ba76a5b0a5504176a060bab0a150a140a1a451a031)) = box29713_11_gram22_run0 := by decide +kernel

private def box29713_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram22_run0.bind (run row29713Orientation.signs 12 0x817487b1b891817487b1b891817487b1b891b7a071a0a470))).map Grid.toRows)
private def box29713_11_gram22_run32 : Option (Grid 12) := box29713_11_gram22_run32Rows.map Grid.ofRows
private theorem box29713_11_gram22_run32_eq : (box29713_11_gram22_run0.bind (run row29713Orientation.signs 12 0x817487b1b891817487b1b891817487b1b891b7a071a0a470)) = box29713_11_gram22_run32 := by decide +kernel

private theorem box29713_11_gram22_run : box29713_11_gram21_left.bind (run row29713Orientation.signs 44 0x817487b1b891817487b1b891817487b1b891b7a071a0a47061a481748672706287b196b1b891b7a071a081746043706287b164b5604343a1b7a0b4a071a0a470706260ba76a5b0a5504176a060bab0a150a140a1a451a031) = box29713_11_gram22_run32 :=
  run_from_eq row29713Orientation.signs 32 12 0x817487b1b891817487b1b891817487b1b891b7a071a0a47061a481748672706287b196b1b891b7a071a081746043706287b164b5604343a1b7a0b4a071a0a470706260ba76a5b0a5504176a060bab0a150a140a1a451a031 box29713_11_gram22_run0_eq (box29713_11_gram22_run32_eq)

private def box29713_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram22_run32 0 0 5 10 (-88171798982656) false).map Grid.toRows)
private def box29713_11_gram22_left : Option (Grid 12) := box29713_11_gram22_leftRows.map Grid.ofRows
private theorem box29713_11_gram22_left_eq : splitChild? row29713Orientation.signs box29713_11_gram22_run32 0 0 5 10 (-88171798982656) false = box29713_11_gram22_left := by decide +kernel

private def box29713_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram22_run32 0 0 5 10 (-88171798982656) true).map Grid.toRows)
private def box29713_11_gram22_right : Option (Grid 12) := box29713_11_gram22_rightRows.map Grid.ofRows
private theorem box29713_11_gram22_right_eq : splitChild? row29713Orientation.signs box29713_11_gram22_run32 0 0 5 10 (-88171798982656) true = box29713_11_gram22_right := by decide +kernel

private def box29713_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram22_left.bind (run row29713Orientation.signs 18 0x806286b180a1b891a8b6b186a86481648672a8b1b86160ba64b5b6a576a5b4a561a5b0a5))).map Grid.toRows)
private def box29713_11_gram23_run0 : Option (Grid 12) := box29713_11_gram23_run0Rows.map Grid.ofRows
private theorem box29713_11_gram23_run0_eq : (box29713_11_gram22_left.bind (run row29713Orientation.signs 18 0x806286b180a1b891a8b6b186a86481648672a8b1b86160ba64b5b6a576a5b4a561a5b0a5)) = box29713_11_gram23_run0 := by decide +kernel

private theorem box29713_11_gram23_run : box29713_11_gram22_left.bind (run row29713Orientation.signs 18 0x806286b180a1b891a8b6b186a86481648672a8b1b86160ba64b5b6a576a5b4a561a5b0a5) = box29713_11_gram23_run0 :=
  box29713_11_gram23_run0_eq

def box29713_11_gram23 : Tree 12 := .close 18 0x806286b180a1b891a8b6b186a86481648672a8b1b86160ba64b5b6a576a5b4a561a5b0a5
private theorem box29713_11_gram23_checked : box29713_11_gram23.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box29713_11_gram23_run (by decide +kernel)

private def box29713_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram22_right.bind (run row29713Orientation.signs 32 0x948664b5b4a5b685b485856394638543867296b185a143a1b8919681a47063ba61ba83b9b8a664b5b6a576a5b4a5b3a5b1a561a575a4a87481748364b354a8b187b153a143a140a1b891a451))).map Grid.toRows)
private def box29713_11_gram24_run0 : Option (Grid 12) := box29713_11_gram24_run0Rows.map Grid.ofRows
private theorem box29713_11_gram24_run0_eq : (box29713_11_gram22_right.bind (run row29713Orientation.signs 32 0x948664b5b4a5b685b485856394638543867296b185a143a1b8919681a47063ba61ba83b9b8a664b5b6a576a5b4a5b3a5b1a561a575a4a87481748364b354a8b187b153a143a140a1b891a451)) = box29713_11_gram24_run0 := by decide +kernel

private def box29713_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram24_run0.bind (run row29713Orientation.signs 6 0x948664b5b4a5b685b4858563))).map Grid.toRows)
private def box29713_11_gram24_run32 : Option (Grid 12) := box29713_11_gram24_run32Rows.map Grid.ofRows
private theorem box29713_11_gram24_run32_eq : (box29713_11_gram24_run0.bind (run row29713Orientation.signs 6 0x948664b5b4a5b685b4858563)) = box29713_11_gram24_run32 := by decide +kernel

private theorem box29713_11_gram24_run : box29713_11_gram22_right.bind (run row29713Orientation.signs 38 0x948664b5b4a5b685b485856394638543867296b185a143a1b8919681a47063ba61ba83b9b8a664b5b6a576a5b4a5b3a5b1a561a575a4a87481748364b354a8b187b153a143a140a1b891a451) = box29713_11_gram24_run32 :=
  run_from_eq row29713Orientation.signs 32 6 0x948664b5b4a5b685b485856394638543867296b185a143a1b8919681a47063ba61ba83b9b8a664b5b6a576a5b4a5b3a5b1a561a575a4a87481748364b354a8b187b153a143a140a1b891a451 box29713_11_gram24_run0_eq (box29713_11_gram24_run32_eq)

def box29713_11_gram24 : Tree 12 := .close 38 0x948664b5b4a5b685b485856394638543867296b185a143a1b8919681a47063ba61ba83b9b8a664b5b6a576a5b4a5b3a5b1a561a575a4a87481748364b354a8b187b153a143a140a1b891a451
private theorem box29713_11_gram24_checked : box29713_11_gram24.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box29713_11_gram24_run (by decide +kernel)

def box29713_11_gram22 : Tree 12 := .split 44 0x817487b1b891817487b1b891817487b1b891b7a071a0a47061a481748672706287b196b1b891b7a071a081746043706287b164b5604343a1b7a0b4a071a0a470706260ba76a5b0a5504176a060bab0a150a140a1a451a031 5 10 (-88171798982656) box29713_11_gram23 box29713_11_gram24
private theorem box29713_11_gram22_checked : box29713_11_gram22.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box29713_11_gram22_run box29713_11_gram22_left_eq box29713_11_gram22_right_eq box29713_11_gram23_checked box29713_11_gram24_checked

private def box29713_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram21_right.bind (run row29713Orientation.signs 32 0x81746043706287b143a1b891b861b7a071a0a47064b581746043706287b143a1b891b861b7a0b4a071a0a47064b581746043706287b143a1b891b861b7a0b4a071a0a47064b581746043706287b143a1b7a0b4a071a0a4706043706264b576a576a0b4a060bab0a5b0a1b06596b1b861504161a5604343a150a140a1a451a031))).map Grid.toRows)
private def box29713_11_gram25_run0 : Option (Grid 12) := box29713_11_gram25_run0Rows.map Grid.ofRows
private theorem box29713_11_gram25_run0_eq : (box29713_11_gram21_right.bind (run row29713Orientation.signs 32 0x81746043706287b143a1b891b861b7a071a0a47064b581746043706287b143a1b891b861b7a0b4a071a0a47064b581746043706287b143a1b891b861b7a0b4a071a0a47064b581746043706287b143a1b7a0b4a071a0a4706043706264b576a576a0b4a060bab0a5b0a1b06596b1b861504161a5604343a150a140a1a451a031)) = box29713_11_gram25_run0 := by decide +kernel

private def box29713_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram25_run0.bind (run row29713Orientation.signs 32 0x81746043706287b143a1b891b861b7a071a0a47064b581746043706287b143a1b891b861b7a0b4a071a0a47064b581746043706287b143a1b891b861b7a0b4a0))).map Grid.toRows)
private def box29713_11_gram25_run32 : Option (Grid 12) := box29713_11_gram25_run32Rows.map Grid.ofRows
private theorem box29713_11_gram25_run32_eq : (box29713_11_gram25_run0.bind (run row29713Orientation.signs 32 0x81746043706287b143a1b891b861b7a071a0a47064b581746043706287b143a1b891b861b7a0b4a071a0a47064b581746043706287b143a1b891b861b7a0b4a0)) = box29713_11_gram25_run32 := by decide +kernel

private theorem box29713_11_gram25_run : box29713_11_gram21_right.bind (run row29713Orientation.signs 64 0x81746043706287b143a1b891b861b7a071a0a47064b581746043706287b143a1b891b861b7a0b4a071a0a47064b581746043706287b143a1b891b861b7a0b4a071a0a47064b581746043706287b143a1b7a0b4a071a0a4706043706264b576a576a0b4a060bab0a5b0a1b06596b1b861504161a5604343a150a140a1a451a031) = box29713_11_gram25_run32 :=
  run_from_eq row29713Orientation.signs 32 32 0x81746043706287b143a1b891b861b7a071a0a47064b581746043706287b143a1b891b861b7a0b4a071a0a47064b581746043706287b143a1b891b861b7a0b4a071a0a47064b581746043706287b143a1b7a0b4a071a0a4706043706264b576a576a0b4a060bab0a5b0a1b06596b1b861504161a5604343a150a140a1a451a031 box29713_11_gram25_run0_eq (box29713_11_gram25_run32_eq)

private def box29713_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram25_run32 0 0 5 10 (-88171798982656) false).map Grid.toRows)
private def box29713_11_gram25_left : Option (Grid 12) := box29713_11_gram25_leftRows.map Grid.ofRows
private theorem box29713_11_gram25_left_eq : splitChild? row29713Orientation.signs box29713_11_gram25_run32 0 0 5 10 (-88171798982656) false = box29713_11_gram25_left := by decide +kernel

private def box29713_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram25_run32 0 0 5 10 (-88171798982656) true).map Grid.toRows)
private def box29713_11_gram25_right : Option (Grid 12) := box29713_11_gram25_rightRows.map Grid.ofRows
private theorem box29713_11_gram25_right_eq : splitChild? row29713Orientation.signs box29713_11_gram25_run32 0 0 5 10 (-88171798982656) true = box29713_11_gram25_right := by decide +kernel

private def box29713_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram25_left.bind (run row29713Orientation.signs 18 0xb196b18661a496849463867287b196b143a1b891968164b5b6a576a5b4a561a5a45175a0))).map Grid.toRows)
private def box29713_11_gram26_run0 : Option (Grid 12) := box29713_11_gram26_run0Rows.map Grid.ofRows
private theorem box29713_11_gram26_run0_eq : (box29713_11_gram25_left.bind (run row29713Orientation.signs 18 0xb196b18661a496849463867287b196b143a1b891968164b5b6a576a5b4a561a5a45175a0)) = box29713_11_gram26_run0 := by decide +kernel

private theorem box29713_11_gram26_run : box29713_11_gram25_left.bind (run row29713Orientation.signs 18 0xb196b18661a496849463867287b196b143a1b891968164b5b6a576a5b4a561a5a45175a0) = box29713_11_gram26_run0 :=
  box29713_11_gram26_run0_eq

def box29713_11_gram26 : Tree 12 := .close 18 0xb196b18661a496849463867287b196b143a1b891968164b5b6a576a5b4a561a5a45175a0
private theorem box29713_11_gram26_checked : box29713_11_gram26.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box29713_11_gram26_run (by decide +kernel)

private def box29713_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram25_right.bind (run row29713Orientation.signs 32 0x503153bab398b8a6a865836464838563a84386438543867287a143a1b891a831a47063ba83b964b5b4a5b3a5b36585b4817483648672706287b143a1b891b861b7a071a0a47060ba64b5b6a576a5b4a563a561a5b0a58174706287b1b891b861b7a071a0a470))).map Grid.toRows)
private def box29713_11_gram27_run0 : Option (Grid 12) := box29713_11_gram27_run0Rows.map Grid.ofRows
private theorem box29713_11_gram27_run0_eq : (box29713_11_gram25_right.bind (run row29713Orientation.signs 32 0x503153bab398b8a6a865836464838563a84386438543867287a143a1b891a831a47063ba83b964b5b4a5b3a5b36585b4817483648672706287b143a1b891b861b7a071a0a47060ba64b5b6a576a5b4a563a561a5b0a58174706287b1b891b861b7a071a0a470)) = box29713_11_gram27_run0 := by decide +kernel

private def box29713_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram27_run0.bind (run row29713Orientation.signs 19 0x503153bab398b8a6a865836464838563a84386438543867287a143a1b891a831a47063ba83b9))).map Grid.toRows)
private def box29713_11_gram27_run32 : Option (Grid 12) := box29713_11_gram27_run32Rows.map Grid.ofRows
private theorem box29713_11_gram27_run32_eq : (box29713_11_gram27_run0.bind (run row29713Orientation.signs 19 0x503153bab398b8a6a865836464838563a84386438543867287a143a1b891a831a47063ba83b9)) = box29713_11_gram27_run32 := by decide +kernel

private theorem box29713_11_gram27_run : box29713_11_gram25_right.bind (run row29713Orientation.signs 51 0x503153bab398b8a6a865836464838563a84386438543867287a143a1b891a831a47063ba83b964b5b4a5b3a5b36585b4817483648672706287b143a1b891b861b7a071a0a47060ba64b5b6a576a5b4a563a561a5b0a58174706287b1b891b861b7a071a0a470) = box29713_11_gram27_run32 :=
  run_from_eq row29713Orientation.signs 32 19 0x503153bab398b8a6a865836464838563a84386438543867287a143a1b891a831a47063ba83b964b5b4a5b3a5b36585b4817483648672706287b143a1b891b861b7a071a0a47060ba64b5b6a576a5b4a563a561a5b0a58174706287b1b891b861b7a071a0a470 box29713_11_gram27_run0_eq (box29713_11_gram27_run32_eq)

def box29713_11_gram27 : Tree 12 := .close 51 0x503153bab398b8a6a865836464838563a84386438543867287a143a1b891a831a47063ba83b964b5b4a5b3a5b36585b4817483648672706287b143a1b891b861b7a071a0a47060ba64b5b6a576a5b4a563a561a5b0a58174706287b1b891b861b7a071a0a470
private theorem box29713_11_gram27_checked : box29713_11_gram27.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box29713_11_gram27_run (by decide +kernel)

def box29713_11_gram25 : Tree 12 := .split 64 0x81746043706287b143a1b891b861b7a071a0a47064b581746043706287b143a1b891b861b7a0b4a071a0a47064b581746043706287b143a1b891b861b7a0b4a071a0a47064b581746043706287b143a1b7a0b4a071a0a4706043706264b576a576a0b4a060bab0a5b0a1b06596b1b861504161a5604343a150a140a1a451a031 5 10 (-88171798982656) box29713_11_gram26 box29713_11_gram27
private theorem box29713_11_gram25_checked : box29713_11_gram25.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box29713_11_gram25_run box29713_11_gram25_left_eq box29713_11_gram25_right_eq box29713_11_gram26_checked box29713_11_gram27_checked

def box29713_11_gram21 : Tree 12 := .split 1 0xb6a5 1 10 (104930153172815) box29713_11_gram22 box29713_11_gram25
private theorem box29713_11_gram21_checked : box29713_11_gram21.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box29713_11_gram21_run box29713_11_gram21_left_eq box29713_11_gram21_right_eq box29713_11_gram22_checked box29713_11_gram25_checked

private def box29713_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram20_right.bind (run row29713Orientation.signs 6 0xb365a470b6a5b07553a150a1))).map Grid.toRows)
private def box29713_11_gram28_run0 : Option (Grid 12) := box29713_11_gram28_run0Rows.map Grid.ofRows
private theorem box29713_11_gram28_run0_eq : (box29713_11_gram20_right.bind (run row29713Orientation.signs 6 0xb365a470b6a5b07553a150a1)) = box29713_11_gram28_run0 := by decide +kernel

private theorem box29713_11_gram28_run : box29713_11_gram20_right.bind (run row29713Orientation.signs 6 0xb365a470b6a5b07553a150a1) = box29713_11_gram28_run0 :=
  box29713_11_gram28_run0_eq

private def box29713_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram28_run0 0 0 1 10 (104930153172815) false).map Grid.toRows)
private def box29713_11_gram28_left : Option (Grid 12) := box29713_11_gram28_leftRows.map Grid.ofRows
private theorem box29713_11_gram28_left_eq : splitChild? row29713Orientation.signs box29713_11_gram28_run0 0 0 1 10 (104930153172815) false = box29713_11_gram28_left := by decide +kernel

private def box29713_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_11_gram28_run0 0 0 1 10 (104930153172815) true).map Grid.toRows)
private def box29713_11_gram28_right : Option (Grid 12) := box29713_11_gram28_rightRows.map Grid.ofRows
private theorem box29713_11_gram28_right_eq : splitChild? row29713Orientation.signs box29713_11_gram28_run0 0 0 1 10 (104930153172815) true = box29713_11_gram28_right := by decide +kernel

private def box29713_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram28_left.bind (run row29713Orientation.signs 27 0xa0747082807287b180a170a140a1b891b871b7a0a470b1a5b0a581a471a4a874a864645387b153a143a1b0a150a140a1a451a03171a0))).map Grid.toRows)
private def box29713_11_gram29_run0 : Option (Grid 12) := box29713_11_gram29_run0Rows.map Grid.ofRows
private theorem box29713_11_gram29_run0_eq : (box29713_11_gram28_left.bind (run row29713Orientation.signs 27 0xa0747082807287b180a170a140a1b891b871b7a0a470b1a5b0a581a471a4a874a864645387b153a143a1b0a150a140a1a451a03171a0)) = box29713_11_gram29_run0 := by decide +kernel

private theorem box29713_11_gram29_run : box29713_11_gram28_left.bind (run row29713Orientation.signs 27 0xa0747082807287b180a170a140a1b891b871b7a0a470b1a5b0a581a471a4a874a864645387b153a143a1b0a150a140a1a451a03171a0) = box29713_11_gram29_run0 :=
  box29713_11_gram29_run0_eq

def box29713_11_gram29 : Tree 12 := .close 27 0xa0747082807287b180a170a140a1b891b871b7a0a470b1a5b0a581a471a4a874a864645387b153a143a1b0a150a140a1a451a03171a0
private theorem box29713_11_gram29_checked : box29713_11_gram29.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box29713_11_gram29_run (by decide +kernel)

private def box29713_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram28_right.bind (run row29713Orientation.signs 32 0x83b9b398b8a6b6a5b3a5a8648364a8438643867287a153a143a1a541a47063ba83b9b8a664b5b6a576a5b4a5b3a5a874a85385438672706287b153a143a1a541b7a0b4a071a0a47083b976a5b0a585635043706243a1b86176a0a47060bab3a561a5b0a5b3a153a1b0a150a140a1a451a031))).map Grid.toRows)
private def box29713_11_gram30_run0 : Option (Grid 12) := box29713_11_gram30_run0Rows.map Grid.ofRows
private theorem box29713_11_gram30_run0_eq : (box29713_11_gram28_right.bind (run row29713Orientation.signs 32 0x83b9b398b8a6b6a5b3a5a8648364a8438643867287a153a143a1a541a47063ba83b9b8a664b5b6a576a5b4a5b3a5a874a85385438672706287b153a143a1a541b7a0b4a071a0a47083b976a5b0a585635043706243a1b86176a0a47060bab3a561a5b0a5b3a153a1b0a150a140a1a451a031)) = box29713_11_gram30_run0 := by decide +kernel

private def box29713_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram30_run0.bind (run row29713Orientation.signs 25 0x83b9b398b8a6b6a5b3a5a8648364a8438643867287a153a143a1a541a47063ba83b9b8a664b5b6a576a5b4a5b3a5a874a853))).map Grid.toRows)
private def box29713_11_gram30_run32 : Option (Grid 12) := box29713_11_gram30_run32Rows.map Grid.ofRows
private theorem box29713_11_gram30_run32_eq : (box29713_11_gram30_run0.bind (run row29713Orientation.signs 25 0x83b9b398b8a6b6a5b3a5a8648364a8438643867287a153a143a1a541a47063ba83b9b8a664b5b6a576a5b4a5b3a5a874a853)) = box29713_11_gram30_run32 := by decide +kernel

private theorem box29713_11_gram30_run : box29713_11_gram28_right.bind (run row29713Orientation.signs 57 0x83b9b398b8a6b6a5b3a5a8648364a8438643867287a153a143a1a541a47063ba83b9b8a664b5b6a576a5b4a5b3a5a874a85385438672706287b153a143a1a541b7a0b4a071a0a47083b976a5b0a585635043706243a1b86176a0a47060bab3a561a5b0a5b3a153a1b0a150a140a1a451a031) = box29713_11_gram30_run32 :=
  run_from_eq row29713Orientation.signs 32 25 0x83b9b398b8a6b6a5b3a5a8648364a8438643867287a153a143a1a541a47063ba83b9b8a664b5b6a576a5b4a5b3a5a874a85385438672706287b153a143a1a541b7a0b4a071a0a47083b976a5b0a585635043706243a1b86176a0a47060bab3a561a5b0a5b3a153a1b0a150a140a1a451a031 box29713_11_gram30_run0_eq (box29713_11_gram30_run32_eq)

def box29713_11_gram30 : Tree 12 := .close 57 0x83b9b398b8a6b6a5b3a5a8648364a8438643867287a153a143a1a541a47063ba83b9b8a664b5b6a576a5b4a5b3a5a874a85385438672706287b153a143a1a541b7a0b4a071a0a47083b976a5b0a585635043706243a1b86176a0a47060bab3a561a5b0a5b3a153a1b0a150a140a1a451a031
private theorem box29713_11_gram30_checked : box29713_11_gram30.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box29713_11_gram30_run (by decide +kernel)

def box29713_11_gram28 : Tree 12 := .split 6 0xb365a470b6a5b07553a150a1 1 10 (104930153172815) box29713_11_gram29 box29713_11_gram30
private theorem box29713_11_gram28_checked : box29713_11_gram28.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box29713_11_gram28_run box29713_11_gram28_left_eq box29713_11_gram28_right_eq box29713_11_gram29_checked box29713_11_gram30_checked

def box29713_11_gram20 : Tree 12 := .split 4 0x504140a1a470a031 5 10 (-79218109185862) box29713_11_gram21 box29713_11_gram28
private theorem box29713_11_gram20_checked : box29713_11_gram20.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box29713_11_gram20_run box29713_11_gram20_left_eq box29713_11_gram20_right_eq box29713_11_gram21_checked box29713_11_gram28_checked

def box29713_11_gram14 : Tree 12 := .split 0 0x0 1 10 (94172143994236) box29713_11_gram15 box29713_11_gram20
private theorem box29713_11_gram14_checked : box29713_11_gram14.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box29713_11_gram14_run box29713_11_gram14_left_eq box29713_11_gram14_right_eq box29713_11_gram15_checked box29713_11_gram20_checked

private def box29713_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_11_gram13_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_11_gram31_run0 : Option (Grid 12) := box29713_11_gram31_run0Rows.map Grid.ofRows
private theorem box29713_11_gram31_run0_eq : (box29713_11_gram13_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_11_gram31_run0 := by decide +kernel

private theorem box29713_11_gram31_run : box29713_11_gram13_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_11_gram31_run0 :=
  box29713_11_gram31_run0_eq

def box29713_11_gram31 : Tree 12 := .close 1 0xb6a5
private theorem box29713_11_gram31_checked : box29713_11_gram31.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box29713_11_gram31_run (by decide +kernel)

def box29713_11_gram13 : Tree 12 := .split 0 0x0 5 10 (-61310729592274) box29713_11_gram14 box29713_11_gram31
private theorem box29713_11_gram13_checked : box29713_11_gram13.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box29713_11_gram13_run box29713_11_gram13_left_eq box29713_11_gram13_right_eq box29713_11_gram14_checked box29713_11_gram31_checked

def box29713_11_gram11 : Tree 12 := .split 0 0x0 1 10 (72656125637078) box29713_11_gram12 box29713_11_gram13
private theorem box29713_11_gram11_checked : box29713_11_gram11.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box29713_11_gram11_run box29713_11_gram11_left_eq box29713_11_gram11_right_eq box29713_11_gram12_checked box29713_11_gram13_checked

def box29713_11_gram1 : Tree 12 := .split 0 0x0 5 10 (-97125488779450) box29713_11_gram2 box29713_11_gram11
theorem box29713_11_gram1_checked : box29713_11_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_11_gram1_run box29713_11_gram1_left_eq box29713_11_gram1_right_eq box29713_11_gram2_checked box29713_11_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
