module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27789_11_start : Option (Grid 12) := box27789_11_startRows.map Grid.ofRows
private theorem box27789_11_start_eq : (some (angleStart row27789Pattern row27789Cuts (207851678114774, 208221114021707))) = box27789_11_start := by decide +kernel

private def box27789_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_start.bind (run row27789Orientation.signs 6 0x61b8a395a175b184a093b741))).map Grid.toRows)
private def box27789_11_gram0_run0 : Option (Grid 12) := box27789_11_gram0_run0Rows.map Grid.ofRows
private theorem box27789_11_gram0_run0_eq : (box27789_11_start.bind (run row27789Orientation.signs 6 0x61b8a395a175b184a093b741)) = box27789_11_gram0_run0 := by decide +kernel

private theorem box27789_11_gram0_run : box27789_11_start.bind (run row27789Orientation.signs 6 0x61b8a395a175b184a093b741) = box27789_11_gram0_run0 :=
  box27789_11_gram0_run0_eq

private def box27789_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram0_run0 0 0 1 10 (129474129431759) false).map Grid.toRows)
private def box27789_11_gram0_left : Option (Grid 12) := box27789_11_gram0_leftRows.map Grid.ofRows
private theorem box27789_11_gram0_left_eq : splitChild? row27789Orientation.signs box27789_11_gram0_run0 0 0 1 10 (129474129431759) false = box27789_11_gram0_left := by decide +kernel

private def box27789_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram0_run0 0 0 1 10 (129474129431759) true).map Grid.toRows)
private def box27789_11_gram0_right : Option (Grid 12) := box27789_11_gram0_rightRows.map Grid.ofRows
private theorem box27789_11_gram0_right_eq : splitChild? row27789Orientation.signs box27789_11_gram0_run0 0 0 1 10 (129474129431759) true = box27789_11_gram0_right := by decide +kernel

private def box27789_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram0_left.bind (run row27789Orientation.signs 2 0x91a5ba41))).map Grid.toRows)
private def box27789_11_gram1_run0 : Option (Grid 12) := box27789_11_gram1_run0Rows.map Grid.ofRows
private theorem box27789_11_gram1_run0_eq : (box27789_11_gram0_left.bind (run row27789Orientation.signs 2 0x91a5ba41)) = box27789_11_gram1_run0 := by decide +kernel

private theorem box27789_11_gram1_run : box27789_11_gram0_left.bind (run row27789Orientation.signs 2 0x91a5ba41) = box27789_11_gram1_run0 :=
  box27789_11_gram1_run0_eq

private def box27789_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram1_run0 0 0 1 10 (91906655816543) false).map Grid.toRows)
private def box27789_11_gram1_left : Option (Grid 12) := box27789_11_gram1_leftRows.map Grid.ofRows
private theorem box27789_11_gram1_left_eq : splitChild? row27789Orientation.signs box27789_11_gram1_run0 0 0 1 10 (91906655816543) false = box27789_11_gram1_left := by decide +kernel

private def box27789_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram1_run0 0 0 1 10 (91906655816543) true).map Grid.toRows)
private def box27789_11_gram1_right : Option (Grid 12) := box27789_11_gram1_rightRows.map Grid.ofRows
private theorem box27789_11_gram1_right_eq : splitChild? row27789Orientation.signs box27789_11_gram1_run0 0 0 1 10 (91906655816543) true = box27789_11_gram1_right := by decide +kernel

private def box27789_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram1_left.bind (run row27789Orientation.signs 2 0xa59454a1))).map Grid.toRows)
private def box27789_11_gram2_run0 : Option (Grid 12) := box27789_11_gram2_run0Rows.map Grid.ofRows
private theorem box27789_11_gram2_run0_eq : (box27789_11_gram1_left.bind (run row27789Orientation.signs 2 0xa59454a1)) = box27789_11_gram2_run0 := by decide +kernel

private theorem box27789_11_gram2_run : box27789_11_gram1_left.bind (run row27789Orientation.signs 2 0xa59454a1) = box27789_11_gram2_run0 :=
  box27789_11_gram2_run0_eq

def box27789_11_gram2 : Tree 12 := .close 2 0xa59454a1
private theorem box27789_11_gram2_checked : box27789_11_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box27789_11_gram2_run (by decide +kernel)

private def box27789_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram1_right.bind (run row27789Orientation.signs 5 0x439571a497a154a1a091))).map Grid.toRows)
private def box27789_11_gram3_run0 : Option (Grid 12) := box27789_11_gram3_run0Rows.map Grid.ofRows
private theorem box27789_11_gram3_run0_eq : (box27789_11_gram1_right.bind (run row27789Orientation.signs 5 0x439571a497a154a1a091)) = box27789_11_gram3_run0 := by decide +kernel

private theorem box27789_11_gram3_run : box27789_11_gram1_right.bind (run row27789Orientation.signs 5 0x439571a497a154a1a091) = box27789_11_gram3_run0 :=
  box27789_11_gram3_run0_eq

private def box27789_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram3_run0 0 0 3 10 (-49869501329612) false).map Grid.toRows)
private def box27789_11_gram3_left : Option (Grid 12) := box27789_11_gram3_leftRows.map Grid.ofRows
private theorem box27789_11_gram3_left_eq : splitChild? row27789Orientation.signs box27789_11_gram3_run0 0 0 3 10 (-49869501329612) false = box27789_11_gram3_left := by decide +kernel

private def box27789_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram3_run0 0 0 3 10 (-49869501329612) true).map Grid.toRows)
private def box27789_11_gram3_right : Option (Grid 12) := box27789_11_gram3_rightRows.map Grid.ofRows
private theorem box27789_11_gram3_right_eq : splitChild? row27789Orientation.signs box27789_11_gram3_run0 0 0 3 10 (-49869501329612) true = box27789_11_gram3_right := by decide +kernel

private def box27789_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram3_left.bind (run row27789Orientation.signs 32 0x976176316180762061b961a9709480a360a3a0838063607297a1a0919031739597a491a47094a953a653765397a19031403165b953a943a9a395739597a491a495a380a3a693a95373a1a031))).map Grid.toRows)
private def box27789_11_gram4_run0 : Option (Grid 12) := box27789_11_gram4_run0Rows.map Grid.ofRows
private theorem box27789_11_gram4_run0_eq : (box27789_11_gram3_left.bind (run row27789Orientation.signs 32 0x976176316180762061b961a9709480a360a3a0838063607297a1a0919031739597a491a47094a953a653765397a19031403165b953a943a9a395739597a491a495a380a3a693a95373a1a031)) = box27789_11_gram4_run0 := by decide +kernel

private def box27789_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram4_run0.bind (run row27789Orientation.signs 6 0x976176316180762061b961a9))).map Grid.toRows)
private def box27789_11_gram4_run32 : Option (Grid 12) := box27789_11_gram4_run32Rows.map Grid.ofRows
private theorem box27789_11_gram4_run32_eq : (box27789_11_gram4_run0.bind (run row27789Orientation.signs 6 0x976176316180762061b961a9)) = box27789_11_gram4_run32 := by decide +kernel

private theorem box27789_11_gram4_run : box27789_11_gram3_left.bind (run row27789Orientation.signs 38 0x976176316180762061b961a9709480a360a3a0838063607297a1a0919031739597a491a47094a953a653765397a19031403165b953a943a9a395739597a491a495a380a3a693a95373a1a031) = box27789_11_gram4_run32 :=
  run_from_eq row27789Orientation.signs 32 6 0x976176316180762061b961a9709480a360a3a0838063607297a1a0919031739597a491a47094a953a653765397a19031403165b953a943a9a395739597a491a495a380a3a693a95373a1a031 box27789_11_gram4_run0_eq (box27789_11_gram4_run32_eq)

def box27789_11_gram4 : Tree 12 := .close 38 0x976176316180762061b961a9709480a360a3a0838063607297a1a0919031739597a491a47094a953a653765397a19031403165b953a943a9a395739597a491a495a380a3a693a95373a1a031
private theorem box27789_11_gram4_checked : box27789_11_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box27789_11_gram4_run (by decide +kernel)

private def box27789_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram3_right.bind (run row27789Orientation.signs 1 0x7395))).map Grid.toRows)
private def box27789_11_gram5_run0 : Option (Grid 12) := box27789_11_gram5_run0Rows.map Grid.ofRows
private theorem box27789_11_gram5_run0_eq : (box27789_11_gram3_right.bind (run row27789Orientation.signs 1 0x7395)) = box27789_11_gram5_run0 := by decide +kernel

private theorem box27789_11_gram5_run : box27789_11_gram3_right.bind (run row27789Orientation.signs 1 0x7395) = box27789_11_gram5_run0 :=
  box27789_11_gram5_run0_eq

private def box27789_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram5_run0 0 0 1 10 (110690392624151) false).map Grid.toRows)
private def box27789_11_gram5_left : Option (Grid 12) := box27789_11_gram5_leftRows.map Grid.ofRows
private theorem box27789_11_gram5_left_eq : splitChild? row27789Orientation.signs box27789_11_gram5_run0 0 0 1 10 (110690392624151) false = box27789_11_gram5_left := by decide +kernel

private def box27789_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram5_run0 0 0 1 10 (110690392624151) true).map Grid.toRows)
private def box27789_11_gram5_right : Option (Grid 12) := box27789_11_gram5_rightRows.map Grid.ofRows
private theorem box27789_11_gram5_right_eq : splitChild? row27789Orientation.signs box27789_11_gram5_run0 0 0 1 10 (110690392624151) true = box27789_11_gram5_right := by decide +kernel

private def box27789_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram5_left.bind (run row27789Orientation.signs 19 0x8063607276b1b7a1ba81b751ba41703161b961b5b1a591a471a480a36573765373a1ba41a031))).map Grid.toRows)
private def box27789_11_gram6_run0 : Option (Grid 12) := box27789_11_gram6_run0Rows.map Grid.ofRows
private theorem box27789_11_gram6_run0_eq : (box27789_11_gram5_left.bind (run row27789Orientation.signs 19 0x8063607276b1b7a1ba81b751ba41703161b961b5b1a591a471a480a36573765373a1ba41a031)) = box27789_11_gram6_run0 := by decide +kernel

private theorem box27789_11_gram6_run : box27789_11_gram5_left.bind (run row27789Orientation.signs 19 0x8063607276b1b7a1ba81b751ba41703161b961b5b1a591a471a480a36573765373a1ba41a031) = box27789_11_gram6_run0 :=
  box27789_11_gram6_run0_eq

def box27789_11_gram6 : Tree 12 := .close 19 0x8063607276b1b7a1ba81b751ba41703161b961b5b1a591a471a480a36573765373a1ba41a031
private theorem box27789_11_gram6_checked : box27789_11_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27789_11_gram6_run (by decide +kernel)

private def box27789_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram5_right.bind (run row27789Orientation.signs 15 0x80636072703163b9b3a5765373a1534175a471a4b38480a354a143a1a031))).map Grid.toRows)
private def box27789_11_gram7_run0 : Option (Grid 12) := box27789_11_gram7_run0Rows.map Grid.ofRows
private theorem box27789_11_gram7_run0_eq : (box27789_11_gram5_right.bind (run row27789Orientation.signs 15 0x80636072703163b9b3a5765373a1534175a471a4b38480a354a143a1a031)) = box27789_11_gram7_run0 := by decide +kernel

private theorem box27789_11_gram7_run : box27789_11_gram5_right.bind (run row27789Orientation.signs 15 0x80636072703163b9b3a5765373a1534175a471a4b38480a354a143a1a031) = box27789_11_gram7_run0 :=
  box27789_11_gram7_run0_eq

def box27789_11_gram7 : Tree 12 := .close 15 0x80636072703163b9b3a5765373a1534175a471a4b38480a354a143a1a031
private theorem box27789_11_gram7_checked : box27789_11_gram7.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27789_11_gram7_run (by decide +kernel)

def box27789_11_gram5 : Tree 12 := .split 1 0x7395 1 10 (110690392624151) box27789_11_gram6 box27789_11_gram7
private theorem box27789_11_gram5_checked : box27789_11_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27789_11_gram5_run box27789_11_gram5_left_eq box27789_11_gram5_right_eq box27789_11_gram6_checked box27789_11_gram7_checked

def box27789_11_gram3 : Tree 12 := .split 5 0x439571a497a154a1a091 3 10 (-49869501329612) box27789_11_gram4 box27789_11_gram5
private theorem box27789_11_gram3_checked : box27789_11_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27789_11_gram3_run box27789_11_gram3_left_eq box27789_11_gram3_right_eq box27789_11_gram4_checked box27789_11_gram5_checked

def box27789_11_gram1 : Tree 12 := .split 2 0x91a5ba41 1 10 (91906655816543) box27789_11_gram2 box27789_11_gram3
private theorem box27789_11_gram1_checked : box27789_11_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27789_11_gram1_run box27789_11_gram1_left_eq box27789_11_gram1_right_eq box27789_11_gram2_checked box27789_11_gram3_checked

private def box27789_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram0_right.bind (run row27789Orientation.signs 2 0xa6b9ba81))).map Grid.toRows)
private def box27789_11_gram8_run0 : Option (Grid 12) := box27789_11_gram8_run0Rows.map Grid.ofRows
private theorem box27789_11_gram8_run0_eq : (box27789_11_gram0_right.bind (run row27789Orientation.signs 2 0xa6b9ba81)) = box27789_11_gram8_run0 := by decide +kernel

private theorem box27789_11_gram8_run : box27789_11_gram0_right.bind (run row27789Orientation.signs 2 0xa6b9ba81) = box27789_11_gram8_run0 :=
  box27789_11_gram8_run0_eq

private def box27789_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram8_run0 0 0 1 10 (167041603046975) false).map Grid.toRows)
private def box27789_11_gram8_left : Option (Grid 12) := box27789_11_gram8_leftRows.map Grid.ofRows
private theorem box27789_11_gram8_left_eq : splitChild? row27789Orientation.signs box27789_11_gram8_run0 0 0 1 10 (167041603046975) false = box27789_11_gram8_left := by decide +kernel

private def box27789_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram8_run0 0 0 1 10 (167041603046975) true).map Grid.toRows)
private def box27789_11_gram8_right : Option (Grid 12) := box27789_11_gram8_rightRows.map Grid.ofRows
private theorem box27789_11_gram8_right_eq : splitChild? row27789Orientation.signs box27789_11_gram8_run0 0 0 1 10 (167041603046975) true = box27789_11_gram8_right := by decide +kernel

private def box27789_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram8_left.bind (run row27789Orientation.signs 7 0xb781439587a15471b1a591a571a4))).map Grid.toRows)
private def box27789_11_gram9_run0 : Option (Grid 12) := box27789_11_gram9_run0Rows.map Grid.ofRows
private theorem box27789_11_gram9_run0_eq : (box27789_11_gram8_left.bind (run row27789Orientation.signs 7 0xb781439587a15471b1a591a571a4)) = box27789_11_gram9_run0 := by decide +kernel

private theorem box27789_11_gram9_run : box27789_11_gram8_left.bind (run row27789Orientation.signs 7 0xb781439587a15471b1a591a571a4) = box27789_11_gram9_run0 :=
  box27789_11_gram9_run0_eq

private def box27789_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram9_run0 0 0 3 10 (-49869501329612) false).map Grid.toRows)
private def box27789_11_gram9_left : Option (Grid 12) := box27789_11_gram9_leftRows.map Grid.ofRows
private theorem box27789_11_gram9_left_eq : splitChild? row27789Orientation.signs box27789_11_gram9_run0 0 0 3 10 (-49869501329612) false = box27789_11_gram9_left := by decide +kernel

private def box27789_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram9_run0 0 0 3 10 (-49869501329612) true).map Grid.toRows)
private def box27789_11_gram9_right : Option (Grid 12) := box27789_11_gram9_rightRows.map Grid.ofRows
private theorem box27789_11_gram9_right_eq : splitChild? row27789Orientation.signs box27789_11_gram9_run0 0 0 3 10 (-49869501329612) true = box27789_11_gram9_right := by decide +kernel

private def box27789_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram9_left.bind (run row27789Orientation.signs 32 0x76212160613060a9a09671a4619464b376a3a193a683a063a053607276b173a143a150917351a0517051b74190315031a6b963b961b9b3a953a961a950a9b3a891a571a495a391a3a693a193a093a953a031))).map Grid.toRows)
private def box27789_11_gram10_run0 : Option (Grid 12) := box27789_11_gram10_run0Rows.map Grid.ofRows
private theorem box27789_11_gram10_run0_eq : (box27789_11_gram9_left.bind (run row27789Orientation.signs 32 0x76212160613060a9a09671a4619464b376a3a193a683a063a053607276b173a143a150917351a0517051b74190315031a6b963b961b9b3a953a961a950a9b3a891a571a495a391a3a693a193a093a953a031)) = box27789_11_gram10_run0 := by decide +kernel

private def box27789_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram10_run0.bind (run row27789Orientation.signs 9 0x76212160613060a9a09671a4619464b376a3))).map Grid.toRows)
private def box27789_11_gram10_run32 : Option (Grid 12) := box27789_11_gram10_run32Rows.map Grid.ofRows
private theorem box27789_11_gram10_run32_eq : (box27789_11_gram10_run0.bind (run row27789Orientation.signs 9 0x76212160613060a9a09671a4619464b376a3)) = box27789_11_gram10_run32 := by decide +kernel

private theorem box27789_11_gram10_run : box27789_11_gram9_left.bind (run row27789Orientation.signs 41 0x76212160613060a9a09671a4619464b376a3a193a683a063a053607276b173a143a150917351a0517051b74190315031a6b963b961b9b3a953a961a950a9b3a891a571a495a391a3a693a193a093a953a031) = box27789_11_gram10_run32 :=
  run_from_eq row27789Orientation.signs 32 9 0x76212160613060a9a09671a4619464b376a3a193a683a063a053607276b173a143a150917351a0517051b74190315031a6b963b961b9b3a953a961a950a9b3a891a571a495a391a3a693a193a093a953a031 box27789_11_gram10_run0_eq (box27789_11_gram10_run32_eq)

def box27789_11_gram10 : Tree 12 := .close 41 0x76212160613060a9a09671a4619464b376a3a193a683a063a053607276b173a143a150917351a0517051b74190315031a6b963b961b9b3a953a961a950a9b3a891a571a495a391a3a693a193a093a953a031
private theorem box27789_11_gram10_checked : box27789_11_gram10.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box27789_11_gram10_run (by decide +kernel)

private def box27789_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram9_right.bind (run row27789Orientation.signs 2 0x98b191a3))).map Grid.toRows)
private def box27789_11_gram11_run0 : Option (Grid 12) := box27789_11_gram11_run0Rows.map Grid.ofRows
private theorem box27789_11_gram11_run0_eq : (box27789_11_gram9_right.bind (run row27789Orientation.signs 2 0x98b191a3)) = box27789_11_gram11_run0 := by decide +kernel

private theorem box27789_11_gram11_run : box27789_11_gram9_right.bind (run row27789Orientation.signs 2 0x98b191a3) = box27789_11_gram11_run0 :=
  box27789_11_gram11_run0_eq

private def box27789_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram11_run0 0 0 1 10 (148257866239367) false).map Grid.toRows)
private def box27789_11_gram11_left : Option (Grid 12) := box27789_11_gram11_leftRows.map Grid.ofRows
private theorem box27789_11_gram11_left_eq : splitChild? row27789Orientation.signs box27789_11_gram11_run0 0 0 1 10 (148257866239367) false = box27789_11_gram11_left := by decide +kernel

private def box27789_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram11_run0 0 0 1 10 (148257866239367) true).map Grid.toRows)
private def box27789_11_gram11_right : Option (Grid 12) := box27789_11_gram11_rightRows.map Grid.ofRows
private theorem box27789_11_gram11_right_eq : splitChild? row27789Orientation.signs box27789_11_gram11_run0 0 0 1 10 (148257866239367) true = box27789_11_gram11_right := by decide +kernel

private def box27789_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram11_left.bind (run row27789Orientation.signs 5 0x75a1a091b74191a571a4))).map Grid.toRows)
private def box27789_11_gram12_run0 : Option (Grid 12) := box27789_11_gram12_run0Rows.map Grid.ofRows
private theorem box27789_11_gram12_run0_eq : (box27789_11_gram11_left.bind (run row27789Orientation.signs 5 0x75a1a091b74191a571a4)) = box27789_11_gram12_run0 := by decide +kernel

private theorem box27789_11_gram12_run : box27789_11_gram11_left.bind (run row27789Orientation.signs 5 0x75a1a091b74191a571a4) = box27789_11_gram12_run0 :=
  box27789_11_gram12_run0_eq

private def box27789_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram12_run0 0 0 3 10 (-37682735867355) false).map Grid.toRows)
private def box27789_11_gram12_left : Option (Grid 12) := box27789_11_gram12_leftRows.map Grid.ofRows
private theorem box27789_11_gram12_left_eq : splitChild? row27789Orientation.signs box27789_11_gram12_run0 0 0 3 10 (-37682735867355) false = box27789_11_gram12_left := by decide +kernel

private def box27789_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_11_gram12_run0 0 0 3 10 (-37682735867355) true).map Grid.toRows)
private def box27789_11_gram12_right : Option (Grid 12) := box27789_11_gram12_rightRows.map Grid.ofRows
private theorem box27789_11_gram12_right_eq : splitChild? row27789Orientation.signs box27789_11_gram12_run0 0 0 3 10 (-37682735867355) true = box27789_11_gram12_right := by decide +kernel

private def box27789_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram12_left.bind (run row27789Orientation.signs 18 0x80968063607276b170519031503163b961b9b3a953a9b3a8619898a391a380a350a3a031))).map Grid.toRows)
private def box27789_11_gram13_run0 : Option (Grid 12) := box27789_11_gram13_run0Rows.map Grid.ofRows
private theorem box27789_11_gram13_run0_eq : (box27789_11_gram12_left.bind (run row27789Orientation.signs 18 0x80968063607276b170519031503163b961b9b3a953a9b3a8619898a391a380a350a3a031)) = box27789_11_gram13_run0 := by decide +kernel

private theorem box27789_11_gram13_run : box27789_11_gram12_left.bind (run row27789Orientation.signs 18 0x80968063607276b170519031503163b961b9b3a953a9b3a8619898a391a380a350a3a031) = box27789_11_gram13_run0 :=
  box27789_11_gram13_run0_eq

def box27789_11_gram13 : Tree 12 := .close 18 0x80968063607276b170519031503163b961b9b3a953a9b3a8619898a391a380a350a3a031
private theorem box27789_11_gram13_checked : box27789_11_gram13.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box27789_11_gram13_run (by decide +kernel)

private def box27789_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram12_right.bind (run row27789Orientation.signs 14 0x706276b1705161b950a9619898a391a360a350a3a693a68353a1a031))).map Grid.toRows)
private def box27789_11_gram14_run0 : Option (Grid 12) := box27789_11_gram14_run0Rows.map Grid.ofRows
private theorem box27789_11_gram14_run0_eq : (box27789_11_gram12_right.bind (run row27789Orientation.signs 14 0x706276b1705161b950a9619898a391a360a350a3a693a68353a1a031)) = box27789_11_gram14_run0 := by decide +kernel

private theorem box27789_11_gram14_run : box27789_11_gram12_right.bind (run row27789Orientation.signs 14 0x706276b1705161b950a9619898a391a360a350a3a693a68353a1a031) = box27789_11_gram14_run0 :=
  box27789_11_gram14_run0_eq

def box27789_11_gram14 : Tree 12 := .close 14 0x706276b1705161b950a9619898a391a360a350a3a693a68353a1a031
private theorem box27789_11_gram14_checked : box27789_11_gram14.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box27789_11_gram14_run (by decide +kernel)

def box27789_11_gram12 : Tree 12 := .split 5 0x75a1a091b74191a571a4 3 10 (-37682735867355) box27789_11_gram13 box27789_11_gram14
private theorem box27789_11_gram12_checked : box27789_11_gram12.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box27789_11_gram12_run box27789_11_gram12_left_eq box27789_11_gram12_right_eq box27789_11_gram13_checked box27789_11_gram14_checked

private def box27789_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram11_right.bind (run row27789Orientation.signs 32 0x1063607276b17051618063b961b8b1a575a4508481938063607298b176b184b1b7a15471ba517051b7418541b3415041403163b961b9b3a9b3a5b1a575a471a491a380a354a143a1ba81ba51a031))).map Grid.toRows)
private def box27789_11_gram15_run0 : Option (Grid 12) := box27789_11_gram15_run0Rows.map Grid.ofRows
private theorem box27789_11_gram15_run0_eq : (box27789_11_gram11_right.bind (run row27789Orientation.signs 32 0x1063607276b17051618063b961b8b1a575a4508481938063607298b176b184b1b7a15471ba517051b7418541b3415041403163b961b9b3a9b3a5b1a575a471a491a380a354a143a1ba81ba51a031)) = box27789_11_gram15_run0 := by decide +kernel

private def box27789_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram15_run0.bind (run row27789Orientation.signs 7 0x1063607276b17051618063b961b8))).map Grid.toRows)
private def box27789_11_gram15_run32 : Option (Grid 12) := box27789_11_gram15_run32Rows.map Grid.ofRows
private theorem box27789_11_gram15_run32_eq : (box27789_11_gram15_run0.bind (run row27789Orientation.signs 7 0x1063607276b17051618063b961b8)) = box27789_11_gram15_run32 := by decide +kernel

private theorem box27789_11_gram15_run : box27789_11_gram11_right.bind (run row27789Orientation.signs 39 0x1063607276b17051618063b961b8b1a575a4508481938063607298b176b184b1b7a15471ba517051b7418541b3415041403163b961b9b3a9b3a5b1a575a471a491a380a354a143a1ba81ba51a031) = box27789_11_gram15_run32 :=
  run_from_eq row27789Orientation.signs 32 7 0x1063607276b17051618063b961b8b1a575a4508481938063607298b176b184b1b7a15471ba517051b7418541b3415041403163b961b9b3a9b3a5b1a575a471a491a380a354a143a1ba81ba51a031 box27789_11_gram15_run0_eq (box27789_11_gram15_run32_eq)

def box27789_11_gram15 : Tree 12 := .close 39 0x1063607276b17051618063b961b8b1a575a4508481938063607298b176b184b1b7a15471ba517051b7418541b3415041403163b961b9b3a9b3a5b1a575a471a491a380a354a143a1ba81ba51a031
private theorem box27789_11_gram15_checked : box27789_11_gram15.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box27789_11_gram15_run (by decide +kernel)

def box27789_11_gram11 : Tree 12 := .split 2 0x98b191a3 1 10 (148257866239367) box27789_11_gram12 box27789_11_gram15
private theorem box27789_11_gram11_checked : box27789_11_gram11.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box27789_11_gram11_run box27789_11_gram11_left_eq box27789_11_gram11_right_eq box27789_11_gram12_checked box27789_11_gram15_checked

def box27789_11_gram9 : Tree 12 := .split 7 0xb781439587a15471b1a591a571a4 3 10 (-49869501329612) box27789_11_gram10 box27789_11_gram11
private theorem box27789_11_gram9_checked : box27789_11_gram9.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box27789_11_gram9_run box27789_11_gram9_left_eq box27789_11_gram9_right_eq box27789_11_gram10_checked box27789_11_gram11_checked

private def box27789_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_11_gram8_right.bind (run row27789Orientation.signs 2 0xa1b5ba81))).map Grid.toRows)
private def box27789_11_gram16_run0 : Option (Grid 12) := box27789_11_gram16_run0Rows.map Grid.ofRows
private theorem box27789_11_gram16_run0_eq : (box27789_11_gram8_right.bind (run row27789Orientation.signs 2 0xa1b5ba81)) = box27789_11_gram16_run0 := by decide +kernel

private theorem box27789_11_gram16_run : box27789_11_gram8_right.bind (run row27789Orientation.signs 2 0xa1b5ba81) = box27789_11_gram16_run0 :=
  box27789_11_gram16_run0_eq

def box27789_11_gram16 : Tree 12 := .close 2 0xa1b5ba81
private theorem box27789_11_gram16_checked : box27789_11_gram16.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box27789_11_gram16_run (by decide +kernel)

def box27789_11_gram8 : Tree 12 := .split 2 0xa6b9ba81 1 10 (167041603046975) box27789_11_gram9 box27789_11_gram16
private theorem box27789_11_gram8_checked : box27789_11_gram8.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_11_gram8_run box27789_11_gram8_left_eq box27789_11_gram8_right_eq box27789_11_gram9_checked box27789_11_gram16_checked

def box27789_11_gram0 : Tree 12 := .split 6 0x61b8a395a175b184a093b741 1 10 (129474129431759) box27789_11_gram1 box27789_11_gram8
private theorem box27789_11_gram0_checked : box27789_11_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_11_start = true :=
  Tree.checkToFrom_split_eq box27789_11_gram0_run box27789_11_gram0_left_eq box27789_11_gram0_right_eq box27789_11_gram1_checked box27789_11_gram8_checked

def box27789_11 : CoherenceTree 12 := .box box27789_11_gram0

theorem box27789_11_checked : box27789_11.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27789_11_gram0)
    box27789_11_start_eq box27789_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
