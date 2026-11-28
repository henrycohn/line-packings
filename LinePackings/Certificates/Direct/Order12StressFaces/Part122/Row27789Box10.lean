module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27789_10_start : Option (Grid 12) := box27789_10_startRows.map Grid.ofRows
private theorem box27789_10_start_eq : (some (angleStart row27789Pattern row27789Cuts (207482242207841, 207851678114774))) = box27789_10_start := by decide +kernel

private def box27789_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_start.bind (run row27789Orientation.signs 5 0x61b8a395a175b184a093))).map Grid.toRows)
private def box27789_10_gram0_run0 : Option (Grid 12) := box27789_10_gram0_run0Rows.map Grid.ofRows
private theorem box27789_10_gram0_run0_eq : (box27789_10_start.bind (run row27789Orientation.signs 5 0x61b8a395a175b184a093)) = box27789_10_gram0_run0 := by decide +kernel

private theorem box27789_10_gram0_run : box27789_10_start.bind (run row27789Orientation.signs 5 0x61b8a395a175b184a093) = box27789_10_gram0_run0 :=
  box27789_10_gram0_run0_eq

private def box27789_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram0_run0 0 0 1 10 (129477731668083) false).map Grid.toRows)
private def box27789_10_gram0_left : Option (Grid 12) := box27789_10_gram0_leftRows.map Grid.ofRows
private theorem box27789_10_gram0_left_eq : splitChild? row27789Orientation.signs box27789_10_gram0_run0 0 0 1 10 (129477731668083) false = box27789_10_gram0_left := by decide +kernel

private def box27789_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram0_run0 0 0 1 10 (129477731668083) true).map Grid.toRows)
private def box27789_10_gram0_right : Option (Grid 12) := box27789_10_gram0_rightRows.map Grid.ofRows
private theorem box27789_10_gram0_right_eq : splitChild? row27789Orientation.signs box27789_10_gram0_run0 0 0 1 10 (129477731668083) true = box27789_10_gram0_right := by decide +kernel

private def box27789_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram0_left.bind (run row27789Orientation.signs 2 0x91a591a4))).map Grid.toRows)
private def box27789_10_gram1_run0 : Option (Grid 12) := box27789_10_gram1_run0Rows.map Grid.ofRows
private theorem box27789_10_gram1_run0_eq : (box27789_10_gram0_left.bind (run row27789Orientation.signs 2 0x91a591a4)) = box27789_10_gram1_run0 := by decide +kernel

private theorem box27789_10_gram1_run : box27789_10_gram0_left.bind (run row27789Orientation.signs 2 0x91a591a4) = box27789_10_gram1_run0 :=
  box27789_10_gram1_run0_eq

private def box27789_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram1_run0 0 0 1 10 (91454273992237) false).map Grid.toRows)
private def box27789_10_gram1_left : Option (Grid 12) := box27789_10_gram1_leftRows.map Grid.ofRows
private theorem box27789_10_gram1_left_eq : splitChild? row27789Orientation.signs box27789_10_gram1_run0 0 0 1 10 (91454273992237) false = box27789_10_gram1_left := by decide +kernel

private def box27789_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram1_run0 0 0 1 10 (91454273992237) true).map Grid.toRows)
private def box27789_10_gram1_right : Option (Grid 12) := box27789_10_gram1_rightRows.map Grid.ofRows
private theorem box27789_10_gram1_right_eq : splitChild? row27789Orientation.signs box27789_10_gram1_run0 0 0 1 10 (91454273992237) true = box27789_10_gram1_right := by decide +kernel

private def box27789_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram1_left.bind (run row27789Orientation.signs 8 0xa951a94191a5a19591a4a974975454a1))).map Grid.toRows)
private def box27789_10_gram2_run0 : Option (Grid 12) := box27789_10_gram2_run0Rows.map Grid.ofRows
private theorem box27789_10_gram2_run0_eq : (box27789_10_gram1_left.bind (run row27789Orientation.signs 8 0xa951a94191a5a19591a4a974975454a1)) = box27789_10_gram2_run0 := by decide +kernel

private theorem box27789_10_gram2_run : box27789_10_gram1_left.bind (run row27789Orientation.signs 8 0xa951a94191a5a19591a4a974975454a1) = box27789_10_gram2_run0 :=
  box27789_10_gram2_run0_eq

def box27789_10_gram2 : Tree 12 := .close 8 0xa951a94191a5a19591a4a974975454a1
private theorem box27789_10_gram2_checked : box27789_10_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27789_10_gram2_run (by decide +kernel)

private def box27789_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram1_right.bind (run row27789Orientation.signs 9 0xb7417395439585b471a497a154a1a091ba81))).map Grid.toRows)
private def box27789_10_gram3_run0 : Option (Grid 12) := box27789_10_gram3_run0Rows.map Grid.ofRows
private theorem box27789_10_gram3_run0_eq : (box27789_10_gram1_right.bind (run row27789Orientation.signs 9 0xb7417395439585b471a497a154a1a091ba81)) = box27789_10_gram3_run0 := by decide +kernel

private theorem box27789_10_gram3_run : box27789_10_gram1_right.bind (run row27789Orientation.signs 9 0xb7417395439585b471a497a154a1a091ba81) = box27789_10_gram3_run0 :=
  box27789_10_gram3_run0_eq

private def box27789_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram3_run0 0 0 3 10 (-51121752778724) false).map Grid.toRows)
private def box27789_10_gram3_left : Option (Grid 12) := box27789_10_gram3_leftRows.map Grid.ofRows
private theorem box27789_10_gram3_left_eq : splitChild? row27789Orientation.signs box27789_10_gram3_run0 0 0 3 10 (-51121752778724) false = box27789_10_gram3_left := by decide +kernel

private def box27789_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram3_run0 0 0 3 10 (-51121752778724) true).map Grid.toRows)
private def box27789_10_gram3_right : Option (Grid 12) := box27789_10_gram3_rightRows.map Grid.ofRows
private theorem box27789_10_gram3_right_eq : splitChild? row27789Orientation.signs box27789_10_gram3_run0 0 0 3 10 (-51121752778724) true = box27789_10_gram3_right := by decide +kernel

private def box27789_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram3_left.bind (run row27789Orientation.signs 32 0xa6717631a6906180a63061a9a683a08380636072a091a698709498a380a3a653765397a1a0319031403165b953a943a998a5739597a491a495a385a3a95397a153a9a39591a495a3a95373a1))).map Grid.toRows)
private def box27789_10_gram4_run0 : Option (Grid 12) := box27789_10_gram4_run0Rows.map Grid.ofRows
private theorem box27789_10_gram4_run0_eq : (box27789_10_gram3_left.bind (run row27789Orientation.signs 32 0xa6717631a6906180a63061a9a683a08380636072a091a698709498a380a3a653765397a1a0319031403165b953a943a998a5739597a491a495a385a3a95397a153a9a39591a495a3a95373a1)) = box27789_10_gram4_run0 := by decide +kernel

private def box27789_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram4_run0.bind (run row27789Orientation.signs 6 0xa6717631a6906180a63061a9))).map Grid.toRows)
private def box27789_10_gram4_run32 : Option (Grid 12) := box27789_10_gram4_run32Rows.map Grid.ofRows
private theorem box27789_10_gram4_run32_eq : (box27789_10_gram4_run0.bind (run row27789Orientation.signs 6 0xa6717631a6906180a63061a9)) = box27789_10_gram4_run32 := by decide +kernel

private theorem box27789_10_gram4_run : box27789_10_gram3_left.bind (run row27789Orientation.signs 38 0xa6717631a6906180a63061a9a683a08380636072a091a698709498a380a3a653765397a1a0319031403165b953a943a998a5739597a491a495a385a3a95397a153a9a39591a495a3a95373a1) = box27789_10_gram4_run32 :=
  run_from_eq row27789Orientation.signs 32 6 0xa6717631a6906180a63061a9a683a08380636072a091a698709498a380a3a653765397a1a0319031403165b953a943a998a5739597a491a495a385a3a95397a153a9a39591a495a3a95373a1 box27789_10_gram4_run0_eq (box27789_10_gram4_run32_eq)

def box27789_10_gram4 : Tree 12 := .close 38 0xa6717631a6906180a63061a9a683a08380636072a091a698709498a380a3a653765397a1a0319031403165b953a943a998a5739597a491a495a385a3a95397a153a9a39591a495a3a95373a1
private theorem box27789_10_gram4_checked : box27789_10_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27789_10_gram4_run (by decide +kernel)

private def box27789_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram3_right.bind (run row27789Orientation.signs 1 0xa683))).map Grid.toRows)
private def box27789_10_gram5_run0 : Option (Grid 12) := box27789_10_gram5_run0Rows.map Grid.ofRows
private theorem box27789_10_gram5_run0_eq : (box27789_10_gram3_right.bind (run row27789Orientation.signs 1 0xa683)) = box27789_10_gram5_run0 := by decide +kernel

private theorem box27789_10_gram5_run : box27789_10_gram3_right.bind (run row27789Orientation.signs 1 0xa683) = box27789_10_gram5_run0 :=
  box27789_10_gram5_run0_eq

private def box27789_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram5_run0 0 0 1 10 (110466002830160) false).map Grid.toRows)
private def box27789_10_gram5_left : Option (Grid 12) := box27789_10_gram5_leftRows.map Grid.ofRows
private theorem box27789_10_gram5_left_eq : splitChild? row27789Orientation.signs box27789_10_gram5_run0 0 0 1 10 (110466002830160) false = box27789_10_gram5_left := by decide +kernel

private def box27789_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram5_run0 0 0 1 10 (110466002830160) true).map Grid.toRows)
private def box27789_10_gram5_right : Option (Grid 12) := box27789_10_gram5_rightRows.map Grid.ofRows
private theorem box27789_10_gram5_right_eq : splitChild? row27789Orientation.signs box27789_10_gram5_run0 0 0 1 10 (110466002830160) true = box27789_10_gram5_right := by decide +kernel

private def box27789_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram5_left.bind (run row27789Orientation.signs 26 0x8063607276b1b7a1b751ba41703163b961b961a9a6b561b5b3a5b1a591a591a471a4b38480a36573765373a153a143a1ba41a031))).map Grid.toRows)
private def box27789_10_gram6_run0 : Option (Grid 12) := box27789_10_gram6_run0Rows.map Grid.ofRows
private theorem box27789_10_gram6_run0_eq : (box27789_10_gram5_left.bind (run row27789Orientation.signs 26 0x8063607276b1b7a1b751ba41703163b961b961a9a6b561b5b3a5b1a591a591a471a4b38480a36573765373a153a143a1ba41a031)) = box27789_10_gram6_run0 := by decide +kernel

private theorem box27789_10_gram6_run : box27789_10_gram5_left.bind (run row27789Orientation.signs 26 0x8063607276b1b7a1b751ba41703163b961b961a9a6b561b5b3a5b1a591a591a471a4b38480a36573765373a153a143a1ba41a031) = box27789_10_gram6_run0 :=
  box27789_10_gram6_run0_eq

def box27789_10_gram6 : Tree 12 := .close 26 0x8063607276b1b7a1b751ba41703163b961b961a9a6b561b5b3a5b1a591a591a471a4b38480a36573765373a153a143a1ba41a031
private theorem box27789_10_gram6_checked : box27789_10_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27789_10_gram6_run (by decide +kernel)

private def box27789_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram5_right.bind (run row27789Orientation.signs 13 0x6083806360727031765373a1534175a471a480a354a143a1a031))).map Grid.toRows)
private def box27789_10_gram7_run0 : Option (Grid 12) := box27789_10_gram7_run0Rows.map Grid.ofRows
private theorem box27789_10_gram7_run0_eq : (box27789_10_gram5_right.bind (run row27789Orientation.signs 13 0x6083806360727031765373a1534175a471a480a354a143a1a031)) = box27789_10_gram7_run0 := by decide +kernel

private theorem box27789_10_gram7_run : box27789_10_gram5_right.bind (run row27789Orientation.signs 13 0x6083806360727031765373a1534175a471a480a354a143a1a031) = box27789_10_gram7_run0 :=
  box27789_10_gram7_run0_eq

def box27789_10_gram7 : Tree 12 := .close 13 0x6083806360727031765373a1534175a471a480a354a143a1a031
private theorem box27789_10_gram7_checked : box27789_10_gram7.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box27789_10_gram7_run (by decide +kernel)

def box27789_10_gram5 : Tree 12 := .split 1 0xa683 1 10 (110466002830160) box27789_10_gram6 box27789_10_gram7
private theorem box27789_10_gram5_checked : box27789_10_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27789_10_gram5_run box27789_10_gram5_left_eq box27789_10_gram5_right_eq box27789_10_gram6_checked box27789_10_gram7_checked

def box27789_10_gram3 : Tree 12 := .split 9 0xb7417395439585b471a497a154a1a091ba81 3 10 (-51121752778724) box27789_10_gram4 box27789_10_gram5
private theorem box27789_10_gram3_checked : box27789_10_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27789_10_gram3_run box27789_10_gram3_left_eq box27789_10_gram3_right_eq box27789_10_gram4_checked box27789_10_gram5_checked

def box27789_10_gram1 : Tree 12 := .split 2 0x91a591a4 1 10 (91454273992237) box27789_10_gram2 box27789_10_gram3
private theorem box27789_10_gram1_checked : box27789_10_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27789_10_gram1_run box27789_10_gram1_left_eq box27789_10_gram1_right_eq box27789_10_gram2_checked box27789_10_gram3_checked

private def box27789_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram0_right.bind (run row27789Orientation.signs 1 0xba81))).map Grid.toRows)
private def box27789_10_gram8_run0 : Option (Grid 12) := box27789_10_gram8_run0Rows.map Grid.ofRows
private theorem box27789_10_gram8_run0_eq : (box27789_10_gram0_right.bind (run row27789Orientation.signs 1 0xba81)) = box27789_10_gram8_run0 := by decide +kernel

private theorem box27789_10_gram8_run : box27789_10_gram0_right.bind (run row27789Orientation.signs 1 0xba81) = box27789_10_gram8_run0 :=
  box27789_10_gram8_run0_eq

private def box27789_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram8_run0 0 0 1 10 (167501189343929) false).map Grid.toRows)
private def box27789_10_gram8_left : Option (Grid 12) := box27789_10_gram8_leftRows.map Grid.ofRows
private theorem box27789_10_gram8_left_eq : splitChild? row27789Orientation.signs box27789_10_gram8_run0 0 0 1 10 (167501189343929) false = box27789_10_gram8_left := by decide +kernel

private def box27789_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram8_run0 0 0 1 10 (167501189343929) true).map Grid.toRows)
private def box27789_10_gram8_right : Option (Grid 12) := box27789_10_gram8_rightRows.map Grid.ofRows
private theorem box27789_10_gram8_right_eq : splitChild? row27789Orientation.signs box27789_10_gram8_run0 0 0 1 10 (167501189343929) true = box27789_10_gram8_right := by decide +kernel

private def box27789_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram8_left.bind (run row27789Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box27789_10_gram9_run0 : Option (Grid 12) := box27789_10_gram9_run0Rows.map Grid.ofRows
private theorem box27789_10_gram9_run0_eq : (box27789_10_gram8_left.bind (run row27789Orientation.signs 1 0xb1a5)) = box27789_10_gram9_run0 := by decide +kernel

private theorem box27789_10_gram9_run : box27789_10_gram8_left.bind (run row27789Orientation.signs 1 0xb1a5) = box27789_10_gram9_run0 :=
  box27789_10_gram9_run0_eq

private def box27789_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram9_run0 0 0 3 10 (-51121752778724) false).map Grid.toRows)
private def box27789_10_gram9_left : Option (Grid 12) := box27789_10_gram9_leftRows.map Grid.ofRows
private theorem box27789_10_gram9_left_eq : splitChild? row27789Orientation.signs box27789_10_gram9_run0 0 0 3 10 (-51121752778724) false = box27789_10_gram9_left := by decide +kernel

private def box27789_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram9_run0 0 0 3 10 (-51121752778724) true).map Grid.toRows)
private def box27789_10_gram9_right : Option (Grid 12) := box27789_10_gram9_rightRows.map Grid.ofRows
private theorem box27789_10_gram9_right_eq : splitChild? row27789Orientation.signs box27789_10_gram9_run0 0 0 3 10 (-51121752778724) true = box27789_10_gram9_right := by decide +kernel

private def box27789_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram9_left.bind (run row27789Orientation.signs 22 0x70627051503153a960a950a971a476a395a3a683a9537351a6b963b9b3a953a9b3a8a693a093a95373a1a031))).map Grid.toRows)
private def box27789_10_gram10_run0 : Option (Grid 12) := box27789_10_gram10_run0Rows.map Grid.ofRows
private theorem box27789_10_gram10_run0_eq : (box27789_10_gram9_left.bind (run row27789Orientation.signs 22 0x70627051503153a960a950a971a476a395a3a683a9537351a6b963b9b3a953a9b3a8a693a093a95373a1a031)) = box27789_10_gram10_run0 := by decide +kernel

private theorem box27789_10_gram10_run : box27789_10_gram9_left.bind (run row27789Orientation.signs 22 0x70627051503153a960a950a971a476a395a3a683a9537351a6b963b9b3a953a9b3a8a693a093a95373a1a031) = box27789_10_gram10_run0 :=
  box27789_10_gram10_run0_eq

def box27789_10_gram10 : Tree 12 := .close 22 0x70627051503153a960a950a971a476a395a3a683a9537351a6b963b9b3a953a9b3a8a693a093a95373a1a031
private theorem box27789_10_gram10_checked : box27789_10_gram10.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box27789_10_gram10_run (by decide +kernel)

private def box27789_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram9_right.bind (run row27789Orientation.signs 1 0xa693))).map Grid.toRows)
private def box27789_10_gram11_run0 : Option (Grid 12) := box27789_10_gram11_run0Rows.map Grid.ofRows
private theorem box27789_10_gram11_run0_eq : (box27789_10_gram9_right.bind (run row27789Orientation.signs 1 0xa693)) = box27789_10_gram11_run0 := by decide +kernel

private theorem box27789_10_gram11_run : box27789_10_gram9_right.bind (run row27789Orientation.signs 1 0xa693) = box27789_10_gram11_run0 :=
  box27789_10_gram11_run0_eq

private def box27789_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram11_run0 0 0 1 10 (148489460506006) false).map Grid.toRows)
private def box27789_10_gram11_left : Option (Grid 12) := box27789_10_gram11_leftRows.map Grid.ofRows
private theorem box27789_10_gram11_left_eq : splitChild? row27789Orientation.signs box27789_10_gram11_run0 0 0 1 10 (148489460506006) false = box27789_10_gram11_left := by decide +kernel

private def box27789_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram11_run0 0 0 1 10 (148489460506006) true).map Grid.toRows)
private def box27789_10_gram11_right : Option (Grid 12) := box27789_10_gram11_rightRows.map Grid.ofRows
private theorem box27789_10_gram11_right_eq : splitChild? row27789Orientation.signs box27789_10_gram11_run0 0 0 1 10 (148489460506006) true = box27789_10_gram11_right := by decide +kernel

private def box27789_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram11_left.bind (run row27789Orientation.signs 10 0xb78187a175a1a091b741504191a5439571a454a1))).map Grid.toRows)
private def box27789_10_gram12_run0 : Option (Grid 12) := box27789_10_gram12_run0Rows.map Grid.ofRows
private theorem box27789_10_gram12_run0_eq : (box27789_10_gram11_left.bind (run row27789Orientation.signs 10 0xb78187a175a1a091b741504191a5439571a454a1)) = box27789_10_gram12_run0 := by decide +kernel

private theorem box27789_10_gram12_run : box27789_10_gram11_left.bind (run row27789Orientation.signs 10 0xb78187a175a1a091b741504191a5439571a454a1) = box27789_10_gram12_run0 :=
  box27789_10_gram12_run0_eq

private def box27789_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram12_run0 0 0 3 10 (-37763735821487) false).map Grid.toRows)
private def box27789_10_gram12_left : Option (Grid 12) := box27789_10_gram12_leftRows.map Grid.ofRows
private theorem box27789_10_gram12_left_eq : splitChild? row27789Orientation.signs box27789_10_gram12_run0 0 0 3 10 (-37763735821487) false = box27789_10_gram12_left := by decide +kernel

private def box27789_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_10_gram12_run0 0 0 3 10 (-37763735821487) true).map Grid.toRows)
private def box27789_10_gram12_right : Option (Grid 12) := box27789_10_gram12_rightRows.map Grid.ofRows
private theorem box27789_10_gram12_right_eq : splitChild? row27789Orientation.signs box27789_10_gram12_run0 0 0 3 10 (-37763735821487) true = box27789_10_gram12_right := by decide +kernel

private def box27789_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram12_left.bind (run row27789Orientation.signs 32 0xa6717631a6906180a630762061a960a97395a6b3ba93a0838063a953607276b1a0917051974190315031a6b963b961b9b3a953a9b3a891a380a350a3a95373a1a031))).map Grid.toRows)
private def box27789_10_gram13_run0 : Option (Grid 12) := box27789_10_gram13_run0Rows.map Grid.ofRows
private theorem box27789_10_gram13_run0_eq : (box27789_10_gram12_left.bind (run row27789Orientation.signs 32 0xa6717631a6906180a630762061a960a97395a6b3ba93a0838063a953607276b1a0917051974190315031a6b963b961b9b3a953a9b3a891a380a350a3a95373a1a031)) = box27789_10_gram13_run0 := by decide +kernel

private def box27789_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram13_run0.bind (run row27789Orientation.signs 1 0xa671))).map Grid.toRows)
private def box27789_10_gram13_run32 : Option (Grid 12) := box27789_10_gram13_run32Rows.map Grid.ofRows
private theorem box27789_10_gram13_run32_eq : (box27789_10_gram13_run0.bind (run row27789Orientation.signs 1 0xa671)) = box27789_10_gram13_run32 := by decide +kernel

private theorem box27789_10_gram13_run : box27789_10_gram12_left.bind (run row27789Orientation.signs 33 0xa6717631a6906180a630762061a960a97395a6b3ba93a0838063a953607276b1a0917051974190315031a6b963b961b9b3a953a9b3a891a380a350a3a95373a1a031) = box27789_10_gram13_run32 :=
  run_from_eq row27789Orientation.signs 32 1 0xa6717631a6906180a630762061a960a97395a6b3ba93a0838063a953607276b1a0917051974190315031a6b963b961b9b3a953a9b3a891a380a350a3a95373a1a031 box27789_10_gram13_run0_eq (box27789_10_gram13_run32_eq)

def box27789_10_gram13 : Tree 12 := .close 33 0xa6717631a6906180a630762061a960a97395a6b3ba93a0838063a953607276b1a0917051974190315031a6b963b961b9b3a953a9b3a891a380a350a3a95373a1a031
private theorem box27789_10_gram13_checked : box27789_10_gram13.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27789_10_gram13_run (by decide +kernel)

private def box27789_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram12_right.bind (run row27789Orientation.signs 14 0xa074706276b170514031612061b950a991a360a350a3a68343a1a031))).map Grid.toRows)
private def box27789_10_gram14_run0 : Option (Grid 12) := box27789_10_gram14_run0Rows.map Grid.ofRows
private theorem box27789_10_gram14_run0_eq : (box27789_10_gram12_right.bind (run row27789Orientation.signs 14 0xa074706276b170514031612061b950a991a360a350a3a68343a1a031)) = box27789_10_gram14_run0 := by decide +kernel

private theorem box27789_10_gram14_run : box27789_10_gram12_right.bind (run row27789Orientation.signs 14 0xa074706276b170514031612061b950a991a360a350a3a68343a1a031) = box27789_10_gram14_run0 :=
  box27789_10_gram14_run0_eq

def box27789_10_gram14 : Tree 12 := .close 14 0xa074706276b170514031612061b950a991a360a350a3a68343a1a031
private theorem box27789_10_gram14_checked : box27789_10_gram14.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box27789_10_gram14_run (by decide +kernel)

def box27789_10_gram12 : Tree 12 := .split 10 0xb78187a175a1a091b741504191a5439571a454a1 3 10 (-37763735821487) box27789_10_gram13 box27789_10_gram14
private theorem box27789_10_gram12_checked : box27789_10_gram12.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box27789_10_gram12_run box27789_10_gram12_left_eq box27789_10_gram12_right_eq box27789_10_gram13_checked box27789_10_gram14_checked

private def box27789_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram11_right.bind (run row27789Orientation.signs 32 0x706276a170516031a6906180a63050a3a0638063a072607276b1b7a17051b74163b961b9b1a575a450a35471ba51a051b3415041a6b9b3a971a491a380a354a143a1ba81a031))).map Grid.toRows)
private def box27789_10_gram15_run0 : Option (Grid 12) := box27789_10_gram15_run0Rows.map Grid.ofRows
private theorem box27789_10_gram15_run0_eq : (box27789_10_gram11_right.bind (run row27789Orientation.signs 32 0x706276a170516031a6906180a63050a3a0638063a072607276b1b7a17051b74163b961b9b1a575a450a35471ba51a051b3415041a6b9b3a971a491a380a354a143a1ba81a031)) = box27789_10_gram15_run0 := by decide +kernel

private def box27789_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram15_run0.bind (run row27789Orientation.signs 3 0x706276a17051))).map Grid.toRows)
private def box27789_10_gram15_run32 : Option (Grid 12) := box27789_10_gram15_run32Rows.map Grid.ofRows
private theorem box27789_10_gram15_run32_eq : (box27789_10_gram15_run0.bind (run row27789Orientation.signs 3 0x706276a17051)) = box27789_10_gram15_run32 := by decide +kernel

private theorem box27789_10_gram15_run : box27789_10_gram11_right.bind (run row27789Orientation.signs 35 0x706276a170516031a6906180a63050a3a0638063a072607276b1b7a17051b74163b961b9b1a575a450a35471ba51a051b3415041a6b9b3a971a491a380a354a143a1ba81a031) = box27789_10_gram15_run32 :=
  run_from_eq row27789Orientation.signs 32 3 0x706276a170516031a6906180a63050a3a0638063a072607276b1b7a17051b74163b961b9b1a575a450a35471ba51a051b3415041a6b9b3a971a491a380a354a143a1ba81a031 box27789_10_gram15_run0_eq (box27789_10_gram15_run32_eq)

def box27789_10_gram15 : Tree 12 := .close 35 0x706276a170516031a6906180a63050a3a0638063a072607276b1b7a17051b74163b961b9b1a575a450a35471ba51a051b3415041a6b9b3a971a491a380a354a143a1ba81a031
private theorem box27789_10_gram15_checked : box27789_10_gram15.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box27789_10_gram15_run (by decide +kernel)

def box27789_10_gram11 : Tree 12 := .split 1 0xa693 1 10 (148489460506006) box27789_10_gram12 box27789_10_gram15
private theorem box27789_10_gram11_checked : box27789_10_gram11.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box27789_10_gram11_run box27789_10_gram11_left_eq box27789_10_gram11_right_eq box27789_10_gram12_checked box27789_10_gram15_checked

def box27789_10_gram9 : Tree 12 := .split 1 0xb1a5 3 10 (-51121752778724) box27789_10_gram10 box27789_10_gram11
private theorem box27789_10_gram9_checked : box27789_10_gram9.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box27789_10_gram9_run box27789_10_gram9_left_eq box27789_10_gram9_right_eq box27789_10_gram10_checked box27789_10_gram11_checked

private def box27789_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_10_gram8_right.bind (run row27789Orientation.signs 2 0xa1b5ba81))).map Grid.toRows)
private def box27789_10_gram16_run0 : Option (Grid 12) := box27789_10_gram16_run0Rows.map Grid.ofRows
private theorem box27789_10_gram16_run0_eq : (box27789_10_gram8_right.bind (run row27789Orientation.signs 2 0xa1b5ba81)) = box27789_10_gram16_run0 := by decide +kernel

private theorem box27789_10_gram16_run : box27789_10_gram8_right.bind (run row27789Orientation.signs 2 0xa1b5ba81) = box27789_10_gram16_run0 :=
  box27789_10_gram16_run0_eq

def box27789_10_gram16 : Tree 12 := .close 2 0xa1b5ba81
private theorem box27789_10_gram16_checked : box27789_10_gram16.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27789_10_gram16_run (by decide +kernel)

def box27789_10_gram8 : Tree 12 := .split 1 0xba81 1 10 (167501189343929) box27789_10_gram9 box27789_10_gram16
private theorem box27789_10_gram8_checked : box27789_10_gram8.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_10_gram8_run box27789_10_gram8_left_eq box27789_10_gram8_right_eq box27789_10_gram9_checked box27789_10_gram16_checked

def box27789_10_gram0 : Tree 12 := .split 5 0x61b8a395a175b184a093 1 10 (129477731668083) box27789_10_gram1 box27789_10_gram8
private theorem box27789_10_gram0_checked : box27789_10_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_10_start = true :=
  Tree.checkToFrom_split_eq box27789_10_gram0_run box27789_10_gram0_left_eq box27789_10_gram0_right_eq box27789_10_gram1_checked box27789_10_gram8_checked

def box27789_10 : CoherenceTree 12 := .box box27789_10_gram0

theorem box27789_10_checked : box27789_10.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27789_10_gram0)
    box27789_10_start_eq box27789_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
