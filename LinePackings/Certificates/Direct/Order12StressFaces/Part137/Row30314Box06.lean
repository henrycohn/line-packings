module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30314_6_start : Option (Grid 12) := box30314_6_startRows.map Grid.ofRows
private theorem box30314_6_start_eq : (some (angleStart row30314Pattern row30314Cuts (206004498580110, 206373934487043))) = box30314_6_start := by decide +kernel

private theorem box30314_6_gram0_run : box30314_6_start.bind (run row30314Orientation.signs 0 0x0) = box30314_6_start :=
  run_from_zero row30314Orientation.signs 0 box30314_6_start

private def box30314_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_start 0 0 8 9 (113065928756824) false).map Grid.toRows)
private def box30314_6_gram0_left : Option (Grid 12) := box30314_6_gram0_leftRows.map Grid.ofRows
private theorem box30314_6_gram0_left_eq : splitChild? row30314Orientation.signs box30314_6_start 0 0 8 9 (113065928756824) false = box30314_6_gram0_left := by decide +kernel

private def box30314_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_start 0 0 8 9 (113065928756824) true).map Grid.toRows)
private def box30314_6_gram0_right : Option (Grid 12) := box30314_6_gram0_rightRows.map Grid.ofRows
private theorem box30314_6_gram0_right_eq : splitChild? row30314Orientation.signs box30314_6_start 0 0 8 9 (113065928756824) true = box30314_6_gram0_right := by decide +kernel

private def box30314_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram0_left.bind (run row30314Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30314_6_gram1_run0 : Option (Grid 12) := box30314_6_gram1_run0Rows.map Grid.ofRows
private theorem box30314_6_gram1_run0_eq : (box30314_6_gram0_left.bind (run row30314Orientation.signs 1 0xb498)) = box30314_6_gram1_run0 := by decide +kernel

private theorem box30314_6_gram1_run : box30314_6_gram0_left.bind (run row30314Orientation.signs 1 0xb498) = box30314_6_gram1_run0 :=
  box30314_6_gram1_run0_eq

private def box30314_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram1_run0 0 0 9 10 (115294288355272) false).map Grid.toRows)
private def box30314_6_gram1_left : Option (Grid 12) := box30314_6_gram1_leftRows.map Grid.ofRows
private theorem box30314_6_gram1_left_eq : splitChild? row30314Orientation.signs box30314_6_gram1_run0 0 0 9 10 (115294288355272) false = box30314_6_gram1_left := by decide +kernel

private def box30314_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram1_run0 0 0 9 10 (115294288355272) true).map Grid.toRows)
private def box30314_6_gram1_right : Option (Grid 12) := box30314_6_gram1_rightRows.map Grid.ofRows
private theorem box30314_6_gram1_right_eq : splitChild? row30314Orientation.signs box30314_6_gram1_run0 0 0 9 10 (115294288355272) true = box30314_6_gram1_right := by decide +kernel

private def box30314_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram1_left.bind (run row30314Orientation.signs 3 0x75a991a5a295))).map Grid.toRows)
private def box30314_6_gram2_run0 : Option (Grid 12) := box30314_6_gram2_run0Rows.map Grid.ofRows
private theorem box30314_6_gram2_run0_eq : (box30314_6_gram1_left.bind (run row30314Orientation.signs 3 0x75a991a5a295)) = box30314_6_gram2_run0 := by decide +kernel

private theorem box30314_6_gram2_run : box30314_6_gram1_left.bind (run row30314Orientation.signs 3 0x75a991a5a295) = box30314_6_gram2_run0 :=
  box30314_6_gram2_run0_eq

private def box30314_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram2_run0 0 0 8 9 (66565018421401) false).map Grid.toRows)
private def box30314_6_gram2_left : Option (Grid 12) := box30314_6_gram2_leftRows.map Grid.ofRows
private theorem box30314_6_gram2_left_eq : splitChild? row30314Orientation.signs box30314_6_gram2_run0 0 0 8 9 (66565018421401) false = box30314_6_gram2_left := by decide +kernel

private def box30314_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram2_run0 0 0 8 9 (66565018421401) true).map Grid.toRows)
private def box30314_6_gram2_right : Option (Grid 12) := box30314_6_gram2_rightRows.map Grid.ofRows
private theorem box30314_6_gram2_right_eq : splitChild? row30314Orientation.signs box30314_6_gram2_run0 0 0 8 9 (66565018421401) true = box30314_6_gram2_right := by decide +kernel

private def box30314_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram2_left.bind (run row30314Orientation.signs 32 0xb498219882b6b25186a9219882b6b251b598219882b6b296829598b4b1948194b49898b4b49898b491a49154b498549898b496a8b49898b4b49898b454b8b498))).map Grid.toRows)
private def box30314_6_gram3_run0 : Option (Grid 12) := box30314_6_gram3_run0Rows.map Grid.ofRows
private theorem box30314_6_gram3_run0_eq : (box30314_6_gram2_left.bind (run row30314Orientation.signs 32 0xb498219882b6b25186a9219882b6b251b598219882b6b296829598b4b1948194b49898b4b49898b491a49154b498549898b496a8b49898b4b49898b454b8b498)) = box30314_6_gram3_run0 := by decide +kernel

private theorem box30314_6_gram3_run : box30314_6_gram2_left.bind (run row30314Orientation.signs 32 0xb498219882b6b25186a9219882b6b251b598219882b6b296829598b4b1948194b49898b4b49898b491a49154b498549898b496a8b49898b4b49898b454b8b498) = box30314_6_gram3_run0 :=
  box30314_6_gram3_run0_eq

private def box30314_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram3_run0 0 0 9 10 (69907557819072) false).map Grid.toRows)
private def box30314_6_gram3_left : Option (Grid 12) := box30314_6_gram3_leftRows.map Grid.ofRows
private theorem box30314_6_gram3_left_eq : splitChild? row30314Orientation.signs box30314_6_gram3_run0 0 0 9 10 (69907557819072) false = box30314_6_gram3_left := by decide +kernel

private def box30314_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram3_run0 0 0 9 10 (69907557819072) true).map Grid.toRows)
private def box30314_6_gram3_right : Option (Grid 12) := box30314_6_gram3_rightRows.map Grid.ofRows
private theorem box30314_6_gram3_right_eq : splitChild? row30314Orientation.signs box30314_6_gram3_run0 0 0 9 10 (69907557819072) true = box30314_6_gram3_right := by decide +kernel

private def box30314_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram3_left.bind (run row30314Orientation.signs 4 0x91a891a5a19591a4))).map Grid.toRows)
private def box30314_6_gram4_run0 : Option (Grid 12) := box30314_6_gram4_run0Rows.map Grid.ofRows
private theorem box30314_6_gram4_run0_eq : (box30314_6_gram3_left.bind (run row30314Orientation.signs 4 0x91a891a5a19591a4)) = box30314_6_gram4_run0 := by decide +kernel

private theorem box30314_6_gram4_run : box30314_6_gram3_left.bind (run row30314Orientation.signs 4 0x91a891a5a19591a4) = box30314_6_gram4_run0 :=
  box30314_6_gram4_run0_eq

def box30314_6_gram4 : Tree 12 := .close 4 0x91a891a5a19591a4
private theorem box30314_6_gram4_checked : box30314_6_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box30314_6_gram4_run (by decide +kernel)

private def box30314_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram3_right.bind (run row30314Orientation.signs 21 0x9284829142515498219882b6b29698b491a4b25186a996a8b598b498a498219882b698b4b1948194b251))).map Grid.toRows)
private def box30314_6_gram5_run0 : Option (Grid 12) := box30314_6_gram5_run0Rows.map Grid.ofRows
private theorem box30314_6_gram5_run0_eq : (box30314_6_gram3_right.bind (run row30314Orientation.signs 21 0x9284829142515498219882b6b29698b491a4b25186a996a8b598b498a498219882b698b4b1948194b251)) = box30314_6_gram5_run0 := by decide +kernel

private theorem box30314_6_gram5_run : box30314_6_gram3_right.bind (run row30314Orientation.signs 21 0x9284829142515498219882b6b29698b491a4b25186a996a8b598b498a498219882b698b4b1948194b251) = box30314_6_gram5_run0 :=
  box30314_6_gram5_run0_eq

def box30314_6_gram5 : Tree 12 := .close 21 0x9284829142515498219882b6b29698b491a4b25186a996a8b598b498a498219882b698b4b1948194b251
private theorem box30314_6_gram5_checked : box30314_6_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box30314_6_gram5_run (by decide +kernel)

def box30314_6_gram3 : Tree 12 := .split 32 0xb498219882b6b25186a9219882b6b251b598219882b6b296829598b4b1948194b49898b4b49898b491a49154b498549898b496a8b49898b4b49898b454b8b498 9 10 (69907557819072) box30314_6_gram4 box30314_6_gram5
private theorem box30314_6_gram3_checked : box30314_6_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box30314_6_gram3_run box30314_6_gram3_left_eq box30314_6_gram3_right_eq box30314_6_gram4_checked box30314_6_gram5_checked

private def box30314_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram2_right.bind (run row30314Orientation.signs 5 0x64b886a9b49882958194))).map Grid.toRows)
private def box30314_6_gram6_run0 : Option (Grid 12) := box30314_6_gram6_run0Rows.map Grid.ofRows
private theorem box30314_6_gram6_run0_eq : (box30314_6_gram2_right.bind (run row30314Orientation.signs 5 0x64b886a9b49882958194)) = box30314_6_gram6_run0 := by decide +kernel

private theorem box30314_6_gram6_run : box30314_6_gram2_right.bind (run row30314Orientation.signs 5 0x64b886a9b49882958194) = box30314_6_gram6_run0 :=
  box30314_6_gram6_run0_eq

private def box30314_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram6_run0 0 0 9 10 (69907557819072) false).map Grid.toRows)
private def box30314_6_gram6_left : Option (Grid 12) := box30314_6_gram6_leftRows.map Grid.ofRows
private theorem box30314_6_gram6_left_eq : splitChild? row30314Orientation.signs box30314_6_gram6_run0 0 0 9 10 (69907557819072) false = box30314_6_gram6_left := by decide +kernel

private def box30314_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram6_run0 0 0 9 10 (69907557819072) true).map Grid.toRows)
private def box30314_6_gram6_right : Option (Grid 12) := box30314_6_gram6_rightRows.map Grid.ofRows
private theorem box30314_6_gram6_right_eq : splitChild? row30314Orientation.signs box30314_6_gram6_run0 0 0 9 10 (69907557819072) true = box30314_6_gram6_right := by decide +kernel

private def box30314_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram6_left.bind (run row30314Orientation.signs 30 0xb86486a2b4928672647287a192a172a142a18791a4917491829172914271a251925142b971a921a982b6b2a672a591a571a5a295a195719591a4ba94))).map Grid.toRows)
private def box30314_6_gram7_run0 : Option (Grid 12) := box30314_6_gram7_run0Rows.map Grid.ofRows
private theorem box30314_6_gram7_run0_eq : (box30314_6_gram6_left.bind (run row30314Orientation.signs 30 0xb86486a2b4928672647287a192a172a142a18791a4917491829172914271a251925142b971a921a982b6b2a672a591a571a5a295a195719591a4ba94)) = box30314_6_gram7_run0 := by decide +kernel

private theorem box30314_6_gram7_run : box30314_6_gram6_left.bind (run row30314Orientation.signs 30 0xb86486a2b4928672647287a192a172a142a18791a4917491829172914271a251925142b971a921a982b6b2a672a591a571a5a295a195719591a4ba94) = box30314_6_gram7_run0 :=
  box30314_6_gram7_run0_eq

def box30314_6_gram7 : Tree 12 := .close 30 0xb86486a2b4928672647287a192a172a142a18791a4917491829172914271a251925142b971a921a982b6b2a672a591a571a5a295a195719591a4ba94
private theorem box30314_6_gram7_checked : box30314_6_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box30314_6_gram7_run (by decide +kernel)

private def box30314_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram6_right.bind (run row30314Orientation.signs 7 0x42b9b29696a464b882a686a964a9))).map Grid.toRows)
private def box30314_6_gram8_run0 : Option (Grid 12) := box30314_6_gram8_run0Rows.map Grid.ofRows
private theorem box30314_6_gram8_run0_eq : (box30314_6_gram6_right.bind (run row30314Orientation.signs 7 0x42b9b29696a464b882a686a964a9)) = box30314_6_gram8_run0 := by decide +kernel

private theorem box30314_6_gram8_run : box30314_6_gram6_right.bind (run row30314Orientation.signs 7 0x42b9b29696a464b882a686a964a9) = box30314_6_gram8_run0 :=
  box30314_6_gram8_run0_eq

private def box30314_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram8_run0 0 0 8 9 (89815473589112) false).map Grid.toRows)
private def box30314_6_gram8_left : Option (Grid 12) := box30314_6_gram8_leftRows.map Grid.ofRows
private theorem box30314_6_gram8_left_eq : splitChild? row30314Orientation.signs box30314_6_gram8_run0 0 0 8 9 (89815473589112) false = box30314_6_gram8_left := by decide +kernel

private def box30314_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram8_run0 0 0 8 9 (89815473589112) true).map Grid.toRows)
private def box30314_6_gram8_right : Option (Grid 12) := box30314_6_gram8_rightRows.map Grid.ofRows
private theorem box30314_6_gram8_right_eq : splitChild? row30314Orientation.signs box30314_6_gram8_run0 0 0 8 9 (89815473589112) true = box30314_6_gram8_right := by decide +kernel

private def box30314_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram8_left.bind (run row30314Orientation.signs 3 0x549854b8b498))).map Grid.toRows)
private def box30314_6_gram9_run0 : Option (Grid 12) := box30314_6_gram9_run0Rows.map Grid.ofRows
private theorem box30314_6_gram9_run0_eq : (box30314_6_gram8_left.bind (run row30314Orientation.signs 3 0x549854b8b498)) = box30314_6_gram9_run0 := by decide +kernel

private theorem box30314_6_gram9_run : box30314_6_gram8_left.bind (run row30314Orientation.signs 3 0x549854b8b498) = box30314_6_gram9_run0 :=
  box30314_6_gram9_run0_eq

private def box30314_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram9_run0 0 0 9 10 (92600923087172) false).map Grid.toRows)
private def box30314_6_gram9_left : Option (Grid 12) := box30314_6_gram9_leftRows.map Grid.ofRows
private theorem box30314_6_gram9_left_eq : splitChild? row30314Orientation.signs box30314_6_gram9_run0 0 0 9 10 (92600923087172) false = box30314_6_gram9_left := by decide +kernel

private def box30314_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram9_run0 0 0 9 10 (92600923087172) true).map Grid.toRows)
private def box30314_6_gram9_right : Option (Grid 12) := box30314_6_gram9_rightRows.map Grid.ofRows
private theorem box30314_6_gram9_right_eq : splitChild? row30314Orientation.signs box30314_6_gram9_run0 0 0 9 10 (92600923087172) true = box30314_6_gram9_right := by decide +kernel

private def box30314_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram9_left.bind (run row30314Orientation.signs 15 0x82b6b2a6ba94b294a2948294425154a921a9a49842a691a5a295a19591a4))).map Grid.toRows)
private def box30314_6_gram10_run0 : Option (Grid 12) := box30314_6_gram10_run0Rows.map Grid.ofRows
private theorem box30314_6_gram10_run0_eq : (box30314_6_gram9_left.bind (run row30314Orientation.signs 15 0x82b6b2a6ba94b294a2948294425154a921a9a49842a691a5a295a19591a4)) = box30314_6_gram10_run0 := by decide +kernel

private theorem box30314_6_gram10_run : box30314_6_gram9_left.bind (run row30314Orientation.signs 15 0x82b6b2a6ba94b294a2948294425154a921a9a49842a691a5a295a19591a4) = box30314_6_gram10_run0 :=
  box30314_6_gram10_run0_eq

def box30314_6_gram10 : Tree 12 := .close 15 0x82b6b2a6ba94b294a2948294425154a921a9a49842a691a5a295a19591a4
private theorem box30314_6_gram10_checked : box30314_6_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box30314_6_gram10_run (by decide +kernel)

private def box30314_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram9_right.bind (run row30314Orientation.signs 23 0x21949284918491828152984242514298219882b6b29696a4b2948294425164b8219882a642a686a964a954a991a4))).map Grid.toRows)
private def box30314_6_gram11_run0 : Option (Grid 12) := box30314_6_gram11_run0Rows.map Grid.ofRows
private theorem box30314_6_gram11_run0_eq : (box30314_6_gram9_right.bind (run row30314Orientation.signs 23 0x21949284918491828152984242514298219882b6b29696a4b2948294425164b8219882a642a686a964a954a991a4)) = box30314_6_gram11_run0 := by decide +kernel

private theorem box30314_6_gram11_run : box30314_6_gram9_right.bind (run row30314Orientation.signs 23 0x21949284918491828152984242514298219882b6b29696a4b2948294425164b8219882a642a686a964a954a991a4) = box30314_6_gram11_run0 :=
  box30314_6_gram11_run0_eq

def box30314_6_gram11 : Tree 12 := .close 23 0x21949284918491828152984242514298219882b6b29696a4b2948294425164b8219882a642a686a964a954a991a4
private theorem box30314_6_gram11_checked : box30314_6_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box30314_6_gram11_run (by decide +kernel)

def box30314_6_gram9 : Tree 12 := .split 3 0x549854b8b498 9 10 (92600923087172) box30314_6_gram10 box30314_6_gram11
private theorem box30314_6_gram9_checked : box30314_6_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box30314_6_gram9_run box30314_6_gram9_left_eq box30314_6_gram9_right_eq box30314_6_gram10_checked box30314_6_gram11_checked

private def box30314_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram8_right.bind (run row30314Orientation.signs 18 0x918491828152825182b62185b298219882a68294425142b986a954b8b498219882958194))).map Grid.toRows)
private def box30314_6_gram12_run0 : Option (Grid 12) := box30314_6_gram12_run0Rows.map Grid.ofRows
private theorem box30314_6_gram12_run0_eq : (box30314_6_gram8_right.bind (run row30314Orientation.signs 18 0x918491828152825182b62185b298219882a68294425142b986a954b8b498219882958194)) = box30314_6_gram12_run0 := by decide +kernel

private theorem box30314_6_gram12_run : box30314_6_gram8_right.bind (run row30314Orientation.signs 18 0x918491828152825182b62185b298219882a68294425142b986a954b8b498219882958194) = box30314_6_gram12_run0 :=
  box30314_6_gram12_run0_eq

def box30314_6_gram12 : Tree 12 := .close 18 0x918491828152825182b62185b298219882a68294425142b986a954b8b498219882958194
private theorem box30314_6_gram12_checked : box30314_6_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box30314_6_gram12_run (by decide +kernel)

def box30314_6_gram8 : Tree 12 := .split 7 0x42b9b29696a464b882a686a964a9 8 9 (89815473589112) box30314_6_gram9 box30314_6_gram12
private theorem box30314_6_gram8_checked : box30314_6_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box30314_6_gram8_run box30314_6_gram8_left_eq box30314_6_gram8_right_eq box30314_6_gram9_checked box30314_6_gram12_checked

def box30314_6_gram6 : Tree 12 := .split 5 0x64b886a9b49882958194 9 10 (69907557819072) box30314_6_gram7 box30314_6_gram8
private theorem box30314_6_gram6_checked : box30314_6_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_6_gram6_run box30314_6_gram6_left_eq box30314_6_gram6_right_eq box30314_6_gram7_checked box30314_6_gram8_checked

def box30314_6_gram2 : Tree 12 := .split 3 0x75a991a5a295 8 9 (66565018421401) box30314_6_gram3 box30314_6_gram6
private theorem box30314_6_gram2_checked : box30314_6_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_6_gram2_run box30314_6_gram2_left_eq box30314_6_gram2_right_eq box30314_6_gram3_checked box30314_6_gram6_checked

private def box30314_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram1_right.bind (run row30314Orientation.signs 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4))).map Grid.toRows)
private def box30314_6_gram13_run0 : Option (Grid 12) := box30314_6_gram13_run0Rows.map Grid.ofRows
private theorem box30314_6_gram13_run0_eq : (box30314_6_gram1_right.bind (run row30314Orientation.signs 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4)) = box30314_6_gram13_run0 := by decide +kernel

private theorem box30314_6_gram13_run : box30314_6_gram1_right.bind (run row30314Orientation.signs 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4) = box30314_6_gram13_run0 :=
  box30314_6_gram13_run0_eq

private def box30314_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram13_run0 0 0 8 9 (66565018421401) false).map Grid.toRows)
private def box30314_6_gram13_left : Option (Grid 12) := box30314_6_gram13_leftRows.map Grid.ofRows
private theorem box30314_6_gram13_left_eq : splitChild? row30314Orientation.signs box30314_6_gram13_run0 0 0 8 9 (66565018421401) false = box30314_6_gram13_left := by decide +kernel

private def box30314_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram13_run0 0 0 8 9 (66565018421401) true).map Grid.toRows)
private def box30314_6_gram13_right : Option (Grid 12) := box30314_6_gram13_rightRows.map Grid.ofRows
private theorem box30314_6_gram13_right_eq : splitChild? row30314Orientation.signs box30314_6_gram13_run0 0 0 8 9 (66565018421401) true = box30314_6_gram13_right := by decide +kernel

private def box30314_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram13_left.bind (run row30314Orientation.signs 24 0x321031bab398329893a7b19421944251213031ba21baba98b4985498a398329893a78296829598b4b19454b8b498a398))).map Grid.toRows)
private def box30314_6_gram14_run0 : Option (Grid 12) := box30314_6_gram14_run0Rows.map Grid.ofRows
private theorem box30314_6_gram14_run0_eq : (box30314_6_gram13_left.bind (run row30314Orientation.signs 24 0x321031bab398329893a7b19421944251213031ba21baba98b4985498a398329893a78296829598b4b19454b8b498a398)) = box30314_6_gram14_run0 := by decide +kernel

private theorem box30314_6_gram14_run : box30314_6_gram13_left.bind (run row30314Orientation.signs 24 0x321031bab398329893a7b19421944251213031ba21baba98b4985498a398329893a78296829598b4b19454b8b498a398) = box30314_6_gram14_run0 :=
  box30314_6_gram14_run0_eq

def box30314_6_gram14 : Tree 12 := .close 24 0x321031bab398329893a7b19421944251213031ba21baba98b4985498a398329893a78296829598b4b19454b8b498a398
private theorem box30314_6_gram14_checked : box30314_6_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box30314_6_gram14_run (by decide +kernel)

private def box30314_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram13_right.bind (run row30314Orientation.signs 25 0x932121303120321093a73296219496b3a98363924251321031ba63a8219893a782a68296b1a4b19486a954b8ba98a3988194))).map Grid.toRows)
private def box30314_6_gram15_run0 : Option (Grid 12) := box30314_6_gram15_run0Rows.map Grid.ofRows
private theorem box30314_6_gram15_run0_eq : (box30314_6_gram13_right.bind (run row30314Orientation.signs 25 0x932121303120321093a73296219496b3a98363924251321031ba63a8219893a782a68296b1a4b19486a954b8ba98a3988194)) = box30314_6_gram15_run0 := by decide +kernel

private theorem box30314_6_gram15_run : box30314_6_gram13_right.bind (run row30314Orientation.signs 25 0x932121303120321093a73296219496b3a98363924251321031ba63a8219893a782a68296b1a4b19486a954b8ba98a3988194) = box30314_6_gram15_run0 :=
  box30314_6_gram15_run0_eq

def box30314_6_gram15 : Tree 12 := .close 25 0x932121303120321093a73296219496b3a98363924251321031ba63a8219893a782a68296b1a4b19486a954b8ba98a3988194
private theorem box30314_6_gram15_checked : box30314_6_gram15.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box30314_6_gram15_run (by decide +kernel)

def box30314_6_gram13 : Tree 12 := .split 12 0x82a642a6b296a29696a4a96442b964b886a964a9a39791a4 8 9 (66565018421401) box30314_6_gram14 box30314_6_gram15
private theorem box30314_6_gram13_checked : box30314_6_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30314_6_gram13_run box30314_6_gram13_left_eq box30314_6_gram13_right_eq box30314_6_gram14_checked box30314_6_gram15_checked

def box30314_6_gram1 : Tree 12 := .split 1 0xb498 9 10 (115294288355272) box30314_6_gram2 box30314_6_gram13
private theorem box30314_6_gram1_checked : box30314_6_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_6_gram1_run box30314_6_gram1_left_eq box30314_6_gram1_right_eq box30314_6_gram2_checked box30314_6_gram13_checked

private def box30314_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram0_right.bind (run row30314Orientation.signs 17 0x31a8a398b29671a48194985353a7719586a97598a3985398a2958295a98591859184))).map Grid.toRows)
private def box30314_6_gram16_run0 : Option (Grid 12) := box30314_6_gram16_run0Rows.map Grid.ofRows
private theorem box30314_6_gram16_run0_eq : (box30314_6_gram0_right.bind (run row30314Orientation.signs 17 0x31a8a398b29671a48194985353a7719586a97598a3985398a2958295a98591859184)) = box30314_6_gram16_run0 := by decide +kernel

private theorem box30314_6_gram16_run : box30314_6_gram0_right.bind (run row30314Orientation.signs 17 0x31a8a398b29671a48194985353a7719586a97598a3985398a2958295a98591859184) = box30314_6_gram16_run0 :=
  box30314_6_gram16_run0_eq

private def box30314_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram16_run0 0 0 9 10 (80295691391953) false).map Grid.toRows)
private def box30314_6_gram16_left : Option (Grid 12) := box30314_6_gram16_leftRows.map Grid.ofRows
private theorem box30314_6_gram16_left_eq : splitChild? row30314Orientation.signs box30314_6_gram16_run0 0 0 9 10 (80295691391953) false = box30314_6_gram16_left := by decide +kernel

private def box30314_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_6_gram16_run0 0 0 9 10 (80295691391953) true).map Grid.toRows)
private def box30314_6_gram16_right : Option (Grid 12) := box30314_6_gram16_rightRows.map Grid.ofRows
private theorem box30314_6_gram16_right_eq : splitChild? row30314Orientation.signs box30314_6_gram16_run0 0 0 9 10 (80295691391953) true = box30314_6_gram16_right := by decide +kernel

private def box30314_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram16_left.bind (run row30314Orientation.signs 18 0x82b6b286b28586a2867287a1a251825172a971a921a982a672a591a5a295a195719591a4))).map Grid.toRows)
private def box30314_6_gram17_run0 : Option (Grid 12) := box30314_6_gram17_run0Rows.map Grid.ofRows
private theorem box30314_6_gram17_run0_eq : (box30314_6_gram16_left.bind (run row30314Orientation.signs 18 0x82b6b286b28586a2867287a1a251825172a971a921a982a672a591a5a295a195719591a4)) = box30314_6_gram17_run0 := by decide +kernel

private theorem box30314_6_gram17_run : box30314_6_gram16_left.bind (run row30314Orientation.signs 18 0x82b6b286b28586a2867287a1a251825172a971a921a982a672a591a5a295a195719591a4) = box30314_6_gram17_run0 :=
  box30314_6_gram17_run0_eq

def box30314_6_gram17 : Tree 12 := .close 18 0x82b6b286b28586a2867287a1a251825172a971a921a982a672a591a5a295a195719591a4
private theorem box30314_6_gram17_checked : box30314_6_gram17.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box30314_6_gram17_run (by decide +kernel)

private def box30314_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_6_gram16_right.bind (run row30314Orientation.signs 24 0x923121303120321093a7218782b6b2967296329691a496b3b293a9837263321063a8219893a782a687a386a9a39898a4))).map Grid.toRows)
private def box30314_6_gram18_run0 : Option (Grid 12) := box30314_6_gram18_run0Rows.map Grid.ofRows
private theorem box30314_6_gram18_run0_eq : (box30314_6_gram16_right.bind (run row30314Orientation.signs 24 0x923121303120321093a7218782b6b2967296329691a496b3b293a9837263321063a8219893a782a687a386a9a39898a4)) = box30314_6_gram18_run0 := by decide +kernel

private theorem box30314_6_gram18_run : box30314_6_gram16_right.bind (run row30314Orientation.signs 24 0x923121303120321093a7218782b6b2967296329691a496b3b293a9837263321063a8219893a782a687a386a9a39898a4) = box30314_6_gram18_run0 :=
  box30314_6_gram18_run0_eq

def box30314_6_gram18 : Tree 12 := .close 24 0x923121303120321093a7218782b6b2967296329691a496b3b293a9837263321063a8219893a782a687a386a9a39898a4
private theorem box30314_6_gram18_checked : box30314_6_gram18.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box30314_6_gram18_run (by decide +kernel)

def box30314_6_gram16 : Tree 12 := .split 17 0x31a8a398b29671a48194985353a7719586a97598a3985398a2958295a98591859184 9 10 (80295691391953) box30314_6_gram17 box30314_6_gram18
private theorem box30314_6_gram16_checked : box30314_6_gram16.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30314_6_gram16_run box30314_6_gram16_left_eq box30314_6_gram16_right_eq box30314_6_gram17_checked box30314_6_gram18_checked

def box30314_6_gram0 : Tree 12 := .split 0 0x0 8 9 (113065928756824) box30314_6_gram1 box30314_6_gram16
private theorem box30314_6_gram0_checked : box30314_6_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_6_start = true :=
  Tree.checkToFrom_split_eq box30314_6_gram0_run box30314_6_gram0_left_eq box30314_6_gram0_right_eq box30314_6_gram1_checked box30314_6_gram16_checked

def box30314_6 : CoherenceTree 12 := .box box30314_6_gram0

theorem box30314_6_checked : box30314_6.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30314_6_gram0)
    box30314_6_start_eq box30314_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
