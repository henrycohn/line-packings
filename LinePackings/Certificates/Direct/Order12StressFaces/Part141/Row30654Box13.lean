module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30654 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30654_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30654Pattern row30654Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30654_13_start : Option (Grid 12) := box30654_13_startRows.map Grid.ofRows
private theorem box30654_13_start_eq : (some (angleStart row30654Pattern row30654Cuts (208590549928640, 208959985835573))) = box30654_13_start := by decide +kernel

private def box30654_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_start.bind (run row30654Orientation.signs 2 0x53b842a7))).map Grid.toRows)
private def box30654_13_gram0_run0 : Option (Grid 12) := box30654_13_gram0_run0Rows.map Grid.ofRows
private theorem box30654_13_gram0_run0_eq : (box30654_13_start.bind (run row30654Orientation.signs 2 0x53b842a7)) = box30654_13_gram0_run0 := by decide +kernel

private theorem box30654_13_gram0_run : box30654_13_start.bind (run row30654Orientation.signs 2 0x53b842a7) = box30654_13_gram0_run0 :=
  box30654_13_gram0_run0_eq

private def box30654_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram0_run0 0 0 6 7 (115210183657349) false).map Grid.toRows)
private def box30654_13_gram0_left : Option (Grid 12) := box30654_13_gram0_leftRows.map Grid.ofRows
private theorem box30654_13_gram0_left_eq : splitChild? row30654Orientation.signs box30654_13_gram0_run0 0 0 6 7 (115210183657349) false = box30654_13_gram0_left := by decide +kernel

private def box30654_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram0_run0 0 0 6 7 (115210183657349) true).map Grid.toRows)
private def box30654_13_gram0_right : Option (Grid 12) := box30654_13_gram0_rightRows.map Grid.ofRows
private theorem box30654_13_gram0_right_eq : splitChild? row30654Orientation.signs box30654_13_gram0_run0 0 0 6 7 (115210183657349) true = box30654_13_gram0_right := by decide +kernel

private def box30654_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram0_left.bind (run row30654Orientation.signs 1 0x6472))).map Grid.toRows)
private def box30654_13_gram1_run0 : Option (Grid 12) := box30654_13_gram1_run0Rows.map Grid.ofRows
private theorem box30654_13_gram1_run0_eq : (box30654_13_gram0_left.bind (run row30654Orientation.signs 1 0x6472)) = box30654_13_gram1_run0 := by decide +kernel

private theorem box30654_13_gram1_run : box30654_13_gram0_left.bind (run row30654Orientation.signs 1 0x6472) = box30654_13_gram1_run0 :=
  box30654_13_gram1_run0_eq

private def box30654_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram1_run0 0 0 6 8 (-115210183657350) false).map Grid.toRows)
private def box30654_13_gram1_left : Option (Grid 12) := box30654_13_gram1_leftRows.map Grid.ofRows
private theorem box30654_13_gram1_left_eq : splitChild? row30654Orientation.signs box30654_13_gram1_run0 0 0 6 8 (-115210183657350) false = box30654_13_gram1_left := by decide +kernel

private def box30654_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram1_run0 0 0 6 8 (-115210183657350) true).map Grid.toRows)
private def box30654_13_gram1_right : Option (Grid 12) := box30654_13_gram1_rightRows.map Grid.ofRows
private theorem box30654_13_gram1_right_eq : splitChild? row30654Orientation.signs box30654_13_gram1_run0 0 0 6 8 (-115210183657350) true = box30654_13_gram1_right := by decide +kernel

private def box30654_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram1_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_13_gram2_run0 : Option (Grid 12) := box30654_13_gram2_run0Rows.map Grid.ofRows
private theorem box30654_13_gram2_run0_eq : (box30654_13_gram1_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_13_gram2_run0 := by decide +kernel

private theorem box30654_13_gram2_run : box30654_13_gram1_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_13_gram2_run0 :=
  box30654_13_gram2_run0_eq

private def box30654_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram2_run0 0 0 6 7 (71446237879838) false).map Grid.toRows)
private def box30654_13_gram2_left : Option (Grid 12) := box30654_13_gram2_leftRows.map Grid.ofRows
private theorem box30654_13_gram2_left_eq : splitChild? row30654Orientation.signs box30654_13_gram2_run0 0 0 6 7 (71446237879838) false = box30654_13_gram2_left := by decide +kernel

private def box30654_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram2_run0 0 0 6 7 (71446237879838) true).map Grid.toRows)
private def box30654_13_gram2_right : Option (Grid 12) := box30654_13_gram2_rightRows.map Grid.ofRows
private theorem box30654_13_gram2_right_eq : splitChild? row30654Orientation.signs box30654_13_gram2_run0 0 0 6 7 (71446237879838) true = box30654_13_gram2_right := by decide +kernel

private def box30654_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram2_left.bind (run row30654Orientation.signs 4 0xb762b27676b2b276))).map Grid.toRows)
private def box30654_13_gram3_run0 : Option (Grid 12) := box30654_13_gram3_run0Rows.map Grid.ofRows
private theorem box30654_13_gram3_run0_eq : (box30654_13_gram2_left.bind (run row30654Orientation.signs 4 0xb762b27676b2b276)) = box30654_13_gram3_run0 := by decide +kernel

private theorem box30654_13_gram3_run : box30654_13_gram2_left.bind (run row30654Orientation.signs 4 0xb762b27676b2b276) = box30654_13_gram3_run0 :=
  box30654_13_gram3_run0_eq

def box30654_13_gram3 : Tree 12 := .close 4 0xb762b27676b2b276
private theorem box30654_13_gram3_checked : box30654_13_gram3.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box30654_13_gram3_run (by decide +kernel)

private def box30654_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram2_right.bind (run row30654Orientation.signs 26 0x53a6a58686b3a58363b853b863a853a8a586a38686b3b86363a886b363a8a365a38463a88476a38464b7b46286a764a7a576b276))).map Grid.toRows)
private def box30654_13_gram4_run0 : Option (Grid 12) := box30654_13_gram4_run0Rows.map Grid.ofRows
private theorem box30654_13_gram4_run0_eq : (box30654_13_gram2_right.bind (run row30654Orientation.signs 26 0x53a6a58686b3a58363b853b863a853a8a586a38686b3b86363a886b363a8a365a38463a88476a38464b7b46286a764a7a576b276)) = box30654_13_gram4_run0 := by decide +kernel

private theorem box30654_13_gram4_run : box30654_13_gram2_right.bind (run row30654Orientation.signs 26 0x53a6a58686b3a58363b853b863a853a8a586a38686b3b86363a886b363a8a365a38463a88476a38464b7b46286a764a7a576b276) = box30654_13_gram4_run0 :=
  box30654_13_gram4_run0_eq

def box30654_13_gram4 : Tree 12 := .close 26 0x53a6a58686b3a58363b853b863a853a8a586a38686b3b86363a886b363a8a365a38463a88476a38464b7b46286a764a7a576b276
private theorem box30654_13_gram4_checked : box30654_13_gram4.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box30654_13_gram4_run (by decide +kernel)

def box30654_13_gram2 : Tree 12 := .split 1 0x63b8 6 7 (71446237879838) box30654_13_gram3 box30654_13_gram4
private theorem box30654_13_gram2_checked : box30654_13_gram2.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box30654_13_gram2_run box30654_13_gram2_left_eq box30654_13_gram2_right_eq box30654_13_gram3_checked box30654_13_gram4_checked

private def box30654_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram1_right.bind (run row30654Orientation.signs 1 0x6385))).map Grid.toRows)
private def box30654_13_gram5_run0 : Option (Grid 12) := box30654_13_gram5_run0Rows.map Grid.ofRows
private theorem box30654_13_gram5_run0_eq : (box30654_13_gram1_right.bind (run row30654Orientation.signs 1 0x6385)) = box30654_13_gram5_run0 := by decide +kernel

private theorem box30654_13_gram5_run : box30654_13_gram1_right.bind (run row30654Orientation.signs 1 0x6385) = box30654_13_gram5_run0 :=
  box30654_13_gram5_run0_eq

private def box30654_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram5_run0 0 0 6 8 (-71446237879839) false).map Grid.toRows)
private def box30654_13_gram5_left : Option (Grid 12) := box30654_13_gram5_leftRows.map Grid.ofRows
private theorem box30654_13_gram5_left_eq : splitChild? row30654Orientation.signs box30654_13_gram5_run0 0 0 6 8 (-71446237879839) false = box30654_13_gram5_left := by decide +kernel

private def box30654_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram5_run0 0 0 6 8 (-71446237879839) true).map Grid.toRows)
private def box30654_13_gram5_right : Option (Grid 12) := box30654_13_gram5_rightRows.map Grid.ofRows
private theorem box30654_13_gram5_right_eq : splitChild? row30654Orientation.signs box30654_13_gram5_run0 0 0 6 8 (-71446237879839) true = box30654_13_gram5_right := by decide +kernel

private def box30654_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram5_left.bind (run row30654Orientation.signs 3 0xa36563b8a586))).map Grid.toRows)
private def box30654_13_gram6_run0 : Option (Grid 12) := box30654_13_gram6_run0Rows.map Grid.ofRows
private theorem box30654_13_gram6_run0_eq : (box30654_13_gram5_left.bind (run row30654Orientation.signs 3 0xa36563b8a586)) = box30654_13_gram6_run0 := by decide +kernel

private theorem box30654_13_gram6_run : box30654_13_gram5_left.bind (run row30654Orientation.signs 3 0xa36563b8a586) = box30654_13_gram6_run0 :=
  box30654_13_gram6_run0_eq

private def box30654_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram6_run0 0 0 6 7 (71446237879838) false).map Grid.toRows)
private def box30654_13_gram6_left : Option (Grid 12) := box30654_13_gram6_leftRows.map Grid.ofRows
private theorem box30654_13_gram6_left_eq : splitChild? row30654Orientation.signs box30654_13_gram6_run0 0 0 6 7 (71446237879838) false = box30654_13_gram6_left := by decide +kernel

private def box30654_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram6_run0 0 0 6 7 (71446237879838) true).map Grid.toRows)
private def box30654_13_gram6_right : Option (Grid 12) := box30654_13_gram6_rightRows.map Grid.ofRows
private theorem box30654_13_gram6_right_eq : splitChild? row30654Orientation.signs box30654_13_gram6_run0 0 0 6 7 (71446237879838) true = box30654_13_gram6_right := by decide +kernel

private def box30654_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram6_left.bind (run row30654Orientation.signs 4 0xb762b27676b2b276))).map Grid.toRows)
private def box30654_13_gram7_run0 : Option (Grid 12) := box30654_13_gram7_run0Rows.map Grid.ofRows
private theorem box30654_13_gram7_run0_eq : (box30654_13_gram6_left.bind (run row30654Orientation.signs 4 0xb762b27676b2b276)) = box30654_13_gram7_run0 := by decide +kernel

private theorem box30654_13_gram7_run : box30654_13_gram6_left.bind (run row30654Orientation.signs 4 0xb762b27676b2b276) = box30654_13_gram7_run0 :=
  box30654_13_gram7_run0_eq

def box30654_13_gram7 : Tree 12 := .close 4 0xb762b27676b2b276
private theorem box30654_13_gram7_checked : box30654_13_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box30654_13_gram7_run (by decide +kernel)

private def box30654_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram6_right.bind (run row30654Orientation.signs 3 0xb46264a7b276))).map Grid.toRows)
private def box30654_13_gram8_run0 : Option (Grid 12) := box30654_13_gram8_run0Rows.map Grid.ofRows
private theorem box30654_13_gram8_run0_eq : (box30654_13_gram6_right.bind (run row30654Orientation.signs 3 0xb46264a7b276)) = box30654_13_gram8_run0 := by decide +kernel

private theorem box30654_13_gram8_run : box30654_13_gram6_right.bind (run row30654Orientation.signs 3 0xb46264a7b276) = box30654_13_gram8_run0 :=
  box30654_13_gram8_run0_eq

private def box30654_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram8_run0 0 0 6 7 (93328210768593) false).map Grid.toRows)
private def box30654_13_gram8_left : Option (Grid 12) := box30654_13_gram8_leftRows.map Grid.ofRows
private theorem box30654_13_gram8_left_eq : splitChild? row30654Orientation.signs box30654_13_gram8_run0 0 0 6 7 (93328210768593) false = box30654_13_gram8_left := by decide +kernel

private def box30654_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram8_run0 0 0 6 7 (93328210768593) true).map Grid.toRows)
private def box30654_13_gram8_right : Option (Grid 12) := box30654_13_gram8_rightRows.map Grid.ofRows
private theorem box30654_13_gram8_right_eq : splitChild? row30654Orientation.signs box30654_13_gram8_run0 0 0 6 7 (93328210768593) true = box30654_13_gram8_right := by decide +kernel

private def box30654_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram8_left.bind (run row30654Orientation.signs 2 0x64b7b276))).map Grid.toRows)
private def box30654_13_gram9_run0 : Option (Grid 12) := box30654_13_gram9_run0Rows.map Grid.ofRows
private theorem box30654_13_gram9_run0_eq : (box30654_13_gram8_left.bind (run row30654Orientation.signs 2 0x64b7b276)) = box30654_13_gram9_run0 := by decide +kernel

private theorem box30654_13_gram9_run : box30654_13_gram8_left.bind (run row30654Orientation.signs 2 0x64b7b276) = box30654_13_gram9_run0 :=
  box30654_13_gram9_run0_eq

private def box30654_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram9_run0 0 0 6 8 (-93328210768595) false).map Grid.toRows)
private def box30654_13_gram9_left : Option (Grid 12) := box30654_13_gram9_leftRows.map Grid.ofRows
private theorem box30654_13_gram9_left_eq : splitChild? row30654Orientation.signs box30654_13_gram9_run0 0 0 6 8 (-93328210768595) false = box30654_13_gram9_left := by decide +kernel

private def box30654_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram9_run0 0 0 6 8 (-93328210768595) true).map Grid.toRows)
private def box30654_13_gram9_right : Option (Grid 12) := box30654_13_gram9_rightRows.map Grid.ofRows
private theorem box30654_13_gram9_right_eq : splitChild? row30654Orientation.signs box30654_13_gram9_run0 0 0 6 8 (-93328210768595) true = box30654_13_gram9_right := by decide +kernel

private def box30654_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram9_left.bind (run row30654Orientation.signs 9 0xba5353b8b386a386ba85b86363b863a8a586))).map Grid.toRows)
private def box30654_13_gram10_run0 : Option (Grid 12) := box30654_13_gram10_run0Rows.map Grid.ofRows
private theorem box30654_13_gram10_run0_eq : (box30654_13_gram9_left.bind (run row30654Orientation.signs 9 0xba5353b8b386a386ba85b86363b863a8a586)) = box30654_13_gram10_run0 := by decide +kernel

private theorem box30654_13_gram10_run : box30654_13_gram9_left.bind (run row30654Orientation.signs 9 0xba5353b8b386a386ba85b86363b863a8a586) = box30654_13_gram10_run0 :=
  box30654_13_gram10_run0_eq

private def box30654_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram10_run0 0 0 6 7 (82387224324215) false).map Grid.toRows)
private def box30654_13_gram10_left : Option (Grid 12) := box30654_13_gram10_leftRows.map Grid.ofRows
private theorem box30654_13_gram10_left_eq : splitChild? row30654Orientation.signs box30654_13_gram10_run0 0 0 6 7 (82387224324215) false = box30654_13_gram10_left := by decide +kernel

private def box30654_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram10_run0 0 0 6 7 (82387224324215) true).map Grid.toRows)
private def box30654_13_gram10_right : Option (Grid 12) := box30654_13_gram10_rightRows.map Grid.ofRows
private theorem box30654_13_gram10_right_eq : splitChild? row30654Orientation.signs box30654_13_gram10_run0 0 0 6 7 (82387224324215) true = box30654_13_gram10_right := by decide +kernel

private def box30654_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram10_left.bind (run row30654Orientation.signs 14 0xb06296b8986380536072703296b832b6b3a964b773b67386ba76b276))).map Grid.toRows)
private def box30654_13_gram11_run0 : Option (Grid 12) := box30654_13_gram11_run0Rows.map Grid.ofRows
private theorem box30654_13_gram11_run0_eq : (box30654_13_gram10_left.bind (run row30654Orientation.signs 14 0xb06296b8986380536072703296b832b6b3a964b773b67386ba76b276)) = box30654_13_gram11_run0 := by decide +kernel

private theorem box30654_13_gram11_run : box30654_13_gram10_left.bind (run row30654Orientation.signs 14 0xb06296b8986380536072703296b832b6b3a964b773b67386ba76b276) = box30654_13_gram11_run0 :=
  box30654_13_gram11_run0_eq

private def box30654_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram11_run0 0 0 6 8 (-104269197212973) false).map Grid.toRows)
private def box30654_13_gram11_left : Option (Grid 12) := box30654_13_gram11_leftRows.map Grid.ofRows
private theorem box30654_13_gram11_left_eq : splitChild? row30654Orientation.signs box30654_13_gram11_run0 0 0 6 8 (-104269197212973) false = box30654_13_gram11_left := by decide +kernel

private def box30654_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram11_run0 0 0 6 8 (-104269197212973) true).map Grid.toRows)
private def box30654_13_gram11_right : Option (Grid 12) := box30654_13_gram11_rightRows.map Grid.ofRows
private theorem box30654_13_gram11_right_eq : splitChild? row30654Orientation.signs box30654_13_gram11_run0 0 0 6 8 (-104269197212973) true = box30654_13_gram11_right := by decide +kernel

private def box30654_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram11_left.bind (run row30654Orientation.signs 13 0x96b896a898a6986396b896a898a6986396b863b896a863a89863))).map Grid.toRows)
private def box30654_13_gram12_run0 : Option (Grid 12) := box30654_13_gram12_run0Rows.map Grid.ofRows
private theorem box30654_13_gram12_run0_eq : (box30654_13_gram11_left.bind (run row30654Orientation.signs 13 0x96b896a898a6986396b896a898a6986396b863b896a863a89863)) = box30654_13_gram12_run0 := by decide +kernel

private theorem box30654_13_gram12_run : box30654_13_gram11_left.bind (run row30654Orientation.signs 13 0x96b896a898a6986396b896a898a6986396b863b896a863a89863) = box30654_13_gram12_run0 :=
  box30654_13_gram12_run0_eq

def box30654_13_gram12 : Tree 12 := .close 13 0x96b896a898a6986396b896a898a6986396b863b896a863a89863
private theorem box30654_13_gram12_checked : box30654_13_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box30654_13_gram12_run (by decide +kernel)

private def box30654_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram11_right.bind (run row30654Orientation.signs 25 0xa043a0424051437650b3a093b08254a67386827680b3b082a4b9b3a963a853a864a7a2b682b6b5a6ba86a786a586b8768276))).map Grid.toRows)
private def box30654_13_gram13_run0 : Option (Grid 12) := box30654_13_gram13_run0Rows.map Grid.ofRows
private theorem box30654_13_gram13_run0_eq : (box30654_13_gram11_right.bind (run row30654Orientation.signs 25 0xa043a0424051437650b3a093b08254a67386827680b3b082a4b9b3a963a853a864a7a2b682b6b5a6ba86a786a586b8768276)) = box30654_13_gram13_run0 := by decide +kernel

private theorem box30654_13_gram13_run : box30654_13_gram11_right.bind (run row30654Orientation.signs 25 0xa043a0424051437650b3a093b08254a67386827680b3b082a4b9b3a963a853a864a7a2b682b6b5a6ba86a786a586b8768276) = box30654_13_gram13_run0 :=
  box30654_13_gram13_run0_eq

def box30654_13_gram13 : Tree 12 := .close 25 0xa043a0424051437650b3a093b08254a67386827680b3b082a4b9b3a963a853a864a7a2b682b6b5a6ba86a786a586b8768276
private theorem box30654_13_gram13_checked : box30654_13_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box30654_13_gram13_run (by decide +kernel)

def box30654_13_gram11 : Tree 12 := .split 14 0xb06296b8986380536072703296b832b6b3a964b773b67386ba76b276 6 8 (-104269197212973) box30654_13_gram12 box30654_13_gram13
private theorem box30654_13_gram11_checked : box30654_13_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box30654_13_gram11_run box30654_13_gram11_left_eq box30654_13_gram11_right_eq box30654_13_gram12_checked box30654_13_gram13_checked

private def box30654_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram10_right.bind (run row30654Orientation.signs 7 0xa764a4b964b742b764a7ba76b276))).map Grid.toRows)
private def box30654_13_gram14_run0 : Option (Grid 12) := box30654_13_gram14_run0Rows.map Grid.ofRows
private theorem box30654_13_gram14_run0_eq : (box30654_13_gram10_right.bind (run row30654Orientation.signs 7 0xa764a4b964b742b764a7ba76b276)) = box30654_13_gram14_run0 := by decide +kernel

private theorem box30654_13_gram14_run : box30654_13_gram10_right.bind (run row30654Orientation.signs 7 0xa764a4b964b742b764a7ba76b276) = box30654_13_gram14_run0 :=
  box30654_13_gram14_run0_eq

private def box30654_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram14_run0 0 0 6 8 (-104269197212973) false).map Grid.toRows)
private def box30654_13_gram14_left : Option (Grid 12) := box30654_13_gram14_leftRows.map Grid.ofRows
private theorem box30654_13_gram14_left_eq : splitChild? row30654Orientation.signs box30654_13_gram14_run0 0 0 6 8 (-104269197212973) false = box30654_13_gram14_left := by decide +kernel

private def box30654_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram14_run0 0 0 6 8 (-104269197212973) true).map Grid.toRows)
private def box30654_13_gram14_right : Option (Grid 12) := box30654_13_gram14_rightRows.map Grid.ofRows
private theorem box30654_13_gram14_right_eq : splitChild? row30654Orientation.signs box30654_13_gram14_run0 0 0 6 8 (-104269197212973) true = box30654_13_gram14_right := by decide +kernel

private def box30654_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram14_left.bind (run row30654Orientation.signs 31 0xa4212130a4b9a2b632b6ba86b38631b5b385a175b184b174a17481547154b863b4638463b3a975b863b863a853a8b5a654a6ba86a586758643868476b863))).map Grid.toRows)
private def box30654_13_gram15_run0 : Option (Grid 12) := box30654_13_gram15_run0Rows.map Grid.ofRows
private theorem box30654_13_gram15_run0_eq : (box30654_13_gram14_left.bind (run row30654Orientation.signs 31 0xa4212130a4b9a2b632b6ba86b38631b5b385a175b184b174a17481547154b863b4638463b3a975b863b863a853a8b5a654a6ba86a586758643868476b863)) = box30654_13_gram15_run0 := by decide +kernel

private theorem box30654_13_gram15_run : box30654_13_gram14_left.bind (run row30654Orientation.signs 31 0xa4212130a4b9a2b632b6ba86b38631b5b385a175b184b174a17481547154b863b4638463b3a975b863b863a853a8b5a654a6ba86a586758643868476b863) = box30654_13_gram15_run0 :=
  box30654_13_gram15_run0_eq

def box30654_13_gram15 : Tree 12 := .close 31 0xa4212130a4b9a2b632b6ba86b38631b5b385a175b184b174a17481547154b863b4638463b3a975b863b863a853a8b5a654a6ba86a586758643868476b863
private theorem box30654_13_gram15_checked : box30654_13_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box30654_13_gram15_run (by decide +kernel)

private def box30654_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram14_right.bind (run row30654Orientation.signs 27 0x5431312032b654a6437621a4a4b9ba867386b476a175a1747154b863b3a963b863a853a864a7a2b675a654a6ba86a786a5867586b876))).map Grid.toRows)
private def box30654_13_gram16_run0 : Option (Grid 12) := box30654_13_gram16_run0Rows.map Grid.ofRows
private theorem box30654_13_gram16_run0_eq : (box30654_13_gram14_right.bind (run row30654Orientation.signs 27 0x5431312032b654a6437621a4a4b9ba867386b476a175a1747154b863b3a963b863a853a864a7a2b675a654a6ba86a786a5867586b876)) = box30654_13_gram16_run0 := by decide +kernel

private theorem box30654_13_gram16_run : box30654_13_gram14_right.bind (run row30654Orientation.signs 27 0x5431312032b654a6437621a4a4b9ba867386b476a175a1747154b863b3a963b863a853a864a7a2b675a654a6ba86a786a5867586b876) = box30654_13_gram16_run0 :=
  box30654_13_gram16_run0_eq

def box30654_13_gram16 : Tree 12 := .close 27 0x5431312032b654a6437621a4a4b9ba867386b476a175a1747154b863b3a963b863a853a864a7a2b675a654a6ba86a786a5867586b876
private theorem box30654_13_gram16_checked : box30654_13_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box30654_13_gram16_run (by decide +kernel)

def box30654_13_gram14 : Tree 12 := .split 7 0xa764a4b964b742b764a7ba76b276 6 8 (-104269197212973) box30654_13_gram15 box30654_13_gram16
private theorem box30654_13_gram14_checked : box30654_13_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box30654_13_gram14_run box30654_13_gram14_left_eq box30654_13_gram14_right_eq box30654_13_gram15_checked box30654_13_gram16_checked

def box30654_13_gram10 : Tree 12 := .split 9 0xba5353b8b386a386ba85b86363b863a8a586 6 7 (82387224324215) box30654_13_gram11 box30654_13_gram14
private theorem box30654_13_gram10_checked : box30654_13_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box30654_13_gram10_run box30654_13_gram10_left_eq box30654_13_gram10_right_eq box30654_13_gram11_checked box30654_13_gram14_checked

private def box30654_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram9_right.bind (run row30654Orientation.signs 3 0xa3657364a586))).map Grid.toRows)
private def box30654_13_gram17_run0 : Option (Grid 12) := box30654_13_gram17_run0Rows.map Grid.ofRows
private theorem box30654_13_gram17_run0_eq : (box30654_13_gram9_right.bind (run row30654Orientation.signs 3 0xa3657364a586)) = box30654_13_gram17_run0 := by decide +kernel

private theorem box30654_13_gram17_run : box30654_13_gram9_right.bind (run row30654Orientation.signs 3 0xa3657364a586) = box30654_13_gram17_run0 :=
  box30654_13_gram17_run0_eq

private def box30654_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram17_run0 0 0 6 8 (-82387224324217) false).map Grid.toRows)
private def box30654_13_gram17_left : Option (Grid 12) := box30654_13_gram17_leftRows.map Grid.ofRows
private theorem box30654_13_gram17_left_eq : splitChild? row30654Orientation.signs box30654_13_gram17_run0 0 0 6 8 (-82387224324217) false = box30654_13_gram17_left := by decide +kernel

private def box30654_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram17_run0 0 0 6 8 (-82387224324217) true).map Grid.toRows)
private def box30654_13_gram17_right : Option (Grid 12) := box30654_13_gram17_rightRows.map Grid.ofRows
private theorem box30654_13_gram17_right_eq : splitChild? row30654Orientation.signs box30654_13_gram17_run0 0 0 6 8 (-82387224324217) true = box30654_13_gram17_right := by decide +kernel

private def box30654_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram17_left.bind (run row30654Orientation.signs 12 0xb3a9ba868053ba7263b863a853a882b675a6a786a586b876))).map Grid.toRows)
private def box30654_13_gram18_run0 : Option (Grid 12) := box30654_13_gram18_run0Rows.map Grid.ofRows
private theorem box30654_13_gram18_run0_eq : (box30654_13_gram17_left.bind (run row30654Orientation.signs 12 0xb3a9ba868053ba7263b863a853a882b675a6a786a586b876)) = box30654_13_gram18_run0 := by decide +kernel

private theorem box30654_13_gram18_run : box30654_13_gram17_left.bind (run row30654Orientation.signs 12 0xb3a9ba868053ba7263b863a853a882b675a6a786a586b876) = box30654_13_gram18_run0 :=
  box30654_13_gram18_run0_eq

private def box30654_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram18_run0 0 0 6 7 (82387224324215) false).map Grid.toRows)
private def box30654_13_gram18_left : Option (Grid 12) := box30654_13_gram18_leftRows.map Grid.ofRows
private theorem box30654_13_gram18_left_eq : splitChild? row30654Orientation.signs box30654_13_gram18_run0 0 0 6 7 (82387224324215) false = box30654_13_gram18_left := by decide +kernel

private def box30654_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram18_run0 0 0 6 7 (82387224324215) true).map Grid.toRows)
private def box30654_13_gram18_right : Option (Grid 12) := box30654_13_gram18_rightRows.map Grid.ofRows
private theorem box30654_13_gram18_right_eq : splitChild? row30654Orientation.signs box30654_13_gram18_run0 0 0 6 7 (82387224324215) true = box30654_13_gram18_right := by decide +kernel

private def box30654_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram18_left.bind (run row30654Orientation.signs 32 0xa042405150b3b083a083b0828042405180b350b3b08254a6a386847680b3b082b0727032a4b9b3a964b764a742a7a2b632b6b5a6ba86a7867386ba76b876b2768276))).map Grid.toRows)
private def box30654_13_gram19_run0 : Option (Grid 12) := box30654_13_gram19_run0Rows.map Grid.ofRows
private theorem box30654_13_gram19_run0_eq : (box30654_13_gram18_left.bind (run row30654Orientation.signs 32 0xa042405150b3b083a083b0828042405180b350b3b08254a6a386847680b3b082b0727032a4b9b3a964b764a742a7a2b632b6b5a6ba86a7867386ba76b876b2768276)) = box30654_13_gram19_run0 := by decide +kernel

private def box30654_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram19_run0.bind (run row30654Orientation.signs 1 0xa042))).map Grid.toRows)
private def box30654_13_gram19_run32 : Option (Grid 12) := box30654_13_gram19_run32Rows.map Grid.ofRows
private theorem box30654_13_gram19_run32_eq : (box30654_13_gram19_run0.bind (run row30654Orientation.signs 1 0xa042)) = box30654_13_gram19_run32 := by decide +kernel

private theorem box30654_13_gram19_run : box30654_13_gram18_left.bind (run row30654Orientation.signs 33 0xa042405150b3b083a083b0828042405180b350b3b08254a6a386847680b3b082b0727032a4b9b3a964b764a742a7a2b632b6b5a6ba86a7867386ba76b876b2768276) = box30654_13_gram19_run32 :=
  run_from_eq row30654Orientation.signs 32 1 0xa042405150b3b083a083b0828042405180b350b3b08254a6a386847680b3b082b0727032a4b9b3a964b764a742a7a2b632b6b5a6ba86a7867386ba76b876b2768276 box30654_13_gram19_run0_eq (box30654_13_gram19_run32_eq)

def box30654_13_gram19 : Tree 12 := .close 33 0xa042405150b3b083a083b0828042405180b350b3b08254a6a386847680b3b082b0727032a4b9b3a964b764a742a7a2b632b6b5a6ba86a7867386ba76b876b2768276
private theorem box30654_13_gram19_checked : box30654_13_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box30654_13_gram19_run (by decide +kernel)

private def box30654_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram18_right.bind (run row30654Orientation.signs 32 0x604360424351405140313120317571a421a450b3b082a175a174715480b3b082b072703232b654a643768276a4b9b3a963b864b742b764a7a2b682b6ba86a78675867386b876b276))).map Grid.toRows)
private def box30654_13_gram20_run0 : Option (Grid 12) := box30654_13_gram20_run0Rows.map Grid.ofRows
private theorem box30654_13_gram20_run0_eq : (box30654_13_gram18_right.bind (run row30654Orientation.signs 32 0x604360424351405140313120317571a421a450b3b082a175a174715480b3b082b072703232b654a643768276a4b9b3a963b864b742b764a7a2b682b6ba86a78675867386b876b276)) = box30654_13_gram20_run0 := by decide +kernel

private def box30654_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram20_run0.bind (run row30654Orientation.signs 4 0x6043604243514051))).map Grid.toRows)
private def box30654_13_gram20_run32 : Option (Grid 12) := box30654_13_gram20_run32Rows.map Grid.ofRows
private theorem box30654_13_gram20_run32_eq : (box30654_13_gram20_run0.bind (run row30654Orientation.signs 4 0x6043604243514051)) = box30654_13_gram20_run32 := by decide +kernel

private theorem box30654_13_gram20_run : box30654_13_gram18_right.bind (run row30654Orientation.signs 36 0x604360424351405140313120317571a421a450b3b082a175a174715480b3b082b072703232b654a643768276a4b9b3a963b864b742b764a7a2b682b6ba86a78675867386b876b276) = box30654_13_gram20_run32 :=
  run_from_eq row30654Orientation.signs 32 4 0x604360424351405140313120317571a421a450b3b082a175a174715480b3b082b072703232b654a643768276a4b9b3a963b864b742b764a7a2b682b6ba86a78675867386b876b276 box30654_13_gram20_run0_eq (box30654_13_gram20_run32_eq)

def box30654_13_gram20 : Tree 12 := .close 36 0x604360424351405140313120317571a421a450b3b082a175a174715480b3b082b072703232b654a643768276a4b9b3a963b864b742b764a7a2b682b6ba86a78675867386b876b276
private theorem box30654_13_gram20_checked : box30654_13_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box30654_13_gram20_run (by decide +kernel)

def box30654_13_gram18 : Tree 12 := .split 12 0xb3a9ba868053ba7263b863a853a882b675a6a786a586b876 6 7 (82387224324215) box30654_13_gram19 box30654_13_gram20
private theorem box30654_13_gram18_checked : box30654_13_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box30654_13_gram18_run box30654_13_gram18_left_eq box30654_13_gram18_right_eq box30654_13_gram19_checked box30654_13_gram20_checked

private def box30654_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram17_right.bind (run row30654Orientation.signs 11 0xb4a6ba768053ba7253b863a882b675a6a786a586b876))).map Grid.toRows)
private def box30654_13_gram21_run0 : Option (Grid 12) := box30654_13_gram21_run0Rows.map Grid.ofRows
private theorem box30654_13_gram21_run0_eq : (box30654_13_gram17_right.bind (run row30654Orientation.signs 11 0xb4a6ba768053ba7253b863a882b675a6a786a586b876)) = box30654_13_gram21_run0 := by decide +kernel

private theorem box30654_13_gram21_run : box30654_13_gram17_right.bind (run row30654Orientation.signs 11 0xb4a6ba768053ba7253b863a882b675a6a786a586b876) = box30654_13_gram21_run0 :=
  box30654_13_gram21_run0_eq

private def box30654_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram21_run0 0 0 6 7 (82387224324215) false).map Grid.toRows)
private def box30654_13_gram21_left : Option (Grid 12) := box30654_13_gram21_leftRows.map Grid.ofRows
private theorem box30654_13_gram21_left_eq : splitChild? row30654Orientation.signs box30654_13_gram21_run0 0 0 6 7 (82387224324215) false = box30654_13_gram21_left := by decide +kernel

private def box30654_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram21_run0 0 0 6 7 (82387224324215) true).map Grid.toRows)
private def box30654_13_gram21_right : Option (Grid 12) := box30654_13_gram21_rightRows.map Grid.ofRows
private theorem box30654_13_gram21_right_eq : splitChild? row30654Orientation.signs box30654_13_gram21_run0 0 0 6 7 (82387224324215) true = box30654_13_gram21_right := by decide +kernel

private def box30654_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram21_left.bind (run row30654Orientation.signs 32 0x5420541040b7708670a480b350b3a083b053b0726072a04280424051504184a070a480b350b3a07380a270a240a2b062b052a04240515041a0b5a06550b340a26072b062b0525041a07370a240a26072a07370a2a073708280b3a083b08280b3b082b07254a6a3867386b476847680537082a4b9b3a963b853b864b764a742a75287a2b6b5a6ba86a7867586b876b2768276))).map Grid.toRows)
private def box30654_13_gram22_run0 : Option (Grid 12) := box30654_13_gram22_run0Rows.map Grid.ofRows
private theorem box30654_13_gram22_run0_eq : (box30654_13_gram21_left.bind (run row30654Orientation.signs 32 0x5420541040b7708670a480b350b3a083b053b0726072a04280424051504184a070a480b350b3a07380a270a240a2b062b052a04240515041a0b5a06550b340a26072b062b0525041a07370a240a26072a07370a2a073708280b3a083b08280b3b082b07254a6a3867386b476847680537082a4b9b3a963b853b864b764a742a75287a2b6b5a6ba86a7867586b876b2768276)) = box30654_13_gram22_run0 := by decide +kernel

private def box30654_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram22_run0.bind (run row30654Orientation.signs 32 0x5420541040b7708670a480b350b3a083b053b0726072a04280424051504184a070a480b350b3a07380a270a240a2b062b052a04240515041a0b5a06550b340a26072b062b0525041a07370a240a26072a073))).map Grid.toRows)
private def box30654_13_gram22_run32 : Option (Grid 12) := box30654_13_gram22_run32Rows.map Grid.ofRows
private theorem box30654_13_gram22_run32_eq : (box30654_13_gram22_run0.bind (run row30654Orientation.signs 32 0x5420541040b7708670a480b350b3a083b053b0726072a04280424051504184a070a480b350b3a07380a270a240a2b062b052a04240515041a0b5a06550b340a26072b062b0525041a07370a240a26072a073)) = box30654_13_gram22_run32 := by decide +kernel

private def box30654_13_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram22_run32.bind (run row30654Orientation.signs 9 0x5420541040b7708670a480b350b3a083b053))).map Grid.toRows)
private def box30654_13_gram22_run64 : Option (Grid 12) := box30654_13_gram22_run64Rows.map Grid.ofRows
private theorem box30654_13_gram22_run64_eq : (box30654_13_gram22_run32.bind (run row30654Orientation.signs 9 0x5420541040b7708670a480b350b3a083b053)) = box30654_13_gram22_run64 := by decide +kernel

private theorem box30654_13_gram22_run : box30654_13_gram21_left.bind (run row30654Orientation.signs 73 0x5420541040b7708670a480b350b3a083b053b0726072a04280424051504184a070a480b350b3a07380a270a240a2b062b052a04240515041a0b5a06550b340a26072b062b0525041a07370a240a26072a07370a2a073708280b3a083b08280b3b082b07254a6a3867386b476847680537082a4b9b3a963b853b864b764a742a75287a2b6b5a6ba86a7867586b876b2768276) = box30654_13_gram22_run64 :=
  run_from_eq row30654Orientation.signs 32 41 0x5420541040b7708670a480b350b3a083b053b0726072a04280424051504184a070a480b350b3a07380a270a240a2b062b052a04240515041a0b5a06550b340a26072b062b0525041a07370a240a26072a07370a2a073708280b3a083b08280b3b082b07254a6a3867386b476847680537082a4b9b3a963b853b864b764a742a75287a2b6b5a6ba86a7867586b876b2768276 box30654_13_gram22_run0_eq (run_from_eq row30654Orientation.signs 32 9 0x5420541040b7708670a480b350b3a083b053b0726072a04280424051504184a070a480b350b3a07380a270a240a2b062b052a04240515041a0b5a06550b340a26072b062b0525041a07370a240a26072a073 box30654_13_gram22_run32_eq (box30654_13_gram22_run64_eq))

def box30654_13_gram22 : Tree 12 := .close 73 0x5420541040b7708670a480b350b3a083b053b0726072a04280424051504184a070a480b350b3a07380a270a240a2b062b052a04240515041a0b5a06550b340a26072b062b0525041a07370a240a26072a07370a2a073708280b3a083b08280b3b082b07254a6a3867386b476847680537082a4b9b3a963b853b864b764a742a75287a2b6b5a6ba86a7867586b876b2768276
private theorem box30654_13_gram22_checked : box30654_13_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box30654_13_gram22_run (by decide +kernel)

private def box30654_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram21_right.bind (run row30654Orientation.signs 32 0xb3212130321031b5b174b1537153b1a22130312031b521a4b184b174a1433120a175817571a421a4a175a174715432b654a6a38673864386b4768476a4b9b3a963b853b864b742b764a7a2b6b5a6ba86a7867586b876b276))).map Grid.toRows)
private def box30654_13_gram23_run0 : Option (Grid 12) := box30654_13_gram23_run0Rows.map Grid.ofRows
private theorem box30654_13_gram23_run0_eq : (box30654_13_gram21_right.bind (run row30654Orientation.signs 32 0xb3212130321031b5b174b1537153b1a22130312031b521a4b184b174a1433120a175817571a421a4a175a174715432b654a6a38673864386b4768476a4b9b3a963b853b864b742b764a7a2b6b5a6ba86a7867586b876b276)) = box30654_13_gram23_run0 := by decide +kernel

private def box30654_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram23_run0.bind (run row30654Orientation.signs 12 0xb3212130321031b5b174b1537153b1a22130312031b521a4))).map Grid.toRows)
private def box30654_13_gram23_run32 : Option (Grid 12) := box30654_13_gram23_run32Rows.map Grid.ofRows
private theorem box30654_13_gram23_run32_eq : (box30654_13_gram23_run0.bind (run row30654Orientation.signs 12 0xb3212130321031b5b174b1537153b1a22130312031b521a4)) = box30654_13_gram23_run32 := by decide +kernel

private theorem box30654_13_gram23_run : box30654_13_gram21_right.bind (run row30654Orientation.signs 44 0xb3212130321031b5b174b1537153b1a22130312031b521a4b184b174a1433120a175817571a421a4a175a174715432b654a6a38673864386b4768476a4b9b3a963b853b864b742b764a7a2b6b5a6ba86a7867586b876b276) = box30654_13_gram23_run32 :=
  run_from_eq row30654Orientation.signs 32 12 0xb3212130321031b5b174b1537153b1a22130312031b521a4b184b174a1433120a175817571a421a4a175a174715432b654a6a38673864386b4768476a4b9b3a963b853b864b742b764a7a2b6b5a6ba86a7867586b876b276 box30654_13_gram23_run0_eq (box30654_13_gram23_run32_eq)

def box30654_13_gram23 : Tree 12 := .close 44 0xb3212130321031b5b174b1537153b1a22130312031b521a4b184b174a1433120a175817571a421a4a175a174715432b654a6a38673864386b4768476a4b9b3a963b853b864b742b764a7a2b6b5a6ba86a7867586b876b276
private theorem box30654_13_gram23_checked : box30654_13_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box30654_13_gram23_run (by decide +kernel)

def box30654_13_gram21 : Tree 12 := .split 11 0xb4a6ba768053ba7253b863a882b675a6a786a586b876 6 7 (82387224324215) box30654_13_gram22 box30654_13_gram23
private theorem box30654_13_gram21_checked : box30654_13_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box30654_13_gram21_run box30654_13_gram21_left_eq box30654_13_gram21_right_eq box30654_13_gram22_checked box30654_13_gram23_checked

def box30654_13_gram17 : Tree 12 := .split 3 0xa3657364a586 6 8 (-82387224324217) box30654_13_gram18 box30654_13_gram21
private theorem box30654_13_gram17_checked : box30654_13_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box30654_13_gram17_run box30654_13_gram17_left_eq box30654_13_gram17_right_eq box30654_13_gram18_checked box30654_13_gram21_checked

def box30654_13_gram9 : Tree 12 := .split 2 0x64b7b276 6 8 (-93328210768595) box30654_13_gram10 box30654_13_gram17
private theorem box30654_13_gram9_checked : box30654_13_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box30654_13_gram9_run box30654_13_gram9_left_eq box30654_13_gram9_right_eq box30654_13_gram10_checked box30654_13_gram17_checked

private def box30654_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram8_right.bind (run row30654Orientation.signs 9 0xba42ba74a764b46264b742b796a764a7b276))).map Grid.toRows)
private def box30654_13_gram24_run0 : Option (Grid 12) := box30654_13_gram24_run0Rows.map Grid.ofRows
private theorem box30654_13_gram24_run0_eq : (box30654_13_gram8_right.bind (run row30654Orientation.signs 9 0xba42ba74a764b46264b742b796a764a7b276)) = box30654_13_gram24_run0 := by decide +kernel

private theorem box30654_13_gram24_run : box30654_13_gram8_right.bind (run row30654Orientation.signs 9 0xba42ba74a764b46264b742b796a764a7b276) = box30654_13_gram24_run0 :=
  box30654_13_gram24_run0_eq

private def box30654_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram24_run0 0 0 6 8 (-93328210768595) false).map Grid.toRows)
private def box30654_13_gram24_left : Option (Grid 12) := box30654_13_gram24_leftRows.map Grid.ofRows
private theorem box30654_13_gram24_left_eq : splitChild? row30654Orientation.signs box30654_13_gram24_run0 0 0 6 8 (-93328210768595) false = box30654_13_gram24_left := by decide +kernel

private def box30654_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram24_run0 0 0 6 8 (-93328210768595) true).map Grid.toRows)
private def box30654_13_gram24_right : Option (Grid 12) := box30654_13_gram24_rightRows.map Grid.ofRows
private theorem box30654_13_gram24_right_eq : splitChild? row30654Orientation.signs box30654_13_gram24_run0 0 0 6 8 (-93328210768595) true = box30654_13_gram24_right := by decide +kernel

private def box30654_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram24_left.bind (run row30654Orientation.signs 14 0x827480738463703232b6736463b843877386b86363a853a8a5868476))).map Grid.toRows)
private def box30654_13_gram25_run0 : Option (Grid 12) := box30654_13_gram25_run0Rows.map Grid.ofRows
private theorem box30654_13_gram25_run0_eq : (box30654_13_gram24_left.bind (run row30654Orientation.signs 14 0x827480738463703232b6736463b843877386b86363a853a8a5868476)) = box30654_13_gram25_run0 := by decide +kernel

private theorem box30654_13_gram25_run : box30654_13_gram24_left.bind (run row30654Orientation.signs 14 0x827480738463703232b6736463b843877386b86363a853a8a5868476) = box30654_13_gram25_run0 :=
  box30654_13_gram25_run0_eq

private def box30654_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram25_run0 0 0 6 7 (104269197212971) false).map Grid.toRows)
private def box30654_13_gram25_left : Option (Grid 12) := box30654_13_gram25_leftRows.map Grid.ofRows
private theorem box30654_13_gram25_left_eq : splitChild? row30654Orientation.signs box30654_13_gram25_run0 0 0 6 7 (104269197212971) false = box30654_13_gram25_left := by decide +kernel

private def box30654_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram25_run0 0 0 6 7 (104269197212971) true).map Grid.toRows)
private def box30654_13_gram25_right : Option (Grid 12) := box30654_13_gram25_rightRows.map Grid.ofRows
private theorem box30654_13_gram25_right_eq : splitChild? row30654Orientation.signs box30654_13_gram25_run0 0 0 6 7 (104269197212971) true = box30654_13_gram25_right := by decide +kernel

private def box30654_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram25_left.bind (run row30654Orientation.signs 21 0x604360424051438754a6847650b3b082b0727032a4b9b3a964b742b7a3b632b6b5a67386ba76b2768276))).map Grid.toRows)
private def box30654_13_gram26_run0 : Option (Grid 12) := box30654_13_gram26_run0Rows.map Grid.ofRows
private theorem box30654_13_gram26_run0_eq : (box30654_13_gram25_left.bind (run row30654Orientation.signs 21 0x604360424051438754a6847650b3b082b0727032a4b9b3a964b742b7a3b632b6b5a67386ba76b2768276)) = box30654_13_gram26_run0 := by decide +kernel

private theorem box30654_13_gram26_run : box30654_13_gram25_left.bind (run row30654Orientation.signs 21 0x604360424051438754a6847650b3b082b0727032a4b9b3a964b742b7a3b632b6b5a67386ba76b2768276) = box30654_13_gram26_run0 :=
  box30654_13_gram26_run0_eq

def box30654_13_gram26 : Tree 12 := .close 21 0x604360424051438754a6847650b3b082b0727032a4b9b3a964b742b7a3b632b6b5a67386ba76b2768276
private theorem box30654_13_gram26_checked : box30654_13_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box30654_13_gram26_run (by decide +kernel)

private def box30654_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram25_right.bind (run row30654Orientation.signs 5 0xa9839843438773868476))).map Grid.toRows)
private def box30654_13_gram27_run0 : Option (Grid 12) := box30654_13_gram27_run0Rows.map Grid.ofRows
private theorem box30654_13_gram27_run0_eq : (box30654_13_gram25_right.bind (run row30654Orientation.signs 5 0xa9839843438773868476)) = box30654_13_gram27_run0 := by decide +kernel

private theorem box30654_13_gram27_run : box30654_13_gram25_right.bind (run row30654Orientation.signs 5 0xa9839843438773868476) = box30654_13_gram27_run0 :=
  box30654_13_gram27_run0_eq

def box30654_13_gram27 : Tree 12 := .close 5 0xa9839843438773868476
private theorem box30654_13_gram27_checked : box30654_13_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box30654_13_gram27_run (by decide +kernel)

def box30654_13_gram25 : Tree 12 := .split 14 0x827480738463703232b6736463b843877386b86363a853a8a5868476 6 7 (104269197212971) box30654_13_gram26 box30654_13_gram27
private theorem box30654_13_gram25_checked : box30654_13_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box30654_13_gram25_run box30654_13_gram25_left_eq box30654_13_gram25_right_eq box30654_13_gram26_checked box30654_13_gram27_checked

private def box30654_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram24_right.bind (run row30654Orientation.signs 4 0x63a896a7a5869764))).map Grid.toRows)
private def box30654_13_gram28_run0 : Option (Grid 12) := box30654_13_gram28_run0Rows.map Grid.ofRows
private theorem box30654_13_gram28_run0_eq : (box30654_13_gram24_right.bind (run row30654Orientation.signs 4 0x63a896a7a5869764)) = box30654_13_gram28_run0 := by decide +kernel

private theorem box30654_13_gram28_run : box30654_13_gram24_right.bind (run row30654Orientation.signs 4 0x63a896a7a5869764) = box30654_13_gram28_run0 :=
  box30654_13_gram28_run0_eq

private def box30654_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram28_run0 0 0 6 7 (104269197212971) false).map Grid.toRows)
private def box30654_13_gram28_left : Option (Grid 12) := box30654_13_gram28_leftRows.map Grid.ofRows
private theorem box30654_13_gram28_left_eq : splitChild? row30654Orientation.signs box30654_13_gram28_run0 0 0 6 7 (104269197212971) false = box30654_13_gram28_left := by decide +kernel

private def box30654_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram28_run0 0 0 6 7 (104269197212971) true).map Grid.toRows)
private def box30654_13_gram28_right : Option (Grid 12) := box30654_13_gram28_rightRows.map Grid.ofRows
private theorem box30654_13_gram28_right_eq : splitChild? row30654Orientation.signs box30654_13_gram28_run0 0 0 6 7 (104269197212971) true = box30654_13_gram28_right := by decide +kernel

private def box30654_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram28_left.bind (run row30654Orientation.signs 32 0xa16561a46153a14221303120321061b531b5a16521a461b3b153b143a1436143b1a2534121303120321031b5a16521a4b143a1436143b1a22130312031b5a16521a4b1949174b1436143312097b6a17571a421a4b476a175a16571a461433120a4b9b3a932b6b5a675a654a64386ba76a17571a421a4a764a175b174a1747154a4b9b3a996b796a764a7a3b6a2b675a654a6ba768476a7649764a4b9b3a964b742b797b67586ba76b276))).map Grid.toRows)
private def box30654_13_gram29_run0 : Option (Grid 12) := box30654_13_gram29_run0Rows.map Grid.ofRows
private theorem box30654_13_gram29_run0_eq : (box30654_13_gram28_left.bind (run row30654Orientation.signs 32 0xa16561a46153a14221303120321061b531b5a16521a461b3b153b143a1436143b1a2534121303120321031b5a16521a4b143a1436143b1a22130312031b5a16521a4b1949174b1436143312097b6a17571a421a4b476a175a16571a461433120a4b9b3a932b6b5a675a654a64386ba76a17571a421a4a764a175b174a1747154a4b9b3a996b796a764a7a3b6a2b675a654a6ba768476a7649764a4b9b3a964b742b797b67586ba76b276)) = box30654_13_gram29_run0 := by decide +kernel

private def box30654_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram29_run0.bind (run row30654Orientation.signs 32 0xa16561a46153a14221303120321061b531b5a16521a461b3b153b143a1436143b1a2534121303120321031b5a16521a4b143a1436143b1a22130312031b5a16521a4b1949174b1436143312097b6a17571a421a4b476a175a16571a461433120a4b9b3a932b6b5a675a6))).map Grid.toRows)
private def box30654_13_gram29_run32 : Option (Grid 12) := box30654_13_gram29_run32Rows.map Grid.ofRows
private theorem box30654_13_gram29_run32_eq : (box30654_13_gram29_run0.bind (run row30654Orientation.signs 32 0xa16561a46153a14221303120321061b531b5a16521a461b3b153b143a1436143b1a2534121303120321031b5a16521a4b143a1436143b1a22130312031b5a16521a4b1949174b1436143312097b6a17571a421a4b476a175a16571a461433120a4b9b3a932b6b5a675a6)) = box30654_13_gram29_run32 := by decide +kernel

private def box30654_13_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram29_run32.bind (run row30654Orientation.signs 21 0xa16561a46153a14221303120321061b531b5a16521a461b3b153b143a1436143b1a25341213031203210))).map Grid.toRows)
private def box30654_13_gram29_run64 : Option (Grid 12) := box30654_13_gram29_run64Rows.map Grid.ofRows
private theorem box30654_13_gram29_run64_eq : (box30654_13_gram29_run32.bind (run row30654Orientation.signs 21 0xa16561a46153a14221303120321061b531b5a16521a461b3b153b143a1436143b1a25341213031203210)) = box30654_13_gram29_run64 := by decide +kernel

private theorem box30654_13_gram29_run : box30654_13_gram28_left.bind (run row30654Orientation.signs 85 0xa16561a46153a14221303120321061b531b5a16521a461b3b153b143a1436143b1a2534121303120321031b5a16521a4b143a1436143b1a22130312031b5a16521a4b1949174b1436143312097b6a17571a421a4b476a175a16571a461433120a4b9b3a932b6b5a675a654a64386ba76a17571a421a4a764a175b174a1747154a4b9b3a996b796a764a7a3b6a2b675a654a6ba768476a7649764a4b9b3a964b742b797b67586ba76b276) = box30654_13_gram29_run64 :=
  run_from_eq row30654Orientation.signs 32 53 0xa16561a46153a14221303120321061b531b5a16521a461b3b153b143a1436143b1a2534121303120321031b5a16521a4b143a1436143b1a22130312031b5a16521a4b1949174b1436143312097b6a17571a421a4b476a175a16571a461433120a4b9b3a932b6b5a675a654a64386ba76a17571a421a4a764a175b174a1747154a4b9b3a996b796a764a7a3b6a2b675a654a6ba768476a7649764a4b9b3a964b742b797b67586ba76b276 box30654_13_gram29_run0_eq (run_from_eq row30654Orientation.signs 32 21 0xa16561a46153a14221303120321061b531b5a16521a461b3b153b143a1436143b1a2534121303120321031b5a16521a4b143a1436143b1a22130312031b5a16521a4b1949174b1436143312097b6a17571a421a4b476a175a16571a461433120a4b9b3a932b6b5a675a6 box30654_13_gram29_run32_eq (box30654_13_gram29_run64_eq))

def box30654_13_gram29 : Tree 12 := .close 85 0xa16561a46153a14221303120321061b531b5a16521a461b3b153b143a1436143b1a2534121303120321031b5a16521a4b143a1436143b1a22130312031b5a16521a4b1949174b1436143312097b6a17571a421a4b476a175a16571a461433120a4b9b3a932b6b5a675a654a64386ba76a17571a421a4a764a175b174a1747154a4b9b3a996b796a764a7a3b6a2b675a654a6ba768476a7649764a4b9b3a964b742b797b67586ba76b276
private theorem box30654_13_gram29_checked : box30654_13_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box30654_13_gram29_run (by decide +kernel)

private def box30654_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram28_right.bind (run row30654Orientation.signs 14 0x96b796a797b6976496b796a764a797b6a764976464b796a764a79764))).map Grid.toRows)
private def box30654_13_gram30_run0 : Option (Grid 12) := box30654_13_gram30_run0Rows.map Grid.ofRows
private theorem box30654_13_gram30_run0_eq : (box30654_13_gram28_right.bind (run row30654Orientation.signs 14 0x96b796a797b6976496b796a764a797b6a764976464b796a764a79764)) = box30654_13_gram30_run0 := by decide +kernel

private theorem box30654_13_gram30_run : box30654_13_gram28_right.bind (run row30654Orientation.signs 14 0x96b796a797b6976496b796a764a797b6a764976464b796a764a79764) = box30654_13_gram30_run0 :=
  box30654_13_gram30_run0_eq

def box30654_13_gram30 : Tree 12 := .close 14 0x96b796a797b6976496b796a764a797b6a764976464b796a764a79764
private theorem box30654_13_gram30_checked : box30654_13_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box30654_13_gram30_run (by decide +kernel)

def box30654_13_gram28 : Tree 12 := .split 4 0x63a896a7a5869764 6 7 (104269197212971) box30654_13_gram29 box30654_13_gram30
private theorem box30654_13_gram28_checked : box30654_13_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box30654_13_gram28_run box30654_13_gram28_left_eq box30654_13_gram28_right_eq box30654_13_gram29_checked box30654_13_gram30_checked

def box30654_13_gram24 : Tree 12 := .split 9 0xba42ba74a764b46264b742b796a764a7b276 6 8 (-93328210768595) box30654_13_gram25 box30654_13_gram28
private theorem box30654_13_gram24_checked : box30654_13_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box30654_13_gram24_run box30654_13_gram24_left_eq box30654_13_gram24_right_eq box30654_13_gram25_checked box30654_13_gram28_checked

def box30654_13_gram8 : Tree 12 := .split 3 0xb46264a7b276 6 7 (93328210768593) box30654_13_gram9 box30654_13_gram24
private theorem box30654_13_gram8_checked : box30654_13_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box30654_13_gram8_run box30654_13_gram8_left_eq box30654_13_gram8_right_eq box30654_13_gram9_checked box30654_13_gram24_checked

def box30654_13_gram6 : Tree 12 := .split 3 0xa36563b8a586 6 7 (71446237879838) box30654_13_gram7 box30654_13_gram8
private theorem box30654_13_gram6_checked : box30654_13_gram6.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box30654_13_gram6_run box30654_13_gram6_left_eq box30654_13_gram6_right_eq box30654_13_gram7_checked box30654_13_gram8_checked

private def box30654_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram5_right.bind (run row30654Orientation.signs 4 0xa865a58686a5a586))).map Grid.toRows)
private def box30654_13_gram31_run0 : Option (Grid 12) := box30654_13_gram31_run0Rows.map Grid.ofRows
private theorem box30654_13_gram31_run0_eq : (box30654_13_gram5_right.bind (run row30654Orientation.signs 4 0xa865a58686a5a586)) = box30654_13_gram31_run0 := by decide +kernel

private theorem box30654_13_gram31_run : box30654_13_gram5_right.bind (run row30654Orientation.signs 4 0xa865a58686a5a586) = box30654_13_gram31_run0 :=
  box30654_13_gram31_run0_eq

def box30654_13_gram31 : Tree 12 := .close 4 0xa865a58686a5a586
private theorem box30654_13_gram31_checked : box30654_13_gram31.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box30654_13_gram31_run (by decide +kernel)

def box30654_13_gram5 : Tree 12 := .split 1 0x6385 6 8 (-71446237879839) box30654_13_gram6 box30654_13_gram31
private theorem box30654_13_gram5_checked : box30654_13_gram5.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_13_gram5_run box30654_13_gram5_left_eq box30654_13_gram5_right_eq box30654_13_gram6_checked box30654_13_gram31_checked

def box30654_13_gram1 : Tree 12 := .split 1 0x6472 6 8 (-115210183657350) box30654_13_gram2 box30654_13_gram5
private theorem box30654_13_gram1_checked : box30654_13_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_13_gram1_run box30654_13_gram1_left_eq box30654_13_gram1_right_eq box30654_13_gram2_checked box30654_13_gram5_checked

private def box30654_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram0_right.bind (run row30654Orientation.signs 18 0x64b776a464b776a464b776a464b776a464b776a464b776a464b7b473738586b764a775b6))).map Grid.toRows)
private def box30654_13_gram32_run0 : Option (Grid 12) := box30654_13_gram32_run0Rows.map Grid.ofRows
private theorem box30654_13_gram32_run0_eq : (box30654_13_gram0_right.bind (run row30654Orientation.signs 18 0x64b776a464b776a464b776a464b776a464b776a464b776a464b7b473738586b764a775b6)) = box30654_13_gram32_run0 := by decide +kernel

private theorem box30654_13_gram32_run : box30654_13_gram0_right.bind (run row30654Orientation.signs 18 0x64b776a464b776a464b776a464b776a464b776a464b776a464b7b473738586b764a775b6) = box30654_13_gram32_run0 :=
  box30654_13_gram32_run0_eq

private def box30654_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram32_run0 0 0 6 8 (-82973834839627) false).map Grid.toRows)
private def box30654_13_gram32_left : Option (Grid 12) := box30654_13_gram32_leftRows.map Grid.ofRows
private theorem box30654_13_gram32_left_eq : splitChild? row30654Orientation.signs box30654_13_gram32_run0 0 0 6 8 (-82973834839627) false = box30654_13_gram32_left := by decide +kernel

private def box30654_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_13_gram32_run0 0 0 6 8 (-82973834839627) true).map Grid.toRows)
private def box30654_13_gram32_right : Option (Grid 12) := box30654_13_gram32_rightRows.map Grid.ofRows
private theorem box30654_13_gram32_right_eq : splitChild? row30654Orientation.signs box30654_13_gram32_run0 0 0 6 8 (-82973834839627) true = box30654_13_gram32_right := by decide +kernel

private def box30654_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram32_left.bind (run row30654Orientation.signs 17 0xb764b462764264b742b764a742a7b27676a4a76464b776a464b7b46264b776b8b286))).map Grid.toRows)
private def box30654_13_gram33_run0 : Option (Grid 12) := box30654_13_gram33_run0Rows.map Grid.ofRows
private theorem box30654_13_gram33_run0_eq : (box30654_13_gram32_left.bind (run row30654Orientation.signs 17 0xb764b462764264b742b764a742a7b27676a4a76464b776a464b7b46264b776b8b286)) = box30654_13_gram33_run0 := by decide +kernel

private theorem box30654_13_gram33_run : box30654_13_gram32_left.bind (run row30654Orientation.signs 17 0xb764b462764264b742b764a742a7b27676a4a76464b776a464b7b46264b776b8b286) = box30654_13_gram33_run0 :=
  box30654_13_gram33_run0_eq

def box30654_13_gram33 : Tree 12 := .close 17 0xb764b462764264b742b764a742a7b27676a4a76464b776a464b7b46264b776b8b286
private theorem box30654_13_gram33_checked : box30654_13_gram33.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box30654_13_gram33_run (by decide +kernel)

private def box30654_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram32_right.bind (run row30654Orientation.signs 32 0xb764b46264b742b764a7b476b27676a4a76464b776a464b7b4a676a464b7b4a6ba85b47364b7a586738686a576a4b47364b7a586738686a576a4b47364b7a586738686a576a4b47364b7b4a7a586738686a5ba8576a464b7a586638576a4))).map Grid.toRows)
private def box30654_13_gram34_run0 : Option (Grid 12) := box30654_13_gram34_run0Rows.map Grid.ofRows
private theorem box30654_13_gram34_run0_eq : (box30654_13_gram32_right.bind (run row30654Orientation.signs 32 0xb764b46264b742b764a7b476b27676a4a76464b776a464b7b4a676a464b7b4a6ba85b47364b7a586738686a576a4b47364b7a586738686a576a4b47364b7a586738686a576a4b47364b7b4a7a586738686a5ba8576a464b7a586638576a4)) = box30654_13_gram34_run0 := by decide +kernel

private def box30654_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_13_gram34_run0.bind (run row30654Orientation.signs 15 0xb764b46264b742b764a7b476b27676a4a76464b776a464b7b4a676a464b7))).map Grid.toRows)
private def box30654_13_gram34_run32 : Option (Grid 12) := box30654_13_gram34_run32Rows.map Grid.ofRows
private theorem box30654_13_gram34_run32_eq : (box30654_13_gram34_run0.bind (run row30654Orientation.signs 15 0xb764b46264b742b764a7b476b27676a4a76464b776a464b7b4a676a464b7)) = box30654_13_gram34_run32 := by decide +kernel

private theorem box30654_13_gram34_run : box30654_13_gram32_right.bind (run row30654Orientation.signs 47 0xb764b46264b742b764a7b476b27676a4a76464b776a464b7b4a676a464b7b4a6ba85b47364b7a586738686a576a4b47364b7a586738686a576a4b47364b7a586738686a576a4b47364b7b4a7a586738686a5ba8576a464b7a586638576a4) = box30654_13_gram34_run32 :=
  run_from_eq row30654Orientation.signs 32 15 0xb764b46264b742b764a7b476b27676a4a76464b776a464b7b4a676a464b7b4a6ba85b47364b7a586738686a576a4b47364b7a586738686a576a4b47364b7a586738686a576a4b47364b7b4a7a586738686a5ba8576a464b7a586638576a4 box30654_13_gram34_run0_eq (box30654_13_gram34_run32_eq)

def box30654_13_gram34 : Tree 12 := .close 47 0xb764b46264b742b764a7b476b27676a4a76464b776a464b7b4a676a464b7b4a6ba85b47364b7a586738686a576a4b47364b7a586738686a576a4b47364b7a586738686a576a4b47364b7b4a7a586738686a5ba8576a464b7a586638576a4
private theorem box30654_13_gram34_checked : box30654_13_gram34.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box30654_13_gram34_run (by decide +kernel)

def box30654_13_gram32 : Tree 12 := .split 18 0x64b776a464b776a464b776a464b776a464b776a464b776a464b7b473738586b764a775b6 6 8 (-82973834839627) box30654_13_gram33 box30654_13_gram34
private theorem box30654_13_gram32_checked : box30654_13_gram32.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_13_gram32_run box30654_13_gram32_left_eq box30654_13_gram32_right_eq box30654_13_gram33_checked box30654_13_gram34_checked

def box30654_13_gram0 : Tree 12 := .split 2 0x53b842a7 6 7 (115210183657349) box30654_13_gram1 box30654_13_gram32
private theorem box30654_13_gram0_checked : box30654_13_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_13_start = true :=
  Tree.checkToFrom_split_eq box30654_13_gram0_run box30654_13_gram0_left_eq box30654_13_gram0_right_eq box30654_13_gram1_checked box30654_13_gram32_checked

def box30654_13 : CoherenceTree 12 := .box box30654_13_gram0

theorem box30654_13_checked : box30654_13.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30654_13_gram0)
    box30654_13_start_eq box30654_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
