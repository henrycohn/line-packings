module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27789_13_start : Option (Grid 12) := box27789_13_startRows.map Grid.ofRows
private theorem box27789_13_start_eq : (some (angleStart row27789Pattern row27789Cuts (208590549928640, 208959985835573))) = box27789_13_start := by decide +kernel

private def box27789_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_13_start.bind (run row27789Orientation.signs 17 0x61b8ba95a39591b481b4b18495a3a95384b1b481b74153a9a39581b4b184a093a953))).map Grid.toRows)
private def box27789_13_gram0_run0 : Option (Grid 12) := box27789_13_gram0_run0Rows.map Grid.ofRows
private theorem box27789_13_gram0_run0_eq : (box27789_13_start.bind (run row27789Orientation.signs 17 0x61b8ba95a39591b481b4b18495a3a95384b1b481b74153a9a39581b4b184a093a953)) = box27789_13_gram0_run0 := by decide +kernel

private theorem box27789_13_gram0_run : box27789_13_start.bind (run row27789Orientation.signs 17 0x61b8ba95a39591b481b4b18495a3a95384b1b481b74153a9a39581b4b184a093a953) = box27789_13_gram0_run0 :=
  box27789_13_gram0_run0_eq

private def box27789_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_13_gram0_run0 0 0 1 10 (124857553895700) false).map Grid.toRows)
private def box27789_13_gram0_left : Option (Grid 12) := box27789_13_gram0_leftRows.map Grid.ofRows
private theorem box27789_13_gram0_left_eq : splitChild? row27789Orientation.signs box27789_13_gram0_run0 0 0 1 10 (124857553895700) false = box27789_13_gram0_left := by decide +kernel

private def box27789_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_13_gram0_run0 0 0 1 10 (124857553895700) true).map Grid.toRows)
private def box27789_13_gram0_right : Option (Grid 12) := box27789_13_gram0_rightRows.map Grid.ofRows
private theorem box27789_13_gram0_right_eq : splitChild? row27789Orientation.signs box27789_13_gram0_run0 0 0 1 10 (124857553895700) true = box27789_13_gram0_right := by decide +kernel

private def box27789_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_13_gram0_left.bind (run row27789Orientation.signs 31 0x549363b961b943b86198b3a5439597a491a471a47094b384a953985397a154a153414031439585b497a4a194549354a1984143b8b3a591a5a19591a4ba41))).map Grid.toRows)
private def box27789_13_gram1_run0 : Option (Grid 12) := box27789_13_gram1_run0Rows.map Grid.ofRows
private theorem box27789_13_gram1_run0_eq : (box27789_13_gram0_left.bind (run row27789Orientation.signs 31 0x549363b961b943b86198b3a5439597a491a471a47094b384a953985397a154a153414031439585b497a4a194549354a1984143b8b3a591a5a19591a4ba41)) = box27789_13_gram1_run0 := by decide +kernel

private theorem box27789_13_gram1_run : box27789_13_gram0_left.bind (run row27789Orientation.signs 31 0x549363b961b943b86198b3a5439597a491a471a47094b384a953985397a154a153414031439585b497a4a194549354a1984143b8b3a591a5a19591a4ba41) = box27789_13_gram1_run0 :=
  box27789_13_gram1_run0_eq

private def box27789_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_13_gram1_run0 0 0 1 10 (98303907327874) false).map Grid.toRows)
private def box27789_13_gram1_left : Option (Grid 12) := box27789_13_gram1_leftRows.map Grid.ofRows
private theorem box27789_13_gram1_left_eq : splitChild? row27789Orientation.signs box27789_13_gram1_run0 0 0 1 10 (98303907327874) false = box27789_13_gram1_left := by decide +kernel

private def box27789_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_13_gram1_run0 0 0 1 10 (98303907327874) true).map Grid.toRows)
private def box27789_13_gram1_right : Option (Grid 12) := box27789_13_gram1_rightRows.map Grid.ofRows
private theorem box27789_13_gram1_right_eq : splitChild? row27789Orientation.signs box27789_13_gram1_run0 0 0 1 10 (98303907327874) true = box27789_13_gram1_right := by decide +kernel

private def box27789_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_13_gram1_left.bind (run row27789Orientation.signs 8 0xa0838063607276b1b7a1ba51ba41a031))).map Grid.toRows)
private def box27789_13_gram2_run0 : Option (Grid 12) := box27789_13_gram2_run0Rows.map Grid.ofRows
private theorem box27789_13_gram2_run0_eq : (box27789_13_gram1_left.bind (run row27789Orientation.signs 8 0xa0838063607276b1b7a1ba51ba41a031)) = box27789_13_gram2_run0 := by decide +kernel

private theorem box27789_13_gram2_run : box27789_13_gram1_left.bind (run row27789Orientation.signs 8 0xa0838063607276b1b7a1ba51ba41a031) = box27789_13_gram2_run0 :=
  box27789_13_gram2_run0_eq

def box27789_13_gram2 : Tree 12 := .close 8 0xa0838063607276b1b7a1ba51ba41a031
private theorem box27789_13_gram2_checked : box27789_13_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box27789_13_gram2_run (by decide +kernel)

private def box27789_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_13_gram1_right.bind (run row27789Orientation.signs 27 0x8160613080b6b09660836173607276b1b7a173a1b751b041403161b97395439591a471a47094a95397a154a18091ba81534190314031))).map Grid.toRows)
private def box27789_13_gram3_run0 : Option (Grid 12) := box27789_13_gram3_run0Rows.map Grid.ofRows
private theorem box27789_13_gram3_run0_eq : (box27789_13_gram1_right.bind (run row27789Orientation.signs 27 0x8160613080b6b09660836173607276b1b7a173a1b751b041403161b97395439591a471a47094a95397a154a18091ba81534190314031)) = box27789_13_gram3_run0 := by decide +kernel

private theorem box27789_13_gram3_run : box27789_13_gram1_right.bind (run row27789Orientation.signs 27 0x8160613080b6b09660836173607276b1b7a173a1b751b041403161b97395439591a471a47094a95397a154a18091ba81534190314031) = box27789_13_gram3_run0 :=
  box27789_13_gram3_run0_eq

def box27789_13_gram3 : Tree 12 := .close 27 0x8160613080b6b09660836173607276b1b7a173a1b751b041403161b97395439591a471a47094a95397a154a18091ba81534190314031
private theorem box27789_13_gram3_checked : box27789_13_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27789_13_gram3_run (by decide +kernel)

def box27789_13_gram1 : Tree 12 := .split 31 0x549363b961b943b86198b3a5439597a491a471a47094b384a953985397a154a153414031439585b497a4a194549354a1984143b8b3a591a5a19591a4ba41 1 10 (98303907327874) box27789_13_gram2 box27789_13_gram3
private theorem box27789_13_gram1_checked : box27789_13_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27789_13_gram1_run box27789_13_gram1_left_eq box27789_13_gram1_right_eq box27789_13_gram2_checked box27789_13_gram3_checked

private def box27789_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_13_gram0_right.bind (run row27789Orientation.signs 6 0xa18484b1b1a5a184a6b9ba81))).map Grid.toRows)
private def box27789_13_gram4_run0 : Option (Grid 12) := box27789_13_gram4_run0Rows.map Grid.ofRows
private theorem box27789_13_gram4_run0_eq : (box27789_13_gram0_right.bind (run row27789Orientation.signs 6 0xa18484b1b1a5a184a6b9ba81)) = box27789_13_gram4_run0 := by decide +kernel

private theorem box27789_13_gram4_run : box27789_13_gram0_right.bind (run row27789Orientation.signs 6 0xa18484b1b1a5a184a6b9ba81) = box27789_13_gram4_run0 :=
  box27789_13_gram4_run0_eq

private def box27789_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_13_gram4_run0 0 0 1 10 (158748706350175) false).map Grid.toRows)
private def box27789_13_gram4_left : Option (Grid 12) := box27789_13_gram4_leftRows.map Grid.ofRows
private theorem box27789_13_gram4_left_eq : splitChild? row27789Orientation.signs box27789_13_gram4_run0 0 0 1 10 (158748706350175) false = box27789_13_gram4_left := by decide +kernel

private def box27789_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_13_gram4_run0 0 0 1 10 (158748706350175) true).map Grid.toRows)
private def box27789_13_gram4_right : Option (Grid 12) := box27789_13_gram4_rightRows.map Grid.ofRows
private theorem box27789_13_gram4_right_eq : splitChild? row27789Orientation.signs box27789_13_gram4_run0 0 0 1 10 (158748706350175) true = box27789_13_gram4_right := by decide +kernel

private def box27789_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_13_gram4_left.bind (run row27789Orientation.signs 6 0xb78187a1a091b1a591a571a4))).map Grid.toRows)
private def box27789_13_gram5_run0 : Option (Grid 12) := box27789_13_gram5_run0Rows.map Grid.ofRows
private theorem box27789_13_gram5_run0_eq : (box27789_13_gram4_left.bind (run row27789Orientation.signs 6 0xb78187a1a091b1a591a571a4)) = box27789_13_gram5_run0 := by decide +kernel

private theorem box27789_13_gram5_run : box27789_13_gram4_left.bind (run row27789Orientation.signs 6 0xb78187a1a091b1a591a571a4) = box27789_13_gram5_run0 :=
  box27789_13_gram5_run0_eq

private def box27789_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_13_gram5_run0 0 0 3 10 (-46514590240387) false).map Grid.toRows)
private def box27789_13_gram5_left : Option (Grid 12) := box27789_13_gram5_leftRows.map Grid.ofRows
private theorem box27789_13_gram5_left_eq : splitChild? row27789Orientation.signs box27789_13_gram5_run0 0 0 3 10 (-46514590240387) false = box27789_13_gram5_left := by decide +kernel

private def box27789_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_13_gram5_run0 0 0 3 10 (-46514590240387) true).map Grid.toRows)
private def box27789_13_gram5_right : Option (Grid 12) := box27789_13_gram5_rightRows.map Grid.ofRows
private theorem box27789_13_gram5_right_eq : splitChild? row27789Orientation.signs box27789_13_gram5_run0 0 0 3 10 (-46514590240387) true = box27789_13_gram5_right := by decide +kernel

private def box27789_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_13_gram5_left.bind (run row27789Orientation.signs 25 0xa063a053607276b1a0517051b7415031a6b963b961b9b3a953a961a950a9b3a891a5a39571a495a391a3a693a193a953a031))).map Grid.toRows)
private def box27789_13_gram6_run0 : Option (Grid 12) := box27789_13_gram6_run0Rows.map Grid.ofRows
private theorem box27789_13_gram6_run0_eq : (box27789_13_gram5_left.bind (run row27789Orientation.signs 25 0xa063a053607276b1a0517051b7415031a6b963b961b9b3a953a961a950a9b3a891a5a39571a495a391a3a693a193a953a031)) = box27789_13_gram6_run0 := by decide +kernel

private theorem box27789_13_gram6_run : box27789_13_gram5_left.bind (run row27789Orientation.signs 25 0xa063a053607276b1a0517051b7415031a6b963b961b9b3a953a961a950a9b3a891a5a39571a495a391a3a693a193a953a031) = box27789_13_gram6_run0 :=
  box27789_13_gram6_run0_eq

def box27789_13_gram6 : Tree 12 := .close 25 0xa063a053607276b1a0517051b7415031a6b963b961b9b3a953a961a950a9b3a891a5a39571a495a391a3a693a193a953a031
private theorem box27789_13_gram6_checked : box27789_13_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box27789_13_gram6_run (by decide +kernel)

private def box27789_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_13_gram5_right.bind (run row27789Orientation.signs 4 0x98b198a391a3a693))).map Grid.toRows)
private def box27789_13_gram7_run0 : Option (Grid 12) := box27789_13_gram7_run0Rows.map Grid.ofRows
private theorem box27789_13_gram7_run0_eq : (box27789_13_gram5_right.bind (run row27789Orientation.signs 4 0x98b198a391a3a693)) = box27789_13_gram7_run0 := by decide +kernel

private theorem box27789_13_gram7_run : box27789_13_gram5_right.bind (run row27789Orientation.signs 4 0x98b198a391a3a693) = box27789_13_gram7_run0 :=
  box27789_13_gram7_run0_eq

private def box27789_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_13_gram7_run0 0 0 1 10 (141803130122937) false).map Grid.toRows)
private def box27789_13_gram7_left : Option (Grid 12) := box27789_13_gram7_leftRows.map Grid.ofRows
private theorem box27789_13_gram7_left_eq : splitChild? row27789Orientation.signs box27789_13_gram7_run0 0 0 1 10 (141803130122937) false = box27789_13_gram7_left := by decide +kernel

private def box27789_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_13_gram7_run0 0 0 1 10 (141803130122937) true).map Grid.toRows)
private def box27789_13_gram7_right : Option (Grid 12) := box27789_13_gram7_rightRows.map Grid.ofRows
private theorem box27789_13_gram7_right_eq : splitChild? row27789Orientation.signs box27789_13_gram7_run0 0 0 1 10 (141803130122937) true = box27789_13_gram7_right := by decide +kernel

private def box27789_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_13_gram7_left.bind (run row27789Orientation.signs 20 0xa074a08380636072706276b1b7817051b74161b950a9619891a571a480a360a350a387a175a1a031))).map Grid.toRows)
private def box27789_13_gram8_run0 : Option (Grid 12) := box27789_13_gram8_run0Rows.map Grid.ofRows
private theorem box27789_13_gram8_run0_eq : (box27789_13_gram7_left.bind (run row27789Orientation.signs 20 0xa074a08380636072706276b1b7817051b74161b950a9619891a571a480a360a350a387a175a1a031)) = box27789_13_gram8_run0 := by decide +kernel

private theorem box27789_13_gram8_run : box27789_13_gram7_left.bind (run row27789Orientation.signs 20 0xa074a08380636072706276b1b7817051b74161b950a9619891a571a480a360a350a387a175a1a031) = box27789_13_gram8_run0 :=
  box27789_13_gram8_run0_eq

def box27789_13_gram8 : Tree 12 := .close 20 0xa074a08380636072706276b1b7817051b74161b950a9619891a571a480a360a350a387a175a1a031
private theorem box27789_13_gram8_checked : box27789_13_gram8.checkToFrom row27789Orientation.signs (fun _ => false) box27789_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box27789_13_gram8_run (by decide +kernel)

private def box27789_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_13_gram7_right.bind (run row27789Orientation.signs 20 0x80968063607276b1b7a17051b741903161b9b1a575a471a491a380a350a3504354a143a1ba81a031))).map Grid.toRows)
private def box27789_13_gram9_run0 : Option (Grid 12) := box27789_13_gram9_run0Rows.map Grid.ofRows
private theorem box27789_13_gram9_run0_eq : (box27789_13_gram7_right.bind (run row27789Orientation.signs 20 0x80968063607276b1b7a17051b741903161b9b1a575a471a491a380a350a3504354a143a1ba81a031)) = box27789_13_gram9_run0 := by decide +kernel

private theorem box27789_13_gram9_run : box27789_13_gram7_right.bind (run row27789Orientation.signs 20 0x80968063607276b1b7a17051b741903161b9b1a575a471a491a380a350a3504354a143a1ba81a031) = box27789_13_gram9_run0 :=
  box27789_13_gram9_run0_eq

def box27789_13_gram9 : Tree 12 := .close 20 0x80968063607276b1b7a17051b741903161b9b1a575a471a491a380a350a3504354a143a1ba81a031
private theorem box27789_13_gram9_checked : box27789_13_gram9.checkToFrom row27789Orientation.signs (fun _ => false) box27789_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box27789_13_gram9_run (by decide +kernel)

def box27789_13_gram7 : Tree 12 := .split 4 0x98b198a391a3a693 1 10 (141803130122937) box27789_13_gram8 box27789_13_gram9
private theorem box27789_13_gram7_checked : box27789_13_gram7.checkToFrom row27789Orientation.signs (fun _ => false) box27789_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27789_13_gram7_run box27789_13_gram7_left_eq box27789_13_gram7_right_eq box27789_13_gram8_checked box27789_13_gram9_checked

def box27789_13_gram5 : Tree 12 := .split 6 0xb78187a1a091b1a591a571a4 3 10 (-46514590240387) box27789_13_gram6 box27789_13_gram7
private theorem box27789_13_gram5_checked : box27789_13_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27789_13_gram5_run box27789_13_gram5_left_eq box27789_13_gram5_right_eq box27789_13_gram6_checked box27789_13_gram7_checked

private def box27789_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_13_gram4_right.bind (run row27789Orientation.signs 27 0x6043607276b143b170b140b1b7a1b4a143a1b0a1b0916481ba51b031a03163b961b9b3a9a3b8b3a8a1b5b3a5b1a571a491a3ba81ba51))).map Grid.toRows)
private def box27789_13_gram10_run0 : Option (Grid 12) := box27789_13_gram10_run0Rows.map Grid.ofRows
private theorem box27789_13_gram10_run0_eq : (box27789_13_gram4_right.bind (run row27789Orientation.signs 27 0x6043607276b143b170b140b1b7a1b4a143a1b0a1b0916481ba51b031a03163b961b9b3a9a3b8b3a8a1b5b3a5b1a571a491a3ba81ba51)) = box27789_13_gram10_run0 := by decide +kernel

private theorem box27789_13_gram10_run : box27789_13_gram4_right.bind (run row27789Orientation.signs 27 0x6043607276b143b170b140b1b7a1b4a143a1b0a1b0916481ba51b031a03163b961b9b3a9a3b8b3a8a1b5b3a5b1a571a491a3ba81ba51) = box27789_13_gram10_run0 :=
  box27789_13_gram10_run0_eq

def box27789_13_gram10 : Tree 12 := .close 27 0x6043607276b143b170b140b1b7a1b4a143a1b0a1b0916481ba51b031a03163b961b9b3a9a3b8b3a8a1b5b3a5b1a571a491a3ba81ba51
private theorem box27789_13_gram10_checked : box27789_13_gram10.checkToFrom row27789Orientation.signs (fun _ => false) box27789_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27789_13_gram10_run (by decide +kernel)

def box27789_13_gram4 : Tree 12 := .split 6 0xa18484b1b1a5a184a6b9ba81 1 10 (158748706350175) box27789_13_gram5 box27789_13_gram10
private theorem box27789_13_gram4_checked : box27789_13_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_13_gram4_run box27789_13_gram4_left_eq box27789_13_gram4_right_eq box27789_13_gram5_checked box27789_13_gram10_checked

def box27789_13_gram0 : Tree 12 := .split 17 0x61b8ba95a39591b481b4b18495a3a95384b1b481b74153a9a39581b4b184a093a953 1 10 (124857553895700) box27789_13_gram1 box27789_13_gram4
private theorem box27789_13_gram0_checked : box27789_13_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_13_start = true :=
  Tree.checkToFrom_split_eq box27789_13_gram0_run box27789_13_gram0_left_eq box27789_13_gram0_right_eq box27789_13_gram1_checked box27789_13_gram4_checked

def box27789_13 : CoherenceTree 12 := .box box27789_13_gram0

theorem box27789_13_checked : box27789_13.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27789_13_gram0)
    box27789_13_start_eq box27789_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
