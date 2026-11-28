module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_14_gram310_run : box12133_14_gram270_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram270_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram270_right

private def box12133_14_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram270_right 0 0 4 8 (103904103528703) false).map Grid.toRows)
private def box12133_14_gram310_left : Option (Grid 12) := box12133_14_gram310_leftRows.map Grid.ofRows
private theorem box12133_14_gram310_left_eq : splitChild? row12133Orientation.signs box12133_14_gram270_right 0 0 4 8 (103904103528703) false = box12133_14_gram310_left := by decide +kernel

private def box12133_14_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram270_right 0 0 4 8 (103904103528703) true).map Grid.toRows)
private def box12133_14_gram310_right : Option (Grid 12) := box12133_14_gram310_rightRows.map Grid.ofRows
private theorem box12133_14_gram310_right_eq : splitChild? row12133Orientation.signs box12133_14_gram270_right 0 0 4 8 (103904103528703) true = box12133_14_gram310_right := by decide +kernel

private def box12133_14_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram310_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_14_gram311_run0 : Option (Grid 12) := box12133_14_gram311_run0Rows.map Grid.ofRows
private theorem box12133_14_gram311_run0_eq : (box12133_14_gram310_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_14_gram311_run0 := by decide +kernel

private theorem box12133_14_gram311_run : box12133_14_gram310_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_14_gram311_run0 :=
  box12133_14_gram311_run0_eq

private def box12133_14_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram311_run0 0 0 1 10 (164191656871557) false).map Grid.toRows)
private def box12133_14_gram311_left : Option (Grid 12) := box12133_14_gram311_leftRows.map Grid.ofRows
private theorem box12133_14_gram311_left_eq : splitChild? row12133Orientation.signs box12133_14_gram311_run0 0 0 1 10 (164191656871557) false = box12133_14_gram311_left := by decide +kernel

private def box12133_14_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram311_run0 0 0 1 10 (164191656871557) true).map Grid.toRows)
private def box12133_14_gram311_right : Option (Grid 12) := box12133_14_gram311_rightRows.map Grid.ofRows
private theorem box12133_14_gram311_right_eq : splitChild? row12133Orientation.signs box12133_14_gram311_run0 0 0 1 10 (164191656871557) true = box12133_14_gram311_right := by decide +kernel

private theorem box12133_14_gram312_run : box12133_14_gram311_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram311_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram311_left

private def box12133_14_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram311_left 0 0 1 8 (165176446014548) false).map Grid.toRows)
private def box12133_14_gram312_left : Option (Grid 12) := box12133_14_gram312_leftRows.map Grid.ofRows
private theorem box12133_14_gram312_left_eq : splitChild? row12133Orientation.signs box12133_14_gram311_left 0 0 1 8 (165176446014548) false = box12133_14_gram312_left := by decide +kernel

private def box12133_14_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram311_left 0 0 1 8 (165176446014548) true).map Grid.toRows)
private def box12133_14_gram312_right : Option (Grid 12) := box12133_14_gram312_rightRows.map Grid.ofRows
private theorem box12133_14_gram312_right_eq : splitChild? row12133Orientation.signs box12133_14_gram311_left 0 0 1 8 (165176446014548) true = box12133_14_gram312_right := by decide +kernel

private def box12133_14_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram312_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_14_gram313_run0 : Option (Grid 12) := box12133_14_gram313_run0Rows.map Grid.ofRows
private theorem box12133_14_gram313_run0_eq : (box12133_14_gram312_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_14_gram313_run0 := by decide +kernel

private theorem box12133_14_gram313_run : box12133_14_gram312_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_14_gram313_run0 :=
  box12133_14_gram313_run0_eq

private def box12133_14_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram313_run0 0 0 4 8 (66341232893706) false).map Grid.toRows)
private def box12133_14_gram313_left : Option (Grid 12) := box12133_14_gram313_leftRows.map Grid.ofRows
private theorem box12133_14_gram313_left_eq : splitChild? row12133Orientation.signs box12133_14_gram313_run0 0 0 4 8 (66341232893706) false = box12133_14_gram313_left := by decide +kernel

private def box12133_14_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram313_run0 0 0 4 8 (66341232893706) true).map Grid.toRows)
private def box12133_14_gram313_right : Option (Grid 12) := box12133_14_gram313_rightRows.map Grid.ofRows
private theorem box12133_14_gram313_right_eq : splitChild? row12133Orientation.signs box12133_14_gram313_run0 0 0 4 8 (66341232893706) true = box12133_14_gram313_right := by decide +kernel

private def box12133_14_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram313_left.bind (run row12133Orientation.signs 3 0x903193819184))).map Grid.toRows)
private def box12133_14_gram314_run0 : Option (Grid 12) := box12133_14_gram314_run0Rows.map Grid.ofRows
private theorem box12133_14_gram314_run0_eq : (box12133_14_gram313_left.bind (run row12133Orientation.signs 3 0x903193819184)) = box12133_14_gram314_run0 := by decide +kernel

private theorem box12133_14_gram314_run : box12133_14_gram313_left.bind (run row12133Orientation.signs 3 0x903193819184) = box12133_14_gram314_run0 :=
  box12133_14_gram314_run0_eq

private def box12133_14_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram314_run0 0 0 1 10 (141622774436082) false).map Grid.toRows)
private def box12133_14_gram314_left : Option (Grid 12) := box12133_14_gram314_leftRows.map Grid.ofRows
private theorem box12133_14_gram314_left_eq : splitChild? row12133Orientation.signs box12133_14_gram314_run0 0 0 1 10 (141622774436082) false = box12133_14_gram314_left := by decide +kernel

private def box12133_14_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram314_run0 0 0 1 10 (141622774436082) true).map Grid.toRows)
private def box12133_14_gram314_right : Option (Grid 12) := box12133_14_gram314_rightRows.map Grid.ofRows
private theorem box12133_14_gram314_right_eq : splitChild? row12133Orientation.signs box12133_14_gram314_run0 0 0 1 10 (141622774436082) true = box12133_14_gram314_right := by decide +kernel

private theorem box12133_14_gram315_run : box12133_14_gram314_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram314_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram314_left

private def box12133_14_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram314_left 0 0 1 8 (143099958150569) false).map Grid.toRows)
private def box12133_14_gram315_left : Option (Grid 12) := box12133_14_gram315_leftRows.map Grid.ofRows
private theorem box12133_14_gram315_left_eq : splitChild? row12133Orientation.signs box12133_14_gram314_left 0 0 1 8 (143099958150569) false = box12133_14_gram315_left := by decide +kernel

private def box12133_14_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram314_left 0 0 1 8 (143099958150569) true).map Grid.toRows)
private def box12133_14_gram315_right : Option (Grid 12) := box12133_14_gram315_rightRows.map Grid.ofRows
private theorem box12133_14_gram315_right_eq : splitChild? row12133Orientation.signs box12133_14_gram314_left 0 0 1 8 (143099958150569) true = box12133_14_gram315_right := by decide +kernel

private def box12133_14_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram315_left.bind (run row12133Orientation.signs 4 0xb580b09890818031))).map Grid.toRows)
private def box12133_14_gram316_run0 : Option (Grid 12) := box12133_14_gram316_run0Rows.map Grid.ofRows
private theorem box12133_14_gram316_run0_eq : (box12133_14_gram315_left.bind (run row12133Orientation.signs 4 0xb580b09890818031)) = box12133_14_gram316_run0 := by decide +kernel

private theorem box12133_14_gram316_run : box12133_14_gram315_left.bind (run row12133Orientation.signs 4 0xb580b09890818031) = box12133_14_gram316_run0 :=
  box12133_14_gram316_run0_eq

private def box12133_14_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram316_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram316_left : Option (Grid 12) := box12133_14_gram316_leftRows.map Grid.ofRows
private theorem box12133_14_gram316_left_eq : splitChild? row12133Orientation.signs box12133_14_gram316_run0 0 0 4 8 (47559797576208) false = box12133_14_gram316_left := by decide +kernel

private def box12133_14_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram316_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram316_right : Option (Grid 12) := box12133_14_gram316_rightRows.map Grid.ofRows
private theorem box12133_14_gram316_right_eq : splitChild? row12133Orientation.signs box12133_14_gram316_run0 0 0 4 8 (47559797576208) true = box12133_14_gram316_right := by decide +kernel

private def box12133_14_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram316_left.bind (run row12133Orientation.signs 17 0xb052b2a1b5815081a25151a95098ba8551a4ba81a94154b851b8b498b1989184a841))).map Grid.toRows)
private def box12133_14_gram317_run0 : Option (Grid 12) := box12133_14_gram317_run0Rows.map Grid.ofRows
private theorem box12133_14_gram317_run0_eq : (box12133_14_gram316_left.bind (run row12133Orientation.signs 17 0xb052b2a1b5815081a25151a95098ba8551a4ba81a94154b851b8b498b1989184a841)) = box12133_14_gram317_run0 := by decide +kernel

private theorem box12133_14_gram317_run : box12133_14_gram316_left.bind (run row12133Orientation.signs 17 0xb052b2a1b5815081a25151a95098ba8551a4ba81a94154b851b8b498b1989184a841) = box12133_14_gram317_run0 :=
  box12133_14_gram317_run0_eq

def box12133_14_gram317 : Tree 12 := .close 17 0xb052b2a1b5815081a25151a95098ba8551a4ba81a94154b851b8b498b1989184a841
private theorem box12133_14_gram317_checked : box12133_14_gram317.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram316_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram317_run (by decide +kernel)

private def box12133_14_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram316_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_14_gram318_run0 : Option (Grid 12) := box12133_14_gram318_run0Rows.map Grid.ofRows
private theorem box12133_14_gram318_run0_eq : (box12133_14_gram316_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_14_gram318_run0 := by decide +kernel

private theorem box12133_14_gram318_run : box12133_14_gram316_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_14_gram318_run0 :=
  box12133_14_gram318_run0_eq

def box12133_14_gram318 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_14_gram318_checked : box12133_14_gram318.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram316_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram318_run (by decide +kernel)

def box12133_14_gram316 : Tree 12 := .split 4 0xb580b09890818031 4 8 (47559797576208) box12133_14_gram317 box12133_14_gram318
private theorem box12133_14_gram316_checked : box12133_14_gram316.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram315_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram316_run box12133_14_gram316_left_eq box12133_14_gram316_right_eq box12133_14_gram317_checked box12133_14_gram318_checked

private def box12133_14_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram315_right.bind (run row12133Orientation.signs 12 0x5183b5805398b0989381a941903193849184438190818031))).map Grid.toRows)
private def box12133_14_gram319_run0 : Option (Grid 12) := box12133_14_gram319_run0Rows.map Grid.ofRows
private theorem box12133_14_gram319_run0_eq : (box12133_14_gram315_right.bind (run row12133Orientation.signs 12 0x5183b5805398b0989381a941903193849184438190818031)) = box12133_14_gram319_run0 := by decide +kernel

private theorem box12133_14_gram319_run : box12133_14_gram315_right.bind (run row12133Orientation.signs 12 0x5183b5805398b0989381a941903193849184438190818031) = box12133_14_gram319_run0 :=
  box12133_14_gram319_run0_eq

private def box12133_14_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram319_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram319_left : Option (Grid 12) := box12133_14_gram319_leftRows.map Grid.ofRows
private theorem box12133_14_gram319_left_eq : splitChild? row12133Orientation.signs box12133_14_gram319_run0 0 0 4 8 (47559797576208) false = box12133_14_gram319_left := by decide +kernel

private def box12133_14_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram319_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram319_right : Option (Grid 12) := box12133_14_gram319_rightRows.map Grid.ofRows
private theorem box12133_14_gram319_right_eq : splitChild? row12133Orientation.signs box12133_14_gram319_run0 0 0 4 8 (47559797576208) true = box12133_14_gram319_right := by decide +kernel

private def box12133_14_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram319_left.bind (run row12133Orientation.signs 6 0x805151a951a4a19491845483))).map Grid.toRows)
private def box12133_14_gram320_run0 : Option (Grid 12) := box12133_14_gram320_run0Rows.map Grid.ofRows
private theorem box12133_14_gram320_run0_eq : (box12133_14_gram319_left.bind (run row12133Orientation.signs 6 0x805151a951a4a19491845483)) = box12133_14_gram320_run0 := by decide +kernel

private theorem box12133_14_gram320_run : box12133_14_gram319_left.bind (run row12133Orientation.signs 6 0x805151a951a4a19491845483) = box12133_14_gram320_run0 :=
  box12133_14_gram320_run0_eq

def box12133_14_gram320 : Tree 12 := .close 6 0x805151a951a4a19491845483
private theorem box12133_14_gram320_checked : box12133_14_gram320.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram319_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram320_run (by decide +kernel)

private def box12133_14_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram319_right.bind (run row12133Orientation.signs 3 0x51a454b8b498))).map Grid.toRows)
private def box12133_14_gram321_run0 : Option (Grid 12) := box12133_14_gram321_run0Rows.map Grid.ofRows
private theorem box12133_14_gram321_run0_eq : (box12133_14_gram319_right.bind (run row12133Orientation.signs 3 0x51a454b8b498)) = box12133_14_gram321_run0 := by decide +kernel

private theorem box12133_14_gram321_run : box12133_14_gram319_right.bind (run row12133Orientation.signs 3 0x51a454b8b498) = box12133_14_gram321_run0 :=
  box12133_14_gram321_run0_eq

def box12133_14_gram321 : Tree 12 := .close 3 0x51a454b8b498
private theorem box12133_14_gram321_checked : box12133_14_gram321.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram319_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram321_run (by decide +kernel)

def box12133_14_gram319 : Tree 12 := .split 12 0x5183b5805398b0989381a941903193849184438190818031 4 8 (47559797576208) box12133_14_gram320 box12133_14_gram321
private theorem box12133_14_gram319_checked : box12133_14_gram319.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram315_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram319_run box12133_14_gram319_left_eq box12133_14_gram319_right_eq box12133_14_gram320_checked box12133_14_gram321_checked

def box12133_14_gram315 : Tree 12 := .split 0 0x0 1 8 (143099958150569) box12133_14_gram316 box12133_14_gram319
private theorem box12133_14_gram315_checked : box12133_14_gram315.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram314_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram315_run box12133_14_gram315_left_eq box12133_14_gram315_right_eq box12133_14_gram316_checked box12133_14_gram319_checked

private def box12133_14_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram314_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4))).map Grid.toRows)
private def box12133_14_gram322_run0 : Option (Grid 12) := box12133_14_gram322_run0Rows.map Grid.ofRows
private theorem box12133_14_gram322_run0_eq : (box12133_14_gram314_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4)) = box12133_14_gram322_run0 := by decide +kernel

private theorem box12133_14_gram322_run : box12133_14_gram314_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4) = box12133_14_gram322_run0 :=
  box12133_14_gram322_run0_eq

private def box12133_14_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram322_run0 0 0 1 8 (141324241892662) false).map Grid.toRows)
private def box12133_14_gram322_left : Option (Grid 12) := box12133_14_gram322_leftRows.map Grid.ofRows
private theorem box12133_14_gram322_left_eq : splitChild? row12133Orientation.signs box12133_14_gram322_run0 0 0 1 8 (141324241892662) false = box12133_14_gram322_left := by decide +kernel

private def box12133_14_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram322_run0 0 0 1 8 (141324241892662) true).map Grid.toRows)
private def box12133_14_gram322_right : Option (Grid 12) := box12133_14_gram322_rightRows.map Grid.ofRows
private theorem box12133_14_gram322_right_eq : splitChild? row12133Orientation.signs box12133_14_gram322_run0 0 0 1 8 (141324241892662) true = box12133_14_gram322_right := by decide +kernel

private def box12133_14_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram322_left.bind (run row12133Orientation.signs 13 0xa15454835183538053a9539850989384a3919381438190818031))).map Grid.toRows)
private def box12133_14_gram323_run0 : Option (Grid 12) := box12133_14_gram323_run0Rows.map Grid.ofRows
private theorem box12133_14_gram323_run0_eq : (box12133_14_gram322_left.bind (run row12133Orientation.signs 13 0xa15454835183538053a9539850989384a3919381438190818031)) = box12133_14_gram323_run0 := by decide +kernel

private theorem box12133_14_gram323_run : box12133_14_gram322_left.bind (run row12133Orientation.signs 13 0xa15454835183538053a9539850989384a3919381438190818031) = box12133_14_gram323_run0 :=
  box12133_14_gram323_run0_eq

def box12133_14_gram323 : Tree 12 := .close 13 0xa15454835183538053a9539850989384a3919381438190818031
private theorem box12133_14_gram323_checked : box12133_14_gram323.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram322_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram323_run (by decide +kernel)

private def box12133_14_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram322_right.bind (run row12133Orientation.signs 4 0xa95151a951989184))).map Grid.toRows)
private def box12133_14_gram324_run0 : Option (Grid 12) := box12133_14_gram324_run0Rows.map Grid.ofRows
private theorem box12133_14_gram324_run0_eq : (box12133_14_gram322_right.bind (run row12133Orientation.signs 4 0xa95151a951989184)) = box12133_14_gram324_run0 := by decide +kernel

private theorem box12133_14_gram324_run : box12133_14_gram322_right.bind (run row12133Orientation.signs 4 0xa95151a951989184) = box12133_14_gram324_run0 :=
  box12133_14_gram324_run0_eq

def box12133_14_gram324 : Tree 12 := .close 4 0xa95151a951989184
private theorem box12133_14_gram324_checked : box12133_14_gram324.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram322_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram324_run (by decide +kernel)

def box12133_14_gram322 : Tree 12 := .split 5 0x54a1a941519891a451a4 1 8 (141324241892662) box12133_14_gram323 box12133_14_gram324
private theorem box12133_14_gram322_checked : box12133_14_gram322.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram314_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram322_run box12133_14_gram322_left_eq box12133_14_gram322_right_eq box12133_14_gram323_checked box12133_14_gram324_checked

def box12133_14_gram314 : Tree 12 := .split 3 0x903193819184 1 10 (141622774436082) box12133_14_gram315 box12133_14_gram322
private theorem box12133_14_gram314_checked : box12133_14_gram314.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram313_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram314_run box12133_14_gram314_left_eq box12133_14_gram314_right_eq box12133_14_gram315_checked box12133_14_gram322_checked

private def box12133_14_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram313_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081))).map Grid.toRows)
private def box12133_14_gram325_run0 : Option (Grid 12) := box12133_14_gram325_run0Rows.map Grid.ofRows
private theorem box12133_14_gram325_run0_eq : (box12133_14_gram313_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081)) = box12133_14_gram325_run0 := by decide +kernel

private theorem box12133_14_gram325_run : box12133_14_gram313_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081) = box12133_14_gram325_run0 :=
  box12133_14_gram325_run0_eq

private def box12133_14_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram325_run0 0 0 1 10 (141622774436082) false).map Grid.toRows)
private def box12133_14_gram325_left : Option (Grid 12) := box12133_14_gram325_leftRows.map Grid.ofRows
private theorem box12133_14_gram325_left_eq : splitChild? row12133Orientation.signs box12133_14_gram325_run0 0 0 1 10 (141622774436082) false = box12133_14_gram325_left := by decide +kernel

private def box12133_14_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram325_run0 0 0 1 10 (141622774436082) true).map Grid.toRows)
private def box12133_14_gram325_right : Option (Grid 12) := box12133_14_gram325_rightRows.map Grid.ofRows
private theorem box12133_14_gram325_right_eq : splitChild? row12133Orientation.signs box12133_14_gram325_run0 0 0 1 10 (141622774436082) true = box12133_14_gram325_right := by decide +kernel

private def box12133_14_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram325_left.bind (run row12133Orientation.signs 1 0xba84))).map Grid.toRows)
private def box12133_14_gram326_run0 : Option (Grid 12) := box12133_14_gram326_run0Rows.map Grid.ofRows
private theorem box12133_14_gram326_run0_eq : (box12133_14_gram325_left.bind (run row12133Orientation.signs 1 0xba84)) = box12133_14_gram326_run0 := by decide +kernel

private theorem box12133_14_gram326_run : box12133_14_gram325_left.bind (run row12133Orientation.signs 1 0xba84) = box12133_14_gram326_run0 :=
  box12133_14_gram326_run0_eq

private def box12133_14_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram326_run0 0 0 1 8 (143099958150569) false).map Grid.toRows)
private def box12133_14_gram326_left : Option (Grid 12) := box12133_14_gram326_leftRows.map Grid.ofRows
private theorem box12133_14_gram326_left_eq : splitChild? row12133Orientation.signs box12133_14_gram326_run0 0 0 1 8 (143099958150569) false = box12133_14_gram326_left := by decide +kernel

private def box12133_14_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram326_run0 0 0 1 8 (143099958150569) true).map Grid.toRows)
private def box12133_14_gram326_right : Option (Grid 12) := box12133_14_gram326_rightRows.map Grid.ofRows
private theorem box12133_14_gram326_right_eq : splitChild? row12133Orientation.signs box12133_14_gram326_run0 0 0 1 8 (143099958150569) true = box12133_14_gram326_right := by decide +kernel

private def box12133_14_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram326_left.bind (run row12133Orientation.signs 30 0xa2b1b2a1a27121b0b1a471b3b05272b1b581b271ba41b731ba85b1a451a4a8b154b85098ba85b1a49084b580b280b198ba8590b4b0844081a8418031))).map Grid.toRows)
private def box12133_14_gram327_run0 : Option (Grid 12) := box12133_14_gram327_run0Rows.map Grid.ofRows
private theorem box12133_14_gram327_run0_eq : (box12133_14_gram326_left.bind (run row12133Orientation.signs 30 0xa2b1b2a1a27121b0b1a471b3b05272b1b581b271ba41b731ba85b1a451a4a8b154b85098ba85b1a49084b580b280b198ba8590b4b0844081a8418031)) = box12133_14_gram327_run0 := by decide +kernel

private theorem box12133_14_gram327_run : box12133_14_gram326_left.bind (run row12133Orientation.signs 30 0xa2b1b2a1a27121b0b1a471b3b05272b1b581b271ba41b731ba85b1a451a4a8b154b85098ba85b1a49084b580b280b198ba8590b4b0844081a8418031) = box12133_14_gram327_run0 :=
  box12133_14_gram327_run0_eq

def box12133_14_gram327 : Tree 12 := .close 30 0xa2b1b2a1a27121b0b1a471b3b05272b1b581b271ba41b731ba85b1a451a4a8b154b85098ba85b1a49084b580b280b198ba8590b4b0844081a8418031
private theorem box12133_14_gram327_checked : box12133_14_gram327.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram326_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram327_run (by decide +kernel)

private def box12133_14_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram326_right.bind (run row12133Orientation.signs 8 0x108551a454b8b581b1a4ba85b184a841))).map Grid.toRows)
private def box12133_14_gram328_run0 : Option (Grid 12) := box12133_14_gram328_run0Rows.map Grid.ofRows
private theorem box12133_14_gram328_run0_eq : (box12133_14_gram326_right.bind (run row12133Orientation.signs 8 0x108551a454b8b581b1a4ba85b184a841)) = box12133_14_gram328_run0 := by decide +kernel

private theorem box12133_14_gram328_run : box12133_14_gram326_right.bind (run row12133Orientation.signs 8 0x108551a454b8b581b1a4ba85b184a841) = box12133_14_gram328_run0 :=
  box12133_14_gram328_run0_eq

def box12133_14_gram328 : Tree 12 := .close 8 0x108551a454b8b581b1a4ba85b184a841
private theorem box12133_14_gram328_checked : box12133_14_gram328.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram326_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram328_run (by decide +kernel)

def box12133_14_gram326 : Tree 12 := .split 1 0xba84 1 8 (143099958150569) box12133_14_gram327 box12133_14_gram328
private theorem box12133_14_gram326_checked : box12133_14_gram326.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram325_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram326_run box12133_14_gram326_left_eq box12133_14_gram326_right_eq box12133_14_gram327_checked box12133_14_gram328_checked

private def box12133_14_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram325_right.bind (run row12133Orientation.signs 5 0xb198519891a451a4a041))).map Grid.toRows)
private def box12133_14_gram329_run0 : Option (Grid 12) := box12133_14_gram329_run0Rows.map Grid.ofRows
private theorem box12133_14_gram329_run0_eq : (box12133_14_gram325_right.bind (run row12133Orientation.signs 5 0xb198519891a451a4a041)) = box12133_14_gram329_run0 := by decide +kernel

private theorem box12133_14_gram329_run : box12133_14_gram325_right.bind (run row12133Orientation.signs 5 0xb198519891a451a4a041) = box12133_14_gram329_run0 :=
  box12133_14_gram329_run0_eq

private def box12133_14_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram329_run0 0 0 1 8 (143099958150569) false).map Grid.toRows)
private def box12133_14_gram329_left : Option (Grid 12) := box12133_14_gram329_leftRows.map Grid.ofRows
private theorem box12133_14_gram329_left_eq : splitChild? row12133Orientation.signs box12133_14_gram329_run0 0 0 1 8 (143099958150569) false = box12133_14_gram329_left := by decide +kernel

private def box12133_14_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram329_run0 0 0 1 8 (143099958150569) true).map Grid.toRows)
private def box12133_14_gram329_right : Option (Grid 12) := box12133_14_gram329_rightRows.map Grid.ofRows
private theorem box12133_14_gram329_right_eq : splitChild? row12133Orientation.signs box12133_14_gram329_run0 0 0 1 8 (143099958150569) true = box12133_14_gram329_right := by decide +kernel

private def box12133_14_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram329_left.bind (run row12133Orientation.signs 16 0xa084a8b1a0b1b031a031ba85b1a4ba41b580b198ba85b084ba814081a8418031))).map Grid.toRows)
private def box12133_14_gram330_run0 : Option (Grid 12) := box12133_14_gram330_run0Rows.map Grid.ofRows
private theorem box12133_14_gram330_run0_eq : (box12133_14_gram329_left.bind (run row12133Orientation.signs 16 0xa084a8b1a0b1b031a031ba85b1a4ba41b580b198ba85b084ba814081a8418031)) = box12133_14_gram330_run0 := by decide +kernel

private theorem box12133_14_gram330_run : box12133_14_gram329_left.bind (run row12133Orientation.signs 16 0xa084a8b1a0b1b031a031ba85b1a4ba41b580b198ba85b084ba814081a8418031) = box12133_14_gram330_run0 :=
  box12133_14_gram330_run0_eq

def box12133_14_gram330 : Tree 12 := .close 16 0xa084a8b1a0b1b031a031ba85b1a4ba41b580b198ba85b084ba814081a8418031
private theorem box12133_14_gram330_checked : box12133_14_gram330.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram329_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram330_run (by decide +kernel)

private def box12133_14_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram329_right.bind (run row12133Orientation.signs 13 0xa951a94191b851b8a1b481b4b1a4b198ba859184ba81b581a841))).map Grid.toRows)
private def box12133_14_gram331_run0 : Option (Grid 12) := box12133_14_gram331_run0Rows.map Grid.ofRows
private theorem box12133_14_gram331_run0_eq : (box12133_14_gram329_right.bind (run row12133Orientation.signs 13 0xa951a94191b851b8a1b481b4b1a4b198ba859184ba81b581a841)) = box12133_14_gram331_run0 := by decide +kernel

private theorem box12133_14_gram331_run : box12133_14_gram329_right.bind (run row12133Orientation.signs 13 0xa951a94191b851b8a1b481b4b1a4b198ba859184ba81b581a841) = box12133_14_gram331_run0 :=
  box12133_14_gram331_run0_eq

def box12133_14_gram331 : Tree 12 := .close 13 0xa951a94191b851b8a1b481b4b1a4b198ba859184ba81b581a841
private theorem box12133_14_gram331_checked : box12133_14_gram331.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram329_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram331_run (by decide +kernel)

def box12133_14_gram329 : Tree 12 := .split 5 0xb198519891a451a4a041 1 8 (143099958150569) box12133_14_gram330 box12133_14_gram331
private theorem box12133_14_gram329_checked : box12133_14_gram329.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram325_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram329_run box12133_14_gram329_left_eq box12133_14_gram329_right_eq box12133_14_gram330_checked box12133_14_gram331_checked

def box12133_14_gram325 : Tree 12 := .split 4 0xb580b084b4984081 1 10 (141622774436082) box12133_14_gram326 box12133_14_gram329
private theorem box12133_14_gram325_checked : box12133_14_gram325.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram313_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram325_run box12133_14_gram325_left_eq box12133_14_gram325_right_eq box12133_14_gram326_checked box12133_14_gram329_checked

def box12133_14_gram313 : Tree 12 := .split 1 0x8031 4 8 (66341232893706) box12133_14_gram314 box12133_14_gram325
private theorem box12133_14_gram313_checked : box12133_14_gram313.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram312_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram313_run box12133_14_gram313_left_eq box12133_14_gram313_right_eq box12133_14_gram314_checked box12133_14_gram325_checked

private def box12133_14_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram312_right.bind (run row12133Orientation.signs 4 0xa941519891848431))).map Grid.toRows)
private def box12133_14_gram332_run0 : Option (Grid 12) := box12133_14_gram332_run0Rows.map Grid.ofRows
private theorem box12133_14_gram332_run0_eq : (box12133_14_gram312_right.bind (run row12133Orientation.signs 4 0xa941519891848431)) = box12133_14_gram332_run0 := by decide +kernel

private theorem box12133_14_gram332_run : box12133_14_gram312_right.bind (run row12133Orientation.signs 4 0xa941519891848431) = box12133_14_gram332_run0 :=
  box12133_14_gram332_run0_eq

private def box12133_14_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram332_run0 0 0 4 8 (69531806080851) false).map Grid.toRows)
private def box12133_14_gram332_left : Option (Grid 12) := box12133_14_gram332_leftRows.map Grid.ofRows
private theorem box12133_14_gram332_left_eq : splitChild? row12133Orientation.signs box12133_14_gram332_run0 0 0 4 8 (69531806080851) false = box12133_14_gram332_left := by decide +kernel

private def box12133_14_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram332_run0 0 0 4 8 (69531806080851) true).map Grid.toRows)
private def box12133_14_gram332_right : Option (Grid 12) := box12133_14_gram332_rightRows.map Grid.ofRows
private theorem box12133_14_gram332_right_eq : splitChild? row12133Orientation.signs box12133_14_gram332_run0 0 0 4 8 (69531806080851) true = box12133_14_gram332_right := by decide +kernel

private def box12133_14_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram332_left.bind (run row12133Orientation.signs 8 0xa95151a4549151a9a194a941a1949184))).map Grid.toRows)
private def box12133_14_gram333_run0 : Option (Grid 12) := box12133_14_gram333_run0Rows.map Grid.ofRows
private theorem box12133_14_gram333_run0_eq : (box12133_14_gram332_left.bind (run row12133Orientation.signs 8 0xa95151a4549151a9a194a941a1949184)) = box12133_14_gram333_run0 := by decide +kernel

private theorem box12133_14_gram333_run : box12133_14_gram332_left.bind (run row12133Orientation.signs 8 0xa95151a4549151a9a194a941a1949184) = box12133_14_gram333_run0 :=
  box12133_14_gram333_run0_eq

def box12133_14_gram333 : Tree 12 := .close 8 0xa95151a4549151a9a194a941a1949184
private theorem box12133_14_gram333_checked : box12133_14_gram333.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram332_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram333_run (by decide +kernel)

private def box12133_14_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram332_right.bind (run row12133Orientation.signs 3 0xba94b184b498))).map Grid.toRows)
private def box12133_14_gram334_run0 : Option (Grid 12) := box12133_14_gram334_run0Rows.map Grid.ofRows
private theorem box12133_14_gram334_run0_eq : (box12133_14_gram332_right.bind (run row12133Orientation.signs 3 0xba94b184b498)) = box12133_14_gram334_run0 := by decide +kernel

private theorem box12133_14_gram334_run : box12133_14_gram332_right.bind (run row12133Orientation.signs 3 0xba94b184b498) = box12133_14_gram334_run0 :=
  box12133_14_gram334_run0_eq

private def box12133_14_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram334_run0 0 0 1 10 (141622774436082) false).map Grid.toRows)
private def box12133_14_gram334_left : Option (Grid 12) := box12133_14_gram334_leftRows.map Grid.ofRows
private theorem box12133_14_gram334_left_eq : splitChild? row12133Orientation.signs box12133_14_gram334_run0 0 0 1 10 (141622774436082) false = box12133_14_gram334_left := by decide +kernel

private def box12133_14_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram334_run0 0 0 1 10 (141622774436082) true).map Grid.toRows)
private def box12133_14_gram334_right : Option (Grid 12) := box12133_14_gram334_rightRows.map Grid.ofRows
private theorem box12133_14_gram334_right_eq : splitChild? row12133Orientation.signs box12133_14_gram334_run0 0 0 1 10 (141622774436082) true = box12133_14_gram334_right := by decide +kernel

private def box12133_14_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram334_left.bind (run row12133Orientation.signs 2 0xb1a4ba71))).map Grid.toRows)
private def box12133_14_gram335_run0 : Option (Grid 12) := box12133_14_gram335_run0Rows.map Grid.ofRows
private theorem box12133_14_gram335_run0_eq : (box12133_14_gram334_left.bind (run row12133Orientation.signs 2 0xb1a4ba71)) = box12133_14_gram335_run0 := by decide +kernel

private theorem box12133_14_gram335_run : box12133_14_gram334_left.bind (run row12133Orientation.signs 2 0xb1a4ba71) = box12133_14_gram335_run0 :=
  box12133_14_gram335_run0_eq

private def box12133_14_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram335_run0 0 0 1 8 (187252933878527) false).map Grid.toRows)
private def box12133_14_gram335_left : Option (Grid 12) := box12133_14_gram335_leftRows.map Grid.ofRows
private theorem box12133_14_gram335_left_eq : splitChild? row12133Orientation.signs box12133_14_gram335_run0 0 0 1 8 (187252933878527) false = box12133_14_gram335_left := by decide +kernel

private def box12133_14_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram335_run0 0 0 1 8 (187252933878527) true).map Grid.toRows)
private def box12133_14_gram335_right : Option (Grid 12) := box12133_14_gram335_rightRows.map Grid.ofRows
private theorem box12133_14_gram335_right_eq : splitChild? row12133Orientation.signs box12133_14_gram335_run0 0 0 1 8 (187252933878527) true = box12133_14_gram335_right := by decide +kernel

private def box12133_14_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram335_left.bind (run row12133Orientation.signs 11 0x51a451ba54b8ba85b581ba41b1a4b198ba85b581a841))).map Grid.toRows)
private def box12133_14_gram336_run0 : Option (Grid 12) := box12133_14_gram336_run0Rows.map Grid.ofRows
private theorem box12133_14_gram336_run0_eq : (box12133_14_gram335_left.bind (run row12133Orientation.signs 11 0x51a451ba54b8ba85b581ba41b1a4b198ba85b581a841)) = box12133_14_gram336_run0 := by decide +kernel

private theorem box12133_14_gram336_run : box12133_14_gram335_left.bind (run row12133Orientation.signs 11 0x51a451ba54b8ba85b581ba41b1a4b198ba85b581a841) = box12133_14_gram336_run0 :=
  box12133_14_gram336_run0_eq

def box12133_14_gram336 : Tree 12 := .close 11 0x51a451ba54b8ba85b581ba41b1a4b198ba85b581a841
private theorem box12133_14_gram336_checked : box12133_14_gram336.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram335_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram336_run (by decide +kernel)

private def box12133_14_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram335_right.bind (run row12133Orientation.signs 3 0x51a454b8b581))).map Grid.toRows)
private def box12133_14_gram337_run0 : Option (Grid 12) := box12133_14_gram337_run0Rows.map Grid.ofRows
private theorem box12133_14_gram337_run0_eq : (box12133_14_gram335_right.bind (run row12133Orientation.signs 3 0x51a454b8b581)) = box12133_14_gram337_run0 := by decide +kernel

private theorem box12133_14_gram337_run : box12133_14_gram335_right.bind (run row12133Orientation.signs 3 0x51a454b8b581) = box12133_14_gram337_run0 :=
  box12133_14_gram337_run0_eq

def box12133_14_gram337 : Tree 12 := .close 3 0x51a454b8b581
private theorem box12133_14_gram337_checked : box12133_14_gram337.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram335_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram337_run (by decide +kernel)

def box12133_14_gram335 : Tree 12 := .split 2 0xb1a4ba71 1 8 (187252933878527) box12133_14_gram336 box12133_14_gram337
private theorem box12133_14_gram335_checked : box12133_14_gram335.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram334_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram335_run box12133_14_gram335_left_eq box12133_14_gram335_right_eq box12133_14_gram336_checked box12133_14_gram337_checked

private def box12133_14_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram334_right.bind (run row12133Orientation.signs 2 0xb1a4ba71))).map Grid.toRows)
private def box12133_14_gram338_run0 : Option (Grid 12) := box12133_14_gram338_run0Rows.map Grid.ofRows
private theorem box12133_14_gram338_run0_eq : (box12133_14_gram334_right.bind (run row12133Orientation.signs 2 0xb1a4ba71)) = box12133_14_gram338_run0 := by decide +kernel

private theorem box12133_14_gram338_run : box12133_14_gram334_right.bind (run row12133Orientation.signs 2 0xb1a4ba71) = box12133_14_gram338_run0 :=
  box12133_14_gram338_run0_eq

def box12133_14_gram338 : Tree 12 := .close 2 0xb1a4ba71
private theorem box12133_14_gram338_checked : box12133_14_gram338.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram334_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram338_run (by decide +kernel)

def box12133_14_gram334 : Tree 12 := .split 3 0xba94b184b498 1 10 (141622774436082) box12133_14_gram335 box12133_14_gram338
private theorem box12133_14_gram334_checked : box12133_14_gram334.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram332_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram334_run box12133_14_gram334_left_eq box12133_14_gram334_right_eq box12133_14_gram335_checked box12133_14_gram338_checked

def box12133_14_gram332 : Tree 12 := .split 4 0xa941519891848431 4 8 (69531806080851) box12133_14_gram333 box12133_14_gram334
private theorem box12133_14_gram332_checked : box12133_14_gram332.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram312_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram332_run box12133_14_gram332_left_eq box12133_14_gram332_right_eq box12133_14_gram333_checked box12133_14_gram334_checked

def box12133_14_gram312 : Tree 12 := .split 0 0x0 1 8 (165176446014548) box12133_14_gram313 box12133_14_gram332
private theorem box12133_14_gram312_checked : box12133_14_gram312.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram311_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram312_run box12133_14_gram312_left_eq box12133_14_gram312_right_eq box12133_14_gram313_checked box12133_14_gram332_checked

private def box12133_14_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram311_right.bind (run row12133Orientation.signs 32 0x51a9519797a591a4a1949783918387b197a175a19381a94193bab198519891a481a371a39183a371a941ba3193bab19891a4a1b3b1a381a371a39183ba71a371a941ba3193bab198a1b3b1a381a371a39183ba71a371a941ba3193bab19891a4a1b3b1a381a371a3a183ba71a871a371a941ba31b19891a4b1a381a371a3a183ba71a871a371a94171a3a183b173a871a37191a481a371a3a183a871a371a94181a371a3a183a871a37171a3a183a871a37191a481a371a3a18387a1a871a371))).map Grid.toRows)
private def box12133_14_gram339_run0 : Option (Grid 12) := box12133_14_gram339_run0Rows.map Grid.ofRows
private theorem box12133_14_gram339_run0_eq : (box12133_14_gram311_right.bind (run row12133Orientation.signs 32 0x51a9519797a591a4a1949783918387b197a175a19381a94193bab198519891a481a371a39183a371a941ba3193bab19891a4a1b3b1a381a371a39183ba71a371a941ba3193bab198a1b3b1a381a371a39183ba71a371a941ba3193bab19891a4a1b3b1a381a371a3a183ba71a871a371a941ba31b19891a4b1a381a371a3a183ba71a871a371a94171a3a183b173a871a37191a481a371a3a183a871a371a94181a371a3a183a871a37171a3a183a871a37191a481a371a3a18387a1a871a371)) = box12133_14_gram339_run0 := by decide +kernel

private def box12133_14_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram339_run0.bind (run row12133Orientation.signs 32 0x51a9519797a591a4a1949783918387b197a175a19381a94193bab198519891a481a371a39183a371a941ba3193bab19891a4a1b3b1a381a371a39183ba71a371a941ba3193bab198a1b3b1a381a371a39183ba71a371a941ba3193bab19891a4a1b3b1a381a371a3a183ba71a871a371a941ba31b19891a4b1a381a371a3a183))).map Grid.toRows)
private def box12133_14_gram339_run32 : Option (Grid 12) := box12133_14_gram339_run32Rows.map Grid.ofRows
private theorem box12133_14_gram339_run32_eq : (box12133_14_gram339_run0.bind (run row12133Orientation.signs 32 0x51a9519797a591a4a1949783918387b197a175a19381a94193bab198519891a481a371a39183a371a941ba3193bab19891a4a1b3b1a381a371a39183ba71a371a941ba3193bab198a1b3b1a381a371a39183ba71a371a941ba3193bab19891a4a1b3b1a381a371a3a183ba71a871a371a941ba31b19891a4b1a381a371a3a183)) = box12133_14_gram339_run32 := by decide +kernel

private def box12133_14_gram339_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram339_run32.bind (run row12133Orientation.signs 32 0x51a9519797a591a4a1949783918387b197a175a19381a94193bab198519891a481a371a39183a371a941ba3193bab19891a4a1b3b1a381a371a39183ba71a371))).map Grid.toRows)
private def box12133_14_gram339_run64 : Option (Grid 12) := box12133_14_gram339_run64Rows.map Grid.ofRows
private theorem box12133_14_gram339_run64_eq : (box12133_14_gram339_run32.bind (run row12133Orientation.signs 32 0x51a9519797a591a4a1949783918387b197a175a19381a94193bab198519891a481a371a39183a371a941ba3193bab19891a4a1b3b1a381a371a39183ba71a371)) = box12133_14_gram339_run64 := by decide +kernel

private theorem box12133_14_gram339_run : box12133_14_gram311_right.bind (run row12133Orientation.signs 96 0x51a9519797a591a4a1949783918387b197a175a19381a94193bab198519891a481a371a39183a371a941ba3193bab19891a4a1b3b1a381a371a39183ba71a371a941ba3193bab198a1b3b1a381a371a39183ba71a371a941ba3193bab19891a4a1b3b1a381a371a3a183ba71a871a371a941ba31b19891a4b1a381a371a3a183ba71a871a371a94171a3a183b173a871a37191a481a371a3a183a871a371a94181a371a3a183a871a37171a3a183a871a37191a481a371a3a18387a1a871a371) = box12133_14_gram339_run64 :=
  run_from_eq row12133Orientation.signs 32 64 0x51a9519797a591a4a1949783918387b197a175a19381a94193bab198519891a481a371a39183a371a941ba3193bab19891a4a1b3b1a381a371a39183ba71a371a941ba3193bab198a1b3b1a381a371a39183ba71a371a941ba3193bab19891a4a1b3b1a381a371a3a183ba71a871a371a941ba31b19891a4b1a381a371a3a183ba71a871a371a94171a3a183b173a871a37191a481a371a3a183a871a371a94181a371a3a183a871a37171a3a183a871a37191a481a371a3a18387a1a871a371 box12133_14_gram339_run0_eq (run_from_eq row12133Orientation.signs 32 32 0x51a9519797a591a4a1949783918387b197a175a19381a94193bab198519891a481a371a39183a371a941ba3193bab19891a4a1b3b1a381a371a39183ba71a371a941ba3193bab198a1b3b1a381a371a39183ba71a371a941ba3193bab19891a4a1b3b1a381a371a3a183ba71a871a371a941ba31b19891a4b1a381a371a3a183 box12133_14_gram339_run32_eq (box12133_14_gram339_run64_eq))

def box12133_14_gram339 : Tree 12 := .close 96 0x51a9519797a591a4a1949783918387b197a175a19381a94193bab198519891a481a371a39183a371a941ba3193bab19891a4a1b3b1a381a371a39183ba71a371a941ba3193bab198a1b3b1a381a371a39183ba71a371a941ba3193bab19891a4a1b3b1a381a371a3a183ba71a871a371a941ba31b19891a4b1a381a371a3a183ba71a871a371a94171a3a183b173a871a37191a481a371a3a183a871a371a94181a371a3a183a871a37171a3a183a871a37191a481a371a3a18387a1a871a371
private theorem box12133_14_gram339_checked : box12133_14_gram339.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram311_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram339_run (by decide +kernel)

def box12133_14_gram311 : Tree 12 := .split 1 0x9184 1 10 (164191656871557) box12133_14_gram312 box12133_14_gram339
private theorem box12133_14_gram311_checked : box12133_14_gram311.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram310_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram311_run box12133_14_gram311_left_eq box12133_14_gram311_right_eq box12133_14_gram312_checked box12133_14_gram339_checked

private def box12133_14_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram310_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_14_gram340_run0 : Option (Grid 12) := box12133_14_gram340_run0Rows.map Grid.ofRows
private theorem box12133_14_gram340_run0_eq : (box12133_14_gram310_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498)) = box12133_14_gram340_run0 := by decide +kernel

private theorem box12133_14_gram340_run : box12133_14_gram310_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498) = box12133_14_gram340_run0 :=
  box12133_14_gram340_run0_eq

def box12133_14_gram340 : Tree 12 := .close 8 0x84b9b49884b9b49884b9b49884b9b498
private theorem box12133_14_gram340_checked : box12133_14_gram340.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram310_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram340_run (by decide +kernel)

def box12133_14_gram310 : Tree 12 := .split 0 0x0 4 8 (103904103528703) box12133_14_gram311 box12133_14_gram340
theorem box12133_14_gram310_checked : box12133_14_gram310.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram270_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram310_run box12133_14_gram310_left_eq box12133_14_gram310_right_eq box12133_14_gram311_checked box12133_14_gram340_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
