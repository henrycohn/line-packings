module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

/-! # Gram checks for row 27031 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_2_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram345_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_2_gram346_run0 : Option (Grid 12) := box27031_2_gram346_run0Rows.map Grid.ofRows
private theorem box27031_2_gram346_run0_eq : (box27031_2_gram345_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_2_gram346_run0 := by decide +kernel

private theorem box27031_2_gram346_run : box27031_2_gram345_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_2_gram346_run0 :=
  box27031_2_gram346_run0_eq

private def box27031_2_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram346_run0 0 0 0 7 (84406824437179) false).map Grid.toRows)
private def box27031_2_gram346_left : Option (Grid 12) := box27031_2_gram346_leftRows.map Grid.ofRows
private theorem box27031_2_gram346_left_eq : splitChild? row27031Orientation.signs box27031_2_gram346_run0 0 0 0 7 (84406824437179) false = box27031_2_gram346_left := by decide +kernel

private def box27031_2_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram346_run0 0 0 0 7 (84406824437179) true).map Grid.toRows)
private def box27031_2_gram346_right : Option (Grid 12) := box27031_2_gram346_rightRows.map Grid.ofRows
private theorem box27031_2_gram346_right_eq : splitChild? row27031Orientation.signs box27031_2_gram346_run0 0 0 0 7 (84406824437179) true = box27031_2_gram346_right := by decide +kernel

private def box27031_2_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram346_left.bind (run row27031Orientation.signs 2 0x90727340))).map Grid.toRows)
private def box27031_2_gram347_run0 : Option (Grid 12) := box27031_2_gram347_run0Rows.map Grid.ofRows
private theorem box27031_2_gram347_run0_eq : (box27031_2_gram346_left.bind (run row27031Orientation.signs 2 0x90727340)) = box27031_2_gram347_run0 := by decide +kernel

private theorem box27031_2_gram347_run : box27031_2_gram346_left.bind (run row27031Orientation.signs 2 0x90727340) = box27031_2_gram347_run0 :=
  box27031_2_gram347_run0_eq

private def box27031_2_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram347_run0 0 0 0 10 (33573543856891) false).map Grid.toRows)
private def box27031_2_gram347_left : Option (Grid 12) := box27031_2_gram347_leftRows.map Grid.ofRows
private theorem box27031_2_gram347_left_eq : splitChild? row27031Orientation.signs box27031_2_gram347_run0 0 0 0 10 (33573543856891) false = box27031_2_gram347_left := by decide +kernel

private def box27031_2_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram347_run0 0 0 0 10 (33573543856891) true).map Grid.toRows)
private def box27031_2_gram347_right : Option (Grid 12) := box27031_2_gram347_rightRows.map Grid.ofRows
private theorem box27031_2_gram347_right_eq : splitChild? row27031Orientation.signs box27031_2_gram347_run0 0 0 0 10 (33573543856891) true = box27031_2_gram347_right := by decide +kernel

private def box27031_2_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram347_left.bind (run row27031Orientation.signs 3 0xa140a470a430))).map Grid.toRows)
private def box27031_2_gram348_run0 : Option (Grid 12) := box27031_2_gram348_run0Rows.map Grid.ofRows
private theorem box27031_2_gram348_run0_eq : (box27031_2_gram347_left.bind (run row27031Orientation.signs 3 0xa140a470a430)) = box27031_2_gram348_run0 := by decide +kernel

private theorem box27031_2_gram348_run : box27031_2_gram347_left.bind (run row27031Orientation.signs 3 0xa140a470a430) = box27031_2_gram348_run0 :=
  box27031_2_gram348_run0_eq

private def box27031_2_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram348_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram348_left : Option (Grid 12) := box27031_2_gram348_leftRows.map Grid.ofRows
private theorem box27031_2_gram348_left_eq : splitChild? row27031Orientation.signs box27031_2_gram348_run0 0 0 4 7 (-157610525625456) false = box27031_2_gram348_left := by decide +kernel

private def box27031_2_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram348_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram348_right : Option (Grid 12) := box27031_2_gram348_rightRows.map Grid.ofRows
private theorem box27031_2_gram348_right_eq : splitChild? row27031Orientation.signs box27031_2_gram348_run0 0 0 4 7 (-157610525625456) true = box27031_2_gram348_right := by decide +kernel

private def box27031_2_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram348_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_2_gram349_run0 : Option (Grid 12) := box27031_2_gram349_run0Rows.map Grid.ofRows
private theorem box27031_2_gram349_run0_eq : (box27031_2_gram348_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_2_gram349_run0 := by decide +kernel

private theorem box27031_2_gram349_run : box27031_2_gram348_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_2_gram349_run0 :=
  box27031_2_gram349_run0_eq

private def box27031_2_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram349_run0 0 0 0 7 (50080177180532) false).map Grid.toRows)
private def box27031_2_gram349_left : Option (Grid 12) := box27031_2_gram349_leftRows.map Grid.ofRows
private theorem box27031_2_gram349_left_eq : splitChild? row27031Orientation.signs box27031_2_gram349_run0 0 0 0 7 (50080177180532) false = box27031_2_gram349_left := by decide +kernel

private def box27031_2_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram349_run0 0 0 0 7 (50080177180532) true).map Grid.toRows)
private def box27031_2_gram349_right : Option (Grid 12) := box27031_2_gram349_rightRows.map Grid.ofRows
private theorem box27031_2_gram349_right_eq : splitChild? row27031Orientation.signs box27031_2_gram349_run0 0 0 0 7 (50080177180532) true = box27031_2_gram349_right := by decide +kernel

private def box27031_2_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram349_left.bind (run row27031Orientation.signs 9 0xa97474a0a94074a990a7a497a97474a0a470))).map Grid.toRows)
private def box27031_2_gram350_run0 : Option (Grid 12) := box27031_2_gram350_run0Rows.map Grid.ofRows
private theorem box27031_2_gram350_run0_eq : (box27031_2_gram349_left.bind (run row27031Orientation.signs 9 0xa97474a0a94074a990a7a497a97474a0a470)) = box27031_2_gram350_run0 := by decide +kernel

private theorem box27031_2_gram350_run : box27031_2_gram349_left.bind (run row27031Orientation.signs 9 0xa97474a0a94074a990a7a497a97474a0a470) = box27031_2_gram350_run0 :=
  box27031_2_gram350_run0_eq

def box27031_2_gram350 : Tree 12 := .close 9 0xa97474a0a94074a990a7a497a97474a0a470
private theorem box27031_2_gram350_checked : box27031_2_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram349_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram350_run (by decide +kernel)

private def box27031_2_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram349_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_2_gram351_run0 : Option (Grid 12) := box27031_2_gram351_run0Rows.map Grid.ofRows
private theorem box27031_2_gram351_run0_eq : (box27031_2_gram349_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_2_gram351_run0 := by decide +kernel

private theorem box27031_2_gram351_run : box27031_2_gram349_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_2_gram351_run0 :=
  box27031_2_gram351_run0_eq

private def box27031_2_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram351_run0 0 0 0 10 (9726570385271) false).map Grid.toRows)
private def box27031_2_gram351_left : Option (Grid 12) := box27031_2_gram351_leftRows.map Grid.ofRows
private theorem box27031_2_gram351_left_eq : splitChild? row27031Orientation.signs box27031_2_gram351_run0 0 0 0 10 (9726570385271) false = box27031_2_gram351_left := by decide +kernel

private def box27031_2_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram351_run0 0 0 0 10 (9726570385271) true).map Grid.toRows)
private def box27031_2_gram351_right : Option (Grid 12) := box27031_2_gram351_rightRows.map Grid.ofRows
private theorem box27031_2_gram351_right_eq : splitChild? row27031Orientation.signs box27031_2_gram351_run0 0 0 0 10 (9726570385271) true = box27031_2_gram351_right := by decide +kernel

private def box27031_2_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram351_left.bind (run row27031Orientation.signs 3 0xa497a940a470))).map Grid.toRows)
private def box27031_2_gram352_run0 : Option (Grid 12) := box27031_2_gram352_run0Rows.map Grid.ofRows
private theorem box27031_2_gram352_run0_eq : (box27031_2_gram351_left.bind (run row27031Orientation.signs 3 0xa497a940a470)) = box27031_2_gram352_run0 := by decide +kernel

private theorem box27031_2_gram352_run : box27031_2_gram351_left.bind (run row27031Orientation.signs 3 0xa497a940a470) = box27031_2_gram352_run0 :=
  box27031_2_gram352_run0_eq

def box27031_2_gram352 : Tree 12 := .close 3 0xa497a940a470
private theorem box27031_2_gram352_checked : box27031_2_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram351_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram352_run (by decide +kernel)

private def box27031_2_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram351_right.bind (run row27031Orientation.signs 14 0x50a4541050a49041541050a491747140713054a173a0a270a340a140))).map Grid.toRows)
private def box27031_2_gram353_run0 : Option (Grid 12) := box27031_2_gram353_run0Rows.map Grid.ofRows
private theorem box27031_2_gram353_run0_eq : (box27031_2_gram351_right.bind (run row27031Orientation.signs 14 0x50a4541050a49041541050a491747140713054a173a0a270a340a140)) = box27031_2_gram353_run0 := by decide +kernel

private theorem box27031_2_gram353_run : box27031_2_gram351_right.bind (run row27031Orientation.signs 14 0x50a4541050a49041541050a491747140713054a173a0a270a340a140) = box27031_2_gram353_run0 :=
  box27031_2_gram353_run0_eq

private def box27031_2_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram353_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram353_left : Option (Grid 12) := box27031_2_gram353_leftRows.map Grid.ofRows
private theorem box27031_2_gram353_left_eq : splitChild? row27031Orientation.signs box27031_2_gram353_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram353_left := by decide +kernel

private def box27031_2_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram353_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram353_right : Option (Grid 12) := box27031_2_gram353_rightRows.map Grid.ofRows
private theorem box27031_2_gram353_right_eq : splitChild? row27031Orientation.signs box27031_2_gram353_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram353_right := by decide +kernel

private def box27031_2_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram353_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974))).map Grid.toRows)
private def box27031_2_gram354_run0 : Option (Grid 12) := box27031_2_gram354_run0Rows.map Grid.ofRows
private theorem box27031_2_gram354_run0_eq : (box27031_2_gram353_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974)) = box27031_2_gram354_run0 := by decide +kernel

private theorem box27031_2_gram354_run : box27031_2_gram353_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974) = box27031_2_gram354_run0 :=
  box27031_2_gram354_run0_eq

def box27031_2_gram354 : Tree 12 := .close 6 0x9074907292a0a97090a4a974
private theorem box27031_2_gram354_checked : box27031_2_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram353_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram354_run (by decide +kernel)

private def box27031_2_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram353_right.bind (run row27031Orientation.signs 12 0x42a992a74297927595a4a97452a342a0a470327075405410))).map Grid.toRows)
private def box27031_2_gram355_run0 : Option (Grid 12) := box27031_2_gram355_run0Rows.map Grid.ofRows
private theorem box27031_2_gram355_run0_eq : (box27031_2_gram353_right.bind (run row27031Orientation.signs 12 0x42a992a74297927595a4a97452a342a0a470327075405410)) = box27031_2_gram355_run0 := by decide +kernel

private theorem box27031_2_gram355_run : box27031_2_gram353_right.bind (run row27031Orientation.signs 12 0x42a992a74297927595a4a97452a342a0a470327075405410) = box27031_2_gram355_run0 :=
  box27031_2_gram355_run0_eq

def box27031_2_gram355 : Tree 12 := .close 12 0x42a992a74297927595a4a97452a342a0a470327075405410
private theorem box27031_2_gram355_checked : box27031_2_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram353_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram355_run (by decide +kernel)

def box27031_2_gram353 : Tree 12 := .split 14 0x50a4541050a49041541050a491747140713054a173a0a270a340a140 4 7 (-181253358242384) box27031_2_gram354 box27031_2_gram355
private theorem box27031_2_gram353_checked : box27031_2_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram351_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram353_run box27031_2_gram353_left_eq box27031_2_gram353_right_eq box27031_2_gram354_checked box27031_2_gram355_checked

def box27031_2_gram351 : Tree 12 := .split 1 0x7340 0 10 (9726570385271) box27031_2_gram352 box27031_2_gram353
private theorem box27031_2_gram351_checked : box27031_2_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram349_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram351_run box27031_2_gram351_left_eq box27031_2_gram351_right_eq box27031_2_gram352_checked box27031_2_gram353_checked

def box27031_2_gram349 : Tree 12 := .split 1 0xa497 0 7 (50080177180532) box27031_2_gram350 box27031_2_gram351
private theorem box27031_2_gram349_checked : box27031_2_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram348_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram349_run box27031_2_gram349_left_eq box27031_2_gram349_right_eq box27031_2_gram350_checked box27031_2_gram351_checked

private def box27031_2_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram348_right.bind (run row27031Orientation.signs 12 0xa09790a4a974904174a0a940a4979174a94071a4a4707140))).map Grid.toRows)
private def box27031_2_gram356_run0 : Option (Grid 12) := box27031_2_gram356_run0Rows.map Grid.ofRows
private theorem box27031_2_gram356_run0_eq : (box27031_2_gram348_right.bind (run row27031Orientation.signs 12 0xa09790a4a974904174a0a940a4979174a94071a4a4707140)) = box27031_2_gram356_run0 := by decide +kernel

private theorem box27031_2_gram356_run : box27031_2_gram348_right.bind (run row27031Orientation.signs 12 0xa09790a4a974904174a0a940a4979174a94071a4a4707140) = box27031_2_gram356_run0 :=
  box27031_2_gram356_run0_eq

def box27031_2_gram356 : Tree 12 := .close 12 0xa09790a4a974904174a0a940a4979174a94071a4a4707140
private theorem box27031_2_gram356_checked : box27031_2_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram348_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram356_run (by decide +kernel)

def box27031_2_gram348 : Tree 12 := .split 3 0xa140a470a430 4 7 (-157610525625456) box27031_2_gram349 box27031_2_gram356
private theorem box27031_2_gram348_checked : box27031_2_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram347_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram348_run box27031_2_gram348_left_eq box27031_2_gram348_right_eq box27031_2_gram349_checked box27031_2_gram356_checked

private def box27031_2_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram347_right.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_2_gram357_run0 : Option (Grid 12) := box27031_2_gram357_run0Rows.map Grid.ofRows
private theorem box27031_2_gram357_run0_eq : (box27031_2_gram347_right.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_2_gram357_run0 := by decide +kernel

private theorem box27031_2_gram357_run : box27031_2_gram347_right.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_2_gram357_run0 :=
  box27031_2_gram357_run0_eq

private def box27031_2_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram357_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram357_left : Option (Grid 12) := box27031_2_gram357_leftRows.map Grid.ofRows
private theorem box27031_2_gram357_left_eq : splitChild? row27031Orientation.signs box27031_2_gram357_run0 0 0 4 7 (-157610525625456) false = box27031_2_gram357_left := by decide +kernel

private def box27031_2_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram357_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram357_right : Option (Grid 12) := box27031_2_gram357_rightRows.map Grid.ofRows
private theorem box27031_2_gram357_right_eq : splitChild? row27031Orientation.signs box27031_2_gram357_run0 0 0 4 7 (-157610525625456) true = box27031_2_gram357_right := by decide +kernel

private def box27031_2_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram357_left.bind (run row27031Orientation.signs 32 0x40a550a4a094a054a490a970a450a94090a450a4a974a0549051a450a430541050a49574a05475a373a0a450a340a430541095a475a450a4a974a054a450541050a4541050a4541050a454a1a140a1309174a340a49771947340))).map Grid.toRows)
private def box27031_2_gram358_run0 : Option (Grid 12) := box27031_2_gram358_run0Rows.map Grid.ofRows
private theorem box27031_2_gram358_run0_eq : (box27031_2_gram357_left.bind (run row27031Orientation.signs 32 0x40a550a4a094a054a490a970a450a94090a450a4a974a0549051a450a430541050a49574a05475a373a0a450a340a430541095a475a450a4a974a054a450541050a4541050a4541050a454a1a140a1309174a340a49771947340)) = box27031_2_gram358_run0 := by decide +kernel

private def box27031_2_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram358_run0.bind (run row27031Orientation.signs 13 0x40a550a4a094a054a490a970a450a94090a450a4a974a0549051))).map Grid.toRows)
private def box27031_2_gram358_run32 : Option (Grid 12) := box27031_2_gram358_run32Rows.map Grid.ofRows
private theorem box27031_2_gram358_run32_eq : (box27031_2_gram358_run0.bind (run row27031Orientation.signs 13 0x40a550a4a094a054a490a970a450a94090a450a4a974a0549051)) = box27031_2_gram358_run32 := by decide +kernel

private theorem box27031_2_gram358_run : box27031_2_gram357_left.bind (run row27031Orientation.signs 45 0x40a550a4a094a054a490a970a450a94090a450a4a974a0549051a450a430541050a49574a05475a373a0a450a340a430541095a475a450a4a974a054a450541050a4541050a4541050a454a1a140a1309174a340a49771947340) = box27031_2_gram358_run32 :=
  run_from_eq row27031Orientation.signs 32 13 0x40a550a4a094a054a490a970a450a94090a450a4a974a0549051a450a430541050a49574a05475a373a0a450a340a430541095a475a450a4a974a054a450541050a4541050a4541050a454a1a140a1309174a340a49771947340 box27031_2_gram358_run0_eq (box27031_2_gram358_run32_eq)

def box27031_2_gram358 : Tree 12 := .close 45 0x40a550a4a094a054a490a970a450a94090a450a4a974a0549051a450a430541050a49574a05475a373a0a450a340a430541095a475a450a4a974a054a450541050a4541050a4541050a454a1a140a1309174a340a49771947340
private theorem box27031_2_gram358_checked : box27031_2_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram357_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram358_run (by decide +kernel)

private def box27031_2_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram357_right.bind (run row27031Orientation.signs 2 0xa140a470))).map Grid.toRows)
private def box27031_2_gram359_run0 : Option (Grid 12) := box27031_2_gram359_run0Rows.map Grid.ofRows
private theorem box27031_2_gram359_run0_eq : (box27031_2_gram357_right.bind (run row27031Orientation.signs 2 0xa140a470)) = box27031_2_gram359_run0 := by decide +kernel

private theorem box27031_2_gram359_run : box27031_2_gram357_right.bind (run row27031Orientation.signs 2 0xa140a470) = box27031_2_gram359_run0 :=
  box27031_2_gram359_run0_eq

private def box27031_2_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram359_run0 0 0 0 7 (50080177180532) false).map Grid.toRows)
private def box27031_2_gram359_left : Option (Grid 12) := box27031_2_gram359_leftRows.map Grid.ofRows
private theorem box27031_2_gram359_left_eq : splitChild? row27031Orientation.signs box27031_2_gram359_run0 0 0 0 7 (50080177180532) false = box27031_2_gram359_left := by decide +kernel

private def box27031_2_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram359_run0 0 0 0 7 (50080177180532) true).map Grid.toRows)
private def box27031_2_gram359_right : Option (Grid 12) := box27031_2_gram359_rightRows.map Grid.ofRows
private theorem box27031_2_gram359_right_eq : splitChild? row27031Orientation.signs box27031_2_gram359_run0 0 0 0 7 (50080177180532) true = box27031_2_gram359_right := by decide +kernel

private def box27031_2_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram359_left.bind (run row27031Orientation.signs 16 0xa054504154a0a450541050a4541050a4541050a4541050a4507354a1a4707340))).map Grid.toRows)
private def box27031_2_gram360_run0 : Option (Grid 12) := box27031_2_gram360_run0Rows.map Grid.ofRows
private theorem box27031_2_gram360_run0_eq : (box27031_2_gram359_left.bind (run row27031Orientation.signs 16 0xa054504154a0a450541050a4541050a4541050a4541050a4507354a1a4707340)) = box27031_2_gram360_run0 := by decide +kernel

private theorem box27031_2_gram360_run : box27031_2_gram359_left.bind (run row27031Orientation.signs 16 0xa054504154a0a450541050a4541050a4541050a4541050a4507354a1a4707340) = box27031_2_gram360_run0 :=
  box27031_2_gram360_run0_eq

def box27031_2_gram360 : Tree 12 := .close 16 0xa054504154a0a450541050a4541050a4541050a4541050a4507354a1a4707340
private theorem box27031_2_gram360_checked : box27031_2_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram359_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram360_run (by decide +kernel)

private def box27031_2_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram359_right.bind (run row27031Orientation.signs 5 0x90419174427071407130))).map Grid.toRows)
private def box27031_2_gram361_run0 : Option (Grid 12) := box27031_2_gram361_run0Rows.map Grid.ofRows
private theorem box27031_2_gram361_run0_eq : (box27031_2_gram359_right.bind (run row27031Orientation.signs 5 0x90419174427071407130)) = box27031_2_gram361_run0 := by decide +kernel

private theorem box27031_2_gram361_run : box27031_2_gram359_right.bind (run row27031Orientation.signs 5 0x90419174427071407130) = box27031_2_gram361_run0 :=
  box27031_2_gram361_run0_eq

private def box27031_2_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram361_run0 0 0 0 10 (57420517328511) false).map Grid.toRows)
private def box27031_2_gram361_left : Option (Grid 12) := box27031_2_gram361_leftRows.map Grid.ofRows
private theorem box27031_2_gram361_left_eq : splitChild? row27031Orientation.signs box27031_2_gram361_run0 0 0 0 10 (57420517328511) false = box27031_2_gram361_left := by decide +kernel

private def box27031_2_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram361_run0 0 0 0 10 (57420517328511) true).map Grid.toRows)
private def box27031_2_gram361_right : Option (Grid 12) := box27031_2_gram361_rightRows.map Grid.ofRows
private theorem box27031_2_gram361_right_eq : splitChild? row27031Orientation.signs box27031_2_gram361_run0 0 0 0 10 (57420517328511) true = box27031_2_gram361_right := by decide +kernel

private def box27031_2_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram361_left.bind (run row27031Orientation.signs 7 0x50a454a15041a14054a1a470a270))).map Grid.toRows)
private def box27031_2_gram362_run0 : Option (Grid 12) := box27031_2_gram362_run0Rows.map Grid.ofRows
private theorem box27031_2_gram362_run0_eq : (box27031_2_gram361_left.bind (run row27031Orientation.signs 7 0x50a454a15041a14054a1a470a270)) = box27031_2_gram362_run0 := by decide +kernel

private theorem box27031_2_gram362_run : box27031_2_gram361_left.bind (run row27031Orientation.signs 7 0x50a454a15041a14054a1a470a270) = box27031_2_gram362_run0 :=
  box27031_2_gram362_run0_eq

private def box27031_2_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram362_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram362_left : Option (Grid 12) := box27031_2_gram362_leftRows.map Grid.ofRows
private theorem box27031_2_gram362_left_eq : splitChild? row27031Orientation.signs box27031_2_gram362_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram362_left := by decide +kernel

private def box27031_2_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram362_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram362_right : Option (Grid 12) := box27031_2_gram362_rightRows.map Grid.ofRows
private theorem box27031_2_gram362_right_eq : splitChild? row27031Orientation.signs box27031_2_gram362_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram362_right := by decide +kernel

private def box27031_2_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram362_left.bind (run row27031Orientation.signs 10 0xa051504154a0a490a970a140a49790a4a974a470))).map Grid.toRows)
private def box27031_2_gram363_run0 : Option (Grid 12) := box27031_2_gram363_run0Rows.map Grid.ofRows
private theorem box27031_2_gram363_run0_eq : (box27031_2_gram362_left.bind (run row27031Orientation.signs 10 0xa051504154a0a490a970a140a49790a4a974a470)) = box27031_2_gram363_run0 := by decide +kernel

private theorem box27031_2_gram363_run : box27031_2_gram362_left.bind (run row27031Orientation.signs 10 0xa051504154a0a490a970a140a49790a4a974a470) = box27031_2_gram363_run0 :=
  box27031_2_gram363_run0_eq

def box27031_2_gram363 : Tree 12 := .close 10 0xa051504154a0a490a970a140a49790a4a974a470
private theorem box27031_2_gram363_checked : box27031_2_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram362_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram363_run (by decide +kernel)

private def box27031_2_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram362_right.bind (run row27031Orientation.signs 7 0xa92092a790a4a974a45154a0a470))).map Grid.toRows)
private def box27031_2_gram364_run0 : Option (Grid 12) := box27031_2_gram364_run0Rows.map Grid.ofRows
private theorem box27031_2_gram364_run0_eq : (box27031_2_gram362_right.bind (run row27031Orientation.signs 7 0xa92092a790a4a974a45154a0a470)) = box27031_2_gram364_run0 := by decide +kernel

private theorem box27031_2_gram364_run : box27031_2_gram362_right.bind (run row27031Orientation.signs 7 0xa92092a790a4a974a45154a0a470) = box27031_2_gram364_run0 :=
  box27031_2_gram364_run0_eq

def box27031_2_gram364 : Tree 12 := .close 7 0xa92092a790a4a974a45154a0a470
private theorem box27031_2_gram364_checked : box27031_2_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram362_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram364_run (by decide +kernel)

def box27031_2_gram362 : Tree 12 := .split 7 0x50a454a15041a14054a1a470a270 4 7 (-133967693008528) box27031_2_gram363 box27031_2_gram364
private theorem box27031_2_gram362_checked : box27031_2_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram361_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram362_run box27031_2_gram362_left_eq box27031_2_gram362_right_eq box27031_2_gram363_checked box27031_2_gram364_checked

private def box27031_2_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram361_right.bind (run row27031Orientation.signs 27 0x20515241504154a0a4702140213074203210429754a1a451a140213092a7a97452a3a4514270a340a140a45142a032a0a270a140a130))).map Grid.toRows)
private def box27031_2_gram365_run0 : Option (Grid 12) := box27031_2_gram365_run0Rows.map Grid.ofRows
private theorem box27031_2_gram365_run0_eq : (box27031_2_gram361_right.bind (run row27031Orientation.signs 27 0x20515241504154a0a4702140213074203210429754a1a451a140213092a7a97452a3a4514270a340a140a45142a032a0a270a140a130)) = box27031_2_gram365_run0 := by decide +kernel

private theorem box27031_2_gram365_run : box27031_2_gram361_right.bind (run row27031Orientation.signs 27 0x20515241504154a0a4702140213074203210429754a1a451a140213092a7a97452a3a4514270a340a140a45142a032a0a270a140a130) = box27031_2_gram365_run0 :=
  box27031_2_gram365_run0_eq

def box27031_2_gram365 : Tree 12 := .close 27 0x20515241504154a0a4702140213074203210429754a1a451a140213092a7a97452a3a4514270a340a140a45142a032a0a270a140a130
private theorem box27031_2_gram365_checked : box27031_2_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram361_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram365_run (by decide +kernel)

def box27031_2_gram361 : Tree 12 := .split 5 0x90419174427071407130 0 10 (57420517328511) box27031_2_gram362 box27031_2_gram365
private theorem box27031_2_gram361_checked : box27031_2_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram359_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram361_run box27031_2_gram361_left_eq box27031_2_gram361_right_eq box27031_2_gram362_checked box27031_2_gram365_checked

def box27031_2_gram359 : Tree 12 := .split 2 0xa140a470 0 7 (50080177180532) box27031_2_gram360 box27031_2_gram361
private theorem box27031_2_gram359_checked : box27031_2_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram357_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram359_run box27031_2_gram359_left_eq box27031_2_gram359_right_eq box27031_2_gram360_checked box27031_2_gram361_checked

def box27031_2_gram357 : Tree 12 := .split 2 0x73a0a430 4 7 (-157610525625456) box27031_2_gram358 box27031_2_gram359
private theorem box27031_2_gram357_checked : box27031_2_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram347_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram357_run box27031_2_gram357_left_eq box27031_2_gram357_right_eq box27031_2_gram358_checked box27031_2_gram359_checked

def box27031_2_gram347 : Tree 12 := .split 2 0x90727340 0 10 (33573543856891) box27031_2_gram348 box27031_2_gram357
private theorem box27031_2_gram347_checked : box27031_2_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram346_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram347_run box27031_2_gram347_left_eq box27031_2_gram347_right_eq box27031_2_gram348_checked box27031_2_gram357_checked

private theorem box27031_2_gram366_run : box27031_2_gram346_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram346_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram346_right

private def box27031_2_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram346_right 0 0 0 10 (33573543856891) false).map Grid.toRows)
private def box27031_2_gram366_left : Option (Grid 12) := box27031_2_gram366_leftRows.map Grid.ofRows
private theorem box27031_2_gram366_left_eq : splitChild? row27031Orientation.signs box27031_2_gram346_right 0 0 0 10 (33573543856891) false = box27031_2_gram366_left := by decide +kernel

private def box27031_2_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram346_right 0 0 0 10 (33573543856891) true).map Grid.toRows)
private def box27031_2_gram366_right : Option (Grid 12) := box27031_2_gram366_rightRows.map Grid.ofRows
private theorem box27031_2_gram366_right_eq : splitChild? row27031Orientation.signs box27031_2_gram346_right 0 0 0 10 (33573543856891) true = box27031_2_gram366_right := by decide +kernel

private def box27031_2_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram366_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_2_gram367_run0 : Option (Grid 12) := box27031_2_gram367_run0Rows.map Grid.ofRows
private theorem box27031_2_gram367_run0_eq : (box27031_2_gram366_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_2_gram367_run0 := by decide +kernel

private theorem box27031_2_gram367_run : box27031_2_gram366_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_2_gram367_run0 :=
  box27031_2_gram367_run0_eq

private def box27031_2_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram367_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram367_left : Option (Grid 12) := box27031_2_gram367_leftRows.map Grid.ofRows
private theorem box27031_2_gram367_left_eq : splitChild? row27031Orientation.signs box27031_2_gram367_run0 0 0 4 7 (-157610525625456) false = box27031_2_gram367_left := by decide +kernel

private def box27031_2_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram367_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram367_right : Option (Grid 12) := box27031_2_gram367_rightRows.map Grid.ofRows
private theorem box27031_2_gram367_right_eq : splitChild? row27031Orientation.signs box27031_2_gram367_run0 0 0 4 7 (-157610525625456) true = box27031_2_gram367_right := by decide +kernel

private def box27031_2_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram367_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_2_gram368_run0 : Option (Grid 12) := box27031_2_gram368_run0Rows.map Grid.ofRows
private theorem box27031_2_gram368_run0_eq : (box27031_2_gram367_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_2_gram368_run0 := by decide +kernel

private theorem box27031_2_gram368_run : box27031_2_gram367_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_2_gram368_run0 :=
  box27031_2_gram368_run0_eq

private def box27031_2_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram368_run0 0 0 0 7 (118009117570237) false).map Grid.toRows)
private def box27031_2_gram368_left : Option (Grid 12) := box27031_2_gram368_leftRows.map Grid.ofRows
private theorem box27031_2_gram368_left_eq : splitChild? row27031Orientation.signs box27031_2_gram368_run0 0 0 0 7 (118009117570237) false = box27031_2_gram368_left := by decide +kernel

private def box27031_2_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram368_run0 0 0 0 7 (118009117570237) true).map Grid.toRows)
private def box27031_2_gram368_right : Option (Grid 12) := box27031_2_gram368_rightRows.map Grid.ofRows
private theorem box27031_2_gram368_right_eq : splitChild? row27031Orientation.signs box27031_2_gram368_run0 0 0 0 7 (118009117570237) true = box27031_2_gram368_right := by decide +kernel

private def box27031_2_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram368_left.bind (run row27031Orientation.signs 2 0x91749072))).map Grid.toRows)
private def box27031_2_gram369_run0 : Option (Grid 12) := box27031_2_gram369_run0Rows.map Grid.ofRows
private theorem box27031_2_gram369_run0_eq : (box27031_2_gram368_left.bind (run row27031Orientation.signs 2 0x91749072)) = box27031_2_gram369_run0 := by decide +kernel

private theorem box27031_2_gram369_run : box27031_2_gram368_left.bind (run row27031Orientation.signs 2 0x91749072) = box27031_2_gram369_run0 :=
  box27031_2_gram369_run0_eq

private def box27031_2_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram369_run0 0 0 0 10 (9726570385271) false).map Grid.toRows)
private def box27031_2_gram369_left : Option (Grid 12) := box27031_2_gram369_leftRows.map Grid.ofRows
private theorem box27031_2_gram369_left_eq : splitChild? row27031Orientation.signs box27031_2_gram369_run0 0 0 0 10 (9726570385271) false = box27031_2_gram369_left := by decide +kernel

private def box27031_2_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram369_run0 0 0 0 10 (9726570385271) true).map Grid.toRows)
private def box27031_2_gram369_right : Option (Grid 12) := box27031_2_gram369_rightRows.map Grid.ofRows
private theorem box27031_2_gram369_right_eq : splitChild? row27031Orientation.signs box27031_2_gram369_run0 0 0 0 10 (9726570385271) true = box27031_2_gram369_right := by decide +kernel

private def box27031_2_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram369_left.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_2_gram370_run0 : Option (Grid 12) := box27031_2_gram370_run0Rows.map Grid.ofRows
private theorem box27031_2_gram370_run0_eq : (box27031_2_gram369_left.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_2_gram370_run0 := by decide +kernel

private theorem box27031_2_gram370_run : box27031_2_gram369_left.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_2_gram370_run0 :=
  box27031_2_gram370_run0_eq

private def box27031_2_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram370_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram370_left : Option (Grid 12) := box27031_2_gram370_leftRows.map Grid.ofRows
private theorem box27031_2_gram370_left_eq : splitChild? row27031Orientation.signs box27031_2_gram370_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram370_left := by decide +kernel

private def box27031_2_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram370_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram370_right : Option (Grid 12) := box27031_2_gram370_rightRows.map Grid.ofRows
private theorem box27031_2_gram370_right_eq : splitChild? row27031Orientation.signs box27031_2_gram370_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram370_right := by decide +kernel

private def box27031_2_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram370_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470))).map Grid.toRows)
private def box27031_2_gram371_run0 : Option (Grid 12) := box27031_2_gram371_run0Rows.map Grid.ofRows
private theorem box27031_2_gram371_run0_eq : (box27031_2_gram370_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470)) = box27031_2_gram371_run0 := by decide +kernel

private theorem box27031_2_gram371_run : box27031_2_gram370_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470) = box27031_2_gram371_run0 :=
  box27031_2_gram371_run0_eq

def box27031_2_gram371 : Tree 12 := .close 8 0xa094a974907292a790a7a497a974a470
private theorem box27031_2_gram371_checked : box27031_2_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram370_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram371_run (by decide +kernel)

private def box27031_2_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram370_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_2_gram372_run0 : Option (Grid 12) := box27031_2_gram372_run0Rows.map Grid.ofRows
private theorem box27031_2_gram372_run0_eq : (box27031_2_gram370_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140)) = box27031_2_gram372_run0 := by decide +kernel

private theorem box27031_2_gram372_run : box27031_2_gram370_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140) = box27031_2_gram372_run0 :=
  box27031_2_gram372_run0_eq

def box27031_2_gram372 : Tree 12 := .close 8 0xa970a92092a790a4a9749071a4707140
private theorem box27031_2_gram372_checked : box27031_2_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram370_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram372_run (by decide +kernel)

def box27031_2_gram370 : Tree 12 := .split 2 0xa270a430 4 7 (-181253358242384) box27031_2_gram371 box27031_2_gram372
private theorem box27031_2_gram370_checked : box27031_2_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram369_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram370_run box27031_2_gram370_left_eq box27031_2_gram370_right_eq box27031_2_gram371_checked box27031_2_gram372_checked

private def box27031_2_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram369_right.bind (run row27031Orientation.signs 6 0x90419174713073a0a270a430))).map Grid.toRows)
private def box27031_2_gram373_run0 : Option (Grid 12) := box27031_2_gram373_run0Rows.map Grid.ofRows
private theorem box27031_2_gram373_run0_eq : (box27031_2_gram369_right.bind (run row27031Orientation.signs 6 0x90419174713073a0a270a430)) = box27031_2_gram373_run0 := by decide +kernel

private theorem box27031_2_gram373_run : box27031_2_gram369_right.bind (run row27031Orientation.signs 6 0x90419174713073a0a270a430) = box27031_2_gram373_run0 :=
  box27031_2_gram373_run0_eq

private def box27031_2_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram373_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram373_left : Option (Grid 12) := box27031_2_gram373_leftRows.map Grid.ofRows
private theorem box27031_2_gram373_left_eq : splitChild? row27031Orientation.signs box27031_2_gram373_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram373_left := by decide +kernel

private def box27031_2_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram373_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram373_right : Option (Grid 12) := box27031_2_gram373_rightRows.map Grid.ofRows
private theorem box27031_2_gram373_right_eq : splitChild? row27031Orientation.signs box27031_2_gram373_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram373_right := by decide +kernel

private def box27031_2_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram373_left.bind (run row27031Orientation.signs 8 0x92a0a290a970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_2_gram374_run0 : Option (Grid 12) := box27031_2_gram374_run0Rows.map Grid.ofRows
private theorem box27031_2_gram374_run0_eq : (box27031_2_gram373_left.bind (run row27031Orientation.signs 8 0x92a0a290a970a92092a790a4a974a470)) = box27031_2_gram374_run0 := by decide +kernel

private theorem box27031_2_gram374_run : box27031_2_gram373_left.bind (run row27031Orientation.signs 8 0x92a0a290a970a92092a790a4a974a470) = box27031_2_gram374_run0 :=
  box27031_2_gram374_run0_eq

def box27031_2_gram374 : Tree 12 := .close 8 0x92a0a290a970a92092a790a4a974a470
private theorem box27031_2_gram374_checked : box27031_2_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram373_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram374_run (by decide +kernel)

private def box27031_2_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram373_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974))).map Grid.toRows)
private def box27031_2_gram375_run0 : Option (Grid 12) := box27031_2_gram375_run0Rows.map Grid.ofRows
private theorem box27031_2_gram375_run0_eq : (box27031_2_gram373_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974)) = box27031_2_gram375_run0 := by decide +kernel

private theorem box27031_2_gram375_run : box27031_2_gram373_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974) = box27031_2_gram375_run0 :=
  box27031_2_gram375_run0_eq

def box27031_2_gram375 : Tree 12 := .close 5 0x907292a0a97090a4a974
private theorem box27031_2_gram375_checked : box27031_2_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram373_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram375_run (by decide +kernel)

def box27031_2_gram373 : Tree 12 := .split 6 0x90419174713073a0a270a430 4 7 (-181253358242384) box27031_2_gram374 box27031_2_gram375
private theorem box27031_2_gram373_checked : box27031_2_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram369_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram373_run box27031_2_gram373_left_eq box27031_2_gram373_right_eq box27031_2_gram374_checked box27031_2_gram375_checked

def box27031_2_gram369 : Tree 12 := .split 2 0x91749072 0 10 (9726570385271) box27031_2_gram370 box27031_2_gram373
private theorem box27031_2_gram369_checked : box27031_2_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram368_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram369_run box27031_2_gram369_left_eq box27031_2_gram369_right_eq box27031_2_gram370_checked box27031_2_gram373_checked

private def box27031_2_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram368_right.bind (run row27031Orientation.signs 2 0x907270a2))).map Grid.toRows)
private def box27031_2_gram376_run0 : Option (Grid 12) := box27031_2_gram376_run0Rows.map Grid.ofRows
private theorem box27031_2_gram376_run0_eq : (box27031_2_gram368_right.bind (run row27031Orientation.signs 2 0x907270a2)) = box27031_2_gram376_run0 := by decide +kernel

private theorem box27031_2_gram376_run : box27031_2_gram368_right.bind (run row27031Orientation.signs 2 0x907270a2) = box27031_2_gram376_run0 :=
  box27031_2_gram376_run0_eq

private def box27031_2_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram376_run0 0 0 0 10 (9726570385271) false).map Grid.toRows)
private def box27031_2_gram376_left : Option (Grid 12) := box27031_2_gram376_leftRows.map Grid.ofRows
private theorem box27031_2_gram376_left_eq : splitChild? row27031Orientation.signs box27031_2_gram376_run0 0 0 0 10 (9726570385271) false = box27031_2_gram376_left := by decide +kernel

private def box27031_2_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram376_run0 0 0 0 10 (9726570385271) true).map Grid.toRows)
private def box27031_2_gram376_right : Option (Grid 12) := box27031_2_gram376_rightRows.map Grid.ofRows
private theorem box27031_2_gram376_right_eq : splitChild? row27031Orientation.signs box27031_2_gram376_run0 0 0 0 10 (9726570385271) true = box27031_2_gram376_right := by decide +kernel

private def box27031_2_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram376_left.bind (run row27031Orientation.signs 3 0xa470a27090a7))).map Grid.toRows)
private def box27031_2_gram377_run0 : Option (Grid 12) := box27031_2_gram377_run0Rows.map Grid.ofRows
private theorem box27031_2_gram377_run0_eq : (box27031_2_gram376_left.bind (run row27031Orientation.signs 3 0xa470a27090a7)) = box27031_2_gram377_run0 := by decide +kernel

private theorem box27031_2_gram377_run : box27031_2_gram376_left.bind (run row27031Orientation.signs 3 0xa470a27090a7) = box27031_2_gram377_run0 :=
  box27031_2_gram377_run0_eq

private def box27031_2_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram377_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram377_left : Option (Grid 12) := box27031_2_gram377_leftRows.map Grid.ofRows
private theorem box27031_2_gram377_left_eq : splitChild? row27031Orientation.signs box27031_2_gram377_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram377_left := by decide +kernel

private def box27031_2_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram377_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram377_right : Option (Grid 12) := box27031_2_gram377_rightRows.map Grid.ofRows
private theorem box27031_2_gram377_right_eq : splitChild? row27031Orientation.signs box27031_2_gram377_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram377_right := by decide +kernel

private def box27031_2_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram377_left.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_2_gram378_run0 : Option (Grid 12) := box27031_2_gram378_run0Rows.map Grid.ofRows
private theorem box27031_2_gram378_run0_eq : (box27031_2_gram377_left.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470)) = box27031_2_gram378_run0 := by decide +kernel

private theorem box27031_2_gram378_run : box27031_2_gram377_left.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470) = box27031_2_gram378_run0 :=
  box27031_2_gram378_run0_eq

def box27031_2_gram378 : Tree 12 := .close 6 0x907292a092a790a4a974a470
private theorem box27031_2_gram378_checked : box27031_2_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram377_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram378_run (by decide +kernel)

private def box27031_2_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram377_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974))).map Grid.toRows)
private def box27031_2_gram379_run0 : Option (Grid 12) := box27031_2_gram379_run0Rows.map Grid.ofRows
private theorem box27031_2_gram379_run0_eq : (box27031_2_gram377_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974)) = box27031_2_gram379_run0 := by decide +kernel

private theorem box27031_2_gram379_run : box27031_2_gram377_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974) = box27031_2_gram379_run0 :=
  box27031_2_gram379_run0_eq

def box27031_2_gram379 : Tree 12 := .close 5 0x907292a092a790a4a974
private theorem box27031_2_gram379_checked : box27031_2_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram377_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram379_run (by decide +kernel)

def box27031_2_gram377 : Tree 12 := .split 3 0xa470a27090a7 4 7 (-181253358242384) box27031_2_gram378 box27031_2_gram379
private theorem box27031_2_gram377_checked : box27031_2_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram376_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram377_run box27031_2_gram377_left_eq box27031_2_gram377_right_eq box27031_2_gram378_checked box27031_2_gram379_checked

private def box27031_2_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram376_right.bind (run row27031Orientation.signs 11 0x907292a0a970a27092a790a4a97470a2a470a270a430))).map Grid.toRows)
private def box27031_2_gram380_run0 : Option (Grid 12) := box27031_2_gram380_run0Rows.map Grid.ofRows
private theorem box27031_2_gram380_run0_eq : (box27031_2_gram376_right.bind (run row27031Orientation.signs 11 0x907292a0a970a27092a790a4a97470a2a470a270a430)) = box27031_2_gram380_run0 := by decide +kernel

private theorem box27031_2_gram380_run : box27031_2_gram376_right.bind (run row27031Orientation.signs 11 0x907292a0a970a27092a790a4a97470a2a470a270a430) = box27031_2_gram380_run0 :=
  box27031_2_gram380_run0_eq

def box27031_2_gram380 : Tree 12 := .close 11 0x907292a0a970a27092a790a4a97470a2a470a270a430
private theorem box27031_2_gram380_checked : box27031_2_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram376_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram380_run (by decide +kernel)

def box27031_2_gram376 : Tree 12 := .split 2 0x907270a2 0 10 (9726570385271) box27031_2_gram377 box27031_2_gram380
private theorem box27031_2_gram376_checked : box27031_2_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram368_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram376_run box27031_2_gram376_left_eq box27031_2_gram376_right_eq box27031_2_gram377_checked box27031_2_gram380_checked

def box27031_2_gram368 : Tree 12 := .split 2 0xa4977194 0 7 (118009117570237) box27031_2_gram369 box27031_2_gram376
private theorem box27031_2_gram368_checked : box27031_2_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram367_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram368_run box27031_2_gram368_left_eq box27031_2_gram368_right_eq box27031_2_gram369_checked box27031_2_gram376_checked

private theorem box27031_2_gram381_run : box27031_2_gram367_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram367_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram367_right

private def box27031_2_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram367_right 0 0 0 7 (118009117570237) false).map Grid.toRows)
private def box27031_2_gram381_left : Option (Grid 12) := box27031_2_gram381_leftRows.map Grid.ofRows
private theorem box27031_2_gram381_left_eq : splitChild? row27031Orientation.signs box27031_2_gram367_right 0 0 0 7 (118009117570237) false = box27031_2_gram381_left := by decide +kernel

private def box27031_2_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram367_right 0 0 0 7 (118009117570237) true).map Grid.toRows)
private def box27031_2_gram381_right : Option (Grid 12) := box27031_2_gram381_rightRows.map Grid.ofRows
private theorem box27031_2_gram381_right_eq : splitChild? row27031Orientation.signs box27031_2_gram367_right 0 0 0 7 (118009117570237) true = box27031_2_gram381_right := by decide +kernel

private def box27031_2_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram381_left.bind (run row27031Orientation.signs 6 0x904191747140713073a07340))).map Grid.toRows)
private def box27031_2_gram382_run0 : Option (Grid 12) := box27031_2_gram382_run0Rows.map Grid.ofRows
private theorem box27031_2_gram382_run0_eq : (box27031_2_gram381_left.bind (run row27031Orientation.signs 6 0x904191747140713073a07340)) = box27031_2_gram382_run0 := by decide +kernel

private theorem box27031_2_gram382_run : box27031_2_gram381_left.bind (run row27031Orientation.signs 6 0x904191747140713073a07340) = box27031_2_gram382_run0 :=
  box27031_2_gram382_run0_eq

private def box27031_2_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram382_run0 0 0 0 10 (9726570385271) false).map Grid.toRows)
private def box27031_2_gram382_left : Option (Grid 12) := box27031_2_gram382_leftRows.map Grid.ofRows
private theorem box27031_2_gram382_left_eq : splitChild? row27031Orientation.signs box27031_2_gram382_run0 0 0 0 10 (9726570385271) false = box27031_2_gram382_left := by decide +kernel

private def box27031_2_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram382_run0 0 0 0 10 (9726570385271) true).map Grid.toRows)
private def box27031_2_gram382_right : Option (Grid 12) := box27031_2_gram382_rightRows.map Grid.ofRows
private theorem box27031_2_gram382_right_eq : splitChild? row27031Orientation.signs box27031_2_gram382_run0 0 0 0 10 (9726570385271) true = box27031_2_gram382_right := by decide +kernel

private def box27031_2_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram382_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270))).map Grid.toRows)
private def box27031_2_gram383_run0 : Option (Grid 12) := box27031_2_gram383_run0Rows.map Grid.ofRows
private theorem box27031_2_gram383_run0_eq : (box27031_2_gram382_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270)) = box27031_2_gram383_run0 := by decide +kernel

private theorem box27031_2_gram383_run : box27031_2_gram382_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270) = box27031_2_gram383_run0 :=
  box27031_2_gram383_run0_eq

def box27031_2_gram383 : Tree 12 := .close 8 0x429792a1a97121a0a14042a0a470a270
private theorem box27031_2_gram383_checked : box27031_2_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram382_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram383_run (by decide +kernel)

private def box27031_2_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram382_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_2_gram384_run0 : Option (Grid 12) := box27031_2_gram384_run0Rows.map Grid.ofRows
private theorem box27031_2_gram384_run0_eq : (box27031_2_gram382_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_2_gram384_run0 := by decide +kernel

private theorem box27031_2_gram384_run : box27031_2_gram382_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_2_gram384_run0 :=
  box27031_2_gram384_run0_eq

private def box27031_2_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram384_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram384_left : Option (Grid 12) := box27031_2_gram384_leftRows.map Grid.ofRows
private theorem box27031_2_gram384_left_eq : splitChild? row27031Orientation.signs box27031_2_gram384_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram384_left := by decide +kernel

private def box27031_2_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram384_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram384_right : Option (Grid 12) := box27031_2_gram384_rightRows.map Grid.ofRows
private theorem box27031_2_gram384_right_eq : splitChild? row27031Orientation.signs box27031_2_gram384_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram384_right := by decide +kernel

private def box27031_2_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram384_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470))).map Grid.toRows)
private def box27031_2_gram385_run0 : Option (Grid 12) := box27031_2_gram385_run0Rows.map Grid.ofRows
private theorem box27031_2_gram385_run0_eq : (box27031_2_gram384_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470)) = box27031_2_gram385_run0 := by decide +kernel

private theorem box27031_2_gram385_run : box27031_2_gram384_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470) = box27031_2_gram385_run0 :=
  box27031_2_gram385_run0_eq

def box27031_2_gram385 : Tree 12 := .close 8 0x907292a0a970924090a4a97442a0a470
private theorem box27031_2_gram385_checked : box27031_2_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram384_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram385_run (by decide +kernel)

private def box27031_2_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram384_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_2_gram386_run0 : Option (Grid 12) := box27031_2_gram386_run0Rows.map Grid.ofRows
private theorem box27031_2_gram386_run0_eq : (box27031_2_gram384_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470)) = box27031_2_gram386_run0 := by decide +kernel

private theorem box27031_2_gram386_run : box27031_2_gram384_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470) = box27031_2_gram386_run0 :=
  box27031_2_gram386_run0_eq

def box27031_2_gram386 : Tree 12 := .close 6 0x907292a092a790a4a974a470
private theorem box27031_2_gram386_checked : box27031_2_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram384_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram386_run (by decide +kernel)

def box27031_2_gram384 : Tree 12 := .split 1 0xa270 4 7 (-133967693008528) box27031_2_gram385 box27031_2_gram386
private theorem box27031_2_gram384_checked : box27031_2_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram382_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram384_run box27031_2_gram384_left_eq box27031_2_gram384_right_eq box27031_2_gram385_checked box27031_2_gram386_checked

def box27031_2_gram382 : Tree 12 := .split 6 0x904191747140713073a07340 0 10 (9726570385271) box27031_2_gram383 box27031_2_gram384
private theorem box27031_2_gram382_checked : box27031_2_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram381_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram382_run box27031_2_gram382_left_eq box27031_2_gram382_right_eq box27031_2_gram383_checked box27031_2_gram384_checked

private def box27031_2_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram381_right.bind (run row27031Orientation.signs 2 0x70a27340))).map Grid.toRows)
private def box27031_2_gram387_run0 : Option (Grid 12) := box27031_2_gram387_run0Rows.map Grid.ofRows
private theorem box27031_2_gram387_run0_eq : (box27031_2_gram381_right.bind (run row27031Orientation.signs 2 0x70a27340)) = box27031_2_gram387_run0 := by decide +kernel

private theorem box27031_2_gram387_run : box27031_2_gram381_right.bind (run row27031Orientation.signs 2 0x70a27340) = box27031_2_gram387_run0 :=
  box27031_2_gram387_run0_eq

private def box27031_2_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram387_run0 0 0 0 10 (9726570385271) false).map Grid.toRows)
private def box27031_2_gram387_left : Option (Grid 12) := box27031_2_gram387_leftRows.map Grid.ofRows
private theorem box27031_2_gram387_left_eq : splitChild? row27031Orientation.signs box27031_2_gram387_run0 0 0 0 10 (9726570385271) false = box27031_2_gram387_left := by decide +kernel

private def box27031_2_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram387_run0 0 0 0 10 (9726570385271) true).map Grid.toRows)
private def box27031_2_gram387_right : Option (Grid 12) := box27031_2_gram387_rightRows.map Grid.ofRows
private theorem box27031_2_gram387_right_eq : splitChild? row27031Orientation.signs box27031_2_gram387_run0 0 0 0 10 (9726570385271) true = box27031_2_gram387_right := by decide +kernel

private def box27031_2_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram387_left.bind (run row27031Orientation.signs 3 0xa27070a2a270))).map Grid.toRows)
private def box27031_2_gram388_run0 : Option (Grid 12) := box27031_2_gram388_run0Rows.map Grid.ofRows
private theorem box27031_2_gram388_run0_eq : (box27031_2_gram387_left.bind (run row27031Orientation.signs 3 0xa27070a2a270)) = box27031_2_gram388_run0 := by decide +kernel

private theorem box27031_2_gram388_run : box27031_2_gram387_left.bind (run row27031Orientation.signs 3 0xa27070a2a270) = box27031_2_gram388_run0 :=
  box27031_2_gram388_run0_eq

private def box27031_2_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram388_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram388_left : Option (Grid 12) := box27031_2_gram388_leftRows.map Grid.ofRows
private theorem box27031_2_gram388_left_eq : splitChild? row27031Orientation.signs box27031_2_gram388_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram388_left := by decide +kernel

private def box27031_2_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram388_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram388_right : Option (Grid 12) := box27031_2_gram388_rightRows.map Grid.ofRows
private theorem box27031_2_gram388_right_eq : splitChild? row27031Orientation.signs box27031_2_gram388_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram388_right := by decide +kernel

private def box27031_2_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram388_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470))).map Grid.toRows)
private def box27031_2_gram389_run0 : Option (Grid 12) := box27031_2_gram389_run0Rows.map Grid.ofRows
private theorem box27031_2_gram389_run0_eq : (box27031_2_gram388_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470)) = box27031_2_gram389_run0 := by decide +kernel

private theorem box27031_2_gram389_run : box27031_2_gram388_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470) = box27031_2_gram389_run0 :=
  box27031_2_gram389_run0_eq

def box27031_2_gram389 : Tree 12 := .close 6 0xa0949074907292a7a974a470
private theorem box27031_2_gram389_checked : box27031_2_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram388_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram389_run (by decide +kernel)

private def box27031_2_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram388_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_2_gram390_run0 : Option (Grid 12) := box27031_2_gram390_run0Rows.map Grid.ofRows
private theorem box27031_2_gram390_run0_eq : (box27031_2_gram388_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_2_gram390_run0 := by decide +kernel

private theorem box27031_2_gram390_run : box27031_2_gram388_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_2_gram390_run0 :=
  box27031_2_gram390_run0_eq

def box27031_2_gram390 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_2_gram390_checked : box27031_2_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram388_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram390_run (by decide +kernel)

def box27031_2_gram388 : Tree 12 := .split 3 0xa27070a2a270 4 7 (-133967693008528) box27031_2_gram389 box27031_2_gram390
private theorem box27031_2_gram388_checked : box27031_2_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram387_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram388_run box27031_2_gram388_left_eq box27031_2_gram388_right_eq box27031_2_gram389_checked box27031_2_gram390_checked

private def box27031_2_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram387_right.bind (run row27031Orientation.signs 25 0x9074907292319031327073402130742042979071934142a0327092a7a9749174a470a2707140713070a273a032a0a270a430))).map Grid.toRows)
private def box27031_2_gram391_run0 : Option (Grid 12) := box27031_2_gram391_run0Rows.map Grid.ofRows
private theorem box27031_2_gram391_run0_eq : (box27031_2_gram387_right.bind (run row27031Orientation.signs 25 0x9074907292319031327073402130742042979071934142a0327092a7a9749174a470a2707140713070a273a032a0a270a430)) = box27031_2_gram391_run0 := by decide +kernel

private theorem box27031_2_gram391_run : box27031_2_gram387_right.bind (run row27031Orientation.signs 25 0x9074907292319031327073402130742042979071934142a0327092a7a9749174a470a2707140713070a273a032a0a270a430) = box27031_2_gram391_run0 :=
  box27031_2_gram391_run0_eq

def box27031_2_gram391 : Tree 12 := .close 25 0x9074907292319031327073402130742042979071934142a0327092a7a9749174a470a2707140713070a273a032a0a270a430
private theorem box27031_2_gram391_checked : box27031_2_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram387_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram391_run (by decide +kernel)

def box27031_2_gram387 : Tree 12 := .split 2 0x70a27340 0 10 (9726570385271) box27031_2_gram388 box27031_2_gram391
private theorem box27031_2_gram387_checked : box27031_2_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram381_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram387_run box27031_2_gram387_left_eq box27031_2_gram387_right_eq box27031_2_gram388_checked box27031_2_gram391_checked

def box27031_2_gram381 : Tree 12 := .split 0 0x0 0 7 (118009117570237) box27031_2_gram382 box27031_2_gram387
private theorem box27031_2_gram381_checked : box27031_2_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram367_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram381_run box27031_2_gram381_left_eq box27031_2_gram381_right_eq box27031_2_gram382_checked box27031_2_gram387_checked

def box27031_2_gram367 : Tree 12 := .split 1 0xa430 4 7 (-157610525625456) box27031_2_gram368 box27031_2_gram381
private theorem box27031_2_gram367_checked : box27031_2_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram366_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram367_run box27031_2_gram367_left_eq box27031_2_gram367_right_eq box27031_2_gram368_checked box27031_2_gram381_checked

private def box27031_2_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram366_right.bind (run row27031Orientation.signs 8 0x713070a2a270734070a273a0a430a230))).map Grid.toRows)
private def box27031_2_gram392_run0 : Option (Grid 12) := box27031_2_gram392_run0Rows.map Grid.ofRows
private theorem box27031_2_gram392_run0_eq : (box27031_2_gram366_right.bind (run row27031Orientation.signs 8 0x713070a2a270734070a273a0a430a230)) = box27031_2_gram392_run0 := by decide +kernel

private theorem box27031_2_gram392_run : box27031_2_gram366_right.bind (run row27031Orientation.signs 8 0x713070a2a270734070a273a0a430a230) = box27031_2_gram392_run0 :=
  box27031_2_gram392_run0_eq

private def box27031_2_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram392_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram392_left : Option (Grid 12) := box27031_2_gram392_leftRows.map Grid.ofRows
private theorem box27031_2_gram392_left_eq : splitChild? row27031Orientation.signs box27031_2_gram392_run0 0 0 4 7 (-157610525625456) false = box27031_2_gram392_left := by decide +kernel

private def box27031_2_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram392_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram392_right : Option (Grid 12) := box27031_2_gram392_rightRows.map Grid.ofRows
private theorem box27031_2_gram392_right_eq : splitChild? row27031Orientation.signs box27031_2_gram392_run0 0 0 4 7 (-157610525625456) true = box27031_2_gram392_right := by decide +kernel

private def box27031_2_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram392_left.bind (run row27031Orientation.signs 32 0x209792a490a47094a974a05492a3a273907293a03270a450a43054104297927590a450a4a9749574a05475a35273a450a3407340a430541095a450a4a05470a242a0a450541050a4541050a454a1a14075a3a273a1434231a340213090a7a974a470427032707340))).map Grid.toRows)
private def box27031_2_gram393_run0 : Option (Grid 12) := box27031_2_gram393_run0Rows.map Grid.ofRows
private theorem box27031_2_gram393_run0_eq : (box27031_2_gram392_left.bind (run row27031Orientation.signs 32 0x209792a490a47094a974a05492a3a273907293a03270a450a43054104297927590a450a4a9749574a05475a35273a450a3407340a430541095a450a4a05470a242a0a450541050a4541050a454a1a14075a3a273a1434231a340213090a7a974a470427032707340)) = box27031_2_gram393_run0 := by decide +kernel

private def box27031_2_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram393_run0.bind (run row27031Orientation.signs 20 0x209792a490a47094a974a05492a3a273907293a03270a450a43054104297927590a450a4a9749574))).map Grid.toRows)
private def box27031_2_gram393_run32 : Option (Grid 12) := box27031_2_gram393_run32Rows.map Grid.ofRows
private theorem box27031_2_gram393_run32_eq : (box27031_2_gram393_run0.bind (run row27031Orientation.signs 20 0x209792a490a47094a974a05492a3a273907293a03270a450a43054104297927590a450a4a9749574)) = box27031_2_gram393_run32 := by decide +kernel

private theorem box27031_2_gram393_run : box27031_2_gram392_left.bind (run row27031Orientation.signs 52 0x209792a490a47094a974a05492a3a273907293a03270a450a43054104297927590a450a4a9749574a05475a35273a450a3407340a430541095a450a4a05470a242a0a450541050a4541050a454a1a14075a3a273a1434231a340213090a7a974a470427032707340) = box27031_2_gram393_run32 :=
  run_from_eq row27031Orientation.signs 32 20 0x209792a490a47094a974a05492a3a273907293a03270a450a43054104297927590a450a4a9749574a05475a35273a450a3407340a430541095a450a4a05470a242a0a450541050a4541050a454a1a14075a3a273a1434231a340213090a7a974a470427032707340 box27031_2_gram393_run0_eq (box27031_2_gram393_run32_eq)

def box27031_2_gram393 : Tree 12 := .close 52 0x209792a490a47094a974a05492a3a273907293a03270a450a43054104297927590a450a4a9749574a05475a35273a450a3407340a430541095a450a4a05470a242a0a450541050a4541050a454a1a14075a3a273a1434231a340213090a7a974a470427032707340
private theorem box27031_2_gram393_checked : box27031_2_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram392_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram393_run (by decide +kernel)

private def box27031_2_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram392_right.bind (run row27031Orientation.signs 3 0x904191747140))).map Grid.toRows)
private def box27031_2_gram394_run0 : Option (Grid 12) := box27031_2_gram394_run0Rows.map Grid.ofRows
private theorem box27031_2_gram394_run0_eq : (box27031_2_gram392_right.bind (run row27031Orientation.signs 3 0x904191747140)) = box27031_2_gram394_run0 := by decide +kernel

private theorem box27031_2_gram394_run : box27031_2_gram392_right.bind (run row27031Orientation.signs 3 0x904191747140) = box27031_2_gram394_run0 :=
  box27031_2_gram394_run0_eq

private def box27031_2_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram394_run0 0 0 0 10 (57420517328511) false).map Grid.toRows)
private def box27031_2_gram394_left : Option (Grid 12) := box27031_2_gram394_leftRows.map Grid.ofRows
private theorem box27031_2_gram394_left_eq : splitChild? row27031Orientation.signs box27031_2_gram394_run0 0 0 0 10 (57420517328511) false = box27031_2_gram394_left := by decide +kernel

private def box27031_2_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram394_run0 0 0 0 10 (57420517328511) true).map Grid.toRows)
private def box27031_2_gram394_right : Option (Grid 12) := box27031_2_gram394_rightRows.map Grid.ofRows
private theorem box27031_2_gram394_right_eq : splitChild? row27031Orientation.signs box27031_2_gram394_run0 0 0 0 10 (57420517328511) true = box27031_2_gram394_right := by decide +kernel

private def box27031_2_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram394_left.bind (run row27031Orientation.signs 7 0x80a370a2a270a34070a2a470a270))).map Grid.toRows)
private def box27031_2_gram395_run0 : Option (Grid 12) := box27031_2_gram395_run0Rows.map Grid.ofRows
private theorem box27031_2_gram395_run0_eq : (box27031_2_gram394_left.bind (run row27031Orientation.signs 7 0x80a370a2a270a34070a2a470a270)) = box27031_2_gram395_run0 := by decide +kernel

private theorem box27031_2_gram395_run : box27031_2_gram394_left.bind (run row27031Orientation.signs 7 0x80a370a2a270a34070a2a470a270) = box27031_2_gram395_run0 :=
  box27031_2_gram395_run0_eq

private def box27031_2_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram395_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram395_left : Option (Grid 12) := box27031_2_gram395_leftRows.map Grid.ofRows
private theorem box27031_2_gram395_left_eq : splitChild? row27031Orientation.signs box27031_2_gram395_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram395_left := by decide +kernel

private def box27031_2_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram395_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram395_right : Option (Grid 12) := box27031_2_gram395_rightRows.map Grid.ofRows
private theorem box27031_2_gram395_right_eq : splitChild? row27031Orientation.signs box27031_2_gram395_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram395_right := by decide +kernel

private def box27031_2_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram395_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_2_gram396_run0 : Option (Grid 12) := box27031_2_gram396_run0Rows.map Grid.ofRows
private theorem box27031_2_gram396_run0_eq : (box27031_2_gram395_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_2_gram396_run0 := by decide +kernel

private theorem box27031_2_gram396_run : box27031_2_gram395_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_2_gram396_run0 :=
  box27031_2_gram396_run0_eq

def box27031_2_gram396 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_2_gram396_checked : box27031_2_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram395_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram396_run (by decide +kernel)

private def box27031_2_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram395_right.bind (run row27031Orientation.signs 10 0x7094907490729081904192a7a9749174a4707140))).map Grid.toRows)
private def box27031_2_gram397_run0 : Option (Grid 12) := box27031_2_gram397_run0Rows.map Grid.ofRows
private theorem box27031_2_gram397_run0_eq : (box27031_2_gram395_right.bind (run row27031Orientation.signs 10 0x7094907490729081904192a7a9749174a4707140)) = box27031_2_gram397_run0 := by decide +kernel

private theorem box27031_2_gram397_run : box27031_2_gram395_right.bind (run row27031Orientation.signs 10 0x7094907490729081904192a7a9749174a4707140) = box27031_2_gram397_run0 :=
  box27031_2_gram397_run0_eq

def box27031_2_gram397 : Tree 12 := .close 10 0x7094907490729081904192a7a9749174a4707140
private theorem box27031_2_gram397_checked : box27031_2_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram395_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram397_run (by decide +kernel)

def box27031_2_gram395 : Tree 12 := .split 7 0x80a370a2a270a34070a2a470a270 4 7 (-133967693008528) box27031_2_gram396 box27031_2_gram397
private theorem box27031_2_gram395_checked : box27031_2_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram394_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram395_run box27031_2_gram395_left_eq box27031_2_gram395_right_eq box27031_2_gram396_checked box27031_2_gram397_checked

private def box27031_2_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram394_right.bind (run row27031Orientation.signs 10 0x7094907470a2907292a790a4a974a470a270a430))).map Grid.toRows)
private def box27031_2_gram398_run0 : Option (Grid 12) := box27031_2_gram398_run0Rows.map Grid.ofRows
private theorem box27031_2_gram398_run0_eq : (box27031_2_gram394_right.bind (run row27031Orientation.signs 10 0x7094907470a2907292a790a4a974a470a270a430)) = box27031_2_gram398_run0 := by decide +kernel

private theorem box27031_2_gram398_run : box27031_2_gram394_right.bind (run row27031Orientation.signs 10 0x7094907470a2907292a790a4a974a470a270a430) = box27031_2_gram398_run0 :=
  box27031_2_gram398_run0_eq

def box27031_2_gram398 : Tree 12 := .close 10 0x7094907470a2907292a790a4a974a470a270a430
private theorem box27031_2_gram398_checked : box27031_2_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram394_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram398_run (by decide +kernel)

def box27031_2_gram394 : Tree 12 := .split 3 0x904191747140 0 10 (57420517328511) box27031_2_gram395 box27031_2_gram398
private theorem box27031_2_gram394_checked : box27031_2_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram392_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram394_run box27031_2_gram394_left_eq box27031_2_gram394_right_eq box27031_2_gram395_checked box27031_2_gram398_checked

def box27031_2_gram392 : Tree 12 := .split 8 0x713070a2a270734070a273a0a430a230 4 7 (-157610525625456) box27031_2_gram393 box27031_2_gram394
private theorem box27031_2_gram392_checked : box27031_2_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram366_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram392_run box27031_2_gram392_left_eq box27031_2_gram392_right_eq box27031_2_gram393_checked box27031_2_gram394_checked

def box27031_2_gram366 : Tree 12 := .split 0 0x0 0 10 (33573543856891) box27031_2_gram367 box27031_2_gram392
private theorem box27031_2_gram366_checked : box27031_2_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram346_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram366_run box27031_2_gram366_left_eq box27031_2_gram366_right_eq box27031_2_gram367_checked box27031_2_gram392_checked

def box27031_2_gram346 : Tree 12 := .split 1 0xa497 0 7 (84406824437179) box27031_2_gram347 box27031_2_gram366
theorem box27031_2_gram346_checked : box27031_2_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram345_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram346_run box27031_2_gram346_left_eq box27031_2_gram346_right_eq box27031_2_gram347_checked box27031_2_gram366_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
