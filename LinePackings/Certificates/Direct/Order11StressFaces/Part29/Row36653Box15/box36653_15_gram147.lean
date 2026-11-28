module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram79_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram147_run0 : Option (Grid 11) := box36653_15_gram147_run0Rows.map Grid.ofRows
private theorem box36653_15_gram147_run0_eq : (box36653_15_gram79_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram147_run0 := by decide +kernel

private theorem box36653_15_gram147_run : box36653_15_gram79_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_15_gram147_run0 :=
  box36653_15_gram147_run0_eq

private def box36653_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram147_run0 0 0 0 5 (53751889668118) false).map Grid.toRows)
private def box36653_15_gram147_left : Option (Grid 11) := box36653_15_gram147_leftRows.map Grid.ofRows
private theorem box36653_15_gram147_left_eq : splitChild? row36653Orientation.signs box36653_15_gram147_run0 0 0 0 5 (53751889668118) false = box36653_15_gram147_left := by decide +kernel

private def box36653_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram147_run0 0 0 0 5 (53751889668118) true).map Grid.toRows)
private def box36653_15_gram147_right : Option (Grid 11) := box36653_15_gram147_rightRows.map Grid.ofRows
private theorem box36653_15_gram147_right_eq : splitChild? row36653Orientation.signs box36653_15_gram147_run0 0 0 0 5 (53751889668118) true = box36653_15_gram147_right := by decide +kernel

private def box36653_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram147_left.bind (run row36653Orientation.signs 6 0x502121504051502121505320))).map Grid.toRows)
private def box36653_15_gram148_run0 : Option (Grid 11) := box36653_15_gram148_run0Rows.map Grid.ofRows
private theorem box36653_15_gram148_run0_eq : (box36653_15_gram147_left.bind (run row36653Orientation.signs 6 0x502121504051502121505320)) = box36653_15_gram148_run0 := by decide +kernel

private theorem box36653_15_gram148_run : box36653_15_gram147_left.bind (run row36653Orientation.signs 6 0x502121504051502121505320) = box36653_15_gram148_run0 :=
  box36653_15_gram148_run0_eq

private def box36653_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram148_run0 0 0 0 8 (151981013213558) false).map Grid.toRows)
private def box36653_15_gram148_left : Option (Grid 11) := box36653_15_gram148_leftRows.map Grid.ofRows
private theorem box36653_15_gram148_left_eq : splitChild? row36653Orientation.signs box36653_15_gram148_run0 0 0 0 8 (151981013213558) false = box36653_15_gram148_left := by decide +kernel

private def box36653_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram148_run0 0 0 0 8 (151981013213558) true).map Grid.toRows)
private def box36653_15_gram148_right : Option (Grid 11) := box36653_15_gram148_rightRows.map Grid.ofRows
private theorem box36653_15_gram148_right_eq : splitChild? row36653Orientation.signs box36653_15_gram148_run0 0 0 0 8 (151981013213558) true = box36653_15_gram148_right := by decide +kernel

private def box36653_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram148_left.bind (run row36653Orientation.signs 4 0x5021215050212150))).map Grid.toRows)
private def box36653_15_gram149_run0 : Option (Grid 11) := box36653_15_gram149_run0Rows.map Grid.ofRows
private theorem box36653_15_gram149_run0_eq : (box36653_15_gram148_left.bind (run row36653Orientation.signs 4 0x5021215050212150)) = box36653_15_gram149_run0 := by decide +kernel

private theorem box36653_15_gram149_run : box36653_15_gram148_left.bind (run row36653Orientation.signs 4 0x5021215050212150) = box36653_15_gram149_run0 :=
  box36653_15_gram149_run0_eq

private def box36653_15_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram149_run0 0 0 5 8 (-53751889668118) false).map Grid.toRows)
private def box36653_15_gram149_left : Option (Grid 11) := box36653_15_gram149_leftRows.map Grid.ofRows
private theorem box36653_15_gram149_left_eq : splitChild? row36653Orientation.signs box36653_15_gram149_run0 0 0 5 8 (-53751889668118) false = box36653_15_gram149_left := by decide +kernel

private def box36653_15_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram149_run0 0 0 5 8 (-53751889668118) true).map Grid.toRows)
private def box36653_15_gram149_right : Option (Grid 11) := box36653_15_gram149_rightRows.map Grid.ofRows
private theorem box36653_15_gram149_right_eq : splitChild? row36653Orientation.signs box36653_15_gram149_run0 0 0 5 8 (-53751889668118) true = box36653_15_gram149_right := by decide +kernel

private def box36653_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram149_left.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_15_gram150_run0 : Option (Grid 11) := box36653_15_gram150_run0Rows.map Grid.ofRows
private theorem box36653_15_gram150_run0_eq : (box36653_15_gram149_left.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_15_gram150_run0 := by decide +kernel

private theorem box36653_15_gram150_run : box36653_15_gram149_left.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_15_gram150_run0 :=
  box36653_15_gram150_run0_eq

def box36653_15_gram150 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_15_gram150_checked : box36653_15_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram149_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram150_run (by decide +kernel)

private def box36653_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram149_right.bind (run row36653Orientation.signs 8 0xa054a0838053a04254a14251a05140515480853053a8a385a18581524051548053808250))).map Grid.toRows)
private def box36653_15_gram151_run0 : Option (Grid 11) := box36653_15_gram151_run0Rows.map Grid.ofRows
private theorem box36653_15_gram151_run0_eq : (box36653_15_gram149_right.bind (run row36653Orientation.signs 8 0xa054a0838053a04254a14251a05140515480853053a8a385a18581524051548053808250)) = box36653_15_gram151_run0 := by decide +kernel

private def box36653_15_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram151_run0.bind (run row36653Orientation.signs 8 0xa054a0838053a04254a14251a051405154808530))).map Grid.toRows)
private def box36653_15_gram151_run8 : Option (Grid 11) := box36653_15_gram151_run8Rows.map Grid.ofRows
private theorem box36653_15_gram151_run8_eq : (box36653_15_gram151_run0.bind (run row36653Orientation.signs 8 0xa054a0838053a04254a14251a051405154808530)) = box36653_15_gram151_run8 := by decide +kernel

private def box36653_15_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram151_run8.bind (run row36653Orientation.signs 2 0xa054a083))).map Grid.toRows)
private def box36653_15_gram151_run16 : Option (Grid 11) := box36653_15_gram151_run16Rows.map Grid.ofRows
private theorem box36653_15_gram151_run16_eq : (box36653_15_gram151_run8.bind (run row36653Orientation.signs 2 0xa054a083)) = box36653_15_gram151_run16 := by decide +kernel

private theorem box36653_15_gram151_run : box36653_15_gram149_right.bind (run row36653Orientation.signs 18 0xa054a0838053a04254a14251a05140515480853053a8a385a18581524051548053808250) = box36653_15_gram151_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa054a0838053a04254a14251a05140515480853053a8a385a18581524051548053808250 box36653_15_gram151_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa054a0838053a04254a14251a051405154808530 box36653_15_gram151_run8_eq (box36653_15_gram151_run16_eq))

def box36653_15_gram151 : Tree 11 := .close 18 0xa054a0838053a04254a14251a05140515480853053a8a385a18581524051548053808250
private theorem box36653_15_gram151_checked : box36653_15_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram149_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram151_run (by decide +kernel)

def box36653_15_gram149 : Tree 11 := .split 4 0x5021215050212150 5 8 (-53751889668118) box36653_15_gram150 box36653_15_gram151
private theorem box36653_15_gram149_checked : box36653_15_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram148_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram149_run box36653_15_gram149_left_eq box36653_15_gram149_right_eq box36653_15_gram150_checked box36653_15_gram151_checked

private def box36653_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram148_right.bind (run row36653Orientation.signs 5 0x53606520608350212150))).map Grid.toRows)
private def box36653_15_gram152_run0 : Option (Grid 11) := box36653_15_gram152_run0Rows.map Grid.ofRows
private theorem box36653_15_gram152_run0_eq : (box36653_15_gram148_right.bind (run row36653Orientation.signs 5 0x53606520608350212150)) = box36653_15_gram152_run0 := by decide +kernel

private theorem box36653_15_gram152_run : box36653_15_gram148_right.bind (run row36653Orientation.signs 5 0x53606520608350212150) = box36653_15_gram152_run0 :=
  box36653_15_gram152_run0_eq

private def box36653_15_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram152_run0 0 0 5 8 (-53751889668118) false).map Grid.toRows)
private def box36653_15_gram152_left : Option (Grid 11) := box36653_15_gram152_leftRows.map Grid.ofRows
private theorem box36653_15_gram152_left_eq : splitChild? row36653Orientation.signs box36653_15_gram152_run0 0 0 5 8 (-53751889668118) false = box36653_15_gram152_left := by decide +kernel

private def box36653_15_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram152_run0 0 0 5 8 (-53751889668118) true).map Grid.toRows)
private def box36653_15_gram152_right : Option (Grid 11) := box36653_15_gram152_rightRows.map Grid.ofRows
private theorem box36653_15_gram152_right_eq : splitChild? row36653Orientation.signs box36653_15_gram152_run0 0 0 5 8 (-53751889668118) true = box36653_15_gram152_right := by decide +kernel

private def box36653_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram152_left.bind (run row36653Orientation.signs 3 0x8350853053a8))).map Grid.toRows)
private def box36653_15_gram153_run0 : Option (Grid 11) := box36653_15_gram153_run0Rows.map Grid.ofRows
private theorem box36653_15_gram153_run0_eq : (box36653_15_gram152_left.bind (run row36653Orientation.signs 3 0x8350853053a8)) = box36653_15_gram153_run0 := by decide +kernel

private theorem box36653_15_gram153_run : box36653_15_gram152_left.bind (run row36653Orientation.signs 3 0x8350853053a8) = box36653_15_gram153_run0 :=
  box36653_15_gram153_run0_eq

def box36653_15_gram153 : Tree 11 := .close 3 0x8350853053a8
private theorem box36653_15_gram153_checked : box36653_15_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram152_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram153_run (by decide +kernel)

private def box36653_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram152_right.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_15_gram154_run0 : Option (Grid 11) := box36653_15_gram154_run0Rows.map Grid.ofRows
private theorem box36653_15_gram154_run0_eq : (box36653_15_gram152_right.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_15_gram154_run0 := by decide +kernel

private theorem box36653_15_gram154_run : box36653_15_gram152_right.bind (run row36653Orientation.signs 2 0x853053a8) = box36653_15_gram154_run0 :=
  box36653_15_gram154_run0_eq

def box36653_15_gram154 : Tree 11 := .close 2 0x853053a8
private theorem box36653_15_gram154_checked : box36653_15_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram152_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram154_run (by decide +kernel)

def box36653_15_gram152 : Tree 11 := .split 5 0x53606520608350212150 5 8 (-53751889668118) box36653_15_gram153 box36653_15_gram154
private theorem box36653_15_gram152_checked : box36653_15_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram148_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram152_run box36653_15_gram152_left_eq box36653_15_gram152_right_eq box36653_15_gram153_checked box36653_15_gram154_checked

def box36653_15_gram148 : Tree 11 := .split 6 0x502121504051502121505320 0 8 (151981013213558) box36653_15_gram149 box36653_15_gram152
private theorem box36653_15_gram148_checked : box36653_15_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram147_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram148_run box36653_15_gram148_left_eq box36653_15_gram148_right_eq box36653_15_gram149_checked box36653_15_gram152_checked

private theorem box36653_15_gram155_run : box36653_15_gram147_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram147_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram147_right

private def box36653_15_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram147_right 0 0 0 8 (151981013213558) false).map Grid.toRows)
private def box36653_15_gram155_left : Option (Grid 11) := box36653_15_gram155_leftRows.map Grid.ofRows
private theorem box36653_15_gram155_left_eq : splitChild? row36653Orientation.signs box36653_15_gram147_right 0 0 0 8 (151981013213558) false = box36653_15_gram155_left := by decide +kernel

private def box36653_15_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram147_right 0 0 0 8 (151981013213558) true).map Grid.toRows)
private def box36653_15_gram155_right : Option (Grid 11) := box36653_15_gram155_rightRows.map Grid.ofRows
private theorem box36653_15_gram155_right_eq : splitChild? row36653Orientation.signs box36653_15_gram147_right 0 0 0 8 (151981013213558) true = box36653_15_gram155_right := by decide +kernel

private theorem box36653_15_gram156_run : box36653_15_gram155_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram155_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram155_left

private def box36653_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram155_left 0 0 5 8 (-53751889668118) false).map Grid.toRows)
private def box36653_15_gram156_left : Option (Grid 11) := box36653_15_gram156_leftRows.map Grid.ofRows
private theorem box36653_15_gram156_left_eq : splitChild? row36653Orientation.signs box36653_15_gram155_left 0 0 5 8 (-53751889668118) false = box36653_15_gram156_left := by decide +kernel

private def box36653_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram155_left 0 0 5 8 (-53751889668118) true).map Grid.toRows)
private def box36653_15_gram156_right : Option (Grid 11) := box36653_15_gram156_rightRows.map Grid.ofRows
private theorem box36653_15_gram156_right_eq : splitChild? row36653Orientation.signs box36653_15_gram155_left 0 0 5 8 (-53751889668118) true = box36653_15_gram156_right := by decide +kernel

private def box36653_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram156_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram157_run0 : Option (Grid 11) := box36653_15_gram157_run0Rows.map Grid.ofRows
private theorem box36653_15_gram157_run0_eq : (box36653_15_gram156_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram157_run0 := by decide +kernel

private theorem box36653_15_gram157_run : box36653_15_gram156_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_15_gram157_run0 :=
  box36653_15_gram157_run0_eq

private def box36653_15_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram157_run0 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram157_left : Option (Grid 11) := box36653_15_gram157_leftRows.map Grid.ofRows
private theorem box36653_15_gram157_left_eq : splitChild? row36653Orientation.signs box36653_15_gram157_run0 0 0 0 5 (78309170554478) false = box36653_15_gram157_left := by decide +kernel

private def box36653_15_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram157_run0 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram157_right : Option (Grid 11) := box36653_15_gram157_rightRows.map Grid.ofRows
private theorem box36653_15_gram157_right_eq : splitChild? row36653Orientation.signs box36653_15_gram157_run0 0 0 0 5 (78309170554478) true = box36653_15_gram157_right := by decide +kernel

private def box36653_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram157_left.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_15_gram158_run0 : Option (Grid 11) := box36653_15_gram158_run0Rows.map Grid.ofRows
private theorem box36653_15_gram158_run0_eq : (box36653_15_gram157_left.bind (run row36653Orientation.signs 1 0x5320)) = box36653_15_gram158_run0 := by decide +kernel

private theorem box36653_15_gram158_run : box36653_15_gram157_left.bind (run row36653Orientation.signs 1 0x5320) = box36653_15_gram158_run0 :=
  box36653_15_gram158_run0_eq

private def box36653_15_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram158_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram158_left : Option (Grid 11) := box36653_15_gram158_leftRows.map Grid.ofRows
private theorem box36653_15_gram158_left_eq : splitChild? row36653Orientation.signs box36653_15_gram158_run0 0 0 0 8 (127423732327198) false = box36653_15_gram158_left := by decide +kernel

private def box36653_15_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram158_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram158_right : Option (Grid 11) := box36653_15_gram158_rightRows.map Grid.ofRows
private theorem box36653_15_gram158_right_eq : splitChild? row36653Orientation.signs box36653_15_gram158_run0 0 0 0 8 (127423732327198) true = box36653_15_gram158_right := by decide +kernel

private def box36653_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram158_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_15_gram159_run0 : Option (Grid 11) := box36653_15_gram159_run0Rows.map Grid.ofRows
private theorem box36653_15_gram159_run0_eq : (box36653_15_gram158_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_15_gram159_run0 := by decide +kernel

private theorem box36653_15_gram159_run : box36653_15_gram158_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_15_gram159_run0 :=
  box36653_15_gram159_run0_eq

def box36653_15_gram159 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_15_gram159_checked : box36653_15_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram158_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram159_run (by decide +kernel)

private def box36653_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram158_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_15_gram160_run0 : Option (Grid 11) := box36653_15_gram160_run0Rows.map Grid.ofRows
private theorem box36653_15_gram160_run0_eq : (box36653_15_gram158_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_15_gram160_run0 := by decide +kernel

private theorem box36653_15_gram160_run : box36653_15_gram158_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_15_gram160_run0 :=
  box36653_15_gram160_run0_eq

def box36653_15_gram160 : Tree 11 := .close 2 0x80535380
private theorem box36653_15_gram160_checked : box36653_15_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram158_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram160_run (by decide +kernel)

def box36653_15_gram158 : Tree 11 := .split 1 0x5320 0 8 (127423732327198) box36653_15_gram159 box36653_15_gram160
private theorem box36653_15_gram158_checked : box36653_15_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram157_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram158_run box36653_15_gram158_left_eq box36653_15_gram158_right_eq box36653_15_gram159_checked box36653_15_gram160_checked

private theorem box36653_15_gram161_run : box36653_15_gram157_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram157_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram157_right

private def box36653_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram157_right 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram161_left : Option (Grid 11) := box36653_15_gram161_leftRows.map Grid.ofRows
private theorem box36653_15_gram161_left_eq : splitChild? row36653Orientation.signs box36653_15_gram157_right 0 0 0 8 (127423732327198) false = box36653_15_gram161_left := by decide +kernel

private def box36653_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram157_right 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram161_right : Option (Grid 11) := box36653_15_gram161_rightRows.map Grid.ofRows
private theorem box36653_15_gram161_right_eq : splitChild? row36653Orientation.signs box36653_15_gram157_right 0 0 0 8 (127423732327198) true = box36653_15_gram161_right := by decide +kernel

private def box36653_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram161_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_15_gram162_run0 : Option (Grid 11) := box36653_15_gram162_run0Rows.map Grid.ofRows
private theorem box36653_15_gram162_run0_eq : (box36653_15_gram161_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_15_gram162_run0 := by decide +kernel

private theorem box36653_15_gram162_run : box36653_15_gram161_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_15_gram162_run0 :=
  box36653_15_gram162_run0_eq

private def box36653_15_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram162_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram162_left : Option (Grid 11) := box36653_15_gram162_leftRows.map Grid.ofRows
private theorem box36653_15_gram162_left_eq : splitChild? row36653Orientation.signs box36653_15_gram162_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram162_left := by decide +kernel

private def box36653_15_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram162_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram162_right : Option (Grid 11) := box36653_15_gram162_rightRows.map Grid.ofRows
private theorem box36653_15_gram162_right_eq : splitChild? row36653Orientation.signs box36653_15_gram162_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram162_right := by decide +kernel

private def box36653_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram162_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_15_gram163_run0 : Option (Grid 11) := box36653_15_gram163_run0Rows.map Grid.ofRows
private theorem box36653_15_gram163_run0_eq : (box36653_15_gram162_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_15_gram163_run0 := by decide +kernel

private theorem box36653_15_gram163_run : box36653_15_gram162_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_15_gram163_run0 :=
  box36653_15_gram163_run0_eq

def box36653_15_gram163 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_15_gram163_checked : box36653_15_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram162_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram163_run (by decide +kernel)

private def box36653_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram162_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_15_gram164_run0 : Option (Grid 11) := box36653_15_gram164_run0Rows.map Grid.ofRows
private theorem box36653_15_gram164_run0_eq : (box36653_15_gram162_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_15_gram164_run0 := by decide +kernel

private theorem box36653_15_gram164_run : box36653_15_gram162_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_15_gram164_run0 :=
  box36653_15_gram164_run0_eq

def box36653_15_gram164 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_15_gram164_checked : box36653_15_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram162_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram164_run (by decide +kernel)

def box36653_15_gram162 : Tree 11 := .split 3 0x531031808150 5 8 (-78309170554478) box36653_15_gram163 box36653_15_gram164
private theorem box36653_15_gram162_checked : box36653_15_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram161_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram162_run box36653_15_gram162_left_eq box36653_15_gram162_right_eq box36653_15_gram163_checked box36653_15_gram164_checked

private def box36653_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram161_right.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_15_gram165_run0 : Option (Grid 11) := box36653_15_gram165_run0Rows.map Grid.ofRows
private theorem box36653_15_gram165_run0_eq : (box36653_15_gram161_right.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_15_gram165_run0 := by decide +kernel

private theorem box36653_15_gram165_run : box36653_15_gram161_right.bind (run row36653Orientation.signs 2 0x53103180) = box36653_15_gram165_run0 :=
  box36653_15_gram165_run0_eq

private def box36653_15_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram165_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram165_left : Option (Grid 11) := box36653_15_gram165_leftRows.map Grid.ofRows
private theorem box36653_15_gram165_left_eq : splitChild? row36653Orientation.signs box36653_15_gram165_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram165_left := by decide +kernel

private def box36653_15_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram165_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram165_right : Option (Grid 11) := box36653_15_gram165_rightRows.map Grid.ofRows
private theorem box36653_15_gram165_right_eq : splitChild? row36653Orientation.signs box36653_15_gram165_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram165_right := by decide +kernel

private def box36653_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram165_left.bind (run row36653Orientation.signs 6 0x8350853053a8a38550835380))).map Grid.toRows)
private def box36653_15_gram166_run0 : Option (Grid 11) := box36653_15_gram166_run0Rows.map Grid.ofRows
private theorem box36653_15_gram166_run0_eq : (box36653_15_gram165_left.bind (run row36653Orientation.signs 6 0x8350853053a8a38550835380)) = box36653_15_gram166_run0 := by decide +kernel

private theorem box36653_15_gram166_run : box36653_15_gram165_left.bind (run row36653Orientation.signs 6 0x8350853053a8a38550835380) = box36653_15_gram166_run0 :=
  box36653_15_gram166_run0_eq

def box36653_15_gram166 : Tree 11 := .close 6 0x8350853053a8a38550835380
private theorem box36653_15_gram166_checked : box36653_15_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram165_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram166_run (by decide +kernel)

private def box36653_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram165_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_15_gram167_run0 : Option (Grid 11) := box36653_15_gram167_run0Rows.map Grid.ofRows
private theorem box36653_15_gram167_run0_eq : (box36653_15_gram165_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_15_gram167_run0 := by decide +kernel

private theorem box36653_15_gram167_run : box36653_15_gram165_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_15_gram167_run0 :=
  box36653_15_gram167_run0_eq

def box36653_15_gram167 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_15_gram167_checked : box36653_15_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram165_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram167_run (by decide +kernel)

def box36653_15_gram165 : Tree 11 := .split 2 0x53103180 5 8 (-78309170554478) box36653_15_gram166 box36653_15_gram167
private theorem box36653_15_gram165_checked : box36653_15_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram161_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram165_run box36653_15_gram165_left_eq box36653_15_gram165_right_eq box36653_15_gram166_checked box36653_15_gram167_checked

def box36653_15_gram161 : Tree 11 := .split 0 0x0 0 8 (127423732327198) box36653_15_gram162 box36653_15_gram165
private theorem box36653_15_gram161_checked : box36653_15_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram157_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram161_run box36653_15_gram161_left_eq box36653_15_gram161_right_eq box36653_15_gram162_checked box36653_15_gram165_checked

def box36653_15_gram157 : Tree 11 := .split 1 0x53a8 0 5 (78309170554478) box36653_15_gram158 box36653_15_gram161
private theorem box36653_15_gram157_checked : box36653_15_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram156_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram157_run box36653_15_gram157_left_eq box36653_15_gram157_right_eq box36653_15_gram158_checked box36653_15_gram161_checked

private def box36653_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram156_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_15_gram168_run0 : Option (Grid 11) := box36653_15_gram168_run0Rows.map Grid.ofRows
private theorem box36653_15_gram168_run0_eq : (box36653_15_gram156_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_15_gram168_run0 := by decide +kernel

private theorem box36653_15_gram168_run : box36653_15_gram156_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_15_gram168_run0 :=
  box36653_15_gram168_run0_eq

private def box36653_15_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram168_run0 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram168_left : Option (Grid 11) := box36653_15_gram168_leftRows.map Grid.ofRows
private theorem box36653_15_gram168_left_eq : splitChild? row36653Orientation.signs box36653_15_gram168_run0 0 0 0 5 (78309170554478) false = box36653_15_gram168_left := by decide +kernel

private def box36653_15_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram168_run0 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram168_right : Option (Grid 11) := box36653_15_gram168_rightRows.map Grid.ofRows
private theorem box36653_15_gram168_right_eq : splitChild? row36653Orientation.signs box36653_15_gram168_run0 0 0 0 5 (78309170554478) true = box36653_15_gram168_right := by decide +kernel

private def box36653_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram168_left.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a34040a5a054a08354a1a051405154a0a340a154405154a043804085405154a0a08340515480a385a052405154805380))).map Grid.toRows)
private def box36653_15_gram169_run0 : Option (Grid 11) := box36653_15_gram169_run0Rows.map Grid.ofRows
private theorem box36653_15_gram169_run0_eq : (box36653_15_gram168_left.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a34040a5a054a08354a1a051405154a0a340a154405154a043804085405154a0a08340515480a385a052405154805380)) = box36653_15_gram169_run0 := by decide +kernel

private def box36653_15_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram169_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a34040a5a054a08354a1a051405154a0a340a154405154a043804085405154a0))).map Grid.toRows)
private def box36653_15_gram169_run8 : Option (Grid 11) := box36653_15_gram169_run8Rows.map Grid.ofRows
private theorem box36653_15_gram169_run8_eq : (box36653_15_gram169_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a34040a5a054a08354a1a051405154a0a340a154405154a043804085405154a0)) = box36653_15_gram169_run8 := by decide +kernel

private def box36653_15_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram169_run8.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a34040a5a054a08354a1a051405154a0))).map Grid.toRows)
private def box36653_15_gram169_run16 : Option (Grid 11) := box36653_15_gram169_run16Rows.map Grid.ofRows
private theorem box36653_15_gram169_run16_eq : (box36653_15_gram169_run8.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a34040a5a054a08354a1a051405154a0)) = box36653_15_gram169_run16 := by decide +kernel

private def box36653_15_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram169_run16.bind (run row36653Orientation.signs 6 0xa054a08354a1a45154a0a450))).map Grid.toRows)
private def box36653_15_gram169_run24 : Option (Grid 11) := box36653_15_gram169_run24Rows.map Grid.ofRows
private theorem box36653_15_gram169_run24_eq : (box36653_15_gram169_run16.bind (run row36653Orientation.signs 6 0xa054a08354a1a45154a0a450)) = box36653_15_gram169_run24 := by decide +kernel

private theorem box36653_15_gram169_run : box36653_15_gram168_left.bind (run row36653Orientation.signs 30 0xa054a08354a1a45154a0a450a34040a5a054a08354a1a051405154a0a340a154405154a043804085405154a0a08340515480a385a052405154805380) = box36653_15_gram169_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0xa054a08354a1a45154a0a450a34040a5a054a08354a1a051405154a0a340a154405154a043804085405154a0a08340515480a385a052405154805380 box36653_15_gram169_run0_eq (run_from_eq row36653Orientation.signs 8 14 0xa054a08354a1a45154a0a450a34040a5a054a08354a1a051405154a0a340a154405154a043804085405154a0 box36653_15_gram169_run8_eq (run_from_eq row36653Orientation.signs 8 6 0xa054a08354a1a45154a0a450a34040a5a054a08354a1a051405154a0 box36653_15_gram169_run16_eq (box36653_15_gram169_run24_eq)))

def box36653_15_gram169 : Tree 11 := .close 30 0xa054a08354a1a45154a0a450a34040a5a054a08354a1a051405154a0a340a154405154a043804085405154a0a08340515480a385a052405154805380
private theorem box36653_15_gram169_checked : box36653_15_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram168_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram169_run (by decide +kernel)

private def box36653_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram168_right.bind (run row36653Orientation.signs 4 0x8152a05282502150))).map Grid.toRows)
private def box36653_15_gram170_run0 : Option (Grid 11) := box36653_15_gram170_run0Rows.map Grid.ofRows
private theorem box36653_15_gram170_run0_eq : (box36653_15_gram168_right.bind (run row36653Orientation.signs 4 0x8152a05282502150)) = box36653_15_gram170_run0 := by decide +kernel

private theorem box36653_15_gram170_run : box36653_15_gram168_right.bind (run row36653Orientation.signs 4 0x8152a05282502150) = box36653_15_gram170_run0 :=
  box36653_15_gram170_run0_eq

private def box36653_15_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram170_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram170_left : Option (Grid 11) := box36653_15_gram170_leftRows.map Grid.ofRows
private theorem box36653_15_gram170_left_eq : splitChild? row36653Orientation.signs box36653_15_gram170_run0 0 0 0 8 (127423732327198) false = box36653_15_gram170_left := by decide +kernel

private def box36653_15_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram170_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram170_right : Option (Grid 11) := box36653_15_gram170_rightRows.map Grid.ofRows
private theorem box36653_15_gram170_right_eq : splitChild? row36653Orientation.signs box36653_15_gram170_run0 0 0 0 8 (127423732327198) true = box36653_15_gram170_right := by decide +kernel

private def box36653_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram170_left.bind (run row36653Orientation.signs 8 0xa051a15050a4a05454a1a45154a0a450a150a054a083405154a0a340a054a08354a1405154804380a385a1854051548053808150))).map Grid.toRows)
private def box36653_15_gram171_run0 : Option (Grid 11) := box36653_15_gram171_run0Rows.map Grid.ofRows
private theorem box36653_15_gram171_run0_eq : (box36653_15_gram170_left.bind (run row36653Orientation.signs 8 0xa051a15050a4a05454a1a45154a0a450a150a054a083405154a0a340a054a08354a1405154804380a385a1854051548053808150)) = box36653_15_gram171_run0 := by decide +kernel

private def box36653_15_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram171_run0.bind (run row36653Orientation.signs 8 0xa051a15050a4a05454a1a45154a0a450a150a054a083405154a0a340a054a08354a14051))).map Grid.toRows)
private def box36653_15_gram171_run8 : Option (Grid 11) := box36653_15_gram171_run8Rows.map Grid.ofRows
private theorem box36653_15_gram171_run8_eq : (box36653_15_gram171_run0.bind (run row36653Orientation.signs 8 0xa051a15050a4a05454a1a45154a0a450a150a054a083405154a0a340a054a08354a14051)) = box36653_15_gram171_run8 := by decide +kernel

private def box36653_15_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram171_run8.bind (run row36653Orientation.signs 8 0xa051a15050a4a05454a1a45154a0a450a150a054))).map Grid.toRows)
private def box36653_15_gram171_run16 : Option (Grid 11) := box36653_15_gram171_run16Rows.map Grid.ofRows
private theorem box36653_15_gram171_run16_eq : (box36653_15_gram171_run8.bind (run row36653Orientation.signs 8 0xa051a15050a4a05454a1a45154a0a450a150a054)) = box36653_15_gram171_run16 := by decide +kernel

private def box36653_15_gram171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram171_run16.bind (run row36653Orientation.signs 2 0xa051a150))).map Grid.toRows)
private def box36653_15_gram171_run24 : Option (Grid 11) := box36653_15_gram171_run24Rows.map Grid.ofRows
private theorem box36653_15_gram171_run24_eq : (box36653_15_gram171_run16.bind (run row36653Orientation.signs 2 0xa051a150)) = box36653_15_gram171_run24 := by decide +kernel

private theorem box36653_15_gram171_run : box36653_15_gram170_left.bind (run row36653Orientation.signs 26 0xa051a15050a4a05454a1a45154a0a450a150a054a083405154a0a340a054a08354a1405154804380a385a1854051548053808150) = box36653_15_gram171_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0xa051a15050a4a05454a1a45154a0a450a150a054a083405154a0a340a054a08354a1405154804380a385a1854051548053808150 box36653_15_gram171_run0_eq (run_from_eq row36653Orientation.signs 8 10 0xa051a15050a4a05454a1a45154a0a450a150a054a083405154a0a340a054a08354a14051 box36653_15_gram171_run8_eq (run_from_eq row36653Orientation.signs 8 2 0xa051a15050a4a05454a1a45154a0a450a150a054 box36653_15_gram171_run16_eq (box36653_15_gram171_run24_eq)))

def box36653_15_gram171 : Tree 11 := .close 26 0xa051a15050a4a05454a1a45154a0a450a150a054a083405154a0a340a054a08354a1405154804380a385a1854051548053808150
private theorem box36653_15_gram171_checked : box36653_15_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram170_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram171_run (by decide +kernel)

private def box36653_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram170_right.bind (run row36653Orientation.signs 8 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250a1503240a210a154a054a0834251405154a0a340a054405154a04380a08354a140515480a385a1854083408153808150))).map Grid.toRows)
private def box36653_15_gram172_run0 : Option (Grid 11) := box36653_15_gram172_run0Rows.map Grid.ofRows
private theorem box36653_15_gram172_run0_eq : (box36653_15_gram170_right.bind (run row36653Orientation.signs 8 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250a1503240a210a154a054a0834251405154a0a340a054405154a04380a08354a140515480a385a1854083408153808150)) = box36653_15_gram172_run0 := by decide +kernel

private def box36653_15_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram172_run0.bind (run row36653Orientation.signs 8 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250a1503240a210a154a054a0834251405154a0a340a054405154a04380a08354a1))).map Grid.toRows)
private def box36653_15_gram172_run8 : Option (Grid 11) := box36653_15_gram172_run8Rows.map Grid.ofRows
private theorem box36653_15_gram172_run8_eq : (box36653_15_gram172_run0.bind (run row36653Orientation.signs 8 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250a1503240a210a154a054a0834251405154a0a340a054405154a04380a08354a1)) = box36653_15_gram172_run8 := by decide +kernel

private def box36653_15_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram172_run8.bind (run row36653Orientation.signs 8 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250a1503240a210a154a054a08342514051))).map Grid.toRows)
private def box36653_15_gram172_run16 : Option (Grid 11) := box36653_15_gram172_run16Rows.map Grid.ofRows
private theorem box36653_15_gram172_run16_eq : (box36653_15_gram172_run8.bind (run row36653Orientation.signs 8 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250a1503240a210a154a054a08342514051)) = box36653_15_gram172_run16 := by decide +kernel

private def box36653_15_gram172_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram172_run16.bind (run row36653Orientation.signs 8 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250))).map Grid.toRows)
private def box36653_15_gram172_run24 : Option (Grid 11) := box36653_15_gram172_run24Rows.map Grid.ofRows
private theorem box36653_15_gram172_run24_eq : (box36653_15_gram172_run16.bind (run row36653Orientation.signs 8 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250)) = box36653_15_gram172_run24 := by decide +kernel

private def box36653_15_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram172_run24.bind (run row36653Orientation.signs 6 0x4362425154a0324021a54263))).map Grid.toRows)
private def box36653_15_gram172_run32 : Option (Grid 11) := box36653_15_gram172_run32Rows.map Grid.ofRows
private theorem box36653_15_gram172_run32_eq : (box36653_15_gram172_run24.bind (run row36653Orientation.signs 6 0x4362425154a0324021a54263)) = box36653_15_gram172_run32 := by decide +kernel

private theorem box36653_15_gram172_run : box36653_15_gram170_right.bind (run row36653Orientation.signs 38 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250a1503240a210a154a054a0834251405154a0a340a054405154a04380a08354a140515480a385a1854083408153808150) = box36653_15_gram172_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250a1503240a210a154a054a0834251405154a0a340a054405154a04380a08354a140515480a385a1854083408153808150 box36653_15_gram172_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250a1503240a210a154a054a0834251405154a0a340a054405154a04380a08354a1 box36653_15_gram172_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250a1503240a210a154a054a08342514051 box36653_15_gram172_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250 box36653_15_gram172_run24_eq (box36653_15_gram172_run32_eq))))

def box36653_15_gram172 : Tree 11 := .close 38 0x4362425154a0324021a5426354a1a051405164a054a04380a450a250a1503240a210a154a054a0834251405154a0a340a054405154a04380a08354a140515480a385a1854083408153808150
private theorem box36653_15_gram172_checked : box36653_15_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram170_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram172_run (by decide +kernel)

def box36653_15_gram170 : Tree 11 := .split 4 0x8152a05282502150 0 8 (127423732327198) box36653_15_gram171 box36653_15_gram172
private theorem box36653_15_gram170_checked : box36653_15_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram168_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram170_run box36653_15_gram170_left_eq box36653_15_gram170_right_eq box36653_15_gram171_checked box36653_15_gram172_checked

def box36653_15_gram168 : Tree 11 := .split 1 0xa285 0 5 (78309170554478) box36653_15_gram169 box36653_15_gram170
private theorem box36653_15_gram168_checked : box36653_15_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram156_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram168_run box36653_15_gram168_left_eq box36653_15_gram168_right_eq box36653_15_gram169_checked box36653_15_gram170_checked

def box36653_15_gram156 : Tree 11 := .split 0 0x0 5 8 (-53751889668118) box36653_15_gram157 box36653_15_gram168
private theorem box36653_15_gram156_checked : box36653_15_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram155_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram156_run box36653_15_gram156_left_eq box36653_15_gram156_right_eq box36653_15_gram157_checked box36653_15_gram168_checked

private def box36653_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram155_right.bind (run row36653Orientation.signs 2 0x60834083))).map Grid.toRows)
private def box36653_15_gram173_run0 : Option (Grid 11) := box36653_15_gram173_run0Rows.map Grid.ofRows
private theorem box36653_15_gram173_run0_eq : (box36653_15_gram155_right.bind (run row36653Orientation.signs 2 0x60834083)) = box36653_15_gram173_run0 := by decide +kernel

private theorem box36653_15_gram173_run : box36653_15_gram155_right.bind (run row36653Orientation.signs 2 0x60834083) = box36653_15_gram173_run0 :=
  box36653_15_gram173_run0_eq

private def box36653_15_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram173_run0 0 0 5 8 (-53751889668118) false).map Grid.toRows)
private def box36653_15_gram173_left : Option (Grid 11) := box36653_15_gram173_leftRows.map Grid.ofRows
private theorem box36653_15_gram173_left_eq : splitChild? row36653Orientation.signs box36653_15_gram173_run0 0 0 5 8 (-53751889668118) false = box36653_15_gram173_left := by decide +kernel

private def box36653_15_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram173_run0 0 0 5 8 (-53751889668118) true).map Grid.toRows)
private def box36653_15_gram173_right : Option (Grid 11) := box36653_15_gram173_rightRows.map Grid.ofRows
private theorem box36653_15_gram173_right_eq : splitChild? row36653Orientation.signs box36653_15_gram173_run0 0 0 5 8 (-53751889668118) true = box36653_15_gram173_right := by decide +kernel

private def box36653_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram173_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram174_run0 : Option (Grid 11) := box36653_15_gram174_run0Rows.map Grid.ofRows
private theorem box36653_15_gram174_run0_eq : (box36653_15_gram173_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram174_run0 := by decide +kernel

private theorem box36653_15_gram174_run : box36653_15_gram173_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_15_gram174_run0 :=
  box36653_15_gram174_run0_eq

private def box36653_15_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram174_run0 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram174_left : Option (Grid 11) := box36653_15_gram174_leftRows.map Grid.ofRows
private theorem box36653_15_gram174_left_eq : splitChild? row36653Orientation.signs box36653_15_gram174_run0 0 0 0 5 (78309170554478) false = box36653_15_gram174_left := by decide +kernel

private def box36653_15_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram174_run0 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram174_right : Option (Grid 11) := box36653_15_gram174_rightRows.map Grid.ofRows
private theorem box36653_15_gram174_right_eq : splitChild? row36653Orientation.signs box36653_15_gram174_run0 0 0 0 5 (78309170554478) true = box36653_15_gram174_right := by decide +kernel

private def box36653_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram174_left.bind (run row36653Orientation.signs 2 0x21505320))).map Grid.toRows)
private def box36653_15_gram175_run0 : Option (Grid 11) := box36653_15_gram175_run0Rows.map Grid.ofRows
private theorem box36653_15_gram175_run0_eq : (box36653_15_gram174_left.bind (run row36653Orientation.signs 2 0x21505320)) = box36653_15_gram175_run0 := by decide +kernel

private theorem box36653_15_gram175_run : box36653_15_gram174_left.bind (run row36653Orientation.signs 2 0x21505320) = box36653_15_gram175_run0 :=
  box36653_15_gram175_run0_eq

private def box36653_15_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram175_run0 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram175_left : Option (Grid 11) := box36653_15_gram175_leftRows.map Grid.ofRows
private theorem box36653_15_gram175_left_eq : splitChild? row36653Orientation.signs box36653_15_gram175_run0 0 0 0 8 (176538294099918) false = box36653_15_gram175_left := by decide +kernel

private def box36653_15_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram175_run0 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram175_right : Option (Grid 11) := box36653_15_gram175_rightRows.map Grid.ofRows
private theorem box36653_15_gram175_right_eq : splitChild? row36653Orientation.signs box36653_15_gram175_run0 0 0 0 8 (176538294099918) true = box36653_15_gram175_right := by decide +kernel

private def box36653_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram175_left.bind (run row36653Orientation.signs 5 0x8350853053a8a3855380))).map Grid.toRows)
private def box36653_15_gram176_run0 : Option (Grid 11) := box36653_15_gram176_run0Rows.map Grid.ofRows
private theorem box36653_15_gram176_run0_eq : (box36653_15_gram175_left.bind (run row36653Orientation.signs 5 0x8350853053a8a3855380)) = box36653_15_gram176_run0 := by decide +kernel

private theorem box36653_15_gram176_run : box36653_15_gram175_left.bind (run row36653Orientation.signs 5 0x8350853053a8a3855380) = box36653_15_gram176_run0 :=
  box36653_15_gram176_run0_eq

def box36653_15_gram176 : Tree 11 := .close 5 0x8350853053a8a3855380
private theorem box36653_15_gram176_checked : box36653_15_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram175_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram176_run (by decide +kernel)

private def box36653_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram175_right.bind (run row36653Orientation.signs 8 0x8350853053a8a34243805360326065204210a2856083408343808250))).map Grid.toRows)
private def box36653_15_gram177_run0 : Option (Grid 11) := box36653_15_gram177_run0Rows.map Grid.ofRows
private theorem box36653_15_gram177_run0_eq : (box36653_15_gram175_right.bind (run row36653Orientation.signs 8 0x8350853053a8a34243805360326065204210a2856083408343808250)) = box36653_15_gram177_run0 := by decide +kernel

private def box36653_15_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram177_run0.bind (run row36653Orientation.signs 6 0x8350853053a8a34243805360))).map Grid.toRows)
private def box36653_15_gram177_run8 : Option (Grid 11) := box36653_15_gram177_run8Rows.map Grid.ofRows
private theorem box36653_15_gram177_run8_eq : (box36653_15_gram177_run0.bind (run row36653Orientation.signs 6 0x8350853053a8a34243805360)) = box36653_15_gram177_run8 := by decide +kernel

private theorem box36653_15_gram177_run : box36653_15_gram175_right.bind (run row36653Orientation.signs 14 0x8350853053a8a34243805360326065204210a2856083408343808250) = box36653_15_gram177_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x8350853053a8a34243805360326065204210a2856083408343808250 box36653_15_gram177_run0_eq (box36653_15_gram177_run8_eq)

def box36653_15_gram177 : Tree 11 := .close 14 0x8350853053a8a34243805360326065204210a2856083408343808250
private theorem box36653_15_gram177_checked : box36653_15_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram175_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram177_run (by decide +kernel)

def box36653_15_gram175 : Tree 11 := .split 2 0x21505320 0 8 (176538294099918) box36653_15_gram176 box36653_15_gram177
private theorem box36653_15_gram175_checked : box36653_15_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram174_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram175_run box36653_15_gram175_left_eq box36653_15_gram175_right_eq box36653_15_gram176_checked box36653_15_gram177_checked

private def box36653_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram174_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram178_run0 : Option (Grid 11) := box36653_15_gram178_run0Rows.map Grid.ofRows
private theorem box36653_15_gram178_run0_eq : (box36653_15_gram174_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram178_run0 := by decide +kernel

private theorem box36653_15_gram178_run : box36653_15_gram174_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram178_run0 :=
  box36653_15_gram178_run0_eq

private def box36653_15_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram178_run0 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram178_left : Option (Grid 11) := box36653_15_gram178_leftRows.map Grid.ofRows
private theorem box36653_15_gram178_left_eq : splitChild? row36653Orientation.signs box36653_15_gram178_run0 0 0 0 8 (176538294099918) false = box36653_15_gram178_left := by decide +kernel

private def box36653_15_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram178_run0 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram178_right : Option (Grid 11) := box36653_15_gram178_rightRows.map Grid.ofRows
private theorem box36653_15_gram178_right_eq : splitChild? row36653Orientation.signs box36653_15_gram178_run0 0 0 0 8 (176538294099918) true = box36653_15_gram178_right := by decide +kernel

private def box36653_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram178_left.bind (run row36653Orientation.signs 5 0x53108152318081508210))).map Grid.toRows)
private def box36653_15_gram179_run0 : Option (Grid 11) := box36653_15_gram179_run0Rows.map Grid.ofRows
private theorem box36653_15_gram179_run0_eq : (box36653_15_gram178_left.bind (run row36653Orientation.signs 5 0x53108152318081508210)) = box36653_15_gram179_run0 := by decide +kernel

private theorem box36653_15_gram179_run : box36653_15_gram178_left.bind (run row36653Orientation.signs 5 0x53108152318081508210) = box36653_15_gram179_run0 :=
  box36653_15_gram179_run0_eq

private def box36653_15_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram179_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram179_left : Option (Grid 11) := box36653_15_gram179_leftRows.map Grid.ofRows
private theorem box36653_15_gram179_left_eq : splitChild? row36653Orientation.signs box36653_15_gram179_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram179_left := by decide +kernel

private def box36653_15_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram179_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram179_right : Option (Grid 11) := box36653_15_gram179_rightRows.map Grid.ofRows
private theorem box36653_15_gram179_right_eq : splitChild? row36653Orientation.signs box36653_15_gram179_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram179_right := by decide +kernel

private def box36653_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram179_left.bind (run row36653Orientation.signs 4 0x3260421053a8a285))).map Grid.toRows)
private def box36653_15_gram180_run0 : Option (Grid 11) := box36653_15_gram180_run0Rows.map Grid.ofRows
private theorem box36653_15_gram180_run0_eq : (box36653_15_gram179_left.bind (run row36653Orientation.signs 4 0x3260421053a8a285)) = box36653_15_gram180_run0 := by decide +kernel

private theorem box36653_15_gram180_run : box36653_15_gram179_left.bind (run row36653Orientation.signs 4 0x3260421053a8a285) = box36653_15_gram180_run0 :=
  box36653_15_gram180_run0_eq

private def box36653_15_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram180_run0 0 0 0 8 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram180_left : Option (Grid 11) := box36653_15_gram180_leftRows.map Grid.ofRows
private theorem box36653_15_gram180_left_eq : splitChild? row36653Orientation.signs box36653_15_gram180_run0 0 0 0 8 (164259653656738) false = box36653_15_gram180_left := by decide +kernel

private def box36653_15_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram180_run0 0 0 0 8 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram180_right : Option (Grid 11) := box36653_15_gram180_rightRows.map Grid.ofRows
private theorem box36653_15_gram180_right_eq : splitChild? row36653Orientation.signs box36653_15_gram180_run0 0 0 0 8 (164259653656738) true = box36653_15_gram180_right := by decide +kernel

private def box36653_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram180_left.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_15_gram181_run0 : Option (Grid 11) := box36653_15_gram181_run0Rows.map Grid.ofRows
private theorem box36653_15_gram181_run0_eq : (box36653_15_gram180_left.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_15_gram181_run0 := by decide +kernel

private theorem box36653_15_gram181_run : box36653_15_gram180_left.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_15_gram181_run0 :=
  box36653_15_gram181_run0_eq

def box36653_15_gram181 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_15_gram181_checked : box36653_15_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram180_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram181_run (by decide +kernel)

private def box36653_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram180_right.bind (run row36653Orientation.signs 8 0x853053a8a34242315380438031808150))).map Grid.toRows)
private def box36653_15_gram182_run0 : Option (Grid 11) := box36653_15_gram182_run0Rows.map Grid.ofRows
private theorem box36653_15_gram182_run0_eq : (box36653_15_gram180_right.bind (run row36653Orientation.signs 8 0x853053a8a34242315380438031808150)) = box36653_15_gram182_run0 := by decide +kernel

private theorem box36653_15_gram182_run : box36653_15_gram180_right.bind (run row36653Orientation.signs 8 0x853053a8a34242315380438031808150) = box36653_15_gram182_run0 :=
  box36653_15_gram182_run0_eq

def box36653_15_gram182 : Tree 11 := .close 8 0x853053a8a34242315380438031808150
private theorem box36653_15_gram182_checked : box36653_15_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram180_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram182_run (by decide +kernel)

def box36653_15_gram180 : Tree 11 := .split 4 0x3260421053a8a285 0 8 (164259653656738) box36653_15_gram181 box36653_15_gram182
private theorem box36653_15_gram180_checked : box36653_15_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram179_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram180_run box36653_15_gram180_left_eq box36653_15_gram180_right_eq box36653_15_gram181_checked box36653_15_gram182_checked

private def box36653_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram179_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_15_gram183_run0 : Option (Grid 11) := box36653_15_gram183_run0Rows.map Grid.ofRows
private theorem box36653_15_gram183_run0_eq : (box36653_15_gram179_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_15_gram183_run0 := by decide +kernel

private theorem box36653_15_gram183_run : box36653_15_gram179_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_15_gram183_run0 :=
  box36653_15_gram183_run0_eq

def box36653_15_gram183 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_15_gram183_checked : box36653_15_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram179_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram183_run (by decide +kernel)

def box36653_15_gram179 : Tree 11 := .split 5 0x53108152318081508210 5 8 (-78309170554478) box36653_15_gram180 box36653_15_gram183
private theorem box36653_15_gram179_checked : box36653_15_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram178_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram179_run box36653_15_gram179_left_eq box36653_15_gram179_right_eq box36653_15_gram180_checked box36653_15_gram183_checked

private def box36653_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram178_right.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a342438065308210421053a84286a28540838152a3424380536082104286a28540836582815243803260821042106083408343808130))).map Grid.toRows)
private def box36653_15_gram184_run0 : Option (Grid 11) := box36653_15_gram184_run0Rows.map Grid.ofRows
private theorem box36653_15_gram184_run0_eq : (box36653_15_gram178_right.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a342438065308210421053a84286a28540838152a3424380536082104286a28540836582815243803260821042106083408343808130)) = box36653_15_gram184_run0 := by decide +kernel

private def box36653_15_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram184_run0.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a342438065308210421053a84286a28540838152a3424380536082104286a285408365828152))).map Grid.toRows)
private def box36653_15_gram184_run8 : Option (Grid 11) := box36653_15_gram184_run8Rows.map Grid.ofRows
private theorem box36653_15_gram184_run8_eq : (box36653_15_gram184_run0.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a342438065308210421053a84286a28540838152a3424380536082104286a285408365828152)) = box36653_15_gram184_run8 := by decide +kernel

private def box36653_15_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram184_run8.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a342438065308210421053a84286a28540838152a342))).map Grid.toRows)
private def box36653_15_gram184_run16 : Option (Grid 11) := box36653_15_gram184_run16Rows.map Grid.ofRows
private theorem box36653_15_gram184_run16_eq : (box36653_15_gram184_run8.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a342438065308210421053a84286a28540838152a342)) = box36653_15_gram184_run16 := by decide +kernel

private def box36653_15_gram184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram184_run16.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a34243806530))).map Grid.toRows)
private def box36653_15_gram184_run24 : Option (Grid 11) := box36653_15_gram184_run24Rows.map Grid.ofRows
private theorem box36653_15_gram184_run24_eq : (box36653_15_gram184_run16.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a34243806530)) = box36653_15_gram184_run24 := by decide +kernel

private def box36653_15_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram184_run24.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a8))).map Grid.toRows)
private def box36653_15_gram184_run32 : Option (Grid 11) := box36653_15_gram184_run32Rows.map Grid.ofRows
private theorem box36653_15_gram184_run32_eq : (box36653_15_gram184_run24.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a8)) = box36653_15_gram184_run32 := by decide +kernel

private def box36653_15_gram184_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram184_run32.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380))).map Grid.toRows)
private def box36653_15_gram184_run40 : Option (Grid 11) := box36653_15_gram184_run40Rows.map Grid.ofRows
private theorem box36653_15_gram184_run40_eq : (box36653_15_gram184_run32.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380)) = box36653_15_gram184_run40 := by decide +kernel

private def box36653_15_gram184_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram184_run40.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431))).map Grid.toRows)
private def box36653_15_gram184_run48 : Option (Grid 11) := box36653_15_gram184_run48Rows.map Grid.ofRows
private theorem box36653_15_gram184_run48_eq : (box36653_15_gram184_run40.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554315360315053a843856052a3425431)) = box36653_15_gram184_run48 := by decide +kernel

private def box36653_15_gram184_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram184_run48.bind (run row36653Orientation.signs 5 0x635053a8a354a3424385))).map Grid.toRows)
private def box36653_15_gram184_run56 : Option (Grid 11) := box36653_15_gram184_run56Rows.map Grid.ofRows
private theorem box36653_15_gram184_run56_eq : (box36653_15_gram184_run48.bind (run row36653Orientation.signs 5 0x635053a8a354a3424385)) = box36653_15_gram184_run56 := by decide +kernel

private theorem box36653_15_gram184_run : box36653_15_gram178_right.bind (run row36653Orientation.signs 61 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a342438065308210421053a84286a28540838152a3424380536082104286a28540836582815243803260821042106083408343808130) = box36653_15_gram184_run56 :=
  run_from_eq row36653Orientation.signs 8 53 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a342438065308210421053a84286a28540838152a3424380536082104286a28540836582815243803260821042106083408343808130 box36653_15_gram184_run0_eq (run_from_eq row36653Orientation.signs 8 45 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a342438065308210421053a84286a28540838152a3424380536082104286a285408365828152 box36653_15_gram184_run8_eq (run_from_eq row36653Orientation.signs 8 37 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a342438065308210421053a84286a28540838152a342 box36653_15_gram184_run16_eq (run_from_eq row36653Orientation.signs 8 29 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a34243806530 box36653_15_gram184_run24_eq (run_from_eq row36653Orientation.signs 8 21 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a8 box36653_15_gram184_run32_eq (run_from_eq row36653Orientation.signs 8 13 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380 box36653_15_gram184_run40_eq (run_from_eq row36653Orientation.signs 8 5 0x635053a8a354a342438554315360315053a843856052a3425431 box36653_15_gram184_run48_eq (box36653_15_gram184_run56_eq)))))))

def box36653_15_gram184 : Tree 11 := .close 61 0x635053a8a354a342438554315360315053a843856052a3425431536032603150653053a86052a3424380536032606530605253606530312053a84286a285328540836052a342438065308210421053a84286a28540838152a3424380536082104286a28540836582815243803260821042106083408343808130
private theorem box36653_15_gram184_checked : box36653_15_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram178_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram184_run (by decide +kernel)

def box36653_15_gram178 : Tree 11 := .split 1 0x2150 0 8 (176538294099918) box36653_15_gram179 box36653_15_gram184
private theorem box36653_15_gram178_checked : box36653_15_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram174_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram178_run box36653_15_gram178_left_eq box36653_15_gram178_right_eq box36653_15_gram179_checked box36653_15_gram184_checked

def box36653_15_gram174 : Tree 11 := .split 1 0x53a8 0 5 (78309170554478) box36653_15_gram175 box36653_15_gram178
private theorem box36653_15_gram174_checked : box36653_15_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram173_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram174_run box36653_15_gram174_left_eq box36653_15_gram174_right_eq box36653_15_gram175_checked box36653_15_gram178_checked

private def box36653_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram173_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram185_run0 : Option (Grid 11) := box36653_15_gram185_run0Rows.map Grid.ofRows
private theorem box36653_15_gram185_run0_eq : (box36653_15_gram173_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram185_run0 := by decide +kernel

private theorem box36653_15_gram185_run : box36653_15_gram173_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_15_gram185_run0 :=
  box36653_15_gram185_run0_eq

private def box36653_15_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram185_run0 0 0 0 5 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram185_left : Option (Grid 11) := box36653_15_gram185_leftRows.map Grid.ofRows
private theorem box36653_15_gram185_left_eq : splitChild? row36653Orientation.signs box36653_15_gram185_run0 0 0 0 5 (78309170554478) false = box36653_15_gram185_left := by decide +kernel

private def box36653_15_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram185_run0 0 0 0 5 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram185_right : Option (Grid 11) := box36653_15_gram185_rightRows.map Grid.ofRows
private theorem box36653_15_gram185_right_eq : splitChild? row36653Orientation.signs box36653_15_gram185_run0 0 0 0 5 (78309170554478) true = box36653_15_gram185_right := by decide +kernel

private def box36653_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram185_left.bind (run row36653Orientation.signs 5 0x53606582825065205320))).map Grid.toRows)
private def box36653_15_gram186_run0 : Option (Grid 11) := box36653_15_gram186_run0Rows.map Grid.ofRows
private theorem box36653_15_gram186_run0_eq : (box36653_15_gram185_left.bind (run row36653Orientation.signs 5 0x53606582825065205320)) = box36653_15_gram186_run0 := by decide +kernel

private theorem box36653_15_gram186_run : box36653_15_gram185_left.bind (run row36653Orientation.signs 5 0x53606582825065205320) = box36653_15_gram186_run0 :=
  box36653_15_gram186_run0_eq

private def box36653_15_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram186_run0 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram186_left : Option (Grid 11) := box36653_15_gram186_leftRows.map Grid.ofRows
private theorem box36653_15_gram186_left_eq : splitChild? row36653Orientation.signs box36653_15_gram186_run0 0 0 0 8 (176538294099918) false = box36653_15_gram186_left := by decide +kernel

private def box36653_15_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram186_run0 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram186_right : Option (Grid 11) := box36653_15_gram186_rightRows.map Grid.ofRows
private theorem box36653_15_gram186_right_eq : splitChild? row36653Orientation.signs box36653_15_gram186_run0 0 0 0 8 (176538294099918) true = box36653_15_gram186_right := by decide +kernel

private def box36653_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram186_left.bind (run row36653Orientation.signs 3 0x853053a88530))).map Grid.toRows)
private def box36653_15_gram187_run0 : Option (Grid 11) := box36653_15_gram187_run0Rows.map Grid.ofRows
private theorem box36653_15_gram187_run0_eq : (box36653_15_gram186_left.bind (run row36653Orientation.signs 3 0x853053a88530)) = box36653_15_gram187_run0 := by decide +kernel

private theorem box36653_15_gram187_run : box36653_15_gram186_left.bind (run row36653Orientation.signs 3 0x853053a88530) = box36653_15_gram187_run0 :=
  box36653_15_gram187_run0_eq

def box36653_15_gram187 : Tree 11 := .close 3 0x853053a88530
private theorem box36653_15_gram187_checked : box36653_15_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram186_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram187_run (by decide +kernel)

private def box36653_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram186_right.bind (run row36653Orientation.signs 4 0x53a8a38553808530))).map Grid.toRows)
private def box36653_15_gram188_run0 : Option (Grid 11) := box36653_15_gram188_run0Rows.map Grid.ofRows
private theorem box36653_15_gram188_run0_eq : (box36653_15_gram186_right.bind (run row36653Orientation.signs 4 0x53a8a38553808530)) = box36653_15_gram188_run0 := by decide +kernel

private theorem box36653_15_gram188_run : box36653_15_gram186_right.bind (run row36653Orientation.signs 4 0x53a8a38553808530) = box36653_15_gram188_run0 :=
  box36653_15_gram188_run0_eq

def box36653_15_gram188 : Tree 11 := .close 4 0x53a8a38553808530
private theorem box36653_15_gram188_checked : box36653_15_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram186_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram188_run (by decide +kernel)

def box36653_15_gram186 : Tree 11 := .split 5 0x53606582825065205320 0 8 (176538294099918) box36653_15_gram187 box36653_15_gram188
private theorem box36653_15_gram186_checked : box36653_15_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram185_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram186_run box36653_15_gram186_left_eq box36653_15_gram186_right_eq box36653_15_gram187_checked box36653_15_gram188_checked

private def box36653_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram185_right.bind (run row36653Orientation.signs 4 0x8150815282502150))).map Grid.toRows)
private def box36653_15_gram189_run0 : Option (Grid 11) := box36653_15_gram189_run0Rows.map Grid.ofRows
private theorem box36653_15_gram189_run0_eq : (box36653_15_gram185_right.bind (run row36653Orientation.signs 4 0x8150815282502150)) = box36653_15_gram189_run0 := by decide +kernel

private theorem box36653_15_gram189_run : box36653_15_gram185_right.bind (run row36653Orientation.signs 4 0x8150815282502150) = box36653_15_gram189_run0 :=
  box36653_15_gram189_run0_eq

private def box36653_15_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram189_run0 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram189_left : Option (Grid 11) := box36653_15_gram189_leftRows.map Grid.ofRows
private theorem box36653_15_gram189_left_eq : splitChild? row36653Orientation.signs box36653_15_gram189_run0 0 0 0 8 (176538294099918) false = box36653_15_gram189_left := by decide +kernel

private def box36653_15_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram189_run0 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram189_right : Option (Grid 11) := box36653_15_gram189_rightRows.map Grid.ofRows
private theorem box36653_15_gram189_right_eq : splitChild? row36653Orientation.signs box36653_15_gram189_run0 0 0 0 8 (176538294099918) true = box36653_15_gram189_right := by decide +kernel

private def box36653_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram189_left.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a043805410a054a0834083405154a04380a3405410a083405154a0a340405154a04380a083a05240515480a385a285408340815380438081508210))).map Grid.toRows)
private def box36653_15_gram190_run0 : Option (Grid 11) := box36653_15_gram190_run0Rows.map Grid.ofRows
private theorem box36653_15_gram190_run0_eq : (box36653_15_gram189_left.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a043805410a054a0834083405154a04380a3405410a083405154a0a340405154a04380a083a05240515480a385a285408340815380438081508210)) = box36653_15_gram190_run0 := by decide +kernel

private def box36653_15_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram190_run0.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a043805410a054a0834083405154a04380a3405410a083405154a0a340405154a04380a083a05240515480))).map Grid.toRows)
private def box36653_15_gram190_run8 : Option (Grid 11) := box36653_15_gram190_run8Rows.map Grid.ofRows
private theorem box36653_15_gram190_run8_eq : (box36653_15_gram190_run0.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a043805410a054a0834083405154a04380a3405410a083405154a0a340405154a04380a083a05240515480)) = box36653_15_gram190_run8 := by decide +kernel

private def box36653_15_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram190_run8.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a043805410a054a0834083405154a04380a3405410a083405154a0))).map Grid.toRows)
private def box36653_15_gram190_run16 : Option (Grid 11) := box36653_15_gram190_run16Rows.map Grid.ofRows
private theorem box36653_15_gram190_run16_eq : (box36653_15_gram190_run8.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a043805410a054a0834083405154a04380a3405410a083405154a0)) = box36653_15_gram190_run16 := by decide +kernel

private def box36653_15_gram190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram190_run16.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a043805410a054a0834083))).map Grid.toRows)
private def box36653_15_gram190_run24 : Option (Grid 11) := box36653_15_gram190_run24Rows.map Grid.ofRows
private theorem box36653_15_gram190_run24_eq : (box36653_15_gram190_run16.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a043805410a054a0834083)) = box36653_15_gram190_run24 := by decide +kernel

private def box36653_15_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram190_run24.bind (run row36653Orientation.signs 3 0x40a54083a043))).map Grid.toRows)
private def box36653_15_gram190_run32 : Option (Grid 11) := box36653_15_gram190_run32Rows.map Grid.ofRows
private theorem box36653_15_gram190_run32_eq : (box36653_15_gram190_run24.bind (run row36653Orientation.signs 3 0x40a54083a043)) = box36653_15_gram190_run32 := by decide +kernel

private theorem box36653_15_gram190_run : box36653_15_gram189_left.bind (run row36653Orientation.signs 35 0x40a54083a0434051504154a043805410a054a0834083405154a04380a3405410a083405154a0a340405154a04380a083a05240515480a385a285408340815380438081508210) = box36653_15_gram190_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x40a54083a0434051504154a043805410a054a0834083405154a04380a3405410a083405154a0a340405154a04380a083a05240515480a385a285408340815380438081508210 box36653_15_gram190_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x40a54083a0434051504154a043805410a054a0834083405154a04380a3405410a083405154a0a340405154a04380a083a05240515480 box36653_15_gram190_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x40a54083a0434051504154a043805410a054a0834083405154a04380a3405410a083405154a0 box36653_15_gram190_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x40a54083a0434051504154a043805410a054a0834083 box36653_15_gram190_run24_eq (box36653_15_gram190_run32_eq))))

def box36653_15_gram190 : Tree 11 := .close 35 0x40a54083a0434051504154a043805410a054a0834083405154a04380a3405410a083405154a0a340405154a04380a083a05240515480a385a285408340815380438081508210
private theorem box36653_15_gram190_checked : box36653_15_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram189_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram190_run (by decide +kernel)

private def box36653_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram189_right.bind (run row36653Orientation.signs 8 0x42863286408354a1438032608210a184608340838152438031808210))).map Grid.toRows)
private def box36653_15_gram191_run0 : Option (Grid 11) := box36653_15_gram191_run0Rows.map Grid.ofRows
private theorem box36653_15_gram191_run0_eq : (box36653_15_gram189_right.bind (run row36653Orientation.signs 8 0x42863286408354a1438032608210a184608340838152438031808210)) = box36653_15_gram191_run0 := by decide +kernel

private def box36653_15_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram191_run0.bind (run row36653Orientation.signs 6 0x42863286408354a143803260))).map Grid.toRows)
private def box36653_15_gram191_run8 : Option (Grid 11) := box36653_15_gram191_run8Rows.map Grid.ofRows
private theorem box36653_15_gram191_run8_eq : (box36653_15_gram191_run0.bind (run row36653Orientation.signs 6 0x42863286408354a143803260)) = box36653_15_gram191_run8 := by decide +kernel

private theorem box36653_15_gram191_run : box36653_15_gram189_right.bind (run row36653Orientation.signs 14 0x42863286408354a1438032608210a184608340838152438031808210) = box36653_15_gram191_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x42863286408354a1438032608210a184608340838152438031808210 box36653_15_gram191_run0_eq (box36653_15_gram191_run8_eq)

private def box36653_15_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram191_run8 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram191_left : Option (Grid 11) := box36653_15_gram191_leftRows.map Grid.ofRows
private theorem box36653_15_gram191_left_eq : splitChild? row36653Orientation.signs box36653_15_gram191_run8 0 0 5 8 (-29194608781758) false = box36653_15_gram191_left := by decide +kernel

private def box36653_15_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram191_run8 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram191_right : Option (Grid 11) := box36653_15_gram191_rightRows.map Grid.ofRows
private theorem box36653_15_gram191_right_eq : splitChild? row36653Orientation.signs box36653_15_gram191_run8 0 0 5 8 (-29194608781758) true = box36653_15_gram191_right := by decide +kernel

private def box36653_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram191_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_15_gram192_run0 : Option (Grid 11) := box36653_15_gram192_run0Rows.map Grid.ofRows
private theorem box36653_15_gram192_run0_eq : (box36653_15_gram191_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_15_gram192_run0 := by decide +kernel

private theorem box36653_15_gram192_run : box36653_15_gram191_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_15_gram192_run0 :=
  box36653_15_gram192_run0_eq

def box36653_15_gram192 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_15_gram192_checked : box36653_15_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram191_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram192_run (by decide +kernel)

private def box36653_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram191_right.bind (run row36653Orientation.signs 8 0x421021a540a5a283508340834263a143a043a3824382a0524051423153804380318064305410321054a853a8a385a2854085318440834382815280524251405154805380))).map Grid.toRows)
private def box36653_15_gram193_run0 : Option (Grid 11) := box36653_15_gram193_run0Rows.map Grid.ofRows
private theorem box36653_15_gram193_run0_eq : (box36653_15_gram191_right.bind (run row36653Orientation.signs 8 0x421021a540a5a283508340834263a143a043a3824382a0524051423153804380318064305410321054a853a8a385a2854085318440834382815280524251405154805380)) = box36653_15_gram193_run0 := by decide +kernel

private def box36653_15_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram193_run0.bind (run row36653Orientation.signs 8 0x421021a540a5a283508340834263a143a043a3824382a0524051423153804380318064305410321054a853a8a385a28540853184))).map Grid.toRows)
private def box36653_15_gram193_run8 : Option (Grid 11) := box36653_15_gram193_run8Rows.map Grid.ofRows
private theorem box36653_15_gram193_run8_eq : (box36653_15_gram193_run0.bind (run row36653Orientation.signs 8 0x421021a540a5a283508340834263a143a043a3824382a0524051423153804380318064305410321054a853a8a385a28540853184)) = box36653_15_gram193_run8 := by decide +kernel

private def box36653_15_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram193_run8.bind (run row36653Orientation.signs 8 0x421021a540a5a283508340834263a143a043a3824382a052405142315380438031806430))).map Grid.toRows)
private def box36653_15_gram193_run16 : Option (Grid 11) := box36653_15_gram193_run16Rows.map Grid.ofRows
private theorem box36653_15_gram193_run16_eq : (box36653_15_gram193_run8.bind (run row36653Orientation.signs 8 0x421021a540a5a283508340834263a143a043a3824382a052405142315380438031806430)) = box36653_15_gram193_run16 := by decide +kernel

private def box36653_15_gram193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram193_run16.bind (run row36653Orientation.signs 8 0x421021a540a5a283508340834263a143a043a382))).map Grid.toRows)
private def box36653_15_gram193_run24 : Option (Grid 11) := box36653_15_gram193_run24Rows.map Grid.ofRows
private theorem box36653_15_gram193_run24_eq : (box36653_15_gram193_run16.bind (run row36653Orientation.signs 8 0x421021a540a5a283508340834263a143a043a382)) = box36653_15_gram193_run24 := by decide +kernel

private def box36653_15_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram193_run24.bind (run row36653Orientation.signs 2 0x421021a5))).map Grid.toRows)
private def box36653_15_gram193_run32 : Option (Grid 11) := box36653_15_gram193_run32Rows.map Grid.ofRows
private theorem box36653_15_gram193_run32_eq : (box36653_15_gram193_run24.bind (run row36653Orientation.signs 2 0x421021a5)) = box36653_15_gram193_run32 := by decide +kernel

private theorem box36653_15_gram193_run : box36653_15_gram191_right.bind (run row36653Orientation.signs 34 0x421021a540a5a283508340834263a143a043a3824382a0524051423153804380318064305410321054a853a8a385a2854085318440834382815280524251405154805380) = box36653_15_gram193_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x421021a540a5a283508340834263a143a043a3824382a0524051423153804380318064305410321054a853a8a385a2854085318440834382815280524251405154805380 box36653_15_gram193_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x421021a540a5a283508340834263a143a043a3824382a0524051423153804380318064305410321054a853a8a385a28540853184 box36653_15_gram193_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x421021a540a5a283508340834263a143a043a3824382a052405142315380438031806430 box36653_15_gram193_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x421021a540a5a283508340834263a143a043a382 box36653_15_gram193_run24_eq (box36653_15_gram193_run32_eq))))

def box36653_15_gram193 : Tree 11 := .close 34 0x421021a540a5a283508340834263a143a043a3824382a0524051423153804380318064305410321054a853a8a385a2854085318440834382815280524251405154805380
private theorem box36653_15_gram193_checked : box36653_15_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram191_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram193_run (by decide +kernel)

def box36653_15_gram191 : Tree 11 := .split 14 0x42863286408354a1438032608210a184608340838152438031808210 5 8 (-29194608781758) box36653_15_gram192 box36653_15_gram193
private theorem box36653_15_gram191_checked : box36653_15_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram189_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram191_run box36653_15_gram191_left_eq box36653_15_gram191_right_eq box36653_15_gram192_checked box36653_15_gram193_checked

def box36653_15_gram189 : Tree 11 := .split 4 0x8150815282502150 0 8 (176538294099918) box36653_15_gram190 box36653_15_gram191
private theorem box36653_15_gram189_checked : box36653_15_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram185_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram189_run box36653_15_gram189_left_eq box36653_15_gram189_right_eq box36653_15_gram190_checked box36653_15_gram191_checked

def box36653_15_gram185 : Tree 11 := .split 1 0x53a8 0 5 (78309170554478) box36653_15_gram186 box36653_15_gram189
private theorem box36653_15_gram185_checked : box36653_15_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram173_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram185_run box36653_15_gram185_left_eq box36653_15_gram185_right_eq box36653_15_gram186_checked box36653_15_gram189_checked

def box36653_15_gram173 : Tree 11 := .split 2 0x60834083 5 8 (-53751889668118) box36653_15_gram174 box36653_15_gram185
private theorem box36653_15_gram173_checked : box36653_15_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram155_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram173_run box36653_15_gram173_left_eq box36653_15_gram173_right_eq box36653_15_gram174_checked box36653_15_gram185_checked

def box36653_15_gram155 : Tree 11 := .split 0 0x0 0 8 (151981013213558) box36653_15_gram156 box36653_15_gram173
private theorem box36653_15_gram155_checked : box36653_15_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram147_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram155_run box36653_15_gram155_left_eq box36653_15_gram155_right_eq box36653_15_gram156_checked box36653_15_gram173_checked

def box36653_15_gram147 : Tree 11 := .split 1 0x53a8 0 5 (53751889668118) box36653_15_gram148 box36653_15_gram155
theorem box36653_15_gram147_checked : box36653_15_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram79_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram147_run box36653_15_gram147_left_eq box36653_15_gram147_right_eq box36653_15_gram148_checked box36653_15_gram155_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
