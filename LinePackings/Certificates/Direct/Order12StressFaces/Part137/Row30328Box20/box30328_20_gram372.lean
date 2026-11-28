module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram352_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_20_gram372_run0 : Option (Grid 12) := box30328_20_gram372_run0Rows.map Grid.ofRows
private theorem box30328_20_gram372_run0_eq : (box30328_20_gram352_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_20_gram372_run0 := by decide +kernel

private theorem box30328_20_gram372_run : box30328_20_gram352_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_20_gram372_run0 :=
  box30328_20_gram372_run0_eq

private def box30328_20_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram372_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram372_left : Option (Grid 12) := box30328_20_gram372_leftRows.map Grid.ofRows
private theorem box30328_20_gram372_left_eq : splitChild? row30328Orientation.signs box30328_20_gram372_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram372_left := by decide +kernel

private def box30328_20_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram372_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram372_right : Option (Grid 12) := box30328_20_gram372_rightRows.map Grid.ofRows
private theorem box30328_20_gram372_right_eq : splitChild? row30328Orientation.signs box30328_20_gram372_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram372_right := by decide +kernel

private def box30328_20_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram372_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram373_run0 : Option (Grid 12) := box30328_20_gram373_run0Rows.map Grid.ofRows
private theorem box30328_20_gram373_run0_eq : (box30328_20_gram372_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram373_run0 := by decide +kernel

private theorem box30328_20_gram373_run : box30328_20_gram372_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram373_run0 :=
  box30328_20_gram373_run0_eq

def box30328_20_gram373 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram373_checked : box30328_20_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram372_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram373_run (by decide +kernel)

private def box30328_20_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram372_right.bind (run row30328Orientation.signs 10 0x6372327072b5b2a0b3a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_20_gram374_run0 : Option (Grid 12) := box30328_20_gram374_run0Rows.map Grid.ofRows
private theorem box30328_20_gram374_run0_eq : (box30328_20_gram372_right.bind (run row30328Orientation.signs 10 0x6372327072b5b2a0b3a7b0a7a0b5b0a5ba75b075)) = box30328_20_gram374_run0 := by decide +kernel

private theorem box30328_20_gram374_run : box30328_20_gram372_right.bind (run row30328Orientation.signs 10 0x6372327072b5b2a0b3a7b0a7a0b5b0a5ba75b075) = box30328_20_gram374_run0 :=
  box30328_20_gram374_run0_eq

private def box30328_20_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram374_run0 0 0 0 5 (196213132580240) false).map Grid.toRows)
private def box30328_20_gram374_left : Option (Grid 12) := box30328_20_gram374_leftRows.map Grid.ofRows
private theorem box30328_20_gram374_left_eq : splitChild? row30328Orientation.signs box30328_20_gram374_run0 0 0 0 5 (196213132580240) false = box30328_20_gram374_left := by decide +kernel

private def box30328_20_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram374_run0 0 0 0 5 (196213132580240) true).map Grid.toRows)
private def box30328_20_gram374_right : Option (Grid 12) := box30328_20_gram374_rightRows.map Grid.ofRows
private theorem box30328_20_gram374_right_eq : splitChild? row30328Orientation.signs box30328_20_gram374_run0 0 0 0 5 (196213132580240) true = box30328_20_gram374_right := by decide +kernel

private def box30328_20_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram374_left.bind (run row30328Orientation.signs 19 0xa2b580736072b052b2a072a0a8b7a2b5a0b571a5b05287b0a1b0b2a03120a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_20_gram375_run0 : Option (Grid 12) := box30328_20_gram375_run0Rows.map Grid.ofRows
private theorem box30328_20_gram375_run0_eq : (box30328_20_gram374_left.bind (run row30328Orientation.signs 19 0xa2b580736072b052b2a072a0a8b7a2b5a0b571a5b05287b0a1b0b2a03120a0b5b0a5b0522150)) = box30328_20_gram375_run0 := by decide +kernel

private theorem box30328_20_gram375_run : box30328_20_gram374_left.bind (run row30328Orientation.signs 19 0xa2b580736072b052b2a072a0a8b7a2b5a0b571a5b05287b0a1b0b2a03120a0b5b0a5b0522150) = box30328_20_gram375_run0 :=
  box30328_20_gram375_run0_eq

private def box30328_20_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram375_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram375_left : Option (Grid 12) := box30328_20_gram375_leftRows.map Grid.ofRows
private theorem box30328_20_gram375_left_eq : splitChild? row30328Orientation.signs box30328_20_gram375_run0 0 0 0 7 (104582511931712) false = box30328_20_gram375_left := by decide +kernel

private def box30328_20_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram375_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram375_right : Option (Grid 12) := box30328_20_gram375_rightRows.map Grid.ofRows
private theorem box30328_20_gram375_right_eq : splitChild? row30328Orientation.signs box30328_20_gram375_run0 0 0 0 7 (104582511931712) true = box30328_20_gram375_right := by decide +kernel

private def box30328_20_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram375_left.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073876363708730652063b8b3a58765867360738753805265328730b3105310321063b882b68673805287b03170b31063b882b6b376b1a5a1723172805282a08670637032707130652063b882b6b376a8533172607272a086706370537032707130))).map Grid.toRows)
private def box30328_20_gram376_run0 : Option (Grid 12) := box30328_20_gram376_run0Rows.map Grid.ofRows
private theorem box30328_20_gram376_run0_eq : (box30328_20_gram375_left.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073876363708730652063b8b3a58765867360738753805265328730b3105310321063b882b68673805287b03170b31063b882b6b376b1a5a1723172805282a08670637032707130652063b882b6b376a8533172607272a086706370537032707130)) = box30328_20_gram376_run0 := by decide +kernel

private def box30328_20_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram376_run0.bind (run row30328Orientation.signs 23 0x7086807676858675876580736073876363708730652063b8b3a58765867360738753805265328730b31053103210))).map Grid.toRows)
private def box30328_20_gram376_run32 : Option (Grid 12) := box30328_20_gram376_run32Rows.map Grid.ofRows
private theorem box30328_20_gram376_run32_eq : (box30328_20_gram376_run0.bind (run row30328Orientation.signs 23 0x7086807676858675876580736073876363708730652063b8b3a58765867360738753805265328730b31053103210)) = box30328_20_gram376_run32 := by decide +kernel

private theorem box30328_20_gram376_run : box30328_20_gram375_left.bind (run row30328Orientation.signs 55 0x7086807676858675876580736073876363708730652063b8b3a58765867360738753805265328730b3105310321063b882b68673805287b03170b31063b882b6b376b1a5a1723172805282a08670637032707130652063b882b6b376a8533172607272a086706370537032707130) = box30328_20_gram376_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x7086807676858675876580736073876363708730652063b8b3a58765867360738753805265328730b3105310321063b882b68673805287b03170b31063b882b6b376b1a5a1723172805282a08670637032707130652063b882b6b376a8533172607272a086706370537032707130 box30328_20_gram376_run0_eq (box30328_20_gram376_run32_eq)

def box30328_20_gram376 : Tree 12 := .close 55 0x7086807676858675876580736073876363708730652063b8b3a58765867360738753805265328730b3105310321063b882b68673805287b03170b31063b882b6b376b1a5a1723172805282a08670637032707130652063b882b6b376a8533172607272a086706370537032707130
private theorem box30328_20_gram376_checked : box30328_20_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram375_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram376_run (by decide +kernel)

private def box30328_20_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram375_right.bind (run row30328Orientation.signs 23 0x852082b680738762805282a072a0867082b6a2b5a0b58073a8536072b05287b0b2a072a08670b0a5a07380735370))).map Grid.toRows)
private def box30328_20_gram377_run0 : Option (Grid 12) := box30328_20_gram377_run0Rows.map Grid.ofRows
private theorem box30328_20_gram377_run0_eq : (box30328_20_gram375_right.bind (run row30328Orientation.signs 23 0x852082b680738762805282a072a0867082b6a2b5a0b58073a8536072b05287b0b2a072a08670b0a5a07380735370)) = box30328_20_gram377_run0 := by decide +kernel

private theorem box30328_20_gram377_run : box30328_20_gram375_right.bind (run row30328Orientation.signs 23 0x852082b680738762805282a072a0867082b6a2b5a0b58073a8536072b05287b0b2a072a08670b0a5a07380735370) = box30328_20_gram377_run0 :=
  box30328_20_gram377_run0_eq

def box30328_20_gram377 : Tree 12 := .close 23 0x852082b680738762805282a072a0867082b6a2b5a0b58073a8536072b05287b0b2a072a08670b0a5a07380735370
private theorem box30328_20_gram377_checked : box30328_20_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram375_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram377_run (by decide +kernel)

def box30328_20_gram375 : Tree 12 := .split 19 0xa2b580736072b052b2a072a0a8b7a2b5a0b571a5b05287b0a1b0b2a03120a0b5b0a5b0522150 0 7 (104582511931712) box30328_20_gram376 box30328_20_gram377
private theorem box30328_20_gram375_checked : box30328_20_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram374_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram375_run box30328_20_gram375_left_eq box30328_20_gram375_right_eq box30328_20_gram376_checked box30328_20_gram377_checked

private def box30328_20_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram374_right.bind (run row30328Orientation.signs 31 0x652065876087807387b0873080738762805282a0a8b782b6a2b5807387b0b2a08670a2b5b0a58073a853a37287b0b2a0a0b5b0a5b075a075607253707250))).map Grid.toRows)
private def box30328_20_gram378_run0 : Option (Grid 12) := box30328_20_gram378_run0Rows.map Grid.ofRows
private theorem box30328_20_gram378_run0_eq : (box30328_20_gram374_right.bind (run row30328Orientation.signs 31 0x652065876087807387b0873080738762805282a0a8b782b6a2b5807387b0b2a08670a2b5b0a58073a853a37287b0b2a0a0b5b0a5b075a075607253707250)) = box30328_20_gram378_run0 := by decide +kernel

private theorem box30328_20_gram378_run : box30328_20_gram374_right.bind (run row30328Orientation.signs 31 0x652065876087807387b0873080738762805282a0a8b782b6a2b5807387b0b2a08670a2b5b0a58073a853a37287b0b2a0a0b5b0a5b075a075607253707250) = box30328_20_gram378_run0 :=
  box30328_20_gram378_run0_eq

def box30328_20_gram378 : Tree 12 := .close 31 0x652065876087807387b0873080738762805282a0a8b782b6a2b5807387b0b2a08670a2b5b0a58073a853a37287b0b2a0a0b5b0a5b075a075607253707250
private theorem box30328_20_gram378_checked : box30328_20_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram374_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram378_run (by decide +kernel)

def box30328_20_gram374 : Tree 12 := .split 10 0x6372327072b5b2a0b3a7b0a7a0b5b0a5ba75b075 0 5 (196213132580240) box30328_20_gram375 box30328_20_gram378
private theorem box30328_20_gram374_checked : box30328_20_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram372_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram374_run box30328_20_gram374_left_eq box30328_20_gram374_right_eq box30328_20_gram375_checked box30328_20_gram378_checked

def box30328_20_gram372 : Tree 12 := .split 1 0xa073 5 7 (-144259190227577) box30328_20_gram373 box30328_20_gram374
theorem box30328_20_gram372_checked : box30328_20_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram352_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram372_run box30328_20_gram372_left_eq box30328_20_gram372_right_eq box30328_20_gram373_checked box30328_20_gram374_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
