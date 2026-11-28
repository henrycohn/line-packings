module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram195_right.bind (run row30328Orientation.signs 2 0x876565a7))).map Grid.toRows)
private def box30328_31_gram257_run0 : Option (Grid 12) := box30328_31_gram257_run0Rows.map Grid.ofRows
private theorem box30328_31_gram257_run0_eq : (box30328_31_gram195_right.bind (run row30328Orientation.signs 2 0x876565a7)) = box30328_31_gram257_run0 := by decide +kernel

private theorem box30328_31_gram257_run : box30328_31_gram195_right.bind (run row30328Orientation.signs 2 0x876565a7) = box30328_31_gram257_run0 :=
  box30328_31_gram257_run0_eq

private def box30328_31_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram257_run0 0 0 0 7 (164880669269076) false).map Grid.toRows)
private def box30328_31_gram257_left : Option (Grid 12) := box30328_31_gram257_leftRows.map Grid.ofRows
private theorem box30328_31_gram257_left_eq : splitChild? row30328Orientation.signs box30328_31_gram257_run0 0 0 0 7 (164880669269076) false = box30328_31_gram257_left := by decide +kernel

private def box30328_31_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram257_run0 0 0 0 7 (164880669269076) true).map Grid.toRows)
private def box30328_31_gram257_right : Option (Grid 12) := box30328_31_gram257_rightRows.map Grid.ofRows
private theorem box30328_31_gram257_right_eq : splitChild? row30328Orientation.signs box30328_31_gram257_run0 0 0 0 7 (164880669269076) true = box30328_31_gram257_right := by decide +kernel

private def box30328_31_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram257_left.bind (run row30328Orientation.signs 4 0x53a78073a3723270))).map Grid.toRows)
private def box30328_31_gram258_run0 : Option (Grid 12) := box30328_31_gram258_run0Rows.map Grid.ofRows
private theorem box30328_31_gram258_run0_eq : (box30328_31_gram257_left.bind (run row30328Orientation.signs 4 0x53a78073a3723270)) = box30328_31_gram258_run0 := by decide +kernel

private theorem box30328_31_gram258_run : box30328_31_gram257_left.bind (run row30328Orientation.signs 4 0x53a78073a3723270) = box30328_31_gram258_run0 :=
  box30328_31_gram258_run0_eq

private def box30328_31_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram258_run0 0 0 0 5 (75244292508352) false).map Grid.toRows)
private def box30328_31_gram258_left : Option (Grid 12) := box30328_31_gram258_leftRows.map Grid.ofRows
private theorem box30328_31_gram258_left_eq : splitChild? row30328Orientation.signs box30328_31_gram258_run0 0 0 0 5 (75244292508352) false = box30328_31_gram258_left := by decide +kernel

private def box30328_31_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram258_run0 0 0 0 5 (75244292508352) true).map Grid.toRows)
private def box30328_31_gram258_right : Option (Grid 12) := box30328_31_gram258_rightRows.map Grid.ofRows
private theorem box30328_31_gram258_right_eq : splitChild? row30328Orientation.signs box30328_31_gram258_run0 0 0 0 5 (75244292508352) true = box30328_31_gram258_right := by decide +kernel

private def box30328_31_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram258_left.bind (run row30328Orientation.signs 15 0x532032105387758353213180875021503120758380735021875021505320))).map Grid.toRows)
private def box30328_31_gram259_run0 : Option (Grid 12) := box30328_31_gram259_run0Rows.map Grid.ofRows
private theorem box30328_31_gram259_run0_eq : (box30328_31_gram258_left.bind (run row30328Orientation.signs 15 0x532032105387758353213180875021503120758380735021875021505320)) = box30328_31_gram259_run0 := by decide +kernel

private theorem box30328_31_gram259_run : box30328_31_gram258_left.bind (run row30328Orientation.signs 15 0x532032105387758353213180875021503120758380735021875021505320) = box30328_31_gram259_run0 :=
  box30328_31_gram259_run0_eq

def box30328_31_gram259 : Tree 12 := .close 15 0x532032105387758353213180875021503120758380735021875021505320
private theorem box30328_31_gram259_checked : box30328_31_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram258_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram259_run (by decide +kernel)

private theorem box30328_31_gram260_run : box30328_31_gram258_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram258_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram258_right

private def box30328_31_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram258_right 0 0 5 7 (-94207914851440) false).map Grid.toRows)
private def box30328_31_gram260_left : Option (Grid 12) := box30328_31_gram260_leftRows.map Grid.ofRows
private theorem box30328_31_gram260_left_eq : splitChild? row30328Orientation.signs box30328_31_gram258_right 0 0 5 7 (-94207914851440) false = box30328_31_gram260_left := by decide +kernel

private def box30328_31_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram258_right 0 0 5 7 (-94207914851440) true).map Grid.toRows)
private def box30328_31_gram260_right : Option (Grid 12) := box30328_31_gram260_rightRows.map Grid.ofRows
private theorem box30328_31_gram260_right_eq : splitChild? row30328Orientation.signs box30328_31_gram258_right 0 0 5 7 (-94207914851440) true = box30328_31_gram260_right := by decide +kernel

private def box30328_31_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram260_left.bind (run row30328Orientation.signs 7 0x60728073876565b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_31_gram261_run0 : Option (Grid 12) := box30328_31_gram261_run0Rows.map Grid.ofRows
private theorem box30328_31_gram261_run0_eq : (box30328_31_gram260_left.bind (run row30328Orientation.signs 7 0x60728073876565b7b3a7b2a6ba75)) = box30328_31_gram261_run0 := by decide +kernel

private theorem box30328_31_gram261_run : box30328_31_gram260_left.bind (run row30328Orientation.signs 7 0x60728073876565b7b3a7b2a6ba75) = box30328_31_gram261_run0 :=
  box30328_31_gram261_run0_eq

private def box30328_31_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram261_run0 0 0 0 5 (97653386698533) false).map Grid.toRows)
private def box30328_31_gram261_left : Option (Grid 12) := box30328_31_gram261_leftRows.map Grid.ofRows
private theorem box30328_31_gram261_left_eq : splitChild? row30328Orientation.signs box30328_31_gram261_run0 0 0 0 5 (97653386698533) false = box30328_31_gram261_left := by decide +kernel

private def box30328_31_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram261_run0 0 0 0 5 (97653386698533) true).map Grid.toRows)
private def box30328_31_gram261_right : Option (Grid 12) := box30328_31_gram261_rightRows.map Grid.ofRows
private theorem box30328_31_gram261_right_eq : splitChild? row30328Orientation.signs box30328_31_gram261_run0 0 0 0 5 (97653386698533) true = box30328_31_gram261_right := by decide +kernel

private def box30328_31_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram261_left.bind (run row30328Orientation.signs 21 0x765365826372823063205320321060b8b0a782b6a08580733180875086503120a8b78073b05287502150))).map Grid.toRows)
private def box30328_31_gram262_run0 : Option (Grid 12) := box30328_31_gram262_run0Rows.map Grid.ofRows
private theorem box30328_31_gram262_run0_eq : (box30328_31_gram261_left.bind (run row30328Orientation.signs 21 0x765365826372823063205320321060b8b0a782b6a08580733180875086503120a8b78073b05287502150)) = box30328_31_gram262_run0 := by decide +kernel

private theorem box30328_31_gram262_run : box30328_31_gram261_left.bind (run row30328Orientation.signs 21 0x765365826372823063205320321060b8b0a782b6a08580733180875086503120a8b78073b05287502150) = box30328_31_gram262_run0 :=
  box30328_31_gram262_run0_eq

def box30328_31_gram262 : Tree 12 := .close 21 0x765365826372823063205320321060b8b0a782b6a08580733180875086503120a8b78073b05287502150
private theorem box30328_31_gram262_checked : box30328_31_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram261_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram262_run (by decide +kernel)

private def box30328_31_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram261_right.bind (run row30328Orientation.signs 1 0xb052))).map Grid.toRows)
private def box30328_31_gram263_run0 : Option (Grid 12) := box30328_31_gram263_run0Rows.map Grid.ofRows
private theorem box30328_31_gram263_run0_eq : (box30328_31_gram261_right.bind (run row30328Orientation.signs 1 0xb052)) = box30328_31_gram263_run0 := by decide +kernel

private theorem box30328_31_gram263_run : box30328_31_gram261_right.bind (run row30328Orientation.signs 1 0xb052) = box30328_31_gram263_run0 :=
  box30328_31_gram263_run0_eq

private def box30328_31_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram263_run0 0 0 0 7 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram263_left : Option (Grid 12) := box30328_31_gram263_leftRows.map Grid.ofRows
private theorem box30328_31_gram263_left_eq : splitChild? row30328Orientation.signs box30328_31_gram263_run0 0 0 0 7 (142471575078895) false = box30328_31_gram263_left := by decide +kernel

private def box30328_31_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram263_run0 0 0 0 7 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram263_right : Option (Grid 12) := box30328_31_gram263_rightRows.map Grid.ofRows
private theorem box30328_31_gram263_right_eq : splitChild? row30328Orientation.signs box30328_31_gram263_run0 0 0 0 7 (142471575078895) true = box30328_31_gram263_right := by decide +kernel

private def box30328_31_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram263_left.bind (run row30328Orientation.signs 12 0x852082b6807386b0875086508230b0a78073a07260728750))).map Grid.toRows)
private def box30328_31_gram264_run0 : Option (Grid 12) := box30328_31_gram264_run0Rows.map Grid.ofRows
private theorem box30328_31_gram264_run0_eq : (box30328_31_gram263_left.bind (run row30328Orientation.signs 12 0x852082b6807386b0875086508230b0a78073a07260728750)) = box30328_31_gram264_run0 := by decide +kernel

private theorem box30328_31_gram264_run : box30328_31_gram263_left.bind (run row30328Orientation.signs 12 0x852082b6807386b0875086508230b0a78073a07260728750) = box30328_31_gram264_run0 :=
  box30328_31_gram264_run0_eq

def box30328_31_gram264 : Tree 12 := .close 12 0x852082b6807386b0875086508230b0a78073a07260728750
private theorem box30328_31_gram264_checked : box30328_31_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram263_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram264_run (by decide +kernel)

private def box30328_31_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram263_right.bind (run row30328Orientation.signs 12 0x706363b8b3a586758753532053a7a3726372607232707230))).map Grid.toRows)
private def box30328_31_gram265_run0 : Option (Grid 12) := box30328_31_gram265_run0Rows.map Grid.ofRows
private theorem box30328_31_gram265_run0_eq : (box30328_31_gram263_right.bind (run row30328Orientation.signs 12 0x706363b8b3a586758753532053a7a3726372607232707230)) = box30328_31_gram265_run0 := by decide +kernel

private theorem box30328_31_gram265_run : box30328_31_gram263_right.bind (run row30328Orientation.signs 12 0x706363b8b3a586758753532053a7a3726372607232707230) = box30328_31_gram265_run0 :=
  box30328_31_gram265_run0_eq

def box30328_31_gram265 : Tree 12 := .close 12 0x706363b8b3a586758753532053a7a3726372607232707230
private theorem box30328_31_gram265_checked : box30328_31_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram263_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram265_run (by decide +kernel)

def box30328_31_gram263 : Tree 12 := .split 1 0xb052 0 7 (142471575078895) box30328_31_gram264 box30328_31_gram265
private theorem box30328_31_gram263_checked : box30328_31_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram261_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram263_run box30328_31_gram263_left_eq box30328_31_gram263_right_eq box30328_31_gram264_checked box30328_31_gram265_checked

def box30328_31_gram261 : Tree 12 := .split 7 0x60728073876565b7b3a7b2a6ba75 0 5 (97653386698533) box30328_31_gram262 box30328_31_gram263
private theorem box30328_31_gram261_checked : box30328_31_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram260_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram261_run box30328_31_gram261_left_eq box30328_31_gram261_right_eq box30328_31_gram262_checked box30328_31_gram263_checked

private def box30328_31_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram260_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_31_gram266_run0 : Option (Grid 12) := box30328_31_gram266_run0Rows.map Grid.ofRows
private theorem box30328_31_gram266_run0_eq : (box30328_31_gram260_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_31_gram266_run0 := by decide +kernel

private theorem box30328_31_gram266_run : box30328_31_gram260_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_31_gram266_run0 :=
  box30328_31_gram266_run0_eq

def box30328_31_gram266 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_31_gram266_checked : box30328_31_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram260_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram266_run (by decide +kernel)

def box30328_31_gram260 : Tree 12 := .split 0 0x0 5 7 (-94207914851440) box30328_31_gram261 box30328_31_gram266
private theorem box30328_31_gram260_checked : box30328_31_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram258_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram260_run box30328_31_gram260_left_eq box30328_31_gram260_right_eq box30328_31_gram261_checked box30328_31_gram266_checked

def box30328_31_gram258 : Tree 12 := .split 4 0x53a78073a3723270 0 5 (75244292508352) box30328_31_gram259 box30328_31_gram260
private theorem box30328_31_gram258_checked : box30328_31_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram257_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram258_run box30328_31_gram258_left_eq box30328_31_gram258_right_eq box30328_31_gram259_checked box30328_31_gram260_checked

private def box30328_31_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram257_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_31_gram267_run0 : Option (Grid 12) := box30328_31_gram267_run0Rows.map Grid.ofRows
private theorem box30328_31_gram267_run0_eq : (box30328_31_gram257_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_31_gram267_run0 := by decide +kernel

private theorem box30328_31_gram267_run : box30328_31_gram257_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_31_gram267_run0 :=
  box30328_31_gram267_run0_eq

def box30328_31_gram267 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_31_gram267_checked : box30328_31_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram257_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram267_run (by decide +kernel)

def box30328_31_gram257 : Tree 12 := .split 2 0x876565a7 0 7 (164880669269076) box30328_31_gram258 box30328_31_gram267
theorem box30328_31_gram257_checked : box30328_31_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram195_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram257_run box30328_31_gram257_left_eq box30328_31_gram257_right_eq box30328_31_gram258_checked box30328_31_gram267_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
