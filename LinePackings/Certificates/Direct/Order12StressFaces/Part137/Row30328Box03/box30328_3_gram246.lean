module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_3_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram190_right.bind (run row30328Orientation.signs 7 0xa3b772a6a6b5ba7575a665b765a7))).map Grid.toRows)
private def box30328_3_gram246_run0 : Option (Grid 12) := box30328_3_gram246_run0Rows.map Grid.ofRows
private theorem box30328_3_gram246_run0_eq : (box30328_3_gram190_right.bind (run row30328Orientation.signs 7 0xa3b772a6a6b5ba7575a665b765a7)) = box30328_3_gram246_run0 := by decide +kernel

private theorem box30328_3_gram246_run : box30328_3_gram190_right.bind (run row30328Orientation.signs 7 0xa3b772a6a6b5ba7575a665b765a7) = box30328_3_gram246_run0 :=
  box30328_3_gram246_run0_eq

private def box30328_3_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram246_run0 0 0 0 5 (157199288622896) false).map Grid.toRows)
private def box30328_3_gram246_left : Option (Grid 12) := box30328_3_gram246_leftRows.map Grid.ofRows
private theorem box30328_3_gram246_left_eq : splitChild? row30328Orientation.signs box30328_3_gram246_run0 0 0 0 5 (157199288622896) false = box30328_3_gram246_left := by decide +kernel

private def box30328_3_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram246_run0 0 0 0 5 (157199288622896) true).map Grid.toRows)
private def box30328_3_gram246_right : Option (Grid 12) := box30328_3_gram246_rightRows.map Grid.ofRows
private theorem box30328_3_gram246_right_eq : splitChild? row30328Orientation.signs box30328_3_gram246_run0 0 0 0 5 (157199288622896) true = box30328_3_gram246_right := by decide +kernel

private theorem box30328_3_gram247_run : box30328_3_gram246_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram246_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram246_left

private def box30328_3_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram246_left 0 0 0 7 (157199288622896) false).map Grid.toRows)
private def box30328_3_gram247_left : Option (Grid 12) := box30328_3_gram247_leftRows.map Grid.ofRows
private theorem box30328_3_gram247_left_eq : splitChild? row30328Orientation.signs box30328_3_gram246_left 0 0 0 7 (157199288622896) false = box30328_3_gram247_left := by decide +kernel

private def box30328_3_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram246_left 0 0 0 7 (157199288622896) true).map Grid.toRows)
private def box30328_3_gram247_right : Option (Grid 12) := box30328_3_gram247_rightRows.map Grid.ofRows
private theorem box30328_3_gram247_right_eq : splitChild? row30328Orientation.signs box30328_3_gram246_left 0 0 0 7 (157199288622896) true = box30328_3_gram247_right := by decide +kernel

private theorem box30328_3_gram248_run : box30328_3_gram247_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram247_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram247_left

private def box30328_3_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram247_left 0 0 5 7 (-70715930272099) false).map Grid.toRows)
private def box30328_3_gram248_left : Option (Grid 12) := box30328_3_gram248_leftRows.map Grid.ofRows
private theorem box30328_3_gram248_left_eq : splitChild? row30328Orientation.signs box30328_3_gram247_left 0 0 5 7 (-70715930272099) false = box30328_3_gram248_left := by decide +kernel

private def box30328_3_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram247_left 0 0 5 7 (-70715930272099) true).map Grid.toRows)
private def box30328_3_gram248_right : Option (Grid 12) := box30328_3_gram248_rightRows.map Grid.ofRows
private theorem box30328_3_gram248_right_eq : splitChild? row30328Orientation.signs box30328_3_gram247_left 0 0 5 7 (-70715930272099) true = box30328_3_gram248_right := by decide +kernel

private def box30328_3_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram248_left.bind (run row30328Orientation.signs 6 0xb2a68073605287b5a6b5ba75))).map Grid.toRows)
private def box30328_3_gram249_run0 : Option (Grid 12) := box30328_3_gram249_run0Rows.map Grid.ofRows
private theorem box30328_3_gram249_run0_eq : (box30328_3_gram248_left.bind (run row30328Orientation.signs 6 0xb2a68073605287b5a6b5ba75)) = box30328_3_gram249_run0 := by decide +kernel

private theorem box30328_3_gram249_run : box30328_3_gram248_left.bind (run row30328Orientation.signs 6 0xb2a68073605287b5a6b5ba75) = box30328_3_gram249_run0 :=
  box30328_3_gram249_run0_eq

private def box30328_3_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram249_run0 0 0 0 5 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram249_left : Option (Grid 12) := box30328_3_gram249_leftRows.map Grid.ofRows
private theorem box30328_3_gram249_left_eq : splitChild? row30328Orientation.signs box30328_3_gram249_run0 0 0 0 5 (133535555458154) false = box30328_3_gram249_left := by decide +kernel

private def box30328_3_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram249_run0 0 0 0 5 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram249_right : Option (Grid 12) := box30328_3_gram249_rightRows.map Grid.ofRows
private theorem box30328_3_gram249_right_eq : splitChild? row30328Orientation.signs box30328_3_gram249_run0 0 0 0 5 (133535555458154) true = box30328_3_gram249_right := by decide +kernel

private def box30328_3_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram249_left.bind (run row30328Orientation.signs 15 0x807570838052873082b6b285805282508230321082b63180865081502150))).map Grid.toRows)
private def box30328_3_gram250_run0 : Option (Grid 12) := box30328_3_gram250_run0Rows.map Grid.ofRows
private theorem box30328_3_gram250_run0_eq : (box30328_3_gram249_left.bind (run row30328Orientation.signs 15 0x807570838052873082b6b285805282508230321082b63180865081502150)) = box30328_3_gram250_run0 := by decide +kernel

private theorem box30328_3_gram250_run : box30328_3_gram249_left.bind (run row30328Orientation.signs 15 0x807570838052873082b6b285805282508230321082b63180865081502150) = box30328_3_gram250_run0 :=
  box30328_3_gram250_run0_eq

def box30328_3_gram250 : Tree 12 := .close 15 0x807570838052873082b6b285805282508230321082b63180865081502150
private theorem box30328_3_gram250_checked : box30328_3_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram249_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram250_run (by decide +kernel)

private def box30328_3_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram249_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150))).map Grid.toRows)
private def box30328_3_gram251_run0 : Option (Grid 12) := box30328_3_gram251_run0Rows.map Grid.ofRows
private theorem box30328_3_gram251_run0_eq : (box30328_3_gram249_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150)) = box30328_3_gram251_run0 := by decide +kernel

private theorem box30328_3_gram251_run : box30328_3_gram249_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150) = box30328_3_gram251_run0 :=
  box30328_3_gram251_run0_eq

def box30328_3_gram251 : Tree 12 := .close 9 0x807380528760821082b66052865081502150
private theorem box30328_3_gram251_checked : box30328_3_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram249_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram251_run (by decide +kernel)

def box30328_3_gram249 : Tree 12 := .split 6 0xb2a68073605287b5a6b5ba75 0 5 (133535555458154) box30328_3_gram250 box30328_3_gram251
private theorem box30328_3_gram249_checked : box30328_3_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram248_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram249_run box30328_3_gram249_left_eq box30328_3_gram249_right_eq box30328_3_gram250_checked box30328_3_gram251_checked

private def box30328_3_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram248_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_3_gram252_run0 : Option (Grid 12) := box30328_3_gram252_run0Rows.map Grid.ofRows
private theorem box30328_3_gram252_run0_eq : (box30328_3_gram248_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_3_gram252_run0 := by decide +kernel

private theorem box30328_3_gram252_run : box30328_3_gram248_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_3_gram252_run0 :=
  box30328_3_gram252_run0_eq

def box30328_3_gram252 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_3_gram252_checked : box30328_3_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram248_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram252_run (by decide +kernel)

def box30328_3_gram248 : Tree 12 := .split 0 0x0 5 7 (-70715930272099) box30328_3_gram249 box30328_3_gram252
private theorem box30328_3_gram248_checked : box30328_3_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram247_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram248_run box30328_3_gram248_left_eq box30328_3_gram248_right_eq box30328_3_gram249_checked box30328_3_gram252_checked

private def box30328_3_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram247_right.bind (run row30328Orientation.signs 25 0xa270723032a7a073a320a073a320a073a3723270a32072a6a073a672a32072a6a073a672a372327072a6a67272a6a6727230))).map Grid.toRows)
private def box30328_3_gram253_run0 : Option (Grid 12) := box30328_3_gram253_run0Rows.map Grid.ofRows
private theorem box30328_3_gram253_run0_eq : (box30328_3_gram247_right.bind (run row30328Orientation.signs 25 0xa270723032a7a073a320a073a320a073a3723270a32072a6a073a672a32072a6a073a672a372327072a6a67272a6a6727230)) = box30328_3_gram253_run0 := by decide +kernel

private theorem box30328_3_gram253_run : box30328_3_gram247_right.bind (run row30328Orientation.signs 25 0xa270723032a7a073a320a073a320a073a3723270a32072a6a073a672a32072a6a073a672a372327072a6a67272a6a6727230) = box30328_3_gram253_run0 :=
  box30328_3_gram253_run0_eq

def box30328_3_gram253 : Tree 12 := .close 25 0xa270723032a7a073a320a073a320a073a3723270a32072a6a073a672a32072a6a073a672a372327072a6a67272a6a6727230
private theorem box30328_3_gram253_checked : box30328_3_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram247_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram253_run (by decide +kernel)

def box30328_3_gram247 : Tree 12 := .split 0 0x0 0 7 (157199288622896) box30328_3_gram248 box30328_3_gram253
private theorem box30328_3_gram247_checked : box30328_3_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram246_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram247_run box30328_3_gram247_left_eq box30328_3_gram247_right_eq box30328_3_gram248_checked box30328_3_gram253_checked

private def box30328_3_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram246_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_3_gram254_run0 : Option (Grid 12) := box30328_3_gram254_run0Rows.map Grid.ofRows
private theorem box30328_3_gram254_run0_eq : (box30328_3_gram246_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_3_gram254_run0 := by decide +kernel

private theorem box30328_3_gram254_run : box30328_3_gram246_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_3_gram254_run0 :=
  box30328_3_gram254_run0_eq

private def box30328_3_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram254_run0 0 0 0 7 (157199288622896) false).map Grid.toRows)
private def box30328_3_gram254_left : Option (Grid 12) := box30328_3_gram254_leftRows.map Grid.ofRows
private theorem box30328_3_gram254_left_eq : splitChild? row30328Orientation.signs box30328_3_gram254_run0 0 0 0 7 (157199288622896) false = box30328_3_gram254_left := by decide +kernel

private def box30328_3_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram254_run0 0 0 0 7 (157199288622896) true).map Grid.toRows)
private def box30328_3_gram254_right : Option (Grid 12) := box30328_3_gram254_rightRows.map Grid.ofRows
private theorem box30328_3_gram254_right_eq : splitChild? row30328Orientation.signs box30328_3_gram254_run0 0 0 0 7 (157199288622896) true = box30328_3_gram254_right := by decide +kernel

private theorem box30328_3_gram255_run : box30328_3_gram254_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram254_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram254_left

private def box30328_3_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram254_left 0 0 5 7 (-70715930272099) false).map Grid.toRows)
private def box30328_3_gram255_left : Option (Grid 12) := box30328_3_gram255_leftRows.map Grid.ofRows
private theorem box30328_3_gram255_left_eq : splitChild? row30328Orientation.signs box30328_3_gram254_left 0 0 5 7 (-70715930272099) false = box30328_3_gram255_left := by decide +kernel

private def box30328_3_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram254_left 0 0 5 7 (-70715930272099) true).map Grid.toRows)
private def box30328_3_gram255_right : Option (Grid 12) := box30328_3_gram255_rightRows.map Grid.ofRows
private theorem box30328_3_gram255_right_eq : splitChild? row30328Orientation.signs box30328_3_gram254_left 0 0 5 7 (-70715930272099) true = box30328_3_gram255_right := by decide +kernel

private def box30328_3_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram255_left.bind (run row30328Orientation.signs 7 0x8073605265b7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_3_gram256_run0 : Option (Grid 12) := box30328_3_gram256_run0Rows.map Grid.ofRows
private theorem box30328_3_gram256_run0_eq : (box30328_3_gram255_left.bind (run row30328Orientation.signs 7 0x8073605265b7b2a687b5a6b5ba75)) = box30328_3_gram256_run0 := by decide +kernel

private theorem box30328_3_gram256_run : box30328_3_gram255_left.bind (run row30328Orientation.signs 7 0x8073605265b7b2a687b5a6b5ba75) = box30328_3_gram256_run0 :=
  box30328_3_gram256_run0_eq

private def box30328_3_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram256_run0 0 0 0 5 (180863021787637) false).map Grid.toRows)
private def box30328_3_gram256_left : Option (Grid 12) := box30328_3_gram256_leftRows.map Grid.ofRows
private theorem box30328_3_gram256_left_eq : splitChild? row30328Orientation.signs box30328_3_gram256_run0 0 0 0 5 (180863021787637) false = box30328_3_gram256_left := by decide +kernel

private def box30328_3_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram256_run0 0 0 0 5 (180863021787637) true).map Grid.toRows)
private def box30328_3_gram256_right : Option (Grid 12) := box30328_3_gram256_rightRows.map Grid.ofRows
private theorem box30328_3_gram256_right_eq : splitChild? row30328Orientation.signs box30328_3_gram256_run0 0 0 0 5 (180863021787637) true = box30328_3_gram256_right := by decide +kernel

private def box30328_3_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram256_left.bind (run row30328Orientation.signs 15 0x8520821082b680b6b076b085807360528760865065206052815021506520))).map Grid.toRows)
private def box30328_3_gram257_run0 : Option (Grid 12) := box30328_3_gram257_run0Rows.map Grid.ofRows
private theorem box30328_3_gram257_run0_eq : (box30328_3_gram256_left.bind (run row30328Orientation.signs 15 0x8520821082b680b6b076b085807360528760865065206052815021506520)) = box30328_3_gram257_run0 := by decide +kernel

private theorem box30328_3_gram257_run : box30328_3_gram256_left.bind (run row30328Orientation.signs 15 0x8520821082b680b6b076b085807360528760865065206052815021506520) = box30328_3_gram257_run0 :=
  box30328_3_gram257_run0_eq

def box30328_3_gram257 : Tree 12 := .close 15 0x8520821082b680b6b076b085807360528760865065206052815021506520
private theorem box30328_3_gram257_checked : box30328_3_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram256_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram257_run (by decide +kernel)

private def box30328_3_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram256_right.bind (run row30328Orientation.signs 10 0x60b8b076b0858675807387606052652060526520))).map Grid.toRows)
private def box30328_3_gram258_run0 : Option (Grid 12) := box30328_3_gram258_run0Rows.map Grid.ofRows
private theorem box30328_3_gram258_run0_eq : (box30328_3_gram256_right.bind (run row30328Orientation.signs 10 0x60b8b076b0858675807387606052652060526520)) = box30328_3_gram258_run0 := by decide +kernel

private theorem box30328_3_gram258_run : box30328_3_gram256_right.bind (run row30328Orientation.signs 10 0x60b8b076b0858675807387606052652060526520) = box30328_3_gram258_run0 :=
  box30328_3_gram258_run0_eq

def box30328_3_gram258 : Tree 12 := .close 10 0x60b8b076b0858675807387606052652060526520
private theorem box30328_3_gram258_checked : box30328_3_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram256_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram258_run (by decide +kernel)

def box30328_3_gram256 : Tree 12 := .split 7 0x8073605265b7b2a687b5a6b5ba75 0 5 (180863021787637) box30328_3_gram257 box30328_3_gram258
private theorem box30328_3_gram256_checked : box30328_3_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram255_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram256_run box30328_3_gram256_left_eq box30328_3_gram256_right_eq box30328_3_gram257_checked box30328_3_gram258_checked

private def box30328_3_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram255_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_3_gram259_run0 : Option (Grid 12) := box30328_3_gram259_run0Rows.map Grid.ofRows
private theorem box30328_3_gram259_run0_eq : (box30328_3_gram255_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_3_gram259_run0 := by decide +kernel

private theorem box30328_3_gram259_run : box30328_3_gram255_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_3_gram259_run0 :=
  box30328_3_gram259_run0_eq

def box30328_3_gram259 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_3_gram259_checked : box30328_3_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram255_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram259_run (by decide +kernel)

def box30328_3_gram255 : Tree 12 := .split 0 0x0 5 7 (-70715930272099) box30328_3_gram256 box30328_3_gram259
private theorem box30328_3_gram255_checked : box30328_3_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram255_run box30328_3_gram255_left_eq box30328_3_gram255_right_eq box30328_3_gram256_checked box30328_3_gram259_checked

private def box30328_3_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram254_right.bind (run row30328Orientation.signs 14 0xa27332a0a370a320a07332a0a320a073a37232a072a6a073a6727230))).map Grid.toRows)
private def box30328_3_gram260_run0 : Option (Grid 12) := box30328_3_gram260_run0Rows.map Grid.ofRows
private theorem box30328_3_gram260_run0_eq : (box30328_3_gram254_right.bind (run row30328Orientation.signs 14 0xa27332a0a370a320a07332a0a320a073a37232a072a6a073a6727230)) = box30328_3_gram260_run0 := by decide +kernel

private theorem box30328_3_gram260_run : box30328_3_gram254_right.bind (run row30328Orientation.signs 14 0xa27332a0a370a320a07332a0a320a073a37232a072a6a073a6727230) = box30328_3_gram260_run0 :=
  box30328_3_gram260_run0_eq

def box30328_3_gram260 : Tree 12 := .close 14 0xa27332a0a370a320a07332a0a320a073a37232a072a6a073a6727230
private theorem box30328_3_gram260_checked : box30328_3_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram254_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram260_run (by decide +kernel)

def box30328_3_gram254 : Tree 12 := .split 1 0xa052 0 7 (157199288622896) box30328_3_gram255 box30328_3_gram260
private theorem box30328_3_gram254_checked : box30328_3_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram246_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram254_run box30328_3_gram254_left_eq box30328_3_gram254_right_eq box30328_3_gram255_checked box30328_3_gram260_checked

def box30328_3_gram246 : Tree 12 := .split 7 0xa3b772a6a6b5ba7575a665b765a7 0 5 (157199288622896) box30328_3_gram247 box30328_3_gram254
theorem box30328_3_gram246_checked : box30328_3_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram190_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram246_run box30328_3_gram246_left_eq box30328_3_gram246_right_eq box30328_3_gram247_checked box30328_3_gram254_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
