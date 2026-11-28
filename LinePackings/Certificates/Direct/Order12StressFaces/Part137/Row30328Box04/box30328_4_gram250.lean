module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_4_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram192_right.bind (run row30328Orientation.signs 5 0x72a6a6b7a3b765a7ba75))).map Grid.toRows)
private def box30328_4_gram250_run0 : Option (Grid 12) := box30328_4_gram250_run0Rows.map Grid.ofRows
private theorem box30328_4_gram250_run0_eq : (box30328_4_gram192_right.bind (run row30328Orientation.signs 5 0x72a6a6b7a3b765a7ba75)) = box30328_4_gram250_run0 := by decide +kernel

private theorem box30328_4_gram250_run : box30328_4_gram192_right.bind (run row30328Orientation.signs 5 0x72a6a6b7a3b765a7ba75) = box30328_4_gram250_run0 :=
  box30328_4_gram250_run0_eq

private def box30328_4_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram250_run0 0 0 0 5 (157471987160355) false).map Grid.toRows)
private def box30328_4_gram250_left : Option (Grid 12) := box30328_4_gram250_leftRows.map Grid.ofRows
private theorem box30328_4_gram250_left_eq : splitChild? row30328Orientation.signs box30328_4_gram250_run0 0 0 0 5 (157471987160355) false = box30328_4_gram250_left := by decide +kernel

private def box30328_4_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram250_run0 0 0 0 5 (157471987160355) true).map Grid.toRows)
private def box30328_4_gram250_right : Option (Grid 12) := box30328_4_gram250_rightRows.map Grid.ofRows
private theorem box30328_4_gram250_right_eq : splitChild? row30328Orientation.signs box30328_4_gram250_run0 0 0 0 5 (157471987160355) true = box30328_4_gram250_right := by decide +kernel

private theorem box30328_4_gram251_run : box30328_4_gram250_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram250_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram250_left

private def box30328_4_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram250_left 0 0 0 7 (157471987160355) false).map Grid.toRows)
private def box30328_4_gram251_left : Option (Grid 12) := box30328_4_gram251_leftRows.map Grid.ofRows
private theorem box30328_4_gram251_left_eq : splitChild? row30328Orientation.signs box30328_4_gram250_left 0 0 0 7 (157471987160355) false = box30328_4_gram251_left := by decide +kernel

private def box30328_4_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram250_left 0 0 0 7 (157471987160355) true).map Grid.toRows)
private def box30328_4_gram251_right : Option (Grid 12) := box30328_4_gram251_rightRows.map Grid.ofRows
private theorem box30328_4_gram251_right_eq : splitChild? row30328Orientation.signs box30328_4_gram250_left 0 0 0 7 (157471987160355) true = box30328_4_gram251_right := by decide +kernel

private theorem box30328_4_gram252_run : box30328_4_gram251_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram251_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram251_left

private def box30328_4_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram251_left 0 0 5 7 (-71464558360759) false).map Grid.toRows)
private def box30328_4_gram252_left : Option (Grid 12) := box30328_4_gram252_leftRows.map Grid.ofRows
private theorem box30328_4_gram252_left_eq : splitChild? row30328Orientation.signs box30328_4_gram251_left 0 0 5 7 (-71464558360759) false = box30328_4_gram252_left := by decide +kernel

private def box30328_4_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram251_left 0 0 5 7 (-71464558360759) true).map Grid.toRows)
private def box30328_4_gram252_right : Option (Grid 12) := box30328_4_gram252_rightRows.map Grid.ofRows
private theorem box30328_4_gram252_right_eq : splitChild? row30328Orientation.signs box30328_4_gram251_left 0 0 5 7 (-71464558360759) true = box30328_4_gram252_right := by decide +kernel

private def box30328_4_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram252_left.bind (run row30328Orientation.signs 7 0xb2a680736052a6b765b787b5ba75))).map Grid.toRows)
private def box30328_4_gram253_run0 : Option (Grid 12) := box30328_4_gram253_run0Rows.map Grid.ofRows
private theorem box30328_4_gram253_run0_eq : (box30328_4_gram252_left.bind (run row30328Orientation.signs 7 0xb2a680736052a6b765b787b5ba75)) = box30328_4_gram253_run0 := by decide +kernel

private theorem box30328_4_gram253_run : box30328_4_gram252_left.bind (run row30328Orientation.signs 7 0xb2a680736052a6b765b787b5ba75) = box30328_4_gram253_run0 :=
  box30328_4_gram253_run0_eq

private def box30328_4_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram253_run0 0 0 0 5 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram253_left : Option (Grid 12) := box30328_4_gram253_leftRows.map Grid.ofRows
private theorem box30328_4_gram253_left_eq : splitChild? row30328Orientation.signs box30328_4_gram253_run0 0 0 0 5 (133852244287610) false = box30328_4_gram253_left := by decide +kernel

private def box30328_4_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram253_run0 0 0 0 5 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram253_right : Option (Grid 12) := box30328_4_gram253_rightRows.map Grid.ofRows
private theorem box30328_4_gram253_right_eq : splitChild? row30328Orientation.signs box30328_4_gram253_run0 0 0 0 5 (133852244287610) true = box30328_4_gram253_right := by decide +kernel

private def box30328_4_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram253_left.bind (run row30328Orientation.signs 16 0x8075708380528570873082b6b285805282508230321082b63180865081502150))).map Grid.toRows)
private def box30328_4_gram254_run0 : Option (Grid 12) := box30328_4_gram254_run0Rows.map Grid.ofRows
private theorem box30328_4_gram254_run0_eq : (box30328_4_gram253_left.bind (run row30328Orientation.signs 16 0x8075708380528570873082b6b285805282508230321082b63180865081502150)) = box30328_4_gram254_run0 := by decide +kernel

private theorem box30328_4_gram254_run : box30328_4_gram253_left.bind (run row30328Orientation.signs 16 0x8075708380528570873082b6b285805282508230321082b63180865081502150) = box30328_4_gram254_run0 :=
  box30328_4_gram254_run0_eq

def box30328_4_gram254 : Tree 12 := .close 16 0x8075708380528570873082b6b285805282508230321082b63180865081502150
private theorem box30328_4_gram254_checked : box30328_4_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram253_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram254_run (by decide +kernel)

private def box30328_4_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram253_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150))).map Grid.toRows)
private def box30328_4_gram255_run0 : Option (Grid 12) := box30328_4_gram255_run0Rows.map Grid.ofRows
private theorem box30328_4_gram255_run0_eq : (box30328_4_gram253_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150)) = box30328_4_gram255_run0 := by decide +kernel

private theorem box30328_4_gram255_run : box30328_4_gram253_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150) = box30328_4_gram255_run0 :=
  box30328_4_gram255_run0_eq

def box30328_4_gram255 : Tree 12 := .close 9 0x807380528760821082b66052865081502150
private theorem box30328_4_gram255_checked : box30328_4_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram253_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram255_run (by decide +kernel)

def box30328_4_gram253 : Tree 12 := .split 7 0xb2a680736052a6b765b787b5ba75 0 5 (133852244287610) box30328_4_gram254 box30328_4_gram255
private theorem box30328_4_gram253_checked : box30328_4_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram252_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram253_run box30328_4_gram253_left_eq box30328_4_gram253_right_eq box30328_4_gram254_checked box30328_4_gram255_checked

private def box30328_4_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram252_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_4_gram256_run0 : Option (Grid 12) := box30328_4_gram256_run0Rows.map Grid.ofRows
private theorem box30328_4_gram256_run0_eq : (box30328_4_gram252_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_4_gram256_run0 := by decide +kernel

private theorem box30328_4_gram256_run : box30328_4_gram252_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_4_gram256_run0 :=
  box30328_4_gram256_run0_eq

def box30328_4_gram256 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_4_gram256_checked : box30328_4_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram252_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram256_run (by decide +kernel)

def box30328_4_gram252 : Tree 12 := .split 0 0x0 5 7 (-71464558360759) box30328_4_gram253 box30328_4_gram256
private theorem box30328_4_gram252_checked : box30328_4_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram251_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram252_run box30328_4_gram252_left_eq box30328_4_gram252_right_eq box30328_4_gram253_checked box30328_4_gram256_checked

private def box30328_4_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram251_right.bind (run row30328Orientation.signs 22 0xa27332707230a32032a7a073a372a32072a6a073a672a3723270a32072a6a073a672a372327072a6a6727230))).map Grid.toRows)
private def box30328_4_gram257_run0 : Option (Grid 12) := box30328_4_gram257_run0Rows.map Grid.ofRows
private theorem box30328_4_gram257_run0_eq : (box30328_4_gram251_right.bind (run row30328Orientation.signs 22 0xa27332707230a32032a7a073a372a32072a6a073a672a3723270a32072a6a073a672a372327072a6a6727230)) = box30328_4_gram257_run0 := by decide +kernel

private theorem box30328_4_gram257_run : box30328_4_gram251_right.bind (run row30328Orientation.signs 22 0xa27332707230a32032a7a073a372a32072a6a073a672a3723270a32072a6a073a672a372327072a6a6727230) = box30328_4_gram257_run0 :=
  box30328_4_gram257_run0_eq

def box30328_4_gram257 : Tree 12 := .close 22 0xa27332707230a32032a7a073a372a32072a6a073a672a3723270a32072a6a073a672a372327072a6a6727230
private theorem box30328_4_gram257_checked : box30328_4_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram251_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram257_run (by decide +kernel)

def box30328_4_gram251 : Tree 12 := .split 0 0x0 0 7 (157471987160355) box30328_4_gram252 box30328_4_gram257
private theorem box30328_4_gram251_checked : box30328_4_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram250_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram251_run box30328_4_gram251_left_eq box30328_4_gram251_right_eq box30328_4_gram252_checked box30328_4_gram257_checked

private def box30328_4_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram250_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_4_gram258_run0 : Option (Grid 12) := box30328_4_gram258_run0Rows.map Grid.ofRows
private theorem box30328_4_gram258_run0_eq : (box30328_4_gram250_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_4_gram258_run0 := by decide +kernel

private theorem box30328_4_gram258_run : box30328_4_gram250_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_4_gram258_run0 :=
  box30328_4_gram258_run0_eq

private def box30328_4_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram258_run0 0 0 0 7 (157471987160355) false).map Grid.toRows)
private def box30328_4_gram258_left : Option (Grid 12) := box30328_4_gram258_leftRows.map Grid.ofRows
private theorem box30328_4_gram258_left_eq : splitChild? row30328Orientation.signs box30328_4_gram258_run0 0 0 0 7 (157471987160355) false = box30328_4_gram258_left := by decide +kernel

private def box30328_4_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram258_run0 0 0 0 7 (157471987160355) true).map Grid.toRows)
private def box30328_4_gram258_right : Option (Grid 12) := box30328_4_gram258_rightRows.map Grid.ofRows
private theorem box30328_4_gram258_right_eq : splitChild? row30328Orientation.signs box30328_4_gram258_run0 0 0 0 7 (157471987160355) true = box30328_4_gram258_right := by decide +kernel

private theorem box30328_4_gram259_run : box30328_4_gram258_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram258_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram258_left

private def box30328_4_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram258_left 0 0 5 7 (-71464558360759) false).map Grid.toRows)
private def box30328_4_gram259_left : Option (Grid 12) := box30328_4_gram259_leftRows.map Grid.ofRows
private theorem box30328_4_gram259_left_eq : splitChild? row30328Orientation.signs box30328_4_gram258_left 0 0 5 7 (-71464558360759) false = box30328_4_gram259_left := by decide +kernel

private def box30328_4_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram258_left 0 0 5 7 (-71464558360759) true).map Grid.toRows)
private def box30328_4_gram259_right : Option (Grid 12) := box30328_4_gram259_rightRows.map Grid.ofRows
private theorem box30328_4_gram259_right_eq : splitChild? row30328Orientation.signs box30328_4_gram258_left 0 0 5 7 (-71464558360759) true = box30328_4_gram259_right := by decide +kernel

private def box30328_4_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram259_left.bind (run row30328Orientation.signs 6 0x8073605265b7b2a687b5ba75))).map Grid.toRows)
private def box30328_4_gram260_run0 : Option (Grid 12) := box30328_4_gram260_run0Rows.map Grid.ofRows
private theorem box30328_4_gram260_run0_eq : (box30328_4_gram259_left.bind (run row30328Orientation.signs 6 0x8073605265b7b2a687b5ba75)) = box30328_4_gram260_run0 := by decide +kernel

private theorem box30328_4_gram260_run : box30328_4_gram259_left.bind (run row30328Orientation.signs 6 0x8073605265b7b2a687b5ba75) = box30328_4_gram260_run0 :=
  box30328_4_gram260_run0_eq

private def box30328_4_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram260_run0 0 0 0 5 (181091730033100) false).map Grid.toRows)
private def box30328_4_gram260_left : Option (Grid 12) := box30328_4_gram260_leftRows.map Grid.ofRows
private theorem box30328_4_gram260_left_eq : splitChild? row30328Orientation.signs box30328_4_gram260_run0 0 0 0 5 (181091730033100) false = box30328_4_gram260_left := by decide +kernel

private def box30328_4_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram260_run0 0 0 0 5 (181091730033100) true).map Grid.toRows)
private def box30328_4_gram260_right : Option (Grid 12) := box30328_4_gram260_rightRows.map Grid.ofRows
private theorem box30328_4_gram260_right_eq : splitChild? row30328Orientation.signs box30328_4_gram260_run0 0 0 0 5 (181091730033100) true = box30328_4_gram260_right := by decide +kernel

private def box30328_4_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram260_left.bind (run row30328Orientation.signs 16 0x8260865082506520821060b882b6b076b0858073605287608650652060522150))).map Grid.toRows)
private def box30328_4_gram261_run0 : Option (Grid 12) := box30328_4_gram261_run0Rows.map Grid.ofRows
private theorem box30328_4_gram261_run0_eq : (box30328_4_gram260_left.bind (run row30328Orientation.signs 16 0x8260865082506520821060b882b6b076b0858073605287608650652060522150)) = box30328_4_gram261_run0 := by decide +kernel

private theorem box30328_4_gram261_run : box30328_4_gram260_left.bind (run row30328Orientation.signs 16 0x8260865082506520821060b882b6b076b0858073605287608650652060522150) = box30328_4_gram261_run0 :=
  box30328_4_gram261_run0_eq

def box30328_4_gram261 : Tree 12 := .close 16 0x8260865082506520821060b882b6b076b0858073605287608650652060522150
private theorem box30328_4_gram261_checked : box30328_4_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram260_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram261_run (by decide +kernel)

private def box30328_4_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram260_right.bind (run row30328Orientation.signs 11 0x60b8b076b08580736052876086758765652060526520))).map Grid.toRows)
private def box30328_4_gram262_run0 : Option (Grid 12) := box30328_4_gram262_run0Rows.map Grid.ofRows
private theorem box30328_4_gram262_run0_eq : (box30328_4_gram260_right.bind (run row30328Orientation.signs 11 0x60b8b076b08580736052876086758765652060526520)) = box30328_4_gram262_run0 := by decide +kernel

private theorem box30328_4_gram262_run : box30328_4_gram260_right.bind (run row30328Orientation.signs 11 0x60b8b076b08580736052876086758765652060526520) = box30328_4_gram262_run0 :=
  box30328_4_gram262_run0_eq

def box30328_4_gram262 : Tree 12 := .close 11 0x60b8b076b08580736052876086758765652060526520
private theorem box30328_4_gram262_checked : box30328_4_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram260_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram262_run (by decide +kernel)

def box30328_4_gram260 : Tree 12 := .split 6 0x8073605265b7b2a687b5ba75 0 5 (181091730033100) box30328_4_gram261 box30328_4_gram262
private theorem box30328_4_gram260_checked : box30328_4_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram259_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram260_run box30328_4_gram260_left_eq box30328_4_gram260_right_eq box30328_4_gram261_checked box30328_4_gram262_checked

private def box30328_4_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram259_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_4_gram263_run0 : Option (Grid 12) := box30328_4_gram263_run0Rows.map Grid.ofRows
private theorem box30328_4_gram263_run0_eq : (box30328_4_gram259_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_4_gram263_run0 := by decide +kernel

private theorem box30328_4_gram263_run : box30328_4_gram259_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_4_gram263_run0 :=
  box30328_4_gram263_run0_eq

def box30328_4_gram263 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_4_gram263_checked : box30328_4_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram259_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram263_run (by decide +kernel)

def box30328_4_gram259 : Tree 12 := .split 0 0x0 5 7 (-71464558360759) box30328_4_gram260 box30328_4_gram263
private theorem box30328_4_gram259_checked : box30328_4_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram258_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram259_run box30328_4_gram259_left_eq box30328_4_gram259_right_eq box30328_4_gram260_checked box30328_4_gram263_checked

private def box30328_4_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram258_right.bind (run row30328Orientation.signs 15 0xa073a32032a7a37232a0a32072a6a073a672a37232a072a6a073a6727230))).map Grid.toRows)
private def box30328_4_gram264_run0 : Option (Grid 12) := box30328_4_gram264_run0Rows.map Grid.ofRows
private theorem box30328_4_gram264_run0_eq : (box30328_4_gram258_right.bind (run row30328Orientation.signs 15 0xa073a32032a7a37232a0a32072a6a073a672a37232a072a6a073a6727230)) = box30328_4_gram264_run0 := by decide +kernel

private theorem box30328_4_gram264_run : box30328_4_gram258_right.bind (run row30328Orientation.signs 15 0xa073a32032a7a37232a0a32072a6a073a672a37232a072a6a073a6727230) = box30328_4_gram264_run0 :=
  box30328_4_gram264_run0_eq

def box30328_4_gram264 : Tree 12 := .close 15 0xa073a32032a7a37232a0a32072a6a073a672a37232a072a6a073a6727230
private theorem box30328_4_gram264_checked : box30328_4_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram258_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram264_run (by decide +kernel)

def box30328_4_gram258 : Tree 12 := .split 1 0xa052 0 7 (157471987160355) box30328_4_gram259 box30328_4_gram264
private theorem box30328_4_gram258_checked : box30328_4_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram250_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram258_run box30328_4_gram258_left_eq box30328_4_gram258_right_eq box30328_4_gram259_checked box30328_4_gram264_checked

def box30328_4_gram250 : Tree 12 := .split 5 0x72a6a6b7a3b765a7ba75 0 5 (157471987160355) box30328_4_gram251 box30328_4_gram258
theorem box30328_4_gram250_checked : box30328_4_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram192_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram250_run box30328_4_gram250_left_eq box30328_4_gram250_right_eq box30328_4_gram251_checked box30328_4_gram258_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
