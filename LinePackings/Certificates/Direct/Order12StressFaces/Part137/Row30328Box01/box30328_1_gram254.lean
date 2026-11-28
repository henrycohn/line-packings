module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_1_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram194_right.bind (run row30328Orientation.signs 7 0xa3b787b5a6b5ba7575a665b765a7))).map Grid.toRows)
private def box30328_1_gram254_run0 : Option (Grid 12) := box30328_1_gram254_run0Rows.map Grid.ofRows
private theorem box30328_1_gram254_run0_eq : (box30328_1_gram194_right.bind (run row30328Orientation.signs 7 0xa3b787b5a6b5ba7575a665b765a7)) = box30328_1_gram254_run0 := by decide +kernel

private theorem box30328_1_gram254_run : box30328_1_gram194_right.bind (run row30328Orientation.signs 7 0xa3b787b5a6b5ba7575a665b765a7) = box30328_1_gram254_run0 :=
  box30328_1_gram254_run0_eq

private def box30328_1_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram254_run0 0 0 0 5 (156654255211450) false).map Grid.toRows)
private def box30328_1_gram254_left : Option (Grid 12) := box30328_1_gram254_leftRows.map Grid.ofRows
private theorem box30328_1_gram254_left_eq : splitChild? row30328Orientation.signs box30328_1_gram254_run0 0 0 0 5 (156654255211450) false = box30328_1_gram254_left := by decide +kernel

private def box30328_1_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram254_run0 0 0 0 5 (156654255211450) true).map Grid.toRows)
private def box30328_1_gram254_right : Option (Grid 12) := box30328_1_gram254_rightRows.map Grid.ofRows
private theorem box30328_1_gram254_right_eq : splitChild? row30328Orientation.signs box30328_1_gram254_run0 0 0 0 5 (156654255211450) true = box30328_1_gram254_right := by decide +kernel

private def box30328_1_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram254_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_1_gram255_run0 : Option (Grid 12) := box30328_1_gram255_run0Rows.map Grid.ofRows
private theorem box30328_1_gram255_run0_eq : (box30328_1_gram254_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_1_gram255_run0 := by decide +kernel

private theorem box30328_1_gram255_run : box30328_1_gram254_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_1_gram255_run0 :=
  box30328_1_gram255_run0_eq

private def box30328_1_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram255_run0 0 0 0 7 (156654255211450) false).map Grid.toRows)
private def box30328_1_gram255_left : Option (Grid 12) := box30328_1_gram255_leftRows.map Grid.ofRows
private theorem box30328_1_gram255_left_eq : splitChild? row30328Orientation.signs box30328_1_gram255_run0 0 0 0 7 (156654255211450) false = box30328_1_gram255_left := by decide +kernel

private def box30328_1_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram255_run0 0 0 0 7 (156654255211450) true).map Grid.toRows)
private def box30328_1_gram255_right : Option (Grid 12) := box30328_1_gram255_rightRows.map Grid.ofRows
private theorem box30328_1_gram255_right_eq : splitChild? row30328Orientation.signs box30328_1_gram255_run0 0 0 0 7 (156654255211450) true = box30328_1_gram255_right := by decide +kernel

private theorem box30328_1_gram256_run : box30328_1_gram255_left.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram255_left :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram255_left

private def box30328_1_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram255_left 0 0 5 7 (-69238149619916) false).map Grid.toRows)
private def box30328_1_gram256_left : Option (Grid 12) := box30328_1_gram256_leftRows.map Grid.ofRows
private theorem box30328_1_gram256_left_eq : splitChild? row30328Orientation.signs box30328_1_gram255_left 0 0 5 7 (-69238149619916) false = box30328_1_gram256_left := by decide +kernel

private def box30328_1_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram255_left 0 0 5 7 (-69238149619916) true).map Grid.toRows)
private def box30328_1_gram256_right : Option (Grid 12) := box30328_1_gram256_rightRows.map Grid.ofRows
private theorem box30328_1_gram256_right_eq : splitChild? row30328Orientation.signs box30328_1_gram255_left 0 0 5 7 (-69238149619916) true = box30328_1_gram256_right := by decide +kernel

private def box30328_1_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram256_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_1_gram257_run0 : Option (Grid 12) := box30328_1_gram257_run0Rows.map Grid.ofRows
private theorem box30328_1_gram257_run0_eq : (box30328_1_gram256_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75)) = box30328_1_gram257_run0 := by decide +kernel

private theorem box30328_1_gram257_run : box30328_1_gram256_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75) = box30328_1_gram257_run0 :=
  box30328_1_gram257_run0_eq

private def box30328_1_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram257_run0 0 0 0 5 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram257_left : Option (Grid 12) := box30328_1_gram257_leftRows.map Grid.ofRows
private theorem box30328_1_gram257_left_eq : splitChild? row30328Orientation.signs box30328_1_gram257_run0 0 0 0 5 (132902723294452) false = box30328_1_gram257_left := by decide +kernel

private def box30328_1_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram257_run0 0 0 0 5 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram257_right : Option (Grid 12) := box30328_1_gram257_rightRows.map Grid.ofRows
private theorem box30328_1_gram257_right_eq : splitChild? row30328Orientation.signs box30328_1_gram257_run0 0 0 0 5 (132902723294452) true = box30328_1_gram257_right := by decide +kernel

private def box30328_1_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram257_left.bind (run row30328Orientation.signs 8 0x8650652060b8b0838073b05287508650))).map Grid.toRows)
private def box30328_1_gram258_run0 : Option (Grid 12) := box30328_1_gram258_run0Rows.map Grid.ofRows
private theorem box30328_1_gram258_run0_eq : (box30328_1_gram257_left.bind (run row30328Orientation.signs 8 0x8650652060b8b0838073b05287508650)) = box30328_1_gram258_run0 := by decide +kernel

private theorem box30328_1_gram258_run : box30328_1_gram257_left.bind (run row30328Orientation.signs 8 0x8650652060b8b0838073b05287508650) = box30328_1_gram258_run0 :=
  box30328_1_gram258_run0_eq

def box30328_1_gram258 : Tree 12 := .close 8 0x8650652060b8b0838073b05287508650
private theorem box30328_1_gram258_checked : box30328_1_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram257_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram258_run (by decide +kernel)

private def box30328_1_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram257_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150))).map Grid.toRows)
private def box30328_1_gram259_run0 : Option (Grid 12) := box30328_1_gram259_run0Rows.map Grid.ofRows
private theorem box30328_1_gram259_run0_eq : (box30328_1_gram257_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150)) = box30328_1_gram259_run0 := by decide +kernel

private theorem box30328_1_gram259_run : box30328_1_gram257_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150) = box30328_1_gram259_run0 :=
  box30328_1_gram259_run0_eq

def box30328_1_gram259 : Tree 12 := .close 9 0x807380528760821082b66052865081502150
private theorem box30328_1_gram259_checked : box30328_1_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram257_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram259_run (by decide +kernel)

def box30328_1_gram257 : Tree 12 := .split 8 0xb2a680736052a6b765b7b3a787b5ba75 0 5 (132902723294452) box30328_1_gram258 box30328_1_gram259
private theorem box30328_1_gram257_checked : box30328_1_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram256_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram257_run box30328_1_gram257_left_eq box30328_1_gram257_right_eq box30328_1_gram258_checked box30328_1_gram259_checked

private def box30328_1_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram256_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_1_gram260_run0 : Option (Grid 12) := box30328_1_gram260_run0Rows.map Grid.ofRows
private theorem box30328_1_gram260_run0_eq : (box30328_1_gram256_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_1_gram260_run0 := by decide +kernel

private theorem box30328_1_gram260_run : box30328_1_gram256_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_1_gram260_run0 :=
  box30328_1_gram260_run0_eq

def box30328_1_gram260 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_1_gram260_checked : box30328_1_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram256_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram260_run (by decide +kernel)

def box30328_1_gram256 : Tree 12 := .split 0 0x0 5 7 (-69238149619916) box30328_1_gram257 box30328_1_gram260
private theorem box30328_1_gram256_checked : box30328_1_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram255_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram256_run box30328_1_gram256_left_eq box30328_1_gram256_right_eq box30328_1_gram257_checked box30328_1_gram260_checked

private def box30328_1_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram255_right.bind (run row30328Orientation.signs 5 0x72a68073873080737230))).map Grid.toRows)
private def box30328_1_gram261_run0 : Option (Grid 12) := box30328_1_gram261_run0Rows.map Grid.ofRows
private theorem box30328_1_gram261_run0_eq : (box30328_1_gram255_right.bind (run row30328Orientation.signs 5 0x72a68073873080737230)) = box30328_1_gram261_run0 := by decide +kernel

private theorem box30328_1_gram261_run : box30328_1_gram255_right.bind (run row30328Orientation.signs 5 0x72a68073873080737230) = box30328_1_gram261_run0 :=
  box30328_1_gram261_run0_eq

private def box30328_1_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram261_run0 0 0 5 7 (-69238149619916) false).map Grid.toRows)
private def box30328_1_gram261_left : Option (Grid 12) := box30328_1_gram261_leftRows.map Grid.ofRows
private theorem box30328_1_gram261_left_eq : splitChild? row30328Orientation.signs box30328_1_gram261_run0 0 0 5 7 (-69238149619916) false = box30328_1_gram261_left := by decide +kernel

private def box30328_1_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram261_run0 0 0 5 7 (-69238149619916) true).map Grid.toRows)
private def box30328_1_gram261_right : Option (Grid 12) := box30328_1_gram261_rightRows.map Grid.ofRows
private theorem box30328_1_gram261_right_eq : splitChild? row30328Orientation.signs box30328_1_gram261_run0 0 0 5 7 (-69238149619916) true = box30328_1_gram261_right := by decide +kernel

private def box30328_1_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram261_left.bind (run row30328Orientation.signs 16 0x763063b8b3878650873080526052823065b7b3a782b6b2a6a6b5ba7532708650))).map Grid.toRows)
private def box30328_1_gram262_run0 : Option (Grid 12) := box30328_1_gram262_run0Rows.map Grid.ofRows
private theorem box30328_1_gram262_run0_eq : (box30328_1_gram261_left.bind (run row30328Orientation.signs 16 0x763063b8b3878650873080526052823065b7b3a782b6b2a6a6b5ba7532708650)) = box30328_1_gram262_run0 := by decide +kernel

private theorem box30328_1_gram262_run : box30328_1_gram261_left.bind (run row30328Orientation.signs 16 0x763063b8b3878650873080526052823065b7b3a782b6b2a6a6b5ba7532708650) = box30328_1_gram262_run0 :=
  box30328_1_gram262_run0_eq

def box30328_1_gram262 : Tree 12 := .close 16 0x763063b8b3878650873080526052823065b7b3a782b6b2a6a6b5ba7532708650
private theorem box30328_1_gram262_checked : box30328_1_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram261_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram262_run (by decide +kernel)

private def box30328_1_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram261_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_1_gram263_run0 : Option (Grid 12) := box30328_1_gram263_run0Rows.map Grid.ofRows
private theorem box30328_1_gram263_run0_eq : (box30328_1_gram261_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_1_gram263_run0 := by decide +kernel

private theorem box30328_1_gram263_run : box30328_1_gram261_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_1_gram263_run0 :=
  box30328_1_gram263_run0_eq

def box30328_1_gram263 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_1_gram263_checked : box30328_1_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram261_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram263_run (by decide +kernel)

def box30328_1_gram261 : Tree 12 := .split 5 0x72a68073873080737230 5 7 (-69238149619916) box30328_1_gram262 box30328_1_gram263
private theorem box30328_1_gram261_checked : box30328_1_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram255_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram261_run box30328_1_gram261_left_eq box30328_1_gram261_right_eq box30328_1_gram262_checked box30328_1_gram263_checked

def box30328_1_gram255 : Tree 12 := .split 1 0x6052 0 7 (156654255211450) box30328_1_gram256 box30328_1_gram261
private theorem box30328_1_gram255_checked : box30328_1_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram255_run box30328_1_gram255_left_eq box30328_1_gram255_right_eq box30328_1_gram256_checked box30328_1_gram261_checked

private def box30328_1_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram254_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_1_gram264_run0 : Option (Grid 12) := box30328_1_gram264_run0Rows.map Grid.ofRows
private theorem box30328_1_gram264_run0_eq : (box30328_1_gram254_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_1_gram264_run0 := by decide +kernel

private theorem box30328_1_gram264_run : box30328_1_gram254_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_1_gram264_run0 :=
  box30328_1_gram264_run0_eq

private def box30328_1_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram264_run0 0 0 0 7 (156654255211450) false).map Grid.toRows)
private def box30328_1_gram264_left : Option (Grid 12) := box30328_1_gram264_leftRows.map Grid.ofRows
private theorem box30328_1_gram264_left_eq : splitChild? row30328Orientation.signs box30328_1_gram264_run0 0 0 0 7 (156654255211450) false = box30328_1_gram264_left := by decide +kernel

private def box30328_1_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram264_run0 0 0 0 7 (156654255211450) true).map Grid.toRows)
private def box30328_1_gram264_right : Option (Grid 12) := box30328_1_gram264_rightRows.map Grid.ofRows
private theorem box30328_1_gram264_right_eq : splitChild? row30328Orientation.signs box30328_1_gram264_run0 0 0 0 7 (156654255211450) true = box30328_1_gram264_right := by decide +kernel

private theorem box30328_1_gram265_run : box30328_1_gram264_left.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram264_left :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram264_left

private def box30328_1_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram264_left 0 0 5 7 (-69238149619916) false).map Grid.toRows)
private def box30328_1_gram265_left : Option (Grid 12) := box30328_1_gram265_leftRows.map Grid.ofRows
private theorem box30328_1_gram265_left_eq : splitChild? row30328Orientation.signs box30328_1_gram264_left 0 0 5 7 (-69238149619916) false = box30328_1_gram265_left := by decide +kernel

private def box30328_1_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram264_left 0 0 5 7 (-69238149619916) true).map Grid.toRows)
private def box30328_1_gram265_right : Option (Grid 12) := box30328_1_gram265_rightRows.map Grid.ofRows
private theorem box30328_1_gram265_right_eq : splitChild? row30328Orientation.signs box30328_1_gram264_left 0 0 5 7 (-69238149619916) true = box30328_1_gram265_right := by decide +kernel

private def box30328_1_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram265_left.bind (run row30328Orientation.signs 3 0x8073605265b7))).map Grid.toRows)
private def box30328_1_gram266_run0 : Option (Grid 12) := box30328_1_gram266_run0Rows.map Grid.ofRows
private theorem box30328_1_gram266_run0_eq : (box30328_1_gram265_left.bind (run row30328Orientation.signs 3 0x8073605265b7)) = box30328_1_gram266_run0 := by decide +kernel

private theorem box30328_1_gram266_run : box30328_1_gram265_left.bind (run row30328Orientation.signs 3 0x8073605265b7) = box30328_1_gram266_run0 :=
  box30328_1_gram266_run0_eq

private def box30328_1_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram266_run0 0 0 0 5 (180405787128448) false).map Grid.toRows)
private def box30328_1_gram266_left : Option (Grid 12) := box30328_1_gram266_leftRows.map Grid.ofRows
private theorem box30328_1_gram266_left_eq : splitChild? row30328Orientation.signs box30328_1_gram266_run0 0 0 0 5 (180405787128448) false = box30328_1_gram266_left := by decide +kernel

private def box30328_1_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram266_run0 0 0 0 5 (180405787128448) true).map Grid.toRows)
private def box30328_1_gram266_right : Option (Grid 12) := box30328_1_gram266_rightRows.map Grid.ofRows
private theorem box30328_1_gram266_right_eq : splitChild? row30328Orientation.signs box30328_1_gram266_run0 0 0 0 5 (180405787128448) true = box30328_1_gram266_right := by decide +kernel

private def box30328_1_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram266_left.bind (run row30328Orientation.signs 10 0x60b880b6b076b085807360528760865065206052))).map Grid.toRows)
private def box30328_1_gram267_run0 : Option (Grid 12) := box30328_1_gram267_run0Rows.map Grid.ofRows
private theorem box30328_1_gram267_run0_eq : (box30328_1_gram266_left.bind (run row30328Orientation.signs 10 0x60b880b6b076b085807360528760865065206052)) = box30328_1_gram267_run0 := by decide +kernel

private theorem box30328_1_gram267_run : box30328_1_gram266_left.bind (run row30328Orientation.signs 10 0x60b880b6b076b085807360528760865065206052) = box30328_1_gram267_run0 :=
  box30328_1_gram267_run0_eq

def box30328_1_gram267 : Tree 12 := .close 10 0x60b880b6b076b085807360528760865065206052
private theorem box30328_1_gram267_checked : box30328_1_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram266_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram267_run (by decide +kernel)

private def box30328_1_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram266_right.bind (run row30328Orientation.signs 8 0x60b8b076b08586758073876060526520))).map Grid.toRows)
private def box30328_1_gram268_run0 : Option (Grid 12) := box30328_1_gram268_run0Rows.map Grid.ofRows
private theorem box30328_1_gram268_run0_eq : (box30328_1_gram266_right.bind (run row30328Orientation.signs 8 0x60b8b076b08586758073876060526520)) = box30328_1_gram268_run0 := by decide +kernel

private theorem box30328_1_gram268_run : box30328_1_gram266_right.bind (run row30328Orientation.signs 8 0x60b8b076b08586758073876060526520) = box30328_1_gram268_run0 :=
  box30328_1_gram268_run0_eq

def box30328_1_gram268 : Tree 12 := .close 8 0x60b8b076b08586758073876060526520
private theorem box30328_1_gram268_checked : box30328_1_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram266_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram268_run (by decide +kernel)

def box30328_1_gram266 : Tree 12 := .split 3 0x8073605265b7 0 5 (180405787128448) box30328_1_gram267 box30328_1_gram268
private theorem box30328_1_gram266_checked : box30328_1_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram265_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram266_run box30328_1_gram266_left_eq box30328_1_gram266_right_eq box30328_1_gram267_checked box30328_1_gram268_checked

private def box30328_1_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram265_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_1_gram269_run0 : Option (Grid 12) := box30328_1_gram269_run0Rows.map Grid.ofRows
private theorem box30328_1_gram269_run0_eq : (box30328_1_gram265_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_1_gram269_run0 := by decide +kernel

private theorem box30328_1_gram269_run : box30328_1_gram265_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_1_gram269_run0 :=
  box30328_1_gram269_run0_eq

def box30328_1_gram269 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_1_gram269_checked : box30328_1_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram265_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram269_run (by decide +kernel)

def box30328_1_gram265 : Tree 12 := .split 0 0x0 5 7 (-69238149619916) box30328_1_gram266 box30328_1_gram269
private theorem box30328_1_gram265_checked : box30328_1_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram264_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram265_run box30328_1_gram265_left_eq box30328_1_gram265_right_eq box30328_1_gram266_checked box30328_1_gram269_checked

private def box30328_1_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram264_right.bind (run row30328Orientation.signs 9 0x10a5a073a320a073a320a073a32032a0a073))).map Grid.toRows)
private def box30328_1_gram270_run0 : Option (Grid 12) := box30328_1_gram270_run0Rows.map Grid.ofRows
private theorem box30328_1_gram270_run0_eq : (box30328_1_gram264_right.bind (run row30328Orientation.signs 9 0x10a5a073a320a073a320a073a32032a0a073)) = box30328_1_gram270_run0 := by decide +kernel

private theorem box30328_1_gram270_run : box30328_1_gram264_right.bind (run row30328Orientation.signs 9 0x10a5a073a320a073a320a073a32032a0a073) = box30328_1_gram270_run0 :=
  box30328_1_gram270_run0_eq

def box30328_1_gram270 : Tree 12 := .close 9 0x10a5a073a320a073a320a073a32032a0a073
private theorem box30328_1_gram270_checked : box30328_1_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram264_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram270_run (by decide +kernel)

def box30328_1_gram264 : Tree 12 := .split 1 0xa052 0 7 (156654255211450) box30328_1_gram265 box30328_1_gram270
private theorem box30328_1_gram264_checked : box30328_1_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram254_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram264_run box30328_1_gram264_left_eq box30328_1_gram264_right_eq box30328_1_gram265_checked box30328_1_gram270_checked

def box30328_1_gram254 : Tree 12 := .split 7 0xa3b787b5a6b5ba7575a665b765a7 0 5 (156654255211450) box30328_1_gram255 box30328_1_gram264
theorem box30328_1_gram254_checked : box30328_1_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram194_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram254_run box30328_1_gram254_left_eq box30328_1_gram254_right_eq box30328_1_gram255_checked box30328_1_gram264_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
