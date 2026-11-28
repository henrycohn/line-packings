module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_1_gram17_run : box27686_1_gram16_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram16_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram16_left

private def box27686_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram16_left 0 0 3 7 (-38713102795591) false).map Grid.toRows)
private def box27686_1_gram17_left : Option (Grid 12) := box27686_1_gram17_leftRows.map Grid.ofRows
private theorem box27686_1_gram17_left_eq : splitChild? row27686Orientation.signs box27686_1_gram16_left 0 0 3 7 (-38713102795591) false = box27686_1_gram17_left := by decide +kernel

private def box27686_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram16_left 0 0 3 7 (-38713102795591) true).map Grid.toRows)
private def box27686_1_gram17_right : Option (Grid 12) := box27686_1_gram17_rightRows.map Grid.ofRows
private theorem box27686_1_gram17_right_eq : splitChild? row27686Orientation.signs box27686_1_gram16_left 0 0 3 7 (-38713102795591) true = box27686_1_gram17_right := by decide +kernel

private theorem box27686_1_gram18_run : box27686_1_gram17_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram17_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram17_left

private def box27686_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram17_left 0 0 1 7 (-156654255211450) false).map Grid.toRows)
private def box27686_1_gram18_left : Option (Grid 12) := box27686_1_gram18_leftRows.map Grid.ofRows
private theorem box27686_1_gram18_left_eq : splitChild? row27686Orientation.signs box27686_1_gram17_left 0 0 1 7 (-156654255211450) false = box27686_1_gram18_left := by decide +kernel

private def box27686_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram17_left 0 0 1 7 (-156654255211450) true).map Grid.toRows)
private def box27686_1_gram18_right : Option (Grid 12) := box27686_1_gram18_rightRows.map Grid.ofRows
private theorem box27686_1_gram18_right_eq : splitChild? row27686Orientation.signs box27686_1_gram17_left 0 0 1 7 (-156654255211450) true = box27686_1_gram18_right := by decide +kernel

private def box27686_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram18_left.bind (run row27686Orientation.signs 18 0x439191737341974043917031917373414391917373414391917391749740547175417031))).map Grid.toRows)
private def box27686_1_gram19_run0 : Option (Grid 12) := box27686_1_gram19_run0Rows.map Grid.ofRows
private theorem box27686_1_gram19_run0_eq : (box27686_1_gram18_left.bind (run row27686Orientation.signs 18 0x439191737341974043917031917373414391917373414391917391749740547175417031)) = box27686_1_gram19_run0 := by decide +kernel

private theorem box27686_1_gram19_run : box27686_1_gram18_left.bind (run row27686Orientation.signs 18 0x439191737341974043917031917373414391917373414391917391749740547175417031) = box27686_1_gram19_run0 :=
  box27686_1_gram19_run0_eq

private def box27686_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram19_run0 0 0 1 10 (61648127543458) false).map Grid.toRows)
private def box27686_1_gram19_left : Option (Grid 12) := box27686_1_gram19_leftRows.map Grid.ofRows
private theorem box27686_1_gram19_left_eq : splitChild? row27686Orientation.signs box27686_1_gram19_run0 0 0 1 10 (61648127543458) false = box27686_1_gram19_left := by decide +kernel

private def box27686_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram19_run0 0 0 1 10 (61648127543458) true).map Grid.toRows)
private def box27686_1_gram19_right : Option (Grid 12) := box27686_1_gram19_rightRows.map Grid.ofRows
private theorem box27686_1_gram19_right_eq : splitChild? row27686Orientation.signs box27686_1_gram19_run0 0 0 1 10 (61648127543458) true = box27686_1_gram19_right := by decide +kernel

private def box27686_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram19_left.bind (run row27686Orientation.signs 16 0x73a88793a34173419831437091734391a4717341703171a4a1749173a4517341))).map Grid.toRows)
private def box27686_1_gram20_run0 : Option (Grid 12) := box27686_1_gram20_run0Rows.map Grid.ofRows
private theorem box27686_1_gram20_run0_eq : (box27686_1_gram19_left.bind (run row27686Orientation.signs 16 0x73a88793a34173419831437091734391a4717341703171a4a1749173a4517341)) = box27686_1_gram20_run0 := by decide +kernel

private theorem box27686_1_gram20_run : box27686_1_gram19_left.bind (run row27686Orientation.signs 16 0x73a88793a34173419831437091734391a4717341703171a4a1749173a4517341) = box27686_1_gram20_run0 :=
  box27686_1_gram20_run0_eq

def box27686_1_gram20 : Tree 12 := .close 16 0x73a88793a34173419831437091734391a4717341703171a4a1749173a4517341
private theorem box27686_1_gram20_checked : box27686_1_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram20_run (by decide +kernel)

private def box27686_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram19_right.bind (run row27686Orientation.signs 13 0x439191737341439191737341974043917031a0419173a4717341))).map Grid.toRows)
private def box27686_1_gram21_run0 : Option (Grid 12) := box27686_1_gram21_run0Rows.map Grid.ofRows
private theorem box27686_1_gram21_run0_eq : (box27686_1_gram19_right.bind (run row27686Orientation.signs 13 0x439191737341439191737341974043917031a0419173a4717341)) = box27686_1_gram21_run0 := by decide +kernel

private theorem box27686_1_gram21_run : box27686_1_gram19_right.bind (run row27686Orientation.signs 13 0x439191737341439191737341974043917031a0419173a4717341) = box27686_1_gram21_run0 :=
  box27686_1_gram21_run0_eq

private def box27686_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram21_run0 0 0 1 7 (-180405787128448) false).map Grid.toRows)
private def box27686_1_gram21_left : Option (Grid 12) := box27686_1_gram21_leftRows.map Grid.ofRows
private theorem box27686_1_gram21_left_eq : splitChild? row27686Orientation.signs box27686_1_gram21_run0 0 0 1 7 (-180405787128448) false = box27686_1_gram21_left := by decide +kernel

private def box27686_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram21_run0 0 0 1 7 (-180405787128448) true).map Grid.toRows)
private def box27686_1_gram21_right : Option (Grid 12) := box27686_1_gram21_rightRows.map Grid.ofRows
private theorem box27686_1_gram21_right_eq : splitChild? row27686Orientation.signs box27686_1_gram21_run0 0 0 1 7 (-180405787128448) true = box27686_1_gram21_right := by decide +kernel

private def box27686_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram21_left.bind (run row27686Orientation.signs 32 0xa0838073a04187a0a470a37073a880a7a0978793a98390738791a3417341a041704140319821a970437092709170217097409140a9749073a4718271a07173417041))).map Grid.toRows)
private def box27686_1_gram22_run0 : Option (Grid 12) := box27686_1_gram22_run0Rows.map Grid.ofRows
private theorem box27686_1_gram22_run0_eq : (box27686_1_gram21_left.bind (run row27686Orientation.signs 32 0xa0838073a04187a0a470a37073a880a7a0978793a98390738791a3417341a041704140319821a970437092709170217097409140a9749073a4718271a07173417041)) = box27686_1_gram22_run0 := by decide +kernel

private def box27686_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram22_run0.bind (run row27686Orientation.signs 1 0xa083))).map Grid.toRows)
private def box27686_1_gram22_run32 : Option (Grid 12) := box27686_1_gram22_run32Rows.map Grid.ofRows
private theorem box27686_1_gram22_run32_eq : (box27686_1_gram22_run0.bind (run row27686Orientation.signs 1 0xa083)) = box27686_1_gram22_run32 := by decide +kernel

private theorem box27686_1_gram22_run : box27686_1_gram21_left.bind (run row27686Orientation.signs 33 0xa0838073a04187a0a470a37073a880a7a0978793a98390738791a3417341a041704140319821a970437092709170217097409140a9749073a4718271a07173417041) = box27686_1_gram22_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa0838073a04187a0a470a37073a880a7a0978793a98390738791a3417341a041704140319821a970437092709170217097409140a9749073a4718271a07173417041 box27686_1_gram22_run0_eq (box27686_1_gram22_run32_eq)

def box27686_1_gram22 : Tree 12 := .close 33 0xa0838073a04187a0a470a37073a880a7a0978793a98390738791a3417341a041704140319821a970437092709170217097409140a9749073a4718271a07173417041
private theorem box27686_1_gram22_checked : box27686_1_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram22_run (by decide +kernel)

private def box27686_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram21_right.bind (run row27686Orientation.signs 11 0xa197a983a34198319740a9749173a471437173417031))).map Grid.toRows)
private def box27686_1_gram23_run0 : Option (Grid 12) := box27686_1_gram23_run0Rows.map Grid.ofRows
private theorem box27686_1_gram23_run0_eq : (box27686_1_gram21_right.bind (run row27686Orientation.signs 11 0xa197a983a34198319740a9749173a471437173417031)) = box27686_1_gram23_run0 := by decide +kernel

private theorem box27686_1_gram23_run : box27686_1_gram21_right.bind (run row27686Orientation.signs 11 0xa197a983a34198319740a9749173a471437173417031) = box27686_1_gram23_run0 :=
  box27686_1_gram23_run0_eq

def box27686_1_gram23 : Tree 12 := .close 11 0xa197a983a34198319740a9749173a471437173417031
private theorem box27686_1_gram23_checked : box27686_1_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram23_run (by decide +kernel)

def box27686_1_gram21 : Tree 12 := .split 13 0x439191737341439191737341974043917031a0419173a4717341 1 7 (-180405787128448) box27686_1_gram22 box27686_1_gram23
private theorem box27686_1_gram21_checked : box27686_1_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram21_run box27686_1_gram21_left_eq box27686_1_gram21_right_eq box27686_1_gram22_checked box27686_1_gram23_checked

def box27686_1_gram19 : Tree 12 := .split 18 0x439191737341974043917031917373414391917373414391917391749740547175417031 1 10 (61648127543458) box27686_1_gram20 box27686_1_gram21
private theorem box27686_1_gram19_checked : box27686_1_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram19_run box27686_1_gram19_left_eq box27686_1_gram19_right_eq box27686_1_gram20_checked box27686_1_gram21_checked

private def box27686_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram18_right.bind (run row27686Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27686_1_gram24_run0 : Option (Grid 12) := box27686_1_gram24_run0Rows.map Grid.ofRows
private theorem box27686_1_gram24_run0_eq : (box27686_1_gram18_right.bind (run row27686Orientation.signs 1 0x5471)) = box27686_1_gram24_run0 := by decide +kernel

private theorem box27686_1_gram24_run : box27686_1_gram18_right.bind (run row27686Orientation.signs 1 0x5471) = box27686_1_gram24_run0 :=
  box27686_1_gram24_run0_eq

private def box27686_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram24_run0 0 0 1 10 (61648127543458) false).map Grid.toRows)
private def box27686_1_gram24_left : Option (Grid 12) := box27686_1_gram24_leftRows.map Grid.ofRows
private theorem box27686_1_gram24_left_eq : splitChild? row27686Orientation.signs box27686_1_gram24_run0 0 0 1 10 (61648127543458) false = box27686_1_gram24_left := by decide +kernel

private def box27686_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram24_run0 0 0 1 10 (61648127543458) true).map Grid.toRows)
private def box27686_1_gram24_right : Option (Grid 12) := box27686_1_gram24_rightRows.map Grid.ofRows
private theorem box27686_1_gram24_right_eq : splitChild? row27686Orientation.signs box27686_1_gram24_run0 0 0 1 10 (61648127543458) true = box27686_1_gram24_right := by decide +kernel

private def box27686_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram24_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_1_gram25_run0 : Option (Grid 12) := box27686_1_gram25_run0Rows.map Grid.ofRows
private theorem box27686_1_gram25_run0_eq : (box27686_1_gram24_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_1_gram25_run0 := by decide +kernel

private theorem box27686_1_gram25_run : box27686_1_gram24_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_1_gram25_run0 :=
  box27686_1_gram25_run0_eq

private def box27686_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram25_run0 0 0 1 7 (-132902723294452) false).map Grid.toRows)
private def box27686_1_gram25_left : Option (Grid 12) := box27686_1_gram25_leftRows.map Grid.ofRows
private theorem box27686_1_gram25_left_eq : splitChild? row27686Orientation.signs box27686_1_gram25_run0 0 0 1 7 (-132902723294452) false = box27686_1_gram25_left := by decide +kernel

private def box27686_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram25_run0 0 0 1 7 (-132902723294452) true).map Grid.toRows)
private def box27686_1_gram25_right : Option (Grid 12) := box27686_1_gram25_rightRows.map Grid.ofRows
private theorem box27686_1_gram25_right_eq : splitChild? row27686Orientation.signs box27686_1_gram25_run0 0 0 1 7 (-132902723294452) true = box27686_1_gram25_right := by decide +kernel

private def box27686_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram25_left.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_1_gram26_run0 : Option (Grid 12) := box27686_1_gram26_run0Rows.map Grid.ofRows
private theorem box27686_1_gram26_run0_eq : (box27686_1_gram25_left.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_1_gram26_run0 := by decide +kernel

private theorem box27686_1_gram26_run : box27686_1_gram25_left.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_1_gram26_run0 :=
  box27686_1_gram26_run0_eq

def box27686_1_gram26 : Tree 12 := .close 3 0x417343717341
private theorem box27686_1_gram26_checked : box27686_1_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram26_run (by decide +kernel)

private def box27686_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram25_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_1_gram27_run0 : Option (Grid 12) := box27686_1_gram27_run0Rows.map Grid.ofRows
private theorem box27686_1_gram27_run0_eq : (box27686_1_gram25_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_1_gram27_run0 := by decide +kernel

private theorem box27686_1_gram27_run : box27686_1_gram25_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_1_gram27_run0 :=
  box27686_1_gram27_run0_eq

def box27686_1_gram27 : Tree 12 := .close 3 0x714343717341
private theorem box27686_1_gram27_checked : box27686_1_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram27_run (by decide +kernel)

def box27686_1_gram25 : Tree 12 := .split 3 0x437575a154a1 1 7 (-132902723294452) box27686_1_gram26 box27686_1_gram27
private theorem box27686_1_gram25_checked : box27686_1_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram25_run box27686_1_gram25_left_eq box27686_1_gram25_right_eq box27686_1_gram26_checked box27686_1_gram27_checked

private def box27686_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram24_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_1_gram28_run0 : Option (Grid 12) := box27686_1_gram28_run0Rows.map Grid.ofRows
private theorem box27686_1_gram28_run0_eq : (box27686_1_gram24_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_1_gram28_run0 := by decide +kernel

private theorem box27686_1_gram28_run : box27686_1_gram24_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_1_gram28_run0 :=
  box27686_1_gram28_run0_eq

private def box27686_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram28_run0 0 0 1 7 (-132902723294452) false).map Grid.toRows)
private def box27686_1_gram28_left : Option (Grid 12) := box27686_1_gram28_leftRows.map Grid.ofRows
private theorem box27686_1_gram28_left_eq : splitChild? row27686Orientation.signs box27686_1_gram28_run0 0 0 1 7 (-132902723294452) false = box27686_1_gram28_left := by decide +kernel

private def box27686_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram28_run0 0 0 1 7 (-132902723294452) true).map Grid.toRows)
private def box27686_1_gram28_right : Option (Grid 12) := box27686_1_gram28_rightRows.map Grid.ofRows
private theorem box27686_1_gram28_right_eq : splitChild? row27686Orientation.signs box27686_1_gram28_run0 0 0 1 7 (-132902723294452) true = box27686_1_gram28_right := by decide +kernel

private def box27686_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram28_left.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_1_gram29_run0 : Option (Grid 12) := box27686_1_gram29_run0Rows.map Grid.ofRows
private theorem box27686_1_gram29_run0_eq : (box27686_1_gram28_left.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_1_gram29_run0 := by decide +kernel

private theorem box27686_1_gram29_run : box27686_1_gram28_left.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_1_gram29_run0 :=
  box27686_1_gram29_run0_eq

def box27686_1_gram29 : Tree 12 := .close 3 0x417343717341
private theorem box27686_1_gram29_checked : box27686_1_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram29_run (by decide +kernel)

private def box27686_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram28_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_1_gram30_run0 : Option (Grid 12) := box27686_1_gram30_run0Rows.map Grid.ofRows
private theorem box27686_1_gram30_run0_eq : (box27686_1_gram28_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_1_gram30_run0 := by decide +kernel

private theorem box27686_1_gram30_run : box27686_1_gram28_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_1_gram30_run0 :=
  box27686_1_gram30_run0_eq

def box27686_1_gram30 : Tree 12 := .close 3 0x714343717341
private theorem box27686_1_gram30_checked : box27686_1_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram30_run (by decide +kernel)

def box27686_1_gram28 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-132902723294452) box27686_1_gram29 box27686_1_gram30
private theorem box27686_1_gram28_checked : box27686_1_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram28_run box27686_1_gram28_left_eq box27686_1_gram28_right_eq box27686_1_gram29_checked box27686_1_gram30_checked

def box27686_1_gram24 : Tree 12 := .split 1 0x5471 1 10 (61648127543458) box27686_1_gram25 box27686_1_gram28
private theorem box27686_1_gram24_checked : box27686_1_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram24_run box27686_1_gram24_left_eq box27686_1_gram24_right_eq box27686_1_gram25_checked box27686_1_gram28_checked

def box27686_1_gram18 : Tree 12 := .split 0 0x0 1 7 (-156654255211450) box27686_1_gram19 box27686_1_gram24
private theorem box27686_1_gram18_checked : box27686_1_gram18.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram18_run box27686_1_gram18_left_eq box27686_1_gram18_right_eq box27686_1_gram19_checked box27686_1_gram24_checked

private theorem box27686_1_gram31_run : box27686_1_gram17_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram17_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram17_right

private def box27686_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram17_right 0 0 1 7 (-156654255211450) false).map Grid.toRows)
private def box27686_1_gram31_left : Option (Grid 12) := box27686_1_gram31_leftRows.map Grid.ofRows
private theorem box27686_1_gram31_left_eq : splitChild? row27686Orientation.signs box27686_1_gram17_right 0 0 1 7 (-156654255211450) false = box27686_1_gram31_left := by decide +kernel

private def box27686_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram17_right 0 0 1 7 (-156654255211450) true).map Grid.toRows)
private def box27686_1_gram31_right : Option (Grid 12) := box27686_1_gram31_rightRows.map Grid.ofRows
private theorem box27686_1_gram31_right_eq : splitChild? row27686Orientation.signs box27686_1_gram17_right 0 0 1 7 (-156654255211450) true = box27686_1_gram31_right := by decide +kernel

private def box27686_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram31_left.bind (run row27686Orientation.signs 3 0x547197417541))).map Grid.toRows)
private def box27686_1_gram32_run0 : Option (Grid 12) := box27686_1_gram32_run0Rows.map Grid.ofRows
private theorem box27686_1_gram32_run0_eq : (box27686_1_gram31_left.bind (run row27686Orientation.signs 3 0x547197417541)) = box27686_1_gram32_run0 := by decide +kernel

private theorem box27686_1_gram32_run : box27686_1_gram31_left.bind (run row27686Orientation.signs 3 0x547197417541) = box27686_1_gram32_run0 :=
  box27686_1_gram32_run0_eq

private def box27686_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram32_run0 0 0 1 10 (61648127543458) false).map Grid.toRows)
private def box27686_1_gram32_left : Option (Grid 12) := box27686_1_gram32_leftRows.map Grid.ofRows
private theorem box27686_1_gram32_left_eq : splitChild? row27686Orientation.signs box27686_1_gram32_run0 0 0 1 10 (61648127543458) false = box27686_1_gram32_left := by decide +kernel

private def box27686_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram32_run0 0 0 1 10 (61648127543458) true).map Grid.toRows)
private def box27686_1_gram32_right : Option (Grid 12) := box27686_1_gram32_rightRows.map Grid.ofRows
private theorem box27686_1_gram32_right_eq : splitChild? row27686Orientation.signs box27686_1_gram32_run0 0 0 1 10 (61648127543458) true = box27686_1_gram32_right := by decide +kernel

private def box27686_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram32_left.bind (run row27686Orientation.signs 32 0x21a771a4a1749174a47171a4a174a471703171a4a174a4719670609771a4a17490737653635275a1a471974052a771a4a174a471a27170316320321021a771a4a17475a1a47171a4a451))).map Grid.toRows)
private def box27686_1_gram33_run0 : Option (Grid 12) := box27686_1_gram33_run0Rows.map Grid.ofRows
private theorem box27686_1_gram33_run0_eq : (box27686_1_gram32_left.bind (run row27686Orientation.signs 32 0x21a771a4a1749174a47171a4a174a471703171a4a174a4719670609771a4a17490737653635275a1a471974052a771a4a174a471a27170316320321021a771a4a17475a1a47171a4a451)) = box27686_1_gram33_run0 := by decide +kernel

private def box27686_1_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram33_run0.bind (run row27686Orientation.signs 5 0x21a771a4a1749174a471))).map Grid.toRows)
private def box27686_1_gram33_run32 : Option (Grid 12) := box27686_1_gram33_run32Rows.map Grid.ofRows
private theorem box27686_1_gram33_run32_eq : (box27686_1_gram33_run0.bind (run row27686Orientation.signs 5 0x21a771a4a1749174a471)) = box27686_1_gram33_run32 := by decide +kernel

private theorem box27686_1_gram33_run : box27686_1_gram32_left.bind (run row27686Orientation.signs 37 0x21a771a4a1749174a47171a4a174a471703171a4a174a4719670609771a4a17490737653635275a1a471974052a771a4a174a471a27170316320321021a771a4a17475a1a47171a4a451) = box27686_1_gram33_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21a771a4a1749174a47171a4a174a471703171a4a174a4719670609771a4a17490737653635275a1a471974052a771a4a174a471a27170316320321021a771a4a17475a1a47171a4a451 box27686_1_gram33_run0_eq (box27686_1_gram33_run32_eq)

private def box27686_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram33_run32 0 0 3 7 (-14426060611487) false).map Grid.toRows)
private def box27686_1_gram33_left : Option (Grid 12) := box27686_1_gram33_leftRows.map Grid.ofRows
private theorem box27686_1_gram33_left_eq : splitChild? row27686Orientation.signs box27686_1_gram33_run32 0 0 3 7 (-14426060611487) false = box27686_1_gram33_left := by decide +kernel

private def box27686_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram33_run32 0 0 3 7 (-14426060611487) true).map Grid.toRows)
private def box27686_1_gram33_right : Option (Grid 12) := box27686_1_gram33_rightRows.map Grid.ofRows
private theorem box27686_1_gram33_right_eq : splitChild? row27686Orientation.signs box27686_1_gram33_run32 0 0 3 7 (-14426060611487) true = box27686_1_gram33_right := by decide +kernel

private def box27686_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram33_left.bind (run row27686Orientation.signs 9 0x73a88793a341983191739740907370314370))).map Grid.toRows)
private def box27686_1_gram34_run0 : Option (Grid 12) := box27686_1_gram34_run0Rows.map Grid.ofRows
private theorem box27686_1_gram34_run0_eq : (box27686_1_gram33_left.bind (run row27686Orientation.signs 9 0x73a88793a341983191739740907370314370)) = box27686_1_gram34_run0 := by decide +kernel

private theorem box27686_1_gram34_run : box27686_1_gram33_left.bind (run row27686Orientation.signs 9 0x73a88793a341983191739740907370314370) = box27686_1_gram34_run0 :=
  box27686_1_gram34_run0_eq

def box27686_1_gram34 : Tree 12 := .close 9 0x73a88793a341983191739740907370314370
private theorem box27686_1_gram34_checked : box27686_1_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram34_run (by decide +kernel)

private def box27686_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram33_right.bind (run row27686Orientation.signs 32 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a34170315321a97063704370974071302130321073a882a752a76397a054879380939673907350739863756376535471a27132717031a321637097402130321073a863978793967360739863756376533271a2517031a32163702130321073a863978793967398637653a271a251a3216370213032106397967360737653a271a071a2516370974021303210639796736073765375a17031637021303210639771a4a974a174967360737653a4716370974021303210639771a4a17421739073765375a154a1a4713271703197403210))).map Grid.toRows)
private def box27686_1_gram35_run0 : Option (Grid 12) := box27686_1_gram35_run0Rows.map Grid.ofRows
private theorem box27686_1_gram35_run0_eq : (box27686_1_gram33_right.bind (run row27686Orientation.signs 32 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a34170315321a97063704370974071302130321073a882a752a76397a054879380939673907350739863756376535471a27132717031a321637097402130321073a863978793967360739863756376533271a2517031a32163702130321073a863978793967398637653a271a251a3216370213032106397967360737653a271a071a2516370974021303210639796736073765375a17031637021303210639771a4a974a174967360737653a4716370974021303210639771a4a17421739073765375a154a1a4713271703197403210)) = box27686_1_gram35_run0 := by decide +kernel

private def box27686_1_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram35_run0.bind (run row27686Orientation.signs 32 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a34170315321a97063704370974071302130321073a882a752a76397a054879380939673907350739863756376535471a27132717031a321637097402130321073a863978793967360739863756376533271a2517031a32163702130321073a863978793967398637653a271a251a3216370213032106397967360737653a271a071a251637097402130321063979673))).map Grid.toRows)
private def box27686_1_gram35_run32 : Option (Grid 12) := box27686_1_gram35_run32Rows.map Grid.ofRows
private theorem box27686_1_gram35_run32_eq : (box27686_1_gram35_run0.bind (run row27686Orientation.signs 32 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a34170315321a97063704370974071302130321073a882a752a76397a054879380939673907350739863756376535471a27132717031a321637097402130321073a863978793967360739863756376533271a2517031a32163702130321073a863978793967398637653a271a251a3216370213032106397967360737653a271a071a251637097402130321063979673)) = box27686_1_gram35_run32 := by decide +kernel

private def box27686_1_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram35_run32.bind (run row27686Orientation.signs 32 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a34170315321a97063704370974071302130321073a882a752a76397a054879380939673907350739863756376535471a27132717031a321637097402130321073a86397879396736073986375637653))).map Grid.toRows)
private def box27686_1_gram35_run64 : Option (Grid 12) := box27686_1_gram35_run64Rows.map Grid.ofRows
private theorem box27686_1_gram35_run64_eq : (box27686_1_gram35_run32.bind (run row27686Orientation.signs 32 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a34170315321a97063704370974071302130321073a882a752a76397a054879380939673907350739863756376535471a27132717031a321637097402130321073a86397879396736073986375637653)) = box27686_1_gram35_run64 := by decide +kernel

private def box27686_1_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram35_run64.bind (run row27686Orientation.signs 29 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a34170315321a9706370437097407130))).map Grid.toRows)
private def box27686_1_gram35_run96 : Option (Grid 12) := box27686_1_gram35_run96Rows.map Grid.ofRows
private theorem box27686_1_gram35_run96_eq : (box27686_1_gram35_run64.bind (run row27686Orientation.signs 29 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a34170315321a9706370437097407130)) = box27686_1_gram35_run96 := by decide +kernel

private theorem box27686_1_gram35_run : box27686_1_gram33_right.bind (run row27686Orientation.signs 125 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a34170315321a97063704370974071302130321073a882a752a76397a054879380939673907350739863756376535471a27132717031a321637097402130321073a863978793967360739863756376533271a2517031a32163702130321073a863978793967398637653a271a251a3216370213032106397967360737653a271a071a2516370974021303210639796736073765375a17031637021303210639771a4a974a174967360737653a4716370974021303210639771a4a17421739073765375a154a1a4713271703197403210) = box27686_1_gram35_run96 :=
  run_from_eq row27686Orientation.signs 32 93 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a34170315321a97063704370974071302130321073a882a752a76397a054879380939673907350739863756376535471a27132717031a321637097402130321073a863978793967360739863756376533271a2517031a32163702130321073a863978793967398637653a271a251a3216370213032106397967360737653a271a071a2516370974021303210639796736073765375a17031637021303210639771a4a974a174967360737653a4716370974021303210639771a4a17421739073765375a154a1a4713271703197403210 box27686_1_gram35_run0_eq (run_from_eq row27686Orientation.signs 32 61 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a34170315321a97063704370974071302130321073a882a752a76397a054879380939673907350739863756376535471a27132717031a321637097402130321073a863978793967360739863756376533271a2517031a32163702130321073a863978793967398637653a271a251a3216370213032106397967360737653a271a071a251637097402130321063979673 box27686_1_gram35_run32_eq (run_from_eq row27686Orientation.signs 32 29 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a34170315321a97063704370974071302130321073a882a752a76397a054879380939673907350739863756376535471a27132717031a321637097402130321073a86397879396736073986375637653 box27686_1_gram35_run64_eq (box27686_1_gram35_run96_eq)))

def box27686_1_gram35 : Tree 12 := .close 125 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a34170315321a97063704370974071302130321073a882a752a76397a054879380939673907350739863756376535471a27132717031a321637097402130321073a863978793967360739863756376533271a2517031a32163702130321073a863978793967398637653a271a251a3216370213032106397967360737653a271a071a2516370974021303210639796736073765375a17031637021303210639771a4a974a174967360737653a4716370974021303210639771a4a17421739073765375a154a1a4713271703197403210
private theorem box27686_1_gram35_checked : box27686_1_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram35_run (by decide +kernel)

def box27686_1_gram33 : Tree 12 := .split 37 0x21a771a4a1749174a47171a4a174a471703171a4a174a4719670609771a4a17490737653635275a1a471974052a771a4a174a471a27170316320321021a771a4a17475a1a47171a4a451 3 7 (-14426060611487) box27686_1_gram34 box27686_1_gram35
private theorem box27686_1_gram33_checked : box27686_1_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram33_run box27686_1_gram33_left_eq box27686_1_gram33_right_eq box27686_1_gram34_checked box27686_1_gram35_checked

private theorem box27686_1_gram36_run : box27686_1_gram32_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram32_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram32_right

private def box27686_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram32_right 0 0 3 7 (-14426060611487) false).map Grid.toRows)
private def box27686_1_gram36_left : Option (Grid 12) := box27686_1_gram36_leftRows.map Grid.ofRows
private theorem box27686_1_gram36_left_eq : splitChild? row27686Orientation.signs box27686_1_gram32_right 0 0 3 7 (-14426060611487) false = box27686_1_gram36_left := by decide +kernel

private def box27686_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram32_right 0 0 3 7 (-14426060611487) true).map Grid.toRows)
private def box27686_1_gram36_right : Option (Grid 12) := box27686_1_gram36_rightRows.map Grid.ofRows
private theorem box27686_1_gram36_right_eq : splitChild? row27686Orientation.signs box27686_1_gram32_right 0 0 3 7 (-14426060611487) true = box27686_1_gram36_right := by decide +kernel

private def box27686_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram36_left.bind (run row27686Orientation.signs 3 0x437097407031))).map Grid.toRows)
private def box27686_1_gram37_run0 : Option (Grid 12) := box27686_1_gram37_run0Rows.map Grid.ofRows
private theorem box27686_1_gram37_run0_eq : (box27686_1_gram36_left.bind (run row27686Orientation.signs 3 0x437097407031)) = box27686_1_gram37_run0 := by decide +kernel

private theorem box27686_1_gram37_run : box27686_1_gram36_left.bind (run row27686Orientation.signs 3 0x437097407031) = box27686_1_gram37_run0 :=
  box27686_1_gram37_run0_eq

private def box27686_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram37_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram37_left : Option (Grid 12) := box27686_1_gram37_leftRows.map Grid.ofRows
private theorem box27686_1_gram37_left_eq : splitChild? row27686Orientation.signs box27686_1_gram37_run0 0 0 1 10 (85399659460456) false = box27686_1_gram37_left := by decide +kernel

private def box27686_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram37_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram37_right : Option (Grid 12) := box27686_1_gram37_rightRows.map Grid.ofRows
private theorem box27686_1_gram37_right_eq : splitChild? row27686Orientation.signs box27686_1_gram37_run0 0 0 1 10 (85399659460456) true = box27686_1_gram37_right := by decide +kernel

private theorem box27686_1_gram38_run : box27686_1_gram37_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram37_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram37_left

private def box27686_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram37_left 0 0 1 7 (-179938365855158) false).map Grid.toRows)
private def box27686_1_gram38_left : Option (Grid 12) := box27686_1_gram38_leftRows.map Grid.ofRows
private theorem box27686_1_gram38_left_eq : splitChild? row27686Orientation.signs box27686_1_gram37_left 0 0 1 7 (-179938365855158) false = box27686_1_gram38_left := by decide +kernel

private def box27686_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram37_left 0 0 1 7 (-179938365855158) true).map Grid.toRows)
private def box27686_1_gram38_right : Option (Grid 12) := box27686_1_gram38_rightRows.map Grid.ofRows
private theorem box27686_1_gram38_right_eq : splitChild? row27686Orientation.signs box27686_1_gram37_left 0 0 1 7 (-179938365855158) true = box27686_1_gram38_right := by decide +kernel

private def box27686_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram38_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_1_gram39_run0 : Option (Grid 12) := box27686_1_gram39_run0Rows.map Grid.ofRows
private theorem box27686_1_gram39_run0_eq : (box27686_1_gram38_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_1_gram39_run0 := by decide +kernel

private theorem box27686_1_gram39_run : box27686_1_gram38_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_1_gram39_run0 :=
  box27686_1_gram39_run0_eq

def box27686_1_gram39 : Tree 12 := .close 2 0x31203271
private theorem box27686_1_gram39_checked : box27686_1_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram39_run (by decide +kernel)

private def box27686_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram38_right.bind (run row27686Orientation.signs 14 0xa097a983a0838091a341a041983197409140a97491739073a4717031))).map Grid.toRows)
private def box27686_1_gram40_run0 : Option (Grid 12) := box27686_1_gram40_run0Rows.map Grid.ofRows
private theorem box27686_1_gram40_run0_eq : (box27686_1_gram38_right.bind (run row27686Orientation.signs 14 0xa097a983a0838091a341a041983197409140a97491739073a4717031)) = box27686_1_gram40_run0 := by decide +kernel

private theorem box27686_1_gram40_run : box27686_1_gram38_right.bind (run row27686Orientation.signs 14 0xa097a983a0838091a341a041983197409140a97491739073a4717031) = box27686_1_gram40_run0 :=
  box27686_1_gram40_run0_eq

def box27686_1_gram40 : Tree 12 := .close 14 0xa097a983a0838091a341a041983197409140a97491739073a4717031
private theorem box27686_1_gram40_checked : box27686_1_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram40_run (by decide +kernel)

def box27686_1_gram38 : Tree 12 := .split 0 0x0 1 7 (-179938365855158) box27686_1_gram39 box27686_1_gram40
private theorem box27686_1_gram38_checked : box27686_1_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram37_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram38_run box27686_1_gram38_left_eq box27686_1_gram38_right_eq box27686_1_gram39_checked box27686_1_gram40_checked

private def box27686_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram37_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_1_gram41_run0 : Option (Grid 12) := box27686_1_gram41_run0Rows.map Grid.ofRows
private theorem box27686_1_gram41_run0_eq : (box27686_1_gram37_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_1_gram41_run0 := by decide +kernel

private theorem box27686_1_gram41_run : box27686_1_gram37_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_1_gram41_run0 :=
  box27686_1_gram41_run0_eq

private def box27686_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram41_run0 0 0 1 7 (-179938365855158) false).map Grid.toRows)
private def box27686_1_gram41_left : Option (Grid 12) := box27686_1_gram41_leftRows.map Grid.ofRows
private theorem box27686_1_gram41_left_eq : splitChild? row27686Orientation.signs box27686_1_gram41_run0 0 0 1 7 (-179938365855158) false = box27686_1_gram41_left := by decide +kernel

private def box27686_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram41_run0 0 0 1 7 (-179938365855158) true).map Grid.toRows)
private def box27686_1_gram41_right : Option (Grid 12) := box27686_1_gram41_rightRows.map Grid.ofRows
private theorem box27686_1_gram41_right_eq : splitChild? row27686Orientation.signs box27686_1_gram41_run0 0 0 1 7 (-179938365855158) true = box27686_1_gram41_right := by decide +kernel

private def box27686_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram41_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_1_gram42_run0 : Option (Grid 12) := box27686_1_gram42_run0Rows.map Grid.ofRows
private theorem box27686_1_gram42_run0_eq : (box27686_1_gram41_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_1_gram42_run0 := by decide +kernel

private theorem box27686_1_gram42_run : box27686_1_gram41_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_1_gram42_run0 :=
  box27686_1_gram42_run0_eq

def box27686_1_gram42 : Tree 12 := .close 2 0x31203271
private theorem box27686_1_gram42_checked : box27686_1_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram42_run (by decide +kernel)

private def box27686_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram41_right.bind (run row27686Orientation.signs 10 0xa094a983a0839073a341a04198319173a4714371))).map Grid.toRows)
private def box27686_1_gram43_run0 : Option (Grid 12) := box27686_1_gram43_run0Rows.map Grid.ofRows
private theorem box27686_1_gram43_run0_eq : (box27686_1_gram41_right.bind (run row27686Orientation.signs 10 0xa094a983a0839073a341a04198319173a4714371)) = box27686_1_gram43_run0 := by decide +kernel

private theorem box27686_1_gram43_run : box27686_1_gram41_right.bind (run row27686Orientation.signs 10 0xa094a983a0839073a341a04198319173a4714371) = box27686_1_gram43_run0 :=
  box27686_1_gram43_run0_eq

def box27686_1_gram43 : Tree 12 := .close 10 0xa094a983a0839073a341a04198319173a4714371
private theorem box27686_1_gram43_checked : box27686_1_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram43_run (by decide +kernel)

def box27686_1_gram41 : Tree 12 := .split 1 0xa974 1 7 (-179938365855158) box27686_1_gram42 box27686_1_gram43
private theorem box27686_1_gram41_checked : box27686_1_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram37_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram41_run box27686_1_gram41_left_eq box27686_1_gram41_right_eq box27686_1_gram42_checked box27686_1_gram43_checked

def box27686_1_gram37 : Tree 12 := .split 3 0x437097407031 1 10 (85399659460456) box27686_1_gram38 box27686_1_gram41
private theorem box27686_1_gram37_checked : box27686_1_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram36_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram37_run box27686_1_gram37_left_eq box27686_1_gram37_right_eq box27686_1_gram38_checked box27686_1_gram41_checked

private def box27686_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram36_right.bind (run row27686Orientation.signs 17 0xa471713080939073703143709740713090735073703197407130a9749173a4717031))).map Grid.toRows)
private def box27686_1_gram44_run0 : Option (Grid 12) := box27686_1_gram44_run0Rows.map Grid.ofRows
private theorem box27686_1_gram44_run0_eq : (box27686_1_gram36_right.bind (run row27686Orientation.signs 17 0xa471713080939073703143709740713090735073703197407130a9749173a4717031)) = box27686_1_gram44_run0 := by decide +kernel

private theorem box27686_1_gram44_run : box27686_1_gram36_right.bind (run row27686Orientation.signs 17 0xa471713080939073703143709740713090735073703197407130a9749173a4717031) = box27686_1_gram44_run0 :=
  box27686_1_gram44_run0_eq

private def box27686_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram44_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram44_left : Option (Grid 12) := box27686_1_gram44_leftRows.map Grid.ofRows
private theorem box27686_1_gram44_left_eq : splitChild? row27686Orientation.signs box27686_1_gram44_run0 0 0 1 10 (85399659460456) false = box27686_1_gram44_left := by decide +kernel

private def box27686_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram44_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram44_right : Option (Grid 12) := box27686_1_gram44_rightRows.map Grid.ofRows
private theorem box27686_1_gram44_right_eq : splitChild? row27686Orientation.signs box27686_1_gram44_run0 0 0 1 10 (85399659460456) true = box27686_1_gram44_right := by decide +kernel

private def box27686_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram44_left.bind (run row27686Orientation.signs 10 0xa1949174a983a341a970987087a3a073a471a341))).map Grid.toRows)
private def box27686_1_gram45_run0 : Option (Grid 12) := box27686_1_gram45_run0Rows.map Grid.ofRows
private theorem box27686_1_gram45_run0_eq : (box27686_1_gram44_left.bind (run row27686Orientation.signs 10 0xa1949174a983a341a970987087a3a073a471a341)) = box27686_1_gram45_run0 := by decide +kernel

private theorem box27686_1_gram45_run : box27686_1_gram44_left.bind (run row27686Orientation.signs 10 0xa1949174a983a341a970987087a3a073a471a341) = box27686_1_gram45_run0 :=
  box27686_1_gram45_run0_eq

def box27686_1_gram45 : Tree 12 := .close 10 0xa1949174a983a341a970987087a3a073a471a341
private theorem box27686_1_gram45_checked : box27686_1_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram45_run (by decide +kernel)

private def box27686_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram44_right.bind (run row27686Orientation.signs 24 0xa097a983a083a073a341a490987080a9a983a970987080a980a3a051a0415041a97087a3a983a07354a1a471a051a341))).map Grid.toRows)
private def box27686_1_gram46_run0 : Option (Grid 12) := box27686_1_gram46_run0Rows.map Grid.ofRows
private theorem box27686_1_gram46_run0_eq : (box27686_1_gram44_right.bind (run row27686Orientation.signs 24 0xa097a983a083a073a341a490987080a9a983a970987080a980a3a051a0415041a97087a3a983a07354a1a471a051a341)) = box27686_1_gram46_run0 := by decide +kernel

private theorem box27686_1_gram46_run : box27686_1_gram44_right.bind (run row27686Orientation.signs 24 0xa097a983a083a073a341a490987080a9a983a970987080a980a3a051a0415041a97087a3a983a07354a1a471a051a341) = box27686_1_gram46_run0 :=
  box27686_1_gram46_run0_eq

def box27686_1_gram46 : Tree 12 := .close 24 0xa097a983a083a073a341a490987080a9a983a970987080a980a3a051a0415041a97087a3a983a07354a1a471a051a341
private theorem box27686_1_gram46_checked : box27686_1_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram44_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram46_run (by decide +kernel)

def box27686_1_gram44 : Tree 12 := .split 17 0xa471713080939073703143709740713090735073703197407130a9749173a4717031 1 10 (85399659460456) box27686_1_gram45 box27686_1_gram46
private theorem box27686_1_gram44_checked : box27686_1_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram36_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram44_run box27686_1_gram44_left_eq box27686_1_gram44_right_eq box27686_1_gram45_checked box27686_1_gram46_checked

def box27686_1_gram36 : Tree 12 := .split 0 0x0 3 7 (-14426060611487) box27686_1_gram37 box27686_1_gram44
private theorem box27686_1_gram36_checked : box27686_1_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram36_run box27686_1_gram36_left_eq box27686_1_gram36_right_eq box27686_1_gram37_checked box27686_1_gram44_checked

def box27686_1_gram32 : Tree 12 := .split 3 0x547197417541 1 10 (61648127543458) box27686_1_gram33 box27686_1_gram36
private theorem box27686_1_gram32_checked : box27686_1_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram31_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram32_run box27686_1_gram32_left_eq box27686_1_gram32_right_eq box27686_1_gram33_checked box27686_1_gram36_checked

private theorem box27686_1_gram47_run : box27686_1_gram31_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram31_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram31_right

private def box27686_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram31_right 0 0 1 10 (61648127543458) false).map Grid.toRows)
private def box27686_1_gram47_left : Option (Grid 12) := box27686_1_gram47_leftRows.map Grid.ofRows
private theorem box27686_1_gram47_left_eq : splitChild? row27686Orientation.signs box27686_1_gram31_right 0 0 1 10 (61648127543458) false = box27686_1_gram47_left := by decide +kernel

private def box27686_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram31_right 0 0 1 10 (61648127543458) true).map Grid.toRows)
private def box27686_1_gram47_right : Option (Grid 12) := box27686_1_gram47_rightRows.map Grid.ofRows
private theorem box27686_1_gram47_right_eq : splitChild? row27686Orientation.signs box27686_1_gram31_right 0 0 1 10 (61648127543458) true = box27686_1_gram47_right := by decide +kernel

private theorem box27686_1_gram48_run : box27686_1_gram47_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram47_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram47_left

private def box27686_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram47_left 0 0 3 7 (-14426060611487) false).map Grid.toRows)
private def box27686_1_gram48_left : Option (Grid 12) := box27686_1_gram48_leftRows.map Grid.ofRows
private theorem box27686_1_gram48_left_eq : splitChild? row27686Orientation.signs box27686_1_gram47_left 0 0 3 7 (-14426060611487) false = box27686_1_gram48_left := by decide +kernel

private def box27686_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram47_left 0 0 3 7 (-14426060611487) true).map Grid.toRows)
private def box27686_1_gram48_right : Option (Grid 12) := box27686_1_gram48_rightRows.map Grid.ofRows
private theorem box27686_1_gram48_right_eq : splitChild? row27686Orientation.signs box27686_1_gram47_left 0 0 3 7 (-14426060611487) true = box27686_1_gram48_right := by decide +kernel

private theorem box27686_1_gram49_run : box27686_1_gram48_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram48_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram48_left

private def box27686_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram48_left 0 0 1 7 (-132902723294452) false).map Grid.toRows)
private def box27686_1_gram49_left : Option (Grid 12) := box27686_1_gram49_leftRows.map Grid.ofRows
private theorem box27686_1_gram49_left_eq : splitChild? row27686Orientation.signs box27686_1_gram48_left 0 0 1 7 (-132902723294452) false = box27686_1_gram49_left := by decide +kernel

private def box27686_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram48_left 0 0 1 7 (-132902723294452) true).map Grid.toRows)
private def box27686_1_gram49_right : Option (Grid 12) := box27686_1_gram49_rightRows.map Grid.ofRows
private theorem box27686_1_gram49_right_eq : splitChild? row27686Orientation.signs box27686_1_gram48_left 0 0 1 7 (-132902723294452) true = box27686_1_gram49_right := by decide +kernel

private def box27686_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram49_left.bind (run row27686Orientation.signs 9 0x73a88793a341983191739740a47197417031))).map Grid.toRows)
private def box27686_1_gram50_run0 : Option (Grid 12) := box27686_1_gram50_run0Rows.map Grid.ofRows
private theorem box27686_1_gram50_run0_eq : (box27686_1_gram49_left.bind (run row27686Orientation.signs 9 0x73a88793a341983191739740a47197417031)) = box27686_1_gram50_run0 := by decide +kernel

private theorem box27686_1_gram50_run : box27686_1_gram49_left.bind (run row27686Orientation.signs 9 0x73a88793a341983191739740a47197417031) = box27686_1_gram50_run0 :=
  box27686_1_gram50_run0_eq

def box27686_1_gram50 : Tree 12 := .close 9 0x73a88793a341983191739740a47197417031
private theorem box27686_1_gram50_checked : box27686_1_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram49_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram50_run (by decide +kernel)

private def box27686_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram49_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031))).map Grid.toRows)
private def box27686_1_gram51_run0 : Option (Grid 12) := box27686_1_gram51_run0Rows.map Grid.ofRows
private theorem box27686_1_gram51_run0_eq : (box27686_1_gram49_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031)) = box27686_1_gram51_run0 := by decide +kernel

private theorem box27686_1_gram51_run : box27686_1_gram49_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031) = box27686_1_gram51_run0 :=
  box27686_1_gram51_run0_eq

def box27686_1_gram51 : Tree 12 := .close 7 0x73a8879191739740a37197417031
private theorem box27686_1_gram51_checked : box27686_1_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram51_run (by decide +kernel)

def box27686_1_gram49 : Tree 12 := .split 0 0x0 1 7 (-132902723294452) box27686_1_gram50 box27686_1_gram51
private theorem box27686_1_gram49_checked : box27686_1_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram48_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram49_run box27686_1_gram49_left_eq box27686_1_gram49_right_eq box27686_1_gram50_checked box27686_1_gram51_checked

private theorem box27686_1_gram52_run : box27686_1_gram48_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram48_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram48_right

private def box27686_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram48_right 0 0 1 7 (-132902723294452) false).map Grid.toRows)
private def box27686_1_gram52_left : Option (Grid 12) := box27686_1_gram52_leftRows.map Grid.ofRows
private theorem box27686_1_gram52_left_eq : splitChild? row27686Orientation.signs box27686_1_gram48_right 0 0 1 7 (-132902723294452) false = box27686_1_gram52_left := by decide +kernel

private def box27686_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram48_right 0 0 1 7 (-132902723294452) true).map Grid.toRows)
private def box27686_1_gram52_right : Option (Grid 12) := box27686_1_gram52_rightRows.map Grid.ofRows
private theorem box27686_1_gram52_right_eq : splitChild? row27686Orientation.signs box27686_1_gram48_right 0 0 1 7 (-132902723294452) true = box27686_1_gram52_right := by decide +kernel

private def box27686_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram52_left.bind (run row27686Orientation.signs 22 0x73a887939831974073a891738791703173a891738791974091739073a3414031974043714370a47197417031))).map Grid.toRows)
private def box27686_1_gram53_run0 : Option (Grid 12) := box27686_1_gram53_run0Rows.map Grid.ofRows
private theorem box27686_1_gram53_run0_eq : (box27686_1_gram52_left.bind (run row27686Orientation.signs 22 0x73a887939831974073a891738791703173a891738791974091739073a3414031974043714370a47197417031)) = box27686_1_gram53_run0 := by decide +kernel

private theorem box27686_1_gram53_run : box27686_1_gram52_left.bind (run row27686Orientation.signs 22 0x73a887939831974073a891738791703173a891738791974091739073a3414031974043714370a47197417031) = box27686_1_gram53_run0 :=
  box27686_1_gram53_run0_eq

def box27686_1_gram53 : Tree 12 := .close 22 0x73a887939831974073a891738791703173a891738791974091739073a3414031974043714370a47197417031
private theorem box27686_1_gram53_checked : box27686_1_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram52_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram53_run (by decide +kernel)

private def box27686_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram52_right.bind (run row27686Orientation.signs 9 0x437143919831a97491739740a47197417031))).map Grid.toRows)
private def box27686_1_gram54_run0 : Option (Grid 12) := box27686_1_gram54_run0Rows.map Grid.ofRows
private theorem box27686_1_gram54_run0_eq : (box27686_1_gram52_right.bind (run row27686Orientation.signs 9 0x437143919831a97491739740a47197417031)) = box27686_1_gram54_run0 := by decide +kernel

private theorem box27686_1_gram54_run : box27686_1_gram52_right.bind (run row27686Orientation.signs 9 0x437143919831a97491739740a47197417031) = box27686_1_gram54_run0 :=
  box27686_1_gram54_run0_eq

private def box27686_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram54_run0 0 0 1 10 (37896595626460) false).map Grid.toRows)
private def box27686_1_gram54_left : Option (Grid 12) := box27686_1_gram54_leftRows.map Grid.ofRows
private theorem box27686_1_gram54_left_eq : splitChild? row27686Orientation.signs box27686_1_gram54_run0 0 0 1 10 (37896595626460) false = box27686_1_gram54_left := by decide +kernel

private def box27686_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram54_run0 0 0 1 10 (37896595626460) true).map Grid.toRows)
private def box27686_1_gram54_right : Option (Grid 12) := box27686_1_gram54_rightRows.map Grid.ofRows
private theorem box27686_1_gram54_right_eq : splitChild? row27686Orientation.signs box27686_1_gram54_run0 0 0 1 10 (37896595626460) true = box27686_1_gram54_right := by decide +kernel

private def box27686_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram54_left.bind (run row27686Orientation.signs 6 0x987398a187a187a3a983a341))).map Grid.toRows)
private def box27686_1_gram55_run0 : Option (Grid 12) := box27686_1_gram55_run0Rows.map Grid.ofRows
private theorem box27686_1_gram55_run0_eq : (box27686_1_gram54_left.bind (run row27686Orientation.signs 6 0x987398a187a187a3a983a341)) = box27686_1_gram55_run0 := by decide +kernel

private theorem box27686_1_gram55_run : box27686_1_gram54_left.bind (run row27686Orientation.signs 6 0x987398a187a187a3a983a341) = box27686_1_gram55_run0 :=
  box27686_1_gram55_run0_eq

def box27686_1_gram55 : Tree 12 := .close 6 0x987398a187a187a3a983a341
private theorem box27686_1_gram55_checked : box27686_1_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram54_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram55_run (by decide +kernel)

private def box27686_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram54_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_1_gram56_run0 : Option (Grid 12) := box27686_1_gram56_run0Rows.map Grid.ofRows
private theorem box27686_1_gram56_run0_eq : (box27686_1_gram54_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_1_gram56_run0 := by decide +kernel

private theorem box27686_1_gram56_run : box27686_1_gram54_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_1_gram56_run0 :=
  box27686_1_gram56_run0_eq

def box27686_1_gram56 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_1_gram56_checked : box27686_1_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram54_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram56_run (by decide +kernel)

def box27686_1_gram54 : Tree 12 := .split 9 0x437143919831a97491739740a47197417031 1 10 (37896595626460) box27686_1_gram55 box27686_1_gram56
private theorem box27686_1_gram54_checked : box27686_1_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram52_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram54_run box27686_1_gram54_left_eq box27686_1_gram54_right_eq box27686_1_gram55_checked box27686_1_gram56_checked

def box27686_1_gram52 : Tree 12 := .split 0 0x0 1 7 (-132902723294452) box27686_1_gram53 box27686_1_gram54
private theorem box27686_1_gram52_checked : box27686_1_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram48_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram52_run box27686_1_gram52_left_eq box27686_1_gram52_right_eq box27686_1_gram53_checked box27686_1_gram54_checked

def box27686_1_gram48 : Tree 12 := .split 0 0x0 3 7 (-14426060611487) box27686_1_gram49 box27686_1_gram52
private theorem box27686_1_gram48_checked : box27686_1_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram47_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram48_run box27686_1_gram48_left_eq box27686_1_gram48_right_eq box27686_1_gram49_checked box27686_1_gram52_checked

private def box27686_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram47_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_1_gram57_run0 : Option (Grid 12) := box27686_1_gram57_run0Rows.map Grid.ofRows
private theorem box27686_1_gram57_run0_eq : (box27686_1_gram47_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_1_gram57_run0 := by decide +kernel

private theorem box27686_1_gram57_run : box27686_1_gram47_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_1_gram57_run0 :=
  box27686_1_gram57_run0_eq

private def box27686_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram57_run0 0 0 3 7 (-14426060611487) false).map Grid.toRows)
private def box27686_1_gram57_left : Option (Grid 12) := box27686_1_gram57_leftRows.map Grid.ofRows
private theorem box27686_1_gram57_left_eq : splitChild? row27686Orientation.signs box27686_1_gram57_run0 0 0 3 7 (-14426060611487) false = box27686_1_gram57_left := by decide +kernel

private def box27686_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram57_run0 0 0 3 7 (-14426060611487) true).map Grid.toRows)
private def box27686_1_gram57_right : Option (Grid 12) := box27686_1_gram57_rightRows.map Grid.ofRows
private theorem box27686_1_gram57_right_eq : splitChild? row27686Orientation.signs box27686_1_gram57_run0 0 0 3 7 (-14426060611487) true = box27686_1_gram57_right := by decide +kernel

private theorem box27686_1_gram58_run : box27686_1_gram57_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram57_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram57_left

private def box27686_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram57_left 0 0 1 7 (-132902723294452) false).map Grid.toRows)
private def box27686_1_gram58_left : Option (Grid 12) := box27686_1_gram58_leftRows.map Grid.ofRows
private theorem box27686_1_gram58_left_eq : splitChild? row27686Orientation.signs box27686_1_gram57_left 0 0 1 7 (-132902723294452) false = box27686_1_gram58_left := by decide +kernel

private def box27686_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram57_left 0 0 1 7 (-132902723294452) true).map Grid.toRows)
private def box27686_1_gram58_right : Option (Grid 12) := box27686_1_gram58_rightRows.map Grid.ofRows
private theorem box27686_1_gram58_right_eq : splitChild? row27686Orientation.signs box27686_1_gram57_left 0 0 1 7 (-132902723294452) true = box27686_1_gram58_right := by decide +kernel

private def box27686_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram58_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_1_gram59_run0 : Option (Grid 12) := box27686_1_gram59_run0Rows.map Grid.ofRows
private theorem box27686_1_gram59_run0_eq : (box27686_1_gram58_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_1_gram59_run0 := by decide +kernel

private theorem box27686_1_gram59_run : box27686_1_gram58_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_1_gram59_run0 :=
  box27686_1_gram59_run0_eq

def box27686_1_gram59 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_1_gram59_checked : box27686_1_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram58_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram59_run (by decide +kernel)

private def box27686_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram58_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_1_gram60_run0 : Option (Grid 12) := box27686_1_gram60_run0Rows.map Grid.ofRows
private theorem box27686_1_gram60_run0_eq : (box27686_1_gram58_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_1_gram60_run0 := by decide +kernel

private theorem box27686_1_gram60_run : box27686_1_gram58_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_1_gram60_run0 :=
  box27686_1_gram60_run0_eq

def box27686_1_gram60 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_1_gram60_checked : box27686_1_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram60_run (by decide +kernel)

def box27686_1_gram58 : Tree 12 := .split 0 0x0 1 7 (-132902723294452) box27686_1_gram59 box27686_1_gram60
private theorem box27686_1_gram58_checked : box27686_1_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram57_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram58_run box27686_1_gram58_left_eq box27686_1_gram58_right_eq box27686_1_gram59_checked box27686_1_gram60_checked

private theorem box27686_1_gram61_run : box27686_1_gram57_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram57_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram57_right

private def box27686_1_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram57_right 0 0 1 7 (-132902723294452) false).map Grid.toRows)
private def box27686_1_gram61_left : Option (Grid 12) := box27686_1_gram61_leftRows.map Grid.ofRows
private theorem box27686_1_gram61_left_eq : splitChild? row27686Orientation.signs box27686_1_gram57_right 0 0 1 7 (-132902723294452) false = box27686_1_gram61_left := by decide +kernel

private def box27686_1_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram57_right 0 0 1 7 (-132902723294452) true).map Grid.toRows)
private def box27686_1_gram61_right : Option (Grid 12) := box27686_1_gram61_rightRows.map Grid.ofRows
private theorem box27686_1_gram61_right_eq : splitChild? row27686Orientation.signs box27686_1_gram57_right 0 0 1 7 (-132902723294452) true = box27686_1_gram61_right := by decide +kernel

private def box27686_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram61_left.bind (run row27686Orientation.signs 7 0x9073437143709740a47197417031))).map Grid.toRows)
private def box27686_1_gram62_run0 : Option (Grid 12) := box27686_1_gram62_run0Rows.map Grid.ofRows
private theorem box27686_1_gram62_run0_eq : (box27686_1_gram61_left.bind (run row27686Orientation.signs 7 0x9073437143709740a47197417031)) = box27686_1_gram62_run0 := by decide +kernel

private theorem box27686_1_gram62_run : box27686_1_gram61_left.bind (run row27686Orientation.signs 7 0x9073437143709740a47197417031) = box27686_1_gram62_run0 :=
  box27686_1_gram62_run0_eq

private def box27686_1_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram62_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram62_left : Option (Grid 12) := box27686_1_gram62_leftRows.map Grid.ofRows
private theorem box27686_1_gram62_left_eq : splitChild? row27686Orientation.signs box27686_1_gram62_run0 0 0 1 10 (85399659460456) false = box27686_1_gram62_left := by decide +kernel

private def box27686_1_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram62_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram62_right : Option (Grid 12) := box27686_1_gram62_rightRows.map Grid.ofRows
private theorem box27686_1_gram62_right_eq : splitChild? row27686Orientation.signs box27686_1_gram62_run0 0 0 1 10 (85399659460456) true = box27686_1_gram62_right := by decide +kernel

private def box27686_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram62_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_1_gram63_run0 : Option (Grid 12) := box27686_1_gram63_run0Rows.map Grid.ofRows
private theorem box27686_1_gram63_run0_eq : (box27686_1_gram62_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_1_gram63_run0 := by decide +kernel

private theorem box27686_1_gram63_run : box27686_1_gram62_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_1_gram63_run0 :=
  box27686_1_gram63_run0_eq

def box27686_1_gram63 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_1_gram63_checked : box27686_1_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram62_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram63_run (by decide +kernel)

private def box27686_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram62_right.bind (run row27686Orientation.signs 12 0xa094a983a051a341a041987087a380a35073a471a341a041))).map Grid.toRows)
private def box27686_1_gram64_run0 : Option (Grid 12) := box27686_1_gram64_run0Rows.map Grid.ofRows
private theorem box27686_1_gram64_run0_eq : (box27686_1_gram62_right.bind (run row27686Orientation.signs 12 0xa094a983a051a341a041987087a380a35073a471a341a041)) = box27686_1_gram64_run0 := by decide +kernel

private theorem box27686_1_gram64_run : box27686_1_gram62_right.bind (run row27686Orientation.signs 12 0xa094a983a051a341a041987087a380a35073a471a341a041) = box27686_1_gram64_run0 :=
  box27686_1_gram64_run0_eq

def box27686_1_gram64 : Tree 12 := .close 12 0xa094a983a051a341a041987087a380a35073a471a341a041
private theorem box27686_1_gram64_checked : box27686_1_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram62_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram64_run (by decide +kernel)

def box27686_1_gram62 : Tree 12 := .split 7 0x9073437143709740a47197417031 1 10 (85399659460456) box27686_1_gram63 box27686_1_gram64
private theorem box27686_1_gram62_checked : box27686_1_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram61_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram62_run box27686_1_gram62_left_eq box27686_1_gram62_right_eq box27686_1_gram63_checked box27686_1_gram64_checked

private def box27686_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram61_right.bind (run row27686Orientation.signs 12 0x974091404031917343719740437575a154a1a47197417031))).map Grid.toRows)
private def box27686_1_gram65_run0 : Option (Grid 12) := box27686_1_gram65_run0Rows.map Grid.ofRows
private theorem box27686_1_gram65_run0_eq : (box27686_1_gram61_right.bind (run row27686Orientation.signs 12 0x974091404031917343719740437575a154a1a47197417031)) = box27686_1_gram65_run0 := by decide +kernel

private theorem box27686_1_gram65_run : box27686_1_gram61_right.bind (run row27686Orientation.signs 12 0x974091404031917343719740437575a154a1a47197417031) = box27686_1_gram65_run0 :=
  box27686_1_gram65_run0_eq

private def box27686_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram65_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram65_left : Option (Grid 12) := box27686_1_gram65_leftRows.map Grid.ofRows
private theorem box27686_1_gram65_left_eq : splitChild? row27686Orientation.signs box27686_1_gram65_run0 0 0 1 10 (85399659460456) false = box27686_1_gram65_left := by decide +kernel

private def box27686_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram65_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram65_right : Option (Grid 12) := box27686_1_gram65_rightRows.map Grid.ofRows
private theorem box27686_1_gram65_right_eq : splitChild? row27686Orientation.signs box27686_1_gram65_run0 0 0 1 10 (85399659460456) true = box27686_1_gram65_right := by decide +kernel

private def box27686_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram65_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_1_gram66_run0 : Option (Grid 12) := box27686_1_gram66_run0Rows.map Grid.ofRows
private theorem box27686_1_gram66_run0_eq : (box27686_1_gram65_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_1_gram66_run0 := by decide +kernel

private theorem box27686_1_gram66_run : box27686_1_gram65_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_1_gram66_run0 :=
  box27686_1_gram66_run0_eq

def box27686_1_gram66 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_1_gram66_checked : box27686_1_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram66_run (by decide +kernel)

private def box27686_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_1_gram67_run0 : Option (Grid 12) := box27686_1_gram67_run0Rows.map Grid.ofRows
private theorem box27686_1_gram67_run0_eq : (box27686_1_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_1_gram67_run0 := by decide +kernel

private theorem box27686_1_gram67_run : box27686_1_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_1_gram67_run0 :=
  box27686_1_gram67_run0_eq

def box27686_1_gram67 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_1_gram67_checked : box27686_1_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram67_run (by decide +kernel)

def box27686_1_gram65 : Tree 12 := .split 12 0x974091404031917343719740437575a154a1a47197417031 1 10 (85399659460456) box27686_1_gram66 box27686_1_gram67
private theorem box27686_1_gram65_checked : box27686_1_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram61_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram65_run box27686_1_gram65_left_eq box27686_1_gram65_right_eq box27686_1_gram66_checked box27686_1_gram67_checked

def box27686_1_gram61 : Tree 12 := .split 0 0x0 1 7 (-132902723294452) box27686_1_gram62 box27686_1_gram65
private theorem box27686_1_gram61_checked : box27686_1_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram61_run box27686_1_gram61_left_eq box27686_1_gram61_right_eq box27686_1_gram62_checked box27686_1_gram65_checked

def box27686_1_gram57 : Tree 12 := .split 2 0xa941a471 3 7 (-14426060611487) box27686_1_gram58 box27686_1_gram61
private theorem box27686_1_gram57_checked : box27686_1_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram47_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram57_run box27686_1_gram57_left_eq box27686_1_gram57_right_eq box27686_1_gram58_checked box27686_1_gram61_checked

def box27686_1_gram47 : Tree 12 := .split 0 0x0 1 10 (61648127543458) box27686_1_gram48 box27686_1_gram57
private theorem box27686_1_gram47_checked : box27686_1_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram47_run box27686_1_gram47_left_eq box27686_1_gram47_right_eq box27686_1_gram48_checked box27686_1_gram57_checked

def box27686_1_gram31 : Tree 12 := .split 0 0x0 1 7 (-156654255211450) box27686_1_gram32 box27686_1_gram47
private theorem box27686_1_gram31_checked : box27686_1_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram31_run box27686_1_gram31_left_eq box27686_1_gram31_right_eq box27686_1_gram32_checked box27686_1_gram47_checked

def box27686_1_gram17 : Tree 12 := .split 0 0x0 3 7 (-38713102795591) box27686_1_gram18 box27686_1_gram31
theorem box27686_1_gram17_checked : box27686_1_gram17.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram17_run box27686_1_gram17_left_eq box27686_1_gram17_right_eq box27686_1_gram18_checked box27686_1_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
