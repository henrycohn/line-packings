module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_0_gram17_run : box27686_0_gram16_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram16_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram16_left

private def box27686_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram16_left 0 0 3 7 (-39161985503971) false).map Grid.toRows)
private def box27686_0_gram17_left : Option (Grid 12) := box27686_0_gram17_leftRows.map Grid.ofRows
private theorem box27686_0_gram17_left_eq : splitChild? row27686Orientation.signs box27686_0_gram16_left 0 0 3 7 (-39161985503971) false = box27686_0_gram17_left := by decide +kernel

private def box27686_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram16_left 0 0 3 7 (-39161985503971) true).map Grid.toRows)
private def box27686_0_gram17_right : Option (Grid 12) := box27686_0_gram17_rightRows.map Grid.ofRows
private theorem box27686_0_gram17_right_eq : splitChild? row27686Orientation.signs box27686_0_gram16_left 0 0 3 7 (-39161985503971) true = box27686_0_gram17_right := by decide +kernel

private theorem box27686_0_gram18_run : box27686_0_gram17_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram17_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram17_left

private def box27686_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram17_left 0 0 1 7 (-156381920337463) false).map Grid.toRows)
private def box27686_0_gram18_left : Option (Grid 12) := box27686_0_gram18_leftRows.map Grid.ofRows
private theorem box27686_0_gram18_left_eq : splitChild? row27686Orientation.signs box27686_0_gram17_left 0 0 1 7 (-156381920337463) false = box27686_0_gram18_left := by decide +kernel

private def box27686_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram17_left 0 0 1 7 (-156381920337463) true).map Grid.toRows)
private def box27686_0_gram18_right : Option (Grid 12) := box27686_0_gram18_rightRows.map Grid.ofRows
private theorem box27686_0_gram18_right_eq : splitChild? row27686Orientation.signs box27686_0_gram17_left 0 0 1 7 (-156381920337463) true = box27686_0_gram18_right := by decide +kernel

private def box27686_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram18_left.bind (run row27686Orientation.signs 24 0x439170319173734197404391703191737341974043917031917373414391917373414391917391745471974075417031))).map Grid.toRows)
private def box27686_0_gram19_run0 : Option (Grid 12) := box27686_0_gram19_run0Rows.map Grid.ofRows
private theorem box27686_0_gram19_run0_eq : (box27686_0_gram18_left.bind (run row27686Orientation.signs 24 0x439170319173734197404391703191737341974043917031917373414391917373414391917391745471974075417031)) = box27686_0_gram19_run0 := by decide +kernel

private theorem box27686_0_gram19_run : box27686_0_gram18_left.bind (run row27686Orientation.signs 24 0x439170319173734197404391703191737341974043917031917373414391917373414391917391745471974075417031) = box27686_0_gram19_run0 :=
  box27686_0_gram19_run0_eq

private def box27686_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram19_run0 0 0 1 10 (61200558828427) false).map Grid.toRows)
private def box27686_0_gram19_left : Option (Grid 12) := box27686_0_gram19_leftRows.map Grid.ofRows
private theorem box27686_0_gram19_left_eq : splitChild? row27686Orientation.signs box27686_0_gram19_run0 0 0 1 10 (61200558828427) false = box27686_0_gram19_left := by decide +kernel

private def box27686_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram19_run0 0 0 1 10 (61200558828427) true).map Grid.toRows)
private def box27686_0_gram19_right : Option (Grid 12) := box27686_0_gram19_rightRows.map Grid.ofRows
private theorem box27686_0_gram19_right_eq : splitChild? row27686Orientation.signs box27686_0_gram19_run0 0 0 1 10 (61200558828427) true = box27686_0_gram19_right := by decide +kernel

private def box27686_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram19_left.bind (run row27686Orientation.signs 10 0x73a88793a34198319173a4714371734171a4a451))).map Grid.toRows)
private def box27686_0_gram20_run0 : Option (Grid 12) := box27686_0_gram20_run0Rows.map Grid.ofRows
private theorem box27686_0_gram20_run0_eq : (box27686_0_gram19_left.bind (run row27686Orientation.signs 10 0x73a88793a34198319173a4714371734171a4a451)) = box27686_0_gram20_run0 := by decide +kernel

private theorem box27686_0_gram20_run : box27686_0_gram19_left.bind (run row27686Orientation.signs 10 0x73a88793a34198319173a4714371734171a4a451) = box27686_0_gram20_run0 :=
  box27686_0_gram20_run0_eq

def box27686_0_gram20 : Tree 12 := .close 10 0x73a88793a34198319173a4714371734171a4a451
private theorem box27686_0_gram20_checked : box27686_0_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram20_run (by decide +kernel)

private def box27686_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram19_right.bind (run row27686Orientation.signs 18 0x983191734371734143704391703191737341439191737341974043917031917373419740))).map Grid.toRows)
private def box27686_0_gram21_run0 : Option (Grid 12) := box27686_0_gram21_run0Rows.map Grid.ofRows
private theorem box27686_0_gram21_run0_eq : (box27686_0_gram19_right.bind (run row27686Orientation.signs 18 0x983191734371734143704391703191737341439191737341974043917031917373419740)) = box27686_0_gram21_run0 := by decide +kernel

private theorem box27686_0_gram21_run : box27686_0_gram19_right.bind (run row27686Orientation.signs 18 0x983191734371734143704391703191737341439191737341974043917031917373419740) = box27686_0_gram21_run0 :=
  box27686_0_gram21_run0_eq

private def box27686_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram21_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram21_left : Option (Grid 12) := box27686_0_gram21_leftRows.map Grid.ofRows
private theorem box27686_0_gram21_left_eq : splitChild? row27686Orientation.signs box27686_0_gram21_run0 0 0 1 10 (84995899205686) false = box27686_0_gram21_left := by decide +kernel

private def box27686_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram21_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram21_right : Option (Grid 12) := box27686_0_gram21_rightRows.map Grid.ofRows
private theorem box27686_0_gram21_right_eq : splitChild? row27686Orientation.signs box27686_0_gram21_run0 0 0 1 10 (84995899205686) true = box27686_0_gram21_right := by decide +kernel

private def box27686_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram21_left.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_0_gram22_run0 : Option (Grid 12) := box27686_0_gram22_run0Rows.map Grid.ofRows
private theorem box27686_0_gram22_run0_eq : (box27686_0_gram21_left.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_0_gram22_run0 := by decide +kernel

private theorem box27686_0_gram22_run : box27686_0_gram21_left.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_0_gram22_run0 :=
  box27686_0_gram22_run0_eq

private def box27686_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram22_run0 0 0 1 7 (-180177260714722) false).map Grid.toRows)
private def box27686_0_gram22_left : Option (Grid 12) := box27686_0_gram22_leftRows.map Grid.ofRows
private theorem box27686_0_gram22_left_eq : splitChild? row27686Orientation.signs box27686_0_gram22_run0 0 0 1 7 (-180177260714722) false = box27686_0_gram22_left := by decide +kernel

private def box27686_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram22_run0 0 0 1 7 (-180177260714722) true).map Grid.toRows)
private def box27686_0_gram22_right : Option (Grid 12) := box27686_0_gram22_rightRows.map Grid.ofRows
private theorem box27686_0_gram22_right_eq : splitChild? row27686Orientation.signs box27686_0_gram22_run0 0 0 1 7 (-180177260714722) true = box27686_0_gram22_right := by decide +kernel

private def box27686_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram22_left.bind (run row27686Orientation.signs 18 0xa094a9839073a471a341a04140319870974071a4a97487a39073a4714371a07173417041))).map Grid.toRows)
private def box27686_0_gram23_run0 : Option (Grid 12) := box27686_0_gram23_run0Rows.map Grid.ofRows
private theorem box27686_0_gram23_run0_eq : (box27686_0_gram22_left.bind (run row27686Orientation.signs 18 0xa094a9839073a471a341a04140319870974071a4a97487a39073a4714371a07173417041)) = box27686_0_gram23_run0 := by decide +kernel

private theorem box27686_0_gram23_run : box27686_0_gram22_left.bind (run row27686Orientation.signs 18 0xa094a9839073a471a341a04140319870974071a4a97487a39073a4714371a07173417041) = box27686_0_gram23_run0 :=
  box27686_0_gram23_run0_eq

def box27686_0_gram23 : Tree 12 := .close 18 0xa094a9839073a471a341a04140319870974071a4a97487a39073a4714371a07173417041
private theorem box27686_0_gram23_checked : box27686_0_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram23_run (by decide +kernel)

private def box27686_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram22_right.bind (run row27686Orientation.signs 3 0x73a887937341))).map Grid.toRows)
private def box27686_0_gram24_run0 : Option (Grid 12) := box27686_0_gram24_run0Rows.map Grid.ofRows
private theorem box27686_0_gram24_run0_eq : (box27686_0_gram22_right.bind (run row27686Orientation.signs 3 0x73a887937341)) = box27686_0_gram24_run0 := by decide +kernel

private theorem box27686_0_gram24_run : box27686_0_gram22_right.bind (run row27686Orientation.signs 3 0x73a887937341) = box27686_0_gram24_run0 :=
  box27686_0_gram24_run0_eq

def box27686_0_gram24 : Tree 12 := .close 3 0x73a887937341
private theorem box27686_0_gram24_checked : box27686_0_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram24_run (by decide +kernel)

def box27686_0_gram22 : Tree 12 := .split 2 0xa341a471 1 7 (-180177260714722) box27686_0_gram23 box27686_0_gram24
private theorem box27686_0_gram22_checked : box27686_0_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram22_run box27686_0_gram22_left_eq box27686_0_gram22_right_eq box27686_0_gram23_checked box27686_0_gram24_checked

private def box27686_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram21_right.bind (run row27686Orientation.signs 8 0xa983a051a341a0415041a97454a1a471))).map Grid.toRows)
private def box27686_0_gram25_run0 : Option (Grid 12) := box27686_0_gram25_run0Rows.map Grid.ofRows
private theorem box27686_0_gram25_run0_eq : (box27686_0_gram21_right.bind (run row27686Orientation.signs 8 0xa983a051a341a0415041a97454a1a471)) = box27686_0_gram25_run0 := by decide +kernel

private theorem box27686_0_gram25_run : box27686_0_gram21_right.bind (run row27686Orientation.signs 8 0xa983a051a341a0415041a97454a1a471) = box27686_0_gram25_run0 :=
  box27686_0_gram25_run0_eq

private def box27686_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram25_run0 0 0 1 7 (-180177260714722) false).map Grid.toRows)
private def box27686_0_gram25_left : Option (Grid 12) := box27686_0_gram25_leftRows.map Grid.ofRows
private theorem box27686_0_gram25_left_eq : splitChild? row27686Orientation.signs box27686_0_gram25_run0 0 0 1 7 (-180177260714722) false = box27686_0_gram25_left := by decide +kernel

private def box27686_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram25_run0 0 0 1 7 (-180177260714722) true).map Grid.toRows)
private def box27686_0_gram25_right : Option (Grid 12) := box27686_0_gram25_rightRows.map Grid.ofRows
private theorem box27686_0_gram25_right_eq : splitChild? row27686Orientation.signs box27686_0_gram25_run0 0 0 1 7 (-180177260714722) true = box27686_0_gram25_right := by decide +kernel

private def box27686_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram25_left.bind (run row27686Orientation.signs 10 0xa983a341a9709870974087a39073a47143717041))).map Grid.toRows)
private def box27686_0_gram26_run0 : Option (Grid 12) := box27686_0_gram26_run0Rows.map Grid.ofRows
private theorem box27686_0_gram26_run0_eq : (box27686_0_gram25_left.bind (run row27686Orientation.signs 10 0xa983a341a9709870974087a39073a47143717041)) = box27686_0_gram26_run0 := by decide +kernel

private theorem box27686_0_gram26_run : box27686_0_gram25_left.bind (run row27686Orientation.signs 10 0xa983a341a9709870974087a39073a47143717041) = box27686_0_gram26_run0 :=
  box27686_0_gram26_run0_eq

def box27686_0_gram26 : Tree 12 := .close 10 0xa983a341a9709870974087a39073a47143717041
private theorem box27686_0_gram26_checked : box27686_0_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram26_run (by decide +kernel)

private def box27686_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram25_right.bind (run row27686Orientation.signs 12 0xa983a3419831a490a970974091739073a471437173417031))).map Grid.toRows)
private def box27686_0_gram27_run0 : Option (Grid 12) := box27686_0_gram27_run0Rows.map Grid.ofRows
private theorem box27686_0_gram27_run0_eq : (box27686_0_gram25_right.bind (run row27686Orientation.signs 12 0xa983a3419831a490a970974091739073a471437173417031)) = box27686_0_gram27_run0 := by decide +kernel

private theorem box27686_0_gram27_run : box27686_0_gram25_right.bind (run row27686Orientation.signs 12 0xa983a3419831a490a970974091739073a471437173417031) = box27686_0_gram27_run0 :=
  box27686_0_gram27_run0_eq

def box27686_0_gram27 : Tree 12 := .close 12 0xa983a3419831a490a970974091739073a471437173417031
private theorem box27686_0_gram27_checked : box27686_0_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram27_run (by decide +kernel)

def box27686_0_gram25 : Tree 12 := .split 8 0xa983a051a341a0415041a97454a1a471 1 7 (-180177260714722) box27686_0_gram26 box27686_0_gram27
private theorem box27686_0_gram25_checked : box27686_0_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram25_run box27686_0_gram25_left_eq box27686_0_gram25_right_eq box27686_0_gram26_checked box27686_0_gram27_checked

def box27686_0_gram21 : Tree 12 := .split 18 0x983191734371734143704391703191737341439191737341974043917031917373419740 1 10 (84995899205686) box27686_0_gram22 box27686_0_gram25
private theorem box27686_0_gram21_checked : box27686_0_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram21_run box27686_0_gram21_left_eq box27686_0_gram21_right_eq box27686_0_gram22_checked box27686_0_gram25_checked

def box27686_0_gram19 : Tree 12 := .split 24 0x439170319173734197404391703191737341974043917031917373414391917373414391917391745471974075417031 1 10 (61200558828427) box27686_0_gram20 box27686_0_gram21
private theorem box27686_0_gram19_checked : box27686_0_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram19_run box27686_0_gram19_left_eq box27686_0_gram19_right_eq box27686_0_gram20_checked box27686_0_gram21_checked

private def box27686_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram18_right.bind (run row27686Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27686_0_gram28_run0 : Option (Grid 12) := box27686_0_gram28_run0Rows.map Grid.ofRows
private theorem box27686_0_gram28_run0_eq : (box27686_0_gram18_right.bind (run row27686Orientation.signs 1 0x5471)) = box27686_0_gram28_run0 := by decide +kernel

private theorem box27686_0_gram28_run : box27686_0_gram18_right.bind (run row27686Orientation.signs 1 0x5471) = box27686_0_gram28_run0 :=
  box27686_0_gram28_run0_eq

private def box27686_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram28_run0 0 0 1 10 (61200558828427) false).map Grid.toRows)
private def box27686_0_gram28_left : Option (Grid 12) := box27686_0_gram28_leftRows.map Grid.ofRows
private theorem box27686_0_gram28_left_eq : splitChild? row27686Orientation.signs box27686_0_gram28_run0 0 0 1 10 (61200558828427) false = box27686_0_gram28_left := by decide +kernel

private def box27686_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram28_run0 0 0 1 10 (61200558828427) true).map Grid.toRows)
private def box27686_0_gram28_right : Option (Grid 12) := box27686_0_gram28_rightRows.map Grid.ofRows
private theorem box27686_0_gram28_right_eq : splitChild? row27686Orientation.signs box27686_0_gram28_run0 0 0 1 10 (61200558828427) true = box27686_0_gram28_right := by decide +kernel

private def box27686_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram28_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_0_gram29_run0 : Option (Grid 12) := box27686_0_gram29_run0Rows.map Grid.ofRows
private theorem box27686_0_gram29_run0_eq : (box27686_0_gram28_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_0_gram29_run0 := by decide +kernel

private theorem box27686_0_gram29_run : box27686_0_gram28_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_0_gram29_run0 :=
  box27686_0_gram29_run0_eq

private def box27686_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram29_run0 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram29_left : Option (Grid 12) := box27686_0_gram29_leftRows.map Grid.ofRows
private theorem box27686_0_gram29_left_eq : splitChild? row27686Orientation.signs box27686_0_gram29_run0 0 0 1 7 (-132586579960204) false = box27686_0_gram29_left := by decide +kernel

private def box27686_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram29_run0 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram29_right : Option (Grid 12) := box27686_0_gram29_rightRows.map Grid.ofRows
private theorem box27686_0_gram29_right_eq : splitChild? row27686Orientation.signs box27686_0_gram29_run0 0 0 1 7 (-132586579960204) true = box27686_0_gram29_right := by decide +kernel

private def box27686_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram29_left.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_0_gram30_run0 : Option (Grid 12) := box27686_0_gram30_run0Rows.map Grid.ofRows
private theorem box27686_0_gram30_run0_eq : (box27686_0_gram29_left.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_0_gram30_run0 := by decide +kernel

private theorem box27686_0_gram30_run : box27686_0_gram29_left.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_0_gram30_run0 :=
  box27686_0_gram30_run0_eq

def box27686_0_gram30 : Tree 12 := .close 3 0x417343717341
private theorem box27686_0_gram30_checked : box27686_0_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram30_run (by decide +kernel)

private def box27686_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram29_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_0_gram31_run0 : Option (Grid 12) := box27686_0_gram31_run0Rows.map Grid.ofRows
private theorem box27686_0_gram31_run0_eq : (box27686_0_gram29_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_0_gram31_run0 := by decide +kernel

private theorem box27686_0_gram31_run : box27686_0_gram29_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_0_gram31_run0 :=
  box27686_0_gram31_run0_eq

def box27686_0_gram31 : Tree 12 := .close 3 0x714343717341
private theorem box27686_0_gram31_checked : box27686_0_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram31_run (by decide +kernel)

def box27686_0_gram29 : Tree 12 := .split 3 0x437575a154a1 1 7 (-132586579960204) box27686_0_gram30 box27686_0_gram31
private theorem box27686_0_gram29_checked : box27686_0_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram29_run box27686_0_gram29_left_eq box27686_0_gram29_right_eq box27686_0_gram30_checked box27686_0_gram31_checked

private def box27686_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram28_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_0_gram32_run0 : Option (Grid 12) := box27686_0_gram32_run0Rows.map Grid.ofRows
private theorem box27686_0_gram32_run0_eq : (box27686_0_gram28_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_0_gram32_run0 := by decide +kernel

private theorem box27686_0_gram32_run : box27686_0_gram28_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_0_gram32_run0 :=
  box27686_0_gram32_run0_eq

private def box27686_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram32_run0 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram32_left : Option (Grid 12) := box27686_0_gram32_leftRows.map Grid.ofRows
private theorem box27686_0_gram32_left_eq : splitChild? row27686Orientation.signs box27686_0_gram32_run0 0 0 1 7 (-132586579960204) false = box27686_0_gram32_left := by decide +kernel

private def box27686_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram32_run0 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram32_right : Option (Grid 12) := box27686_0_gram32_rightRows.map Grid.ofRows
private theorem box27686_0_gram32_right_eq : splitChild? row27686Orientation.signs box27686_0_gram32_run0 0 0 1 7 (-132586579960204) true = box27686_0_gram32_right := by decide +kernel

private def box27686_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram32_left.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_0_gram33_run0 : Option (Grid 12) := box27686_0_gram33_run0Rows.map Grid.ofRows
private theorem box27686_0_gram33_run0_eq : (box27686_0_gram32_left.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_0_gram33_run0 := by decide +kernel

private theorem box27686_0_gram33_run : box27686_0_gram32_left.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_0_gram33_run0 :=
  box27686_0_gram33_run0_eq

def box27686_0_gram33 : Tree 12 := .close 3 0x417343717341
private theorem box27686_0_gram33_checked : box27686_0_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram33_run (by decide +kernel)

private def box27686_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram32_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_0_gram34_run0 : Option (Grid 12) := box27686_0_gram34_run0Rows.map Grid.ofRows
private theorem box27686_0_gram34_run0_eq : (box27686_0_gram32_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_0_gram34_run0 := by decide +kernel

private theorem box27686_0_gram34_run : box27686_0_gram32_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_0_gram34_run0 :=
  box27686_0_gram34_run0_eq

def box27686_0_gram34 : Tree 12 := .close 3 0x714343717341
private theorem box27686_0_gram34_checked : box27686_0_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram34_run (by decide +kernel)

def box27686_0_gram32 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-132586579960204) box27686_0_gram33 box27686_0_gram34
private theorem box27686_0_gram32_checked : box27686_0_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram32_run box27686_0_gram32_left_eq box27686_0_gram32_right_eq box27686_0_gram33_checked box27686_0_gram34_checked

def box27686_0_gram28 : Tree 12 := .split 1 0x5471 1 10 (61200558828427) box27686_0_gram29 box27686_0_gram32
private theorem box27686_0_gram28_checked : box27686_0_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram28_run box27686_0_gram28_left_eq box27686_0_gram28_right_eq box27686_0_gram29_checked box27686_0_gram32_checked

def box27686_0_gram18 : Tree 12 := .split 0 0x0 1 7 (-156381920337463) box27686_0_gram19 box27686_0_gram28
private theorem box27686_0_gram18_checked : box27686_0_gram18.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram18_run box27686_0_gram18_left_eq box27686_0_gram18_right_eq box27686_0_gram19_checked box27686_0_gram28_checked

private theorem box27686_0_gram35_run : box27686_0_gram17_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram17_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram17_right

private def box27686_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram17_right 0 0 1 7 (-156381920337463) false).map Grid.toRows)
private def box27686_0_gram35_left : Option (Grid 12) := box27686_0_gram35_leftRows.map Grid.ofRows
private theorem box27686_0_gram35_left_eq : splitChild? row27686Orientation.signs box27686_0_gram17_right 0 0 1 7 (-156381920337463) false = box27686_0_gram35_left := by decide +kernel

private def box27686_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram17_right 0 0 1 7 (-156381920337463) true).map Grid.toRows)
private def box27686_0_gram35_right : Option (Grid 12) := box27686_0_gram35_rightRows.map Grid.ofRows
private theorem box27686_0_gram35_right_eq : splitChild? row27686Orientation.signs box27686_0_gram17_right 0 0 1 7 (-156381920337463) true = box27686_0_gram35_right := by decide +kernel

private def box27686_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram35_left.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_0_gram36_run0 : Option (Grid 12) := box27686_0_gram36_run0Rows.map Grid.ofRows
private theorem box27686_0_gram36_run0_eq : (box27686_0_gram35_left.bind (run row27686Orientation.signs 1 0x9741)) = box27686_0_gram36_run0 := by decide +kernel

private theorem box27686_0_gram36_run : box27686_0_gram35_left.bind (run row27686Orientation.signs 1 0x9741) = box27686_0_gram36_run0 :=
  box27686_0_gram36_run0_eq

private def box27686_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram36_run0 0 0 1 10 (61200558828427) false).map Grid.toRows)
private def box27686_0_gram36_left : Option (Grid 12) := box27686_0_gram36_leftRows.map Grid.ofRows
private theorem box27686_0_gram36_left_eq : splitChild? row27686Orientation.signs box27686_0_gram36_run0 0 0 1 10 (61200558828427) false = box27686_0_gram36_left := by decide +kernel

private def box27686_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram36_run0 0 0 1 10 (61200558828427) true).map Grid.toRows)
private def box27686_0_gram36_right : Option (Grid 12) := box27686_0_gram36_rightRows.map Grid.ofRows
private theorem box27686_0_gram36_right_eq : splitChild? row27686Orientation.signs box27686_0_gram36_run0 0 0 1 10 (61200558828427) true = box27686_0_gram36_right := by decide +kernel

private def box27686_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram36_left.bind (run row27686Orientation.signs 23 0x71a4a1749174a471703171a4a174a47171a4a174a47171a4a174a471609771a4765375a1a4719740a174a4717031))).map Grid.toRows)
private def box27686_0_gram37_run0 : Option (Grid 12) := box27686_0_gram37_run0Rows.map Grid.ofRows
private theorem box27686_0_gram37_run0_eq : (box27686_0_gram36_left.bind (run row27686Orientation.signs 23 0x71a4a1749174a471703171a4a174a47171a4a174a47171a4a174a471609771a4765375a1a4719740a174a4717031)) = box27686_0_gram37_run0 := by decide +kernel

private theorem box27686_0_gram37_run : box27686_0_gram36_left.bind (run row27686Orientation.signs 23 0x71a4a1749174a471703171a4a174a47171a4a174a47171a4a174a471609771a4765375a1a4719740a174a4717031) = box27686_0_gram37_run0 :=
  box27686_0_gram37_run0_eq

private def box27686_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram37_run0 0 0 3 7 (-14848526844376) false).map Grid.toRows)
private def box27686_0_gram37_left : Option (Grid 12) := box27686_0_gram37_leftRows.map Grid.ofRows
private theorem box27686_0_gram37_left_eq : splitChild? row27686Orientation.signs box27686_0_gram37_run0 0 0 3 7 (-14848526844376) false = box27686_0_gram37_left := by decide +kernel

private def box27686_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram37_run0 0 0 3 7 (-14848526844376) true).map Grid.toRows)
private def box27686_0_gram37_right : Option (Grid 12) := box27686_0_gram37_rightRows.map Grid.ofRows
private theorem box27686_0_gram37_right_eq : splitChild? row27686Orientation.signs box27686_0_gram37_run0 0 0 3 7 (-14848526844376) true = box27686_0_gram37_right := by decide +kernel

private def box27686_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram37_left.bind (run row27686Orientation.signs 10 0x73a88793a34198319173a4719740907370314370))).map Grid.toRows)
private def box27686_0_gram38_run0 : Option (Grid 12) := box27686_0_gram38_run0Rows.map Grid.ofRows
private theorem box27686_0_gram38_run0_eq : (box27686_0_gram37_left.bind (run row27686Orientation.signs 10 0x73a88793a34198319173a4719740907370314370)) = box27686_0_gram38_run0 := by decide +kernel

private theorem box27686_0_gram38_run : box27686_0_gram37_left.bind (run row27686Orientation.signs 10 0x73a88793a34198319173a4719740907370314370) = box27686_0_gram38_run0 :=
  box27686_0_gram38_run0_eq

def box27686_0_gram38 : Tree 12 := .close 10 0x73a88793a34198319173a4719740907370314370
private theorem box27686_0_gram38_checked : box27686_0_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram38_run (by decide +kernel)

private def box27686_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram37_right.bind (run row27686Orientation.signs 32 0x82a787939863a27196737653637063979673607376536370639796736073765375a1a47163704370974021303210639771a480939673907360737653a47170316370639771a4a1747653a4719670637097402130632071a4a17491739073765375a1a47132717031))).map Grid.toRows)
private def box27686_0_gram39_run0 : Option (Grid 12) := box27686_0_gram39_run0Rows.map Grid.ofRows
private theorem box27686_0_gram39_run0_eq : (box27686_0_gram37_right.bind (run row27686Orientation.signs 32 0x82a787939863a27196737653637063979673607376536370639796736073765375a1a47163704370974021303210639771a480939673907360737653a47170316370639771a4a1747653a4719670637097402130632071a4a17491739073765375a1a47132717031)) = box27686_0_gram39_run0 := by decide +kernel

private def box27686_0_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram39_run0.bind (run row27686Orientation.signs 20 0x82a787939863a27196737653637063979673607376536370639796736073765375a1a47163704370))).map Grid.toRows)
private def box27686_0_gram39_run32 : Option (Grid 12) := box27686_0_gram39_run32Rows.map Grid.ofRows
private theorem box27686_0_gram39_run32_eq : (box27686_0_gram39_run0.bind (run row27686Orientation.signs 20 0x82a787939863a27196737653637063979673607376536370639796736073765375a1a47163704370)) = box27686_0_gram39_run32 := by decide +kernel

private theorem box27686_0_gram39_run : box27686_0_gram37_right.bind (run row27686Orientation.signs 52 0x82a787939863a27196737653637063979673607376536370639796736073765375a1a47163704370974021303210639771a480939673907360737653a47170316370639771a4a1747653a4719670637097402130632071a4a17491739073765375a1a47132717031) = box27686_0_gram39_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x82a787939863a27196737653637063979673607376536370639796736073765375a1a47163704370974021303210639771a480939673907360737653a47170316370639771a4a1747653a4719670637097402130632071a4a17491739073765375a1a47132717031 box27686_0_gram39_run0_eq (box27686_0_gram39_run32_eq)

private def box27686_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram39_run32 0 0 1 10 (39796678804821) false).map Grid.toRows)
private def box27686_0_gram39_left : Option (Grid 12) := box27686_0_gram39_leftRows.map Grid.ofRows
private theorem box27686_0_gram39_left_eq : splitChild? row27686Orientation.signs box27686_0_gram39_run32 0 0 1 10 (39796678804821) false = box27686_0_gram39_left := by decide +kernel

private def box27686_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram39_run32 0 0 1 10 (39796678804821) true).map Grid.toRows)
private def box27686_0_gram39_right : Option (Grid 12) := box27686_0_gram39_rightRows.map Grid.ofRows
private theorem box27686_0_gram39_right_eq : splitChild? row27686Orientation.signs box27686_0_gram39_run32 0 0 1 10 (39796678804821) true = box27686_0_gram39_right := by decide +kernel

private def box27686_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram39_left.bind (run row27686Orientation.signs 3 0x82a1a271a251))).map Grid.toRows)
private def box27686_0_gram40_run0 : Option (Grid 12) := box27686_0_gram40_run0Rows.map Grid.ofRows
private theorem box27686_0_gram40_run0_eq : (box27686_0_gram39_left.bind (run row27686Orientation.signs 3 0x82a1a271a251)) = box27686_0_gram40_run0 := by decide +kernel

private theorem box27686_0_gram40_run : box27686_0_gram39_left.bind (run row27686Orientation.signs 3 0x82a1a271a251) = box27686_0_gram40_run0 :=
  box27686_0_gram40_run0_eq

def box27686_0_gram40 : Tree 12 := .close 3 0x82a1a271a251
private theorem box27686_0_gram40_checked : box27686_0_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram40_run (by decide +kernel)

private def box27686_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram39_right.bind (run row27686Orientation.signs 23 0x80a7a09787a380a38793a983a083a07390739863a941a34170316370437073a8639771a49673765375a1a471a341))).map Grid.toRows)
private def box27686_0_gram41_run0 : Option (Grid 12) := box27686_0_gram41_run0Rows.map Grid.ofRows
private theorem box27686_0_gram41_run0_eq : (box27686_0_gram39_right.bind (run row27686Orientation.signs 23 0x80a7a09787a380a38793a983a083a07390739863a941a34170316370437073a8639771a49673765375a1a471a341)) = box27686_0_gram41_run0 := by decide +kernel

private theorem box27686_0_gram41_run : box27686_0_gram39_right.bind (run row27686Orientation.signs 23 0x80a7a09787a380a38793a983a083a07390739863a941a34170316370437073a8639771a49673765375a1a471a341) = box27686_0_gram41_run0 :=
  box27686_0_gram41_run0_eq

def box27686_0_gram41 : Tree 12 := .close 23 0x80a7a09787a380a38793a983a083a07390739863a941a34170316370437073a8639771a49673765375a1a471a341
private theorem box27686_0_gram41_checked : box27686_0_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram41_run (by decide +kernel)

def box27686_0_gram39 : Tree 12 := .split 52 0x82a787939863a27196737653637063979673607376536370639796736073765375a1a47163704370974021303210639771a480939673907360737653a47170316370639771a4a1747653a4719670637097402130632071a4a17491739073765375a1a47132717031 1 10 (39796678804821) box27686_0_gram40 box27686_0_gram41
private theorem box27686_0_gram39_checked : box27686_0_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram37_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram39_run box27686_0_gram39_left_eq box27686_0_gram39_right_eq box27686_0_gram40_checked box27686_0_gram41_checked

def box27686_0_gram37 : Tree 12 := .split 23 0x71a4a1749174a471703171a4a174a47171a4a174a47171a4a174a471609771a4765375a1a4719740a174a4717031 3 7 (-14848526844376) box27686_0_gram38 box27686_0_gram39
private theorem box27686_0_gram37_checked : box27686_0_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram36_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram37_run box27686_0_gram37_left_eq box27686_0_gram37_right_eq box27686_0_gram38_checked box27686_0_gram39_checked

private theorem box27686_0_gram42_run : box27686_0_gram36_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram36_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram36_right

private def box27686_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram36_right 0 0 3 7 (-14848526844376) false).map Grid.toRows)
private def box27686_0_gram42_left : Option (Grid 12) := box27686_0_gram42_leftRows.map Grid.ofRows
private theorem box27686_0_gram42_left_eq : splitChild? row27686Orientation.signs box27686_0_gram36_right 0 0 3 7 (-14848526844376) false = box27686_0_gram42_left := by decide +kernel

private def box27686_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram36_right 0 0 3 7 (-14848526844376) true).map Grid.toRows)
private def box27686_0_gram42_right : Option (Grid 12) := box27686_0_gram42_rightRows.map Grid.ofRows
private theorem box27686_0_gram42_right_eq : splitChild? row27686Orientation.signs box27686_0_gram36_right 0 0 3 7 (-14848526844376) true = box27686_0_gram42_right := by decide +kernel

private def box27686_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram42_left.bind (run row27686Orientation.signs 5 0x97409073437097407031))).map Grid.toRows)
private def box27686_0_gram43_run0 : Option (Grid 12) := box27686_0_gram43_run0Rows.map Grid.ofRows
private theorem box27686_0_gram43_run0_eq : (box27686_0_gram42_left.bind (run row27686Orientation.signs 5 0x97409073437097407031)) = box27686_0_gram43_run0 := by decide +kernel

private theorem box27686_0_gram43_run : box27686_0_gram42_left.bind (run row27686Orientation.signs 5 0x97409073437097407031) = box27686_0_gram43_run0 :=
  box27686_0_gram43_run0_eq

private def box27686_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram43_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram43_left : Option (Grid 12) := box27686_0_gram43_leftRows.map Grid.ofRows
private theorem box27686_0_gram43_left_eq : splitChild? row27686Orientation.signs box27686_0_gram43_run0 0 0 1 10 (84995899205686) false = box27686_0_gram43_left := by decide +kernel

private def box27686_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram43_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram43_right : Option (Grid 12) := box27686_0_gram43_rightRows.map Grid.ofRows
private theorem box27686_0_gram43_right_eq : splitChild? row27686Orientation.signs box27686_0_gram43_run0 0 0 1 10 (84995899205686) true = box27686_0_gram43_right := by decide +kernel

private theorem box27686_0_gram44_run : box27686_0_gram43_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram43_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram43_left

private def box27686_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram43_left 0 0 1 7 (-180177260714722) false).map Grid.toRows)
private def box27686_0_gram44_left : Option (Grid 12) := box27686_0_gram44_leftRows.map Grid.ofRows
private theorem box27686_0_gram44_left_eq : splitChild? row27686Orientation.signs box27686_0_gram43_left 0 0 1 7 (-180177260714722) false = box27686_0_gram44_left := by decide +kernel

private def box27686_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram43_left 0 0 1 7 (-180177260714722) true).map Grid.toRows)
private def box27686_0_gram44_right : Option (Grid 12) := box27686_0_gram44_rightRows.map Grid.ofRows
private theorem box27686_0_gram44_right_eq : splitChild? row27686Orientation.signs box27686_0_gram43_left 0 0 1 7 (-180177260714722) true = box27686_0_gram44_right := by decide +kernel

private def box27686_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram44_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_0_gram45_run0 : Option (Grid 12) := box27686_0_gram45_run0Rows.map Grid.ofRows
private theorem box27686_0_gram45_run0_eq : (box27686_0_gram44_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_0_gram45_run0 := by decide +kernel

private theorem box27686_0_gram45_run : box27686_0_gram44_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_0_gram45_run0 :=
  box27686_0_gram45_run0_eq

def box27686_0_gram45 : Tree 12 := .close 2 0x31203271
private theorem box27686_0_gram45_checked : box27686_0_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram45_run (by decide +kernel)

private def box27686_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram44_right.bind (run row27686Orientation.signs 14 0x80a4a094a97480a38493a983a0838091a341a04198319173a4714371))).map Grid.toRows)
private def box27686_0_gram46_run0 : Option (Grid 12) := box27686_0_gram46_run0Rows.map Grid.ofRows
private theorem box27686_0_gram46_run0_eq : (box27686_0_gram44_right.bind (run row27686Orientation.signs 14 0x80a4a094a97480a38493a983a0838091a341a04198319173a4714371)) = box27686_0_gram46_run0 := by decide +kernel

private theorem box27686_0_gram46_run : box27686_0_gram44_right.bind (run row27686Orientation.signs 14 0x80a4a094a97480a38493a983a0838091a341a04198319173a4714371) = box27686_0_gram46_run0 :=
  box27686_0_gram46_run0_eq

def box27686_0_gram46 : Tree 12 := .close 14 0x80a4a094a97480a38493a983a0838091a341a04198319173a4714371
private theorem box27686_0_gram46_checked : box27686_0_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram46_run (by decide +kernel)

def box27686_0_gram44 : Tree 12 := .split 0 0x0 1 7 (-180177260714722) box27686_0_gram45 box27686_0_gram46
private theorem box27686_0_gram44_checked : box27686_0_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram43_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram44_run box27686_0_gram44_left_eq box27686_0_gram44_right_eq box27686_0_gram45_checked box27686_0_gram46_checked

private def box27686_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram43_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_0_gram47_run0 : Option (Grid 12) := box27686_0_gram47_run0Rows.map Grid.ofRows
private theorem box27686_0_gram47_run0_eq : (box27686_0_gram43_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_0_gram47_run0 := by decide +kernel

private theorem box27686_0_gram47_run : box27686_0_gram43_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_0_gram47_run0 :=
  box27686_0_gram47_run0_eq

private def box27686_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram47_run0 0 0 1 7 (-180177260714722) false).map Grid.toRows)
private def box27686_0_gram47_left : Option (Grid 12) := box27686_0_gram47_leftRows.map Grid.ofRows
private theorem box27686_0_gram47_left_eq : splitChild? row27686Orientation.signs box27686_0_gram47_run0 0 0 1 7 (-180177260714722) false = box27686_0_gram47_left := by decide +kernel

private def box27686_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram47_run0 0 0 1 7 (-180177260714722) true).map Grid.toRows)
private def box27686_0_gram47_right : Option (Grid 12) := box27686_0_gram47_rightRows.map Grid.ofRows
private theorem box27686_0_gram47_right_eq : splitChild? row27686Orientation.signs box27686_0_gram47_run0 0 0 1 7 (-180177260714722) true = box27686_0_gram47_right := by decide +kernel

private def box27686_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram47_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_0_gram48_run0 : Option (Grid 12) := box27686_0_gram48_run0Rows.map Grid.ofRows
private theorem box27686_0_gram48_run0_eq : (box27686_0_gram47_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_0_gram48_run0 := by decide +kernel

private theorem box27686_0_gram48_run : box27686_0_gram47_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_0_gram48_run0 :=
  box27686_0_gram48_run0_eq

def box27686_0_gram48 : Tree 12 := .close 2 0x31203271
private theorem box27686_0_gram48_checked : box27686_0_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram47_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram48_run (by decide +kernel)

private def box27686_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram47_right.bind (run row27686Orientation.signs 9 0xa094a983a083a341a04198319173a4714371))).map Grid.toRows)
private def box27686_0_gram49_run0 : Option (Grid 12) := box27686_0_gram49_run0Rows.map Grid.ofRows
private theorem box27686_0_gram49_run0_eq : (box27686_0_gram47_right.bind (run row27686Orientation.signs 9 0xa094a983a083a341a04198319173a4714371)) = box27686_0_gram49_run0 := by decide +kernel

private theorem box27686_0_gram49_run : box27686_0_gram47_right.bind (run row27686Orientation.signs 9 0xa094a983a083a341a04198319173a4714371) = box27686_0_gram49_run0 :=
  box27686_0_gram49_run0_eq

def box27686_0_gram49 : Tree 12 := .close 9 0xa094a983a083a341a04198319173a4714371
private theorem box27686_0_gram49_checked : box27686_0_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram47_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram49_run (by decide +kernel)

def box27686_0_gram47 : Tree 12 := .split 1 0xa974 1 7 (-180177260714722) box27686_0_gram48 box27686_0_gram49
private theorem box27686_0_gram47_checked : box27686_0_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram43_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram47_run box27686_0_gram47_left_eq box27686_0_gram47_right_eq box27686_0_gram48_checked box27686_0_gram49_checked

def box27686_0_gram43 : Tree 12 := .split 5 0x97409073437097407031 1 10 (84995899205686) box27686_0_gram44 box27686_0_gram47
private theorem box27686_0_gram43_checked : box27686_0_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram42_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram43_run box27686_0_gram43_left_eq box27686_0_gram43_right_eq box27686_0_gram44_checked box27686_0_gram47_checked

private def box27686_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram42_right.bind (run row27686Orientation.signs 19 0x90735073a471983170314370974071309174907370319740713070317130a9749173a4717031))).map Grid.toRows)
private def box27686_0_gram50_run0 : Option (Grid 12) := box27686_0_gram50_run0Rows.map Grid.ofRows
private theorem box27686_0_gram50_run0_eq : (box27686_0_gram42_right.bind (run row27686Orientation.signs 19 0x90735073a471983170314370974071309174907370319740713070317130a9749173a4717031)) = box27686_0_gram50_run0 := by decide +kernel

private theorem box27686_0_gram50_run : box27686_0_gram42_right.bind (run row27686Orientation.signs 19 0x90735073a471983170314370974071309174907370319740713070317130a9749173a4717031) = box27686_0_gram50_run0 :=
  box27686_0_gram50_run0_eq

private def box27686_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram50_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram50_left : Option (Grid 12) := box27686_0_gram50_leftRows.map Grid.ofRows
private theorem box27686_0_gram50_left_eq : splitChild? row27686Orientation.signs box27686_0_gram50_run0 0 0 1 10 (84995899205686) false = box27686_0_gram50_left := by decide +kernel

private def box27686_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram50_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram50_right : Option (Grid 12) := box27686_0_gram50_rightRows.map Grid.ofRows
private theorem box27686_0_gram50_right_eq : splitChild? row27686Orientation.signs box27686_0_gram50_run0 0 0 1 10 (84995899205686) true = box27686_0_gram50_right := by decide +kernel

private def box27686_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram50_left.bind (run row27686Orientation.signs 8 0xa38787a38793a341987087a3a471a341))).map Grid.toRows)
private def box27686_0_gram51_run0 : Option (Grid 12) := box27686_0_gram51_run0Rows.map Grid.ofRows
private theorem box27686_0_gram51_run0_eq : (box27686_0_gram50_left.bind (run row27686Orientation.signs 8 0xa38787a38793a341987087a3a471a341)) = box27686_0_gram51_run0 := by decide +kernel

private theorem box27686_0_gram51_run : box27686_0_gram50_left.bind (run row27686Orientation.signs 8 0xa38787a38793a341987087a3a471a341) = box27686_0_gram51_run0 :=
  box27686_0_gram51_run0_eq

def box27686_0_gram51 : Tree 12 := .close 8 0xa38787a38793a341987087a3a471a341
private theorem box27686_0_gram51_checked : box27686_0_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram50_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram51_run (by decide +kernel)

private def box27686_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram50_right.bind (run row27686Orientation.signs 32 0xa083a073a3417031a490a37080a973a8a983a083a341a4909870873080a9a983a083a970987080a980a3a051a0415041a97087a3a983a07354a1a471a051a341))).map Grid.toRows)
private def box27686_0_gram52_run0 : Option (Grid 12) := box27686_0_gram52_run0Rows.map Grid.ofRows
private theorem box27686_0_gram52_run0_eq : (box27686_0_gram50_right.bind (run row27686Orientation.signs 32 0xa083a073a3417031a490a37080a973a8a983a083a341a4909870873080a9a983a083a970987080a980a3a051a0415041a97087a3a983a07354a1a471a051a341)) = box27686_0_gram52_run0 := by decide +kernel

private theorem box27686_0_gram52_run : box27686_0_gram50_right.bind (run row27686Orientation.signs 32 0xa083a073a3417031a490a37080a973a8a983a083a341a4909870873080a9a983a083a970987080a980a3a051a0415041a97087a3a983a07354a1a471a051a341) = box27686_0_gram52_run0 :=
  box27686_0_gram52_run0_eq

def box27686_0_gram52 : Tree 12 := .close 32 0xa083a073a3417031a490a37080a973a8a983a083a341a4909870873080a9a983a083a970987080a980a3a051a0415041a97087a3a983a07354a1a471a051a341
private theorem box27686_0_gram52_checked : box27686_0_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram50_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram52_run (by decide +kernel)

def box27686_0_gram50 : Tree 12 := .split 19 0x90735073a471983170314370974071309174907370319740713070317130a9749173a4717031 1 10 (84995899205686) box27686_0_gram51 box27686_0_gram52
private theorem box27686_0_gram50_checked : box27686_0_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram42_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram50_run box27686_0_gram50_left_eq box27686_0_gram50_right_eq box27686_0_gram51_checked box27686_0_gram52_checked

def box27686_0_gram42 : Tree 12 := .split 0 0x0 3 7 (-14848526844376) box27686_0_gram43 box27686_0_gram50
private theorem box27686_0_gram42_checked : box27686_0_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram36_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram42_run box27686_0_gram42_left_eq box27686_0_gram42_right_eq box27686_0_gram43_checked box27686_0_gram50_checked

def box27686_0_gram36 : Tree 12 := .split 1 0x9741 1 10 (61200558828427) box27686_0_gram37 box27686_0_gram42
private theorem box27686_0_gram36_checked : box27686_0_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram35_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram36_run box27686_0_gram36_left_eq box27686_0_gram36_right_eq box27686_0_gram37_checked box27686_0_gram42_checked

private theorem box27686_0_gram53_run : box27686_0_gram35_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram35_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram35_right

private def box27686_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram35_right 0 0 1 10 (61200558828427) false).map Grid.toRows)
private def box27686_0_gram53_left : Option (Grid 12) := box27686_0_gram53_leftRows.map Grid.ofRows
private theorem box27686_0_gram53_left_eq : splitChild? row27686Orientation.signs box27686_0_gram35_right 0 0 1 10 (61200558828427) false = box27686_0_gram53_left := by decide +kernel

private def box27686_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram35_right 0 0 1 10 (61200558828427) true).map Grid.toRows)
private def box27686_0_gram53_right : Option (Grid 12) := box27686_0_gram53_rightRows.map Grid.ofRows
private theorem box27686_0_gram53_right_eq : splitChild? row27686Orientation.signs box27686_0_gram35_right 0 0 1 10 (61200558828427) true = box27686_0_gram53_right := by decide +kernel

private theorem box27686_0_gram54_run : box27686_0_gram53_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram53_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram53_left

private def box27686_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram53_left 0 0 3 7 (-14848526844376) false).map Grid.toRows)
private def box27686_0_gram54_left : Option (Grid 12) := box27686_0_gram54_leftRows.map Grid.ofRows
private theorem box27686_0_gram54_left_eq : splitChild? row27686Orientation.signs box27686_0_gram53_left 0 0 3 7 (-14848526844376) false = box27686_0_gram54_left := by decide +kernel

private def box27686_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram53_left 0 0 3 7 (-14848526844376) true).map Grid.toRows)
private def box27686_0_gram54_right : Option (Grid 12) := box27686_0_gram54_rightRows.map Grid.ofRows
private theorem box27686_0_gram54_right_eq : splitChild? row27686Orientation.signs box27686_0_gram53_left 0 0 3 7 (-14848526844376) true = box27686_0_gram54_right := by decide +kernel

private theorem box27686_0_gram55_run : box27686_0_gram54_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram54_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram54_left

private def box27686_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram54_left 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram55_left : Option (Grid 12) := box27686_0_gram55_leftRows.map Grid.ofRows
private theorem box27686_0_gram55_left_eq : splitChild? row27686Orientation.signs box27686_0_gram54_left 0 0 1 7 (-132586579960204) false = box27686_0_gram55_left := by decide +kernel

private def box27686_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram54_left 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram55_right : Option (Grid 12) := box27686_0_gram55_rightRows.map Grid.ofRows
private theorem box27686_0_gram55_right_eq : splitChild? row27686Orientation.signs box27686_0_gram54_left 0 0 1 7 (-132586579960204) true = box27686_0_gram55_right := by decide +kernel

private def box27686_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram55_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031))).map Grid.toRows)
private def box27686_0_gram56_run0 : Option (Grid 12) := box27686_0_gram56_run0Rows.map Grid.ofRows
private theorem box27686_0_gram56_run0_eq : (box27686_0_gram55_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031)) = box27686_0_gram56_run0 := by decide +kernel

private theorem box27686_0_gram56_run : box27686_0_gram55_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031) = box27686_0_gram56_run0 :=
  box27686_0_gram56_run0_eq

def box27686_0_gram56 : Tree 12 := .close 7 0x73a8879191739740a37197417031
private theorem box27686_0_gram56_checked : box27686_0_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram55_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram56_run (by decide +kernel)

private def box27686_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram55_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031))).map Grid.toRows)
private def box27686_0_gram57_run0 : Option (Grid 12) := box27686_0_gram57_run0Rows.map Grid.ofRows
private theorem box27686_0_gram57_run0_eq : (box27686_0_gram55_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031)) = box27686_0_gram57_run0 := by decide +kernel

private theorem box27686_0_gram57_run : box27686_0_gram55_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031) = box27686_0_gram57_run0 :=
  box27686_0_gram57_run0_eq

def box27686_0_gram57 : Tree 12 := .close 7 0x73a8879191739740a37197417031
private theorem box27686_0_gram57_checked : box27686_0_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram55_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram57_run (by decide +kernel)

def box27686_0_gram55 : Tree 12 := .split 0 0x0 1 7 (-132586579960204) box27686_0_gram56 box27686_0_gram57
private theorem box27686_0_gram55_checked : box27686_0_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram54_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram55_run box27686_0_gram55_left_eq box27686_0_gram55_right_eq box27686_0_gram56_checked box27686_0_gram57_checked

private theorem box27686_0_gram58_run : box27686_0_gram54_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram54_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram54_right

private def box27686_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram54_right 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram58_left : Option (Grid 12) := box27686_0_gram58_leftRows.map Grid.ofRows
private theorem box27686_0_gram58_left_eq : splitChild? row27686Orientation.signs box27686_0_gram54_right 0 0 1 7 (-132586579960204) false = box27686_0_gram58_left := by decide +kernel

private def box27686_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram54_right 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram58_right : Option (Grid 12) := box27686_0_gram58_rightRows.map Grid.ofRows
private theorem box27686_0_gram58_right_eq : splitChild? row27686Orientation.signs box27686_0_gram54_right 0 0 1 7 (-132586579960204) true = box27686_0_gram58_right := by decide +kernel

private def box27686_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram58_left.bind (run row27686Orientation.signs 16 0x73a88793983173a891738791a341974091739073437143709740a47197417031))).map Grid.toRows)
private def box27686_0_gram59_run0 : Option (Grid 12) := box27686_0_gram59_run0Rows.map Grid.ofRows
private theorem box27686_0_gram59_run0_eq : (box27686_0_gram58_left.bind (run row27686Orientation.signs 16 0x73a88793983173a891738791a341974091739073437143709740a47197417031)) = box27686_0_gram59_run0 := by decide +kernel

private theorem box27686_0_gram59_run : box27686_0_gram58_left.bind (run row27686Orientation.signs 16 0x73a88793983173a891738791a341974091739073437143709740a47197417031) = box27686_0_gram59_run0 :=
  box27686_0_gram59_run0_eq

def box27686_0_gram59 : Tree 12 := .close 16 0x73a88793983173a891738791a341974091739073437143709740a47197417031
private theorem box27686_0_gram59_checked : box27686_0_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram58_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram59_run (by decide +kernel)

private def box27686_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram58_right.bind (run row27686Orientation.signs 27 0x73a88793a3719740703173a88793974073a88793703173a8879387919831917397409140a34140314371439191739740a47197417031))).map Grid.toRows)
private def box27686_0_gram60_run0 : Option (Grid 12) := box27686_0_gram60_run0Rows.map Grid.ofRows
private theorem box27686_0_gram60_run0_eq : (box27686_0_gram58_right.bind (run row27686Orientation.signs 27 0x73a88793a3719740703173a88793974073a88793703173a8879387919831917397409140a34140314371439191739740a47197417031)) = box27686_0_gram60_run0 := by decide +kernel

private theorem box27686_0_gram60_run : box27686_0_gram58_right.bind (run row27686Orientation.signs 27 0x73a88793a3719740703173a88793974073a88793703173a8879387919831917397409140a34140314371439191739740a47197417031) = box27686_0_gram60_run0 :=
  box27686_0_gram60_run0_eq

def box27686_0_gram60 : Tree 12 := .close 27 0x73a88793a3719740703173a88793974073a88793703173a8879387919831917397409140a34140314371439191739740a47197417031
private theorem box27686_0_gram60_checked : box27686_0_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram58_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram60_run (by decide +kernel)

def box27686_0_gram58 : Tree 12 := .split 0 0x0 1 7 (-132586579960204) box27686_0_gram59 box27686_0_gram60
private theorem box27686_0_gram58_checked : box27686_0_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram54_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram58_run box27686_0_gram58_left_eq box27686_0_gram58_right_eq box27686_0_gram59_checked box27686_0_gram60_checked

def box27686_0_gram54 : Tree 12 := .split 0 0x0 3 7 (-14848526844376) box27686_0_gram55 box27686_0_gram58
private theorem box27686_0_gram54_checked : box27686_0_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram53_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram54_run box27686_0_gram54_left_eq box27686_0_gram54_right_eq box27686_0_gram55_checked box27686_0_gram58_checked

private def box27686_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram53_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_0_gram61_run0 : Option (Grid 12) := box27686_0_gram61_run0Rows.map Grid.ofRows
private theorem box27686_0_gram61_run0_eq : (box27686_0_gram53_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_0_gram61_run0 := by decide +kernel

private theorem box27686_0_gram61_run : box27686_0_gram53_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_0_gram61_run0 :=
  box27686_0_gram61_run0_eq

private def box27686_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram61_run0 0 0 3 7 (-14848526844376) false).map Grid.toRows)
private def box27686_0_gram61_left : Option (Grid 12) := box27686_0_gram61_leftRows.map Grid.ofRows
private theorem box27686_0_gram61_left_eq : splitChild? row27686Orientation.signs box27686_0_gram61_run0 0 0 3 7 (-14848526844376) false = box27686_0_gram61_left := by decide +kernel

private def box27686_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram61_run0 0 0 3 7 (-14848526844376) true).map Grid.toRows)
private def box27686_0_gram61_right : Option (Grid 12) := box27686_0_gram61_rightRows.map Grid.ofRows
private theorem box27686_0_gram61_right_eq : splitChild? row27686Orientation.signs box27686_0_gram61_run0 0 0 3 7 (-14848526844376) true = box27686_0_gram61_right := by decide +kernel

private theorem box27686_0_gram62_run : box27686_0_gram61_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram61_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram61_left

private def box27686_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram61_left 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram62_left : Option (Grid 12) := box27686_0_gram62_leftRows.map Grid.ofRows
private theorem box27686_0_gram62_left_eq : splitChild? row27686Orientation.signs box27686_0_gram61_left 0 0 1 7 (-132586579960204) false = box27686_0_gram62_left := by decide +kernel

private def box27686_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram61_left 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram62_right : Option (Grid 12) := box27686_0_gram62_rightRows.map Grid.ofRows
private theorem box27686_0_gram62_right_eq : splitChild? row27686Orientation.signs box27686_0_gram61_left 0 0 1 7 (-132586579960204) true = box27686_0_gram62_right := by decide +kernel

private def box27686_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram62_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_0_gram63_run0 : Option (Grid 12) := box27686_0_gram63_run0Rows.map Grid.ofRows
private theorem box27686_0_gram63_run0_eq : (box27686_0_gram62_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_0_gram63_run0 := by decide +kernel

private theorem box27686_0_gram63_run : box27686_0_gram62_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_0_gram63_run0 :=
  box27686_0_gram63_run0_eq

def box27686_0_gram63 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_0_gram63_checked : box27686_0_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram62_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram63_run (by decide +kernel)

private def box27686_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram62_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_0_gram64_run0 : Option (Grid 12) := box27686_0_gram64_run0Rows.map Grid.ofRows
private theorem box27686_0_gram64_run0_eq : (box27686_0_gram62_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_0_gram64_run0 := by decide +kernel

private theorem box27686_0_gram64_run : box27686_0_gram62_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_0_gram64_run0 :=
  box27686_0_gram64_run0_eq

def box27686_0_gram64 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_0_gram64_checked : box27686_0_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram62_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram64_run (by decide +kernel)

def box27686_0_gram62 : Tree 12 := .split 0 0x0 1 7 (-132586579960204) box27686_0_gram63 box27686_0_gram64
private theorem box27686_0_gram62_checked : box27686_0_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram61_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram62_run box27686_0_gram62_left_eq box27686_0_gram62_right_eq box27686_0_gram63_checked box27686_0_gram64_checked

private theorem box27686_0_gram65_run : box27686_0_gram61_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram61_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram61_right

private def box27686_0_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram61_right 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram65_left : Option (Grid 12) := box27686_0_gram65_leftRows.map Grid.ofRows
private theorem box27686_0_gram65_left_eq : splitChild? row27686Orientation.signs box27686_0_gram61_right 0 0 1 7 (-132586579960204) false = box27686_0_gram65_left := by decide +kernel

private def box27686_0_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram61_right 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram65_right : Option (Grid 12) := box27686_0_gram65_rightRows.map Grid.ofRows
private theorem box27686_0_gram65_right_eq : splitChild? row27686Orientation.signs box27686_0_gram61_right 0 0 1 7 (-132586579960204) true = box27686_0_gram65_right := by decide +kernel

private def box27686_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram65_left.bind (run row27686Orientation.signs 16 0xa940879180919831a08391734031974090734371a04143709740a47197417031))).map Grid.toRows)
private def box27686_0_gram66_run0 : Option (Grid 12) := box27686_0_gram66_run0Rows.map Grid.ofRows
private theorem box27686_0_gram66_run0_eq : (box27686_0_gram65_left.bind (run row27686Orientation.signs 16 0xa940879180919831a08391734031974090734371a04143709740a47197417031)) = box27686_0_gram66_run0 := by decide +kernel

private theorem box27686_0_gram66_run : box27686_0_gram65_left.bind (run row27686Orientation.signs 16 0xa940879180919831a08391734031974090734371a04143709740a47197417031) = box27686_0_gram66_run0 :=
  box27686_0_gram66_run0_eq

private def box27686_0_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram66_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram66_left : Option (Grid 12) := box27686_0_gram66_leftRows.map Grid.ofRows
private theorem box27686_0_gram66_left_eq : splitChild? row27686Orientation.signs box27686_0_gram66_run0 0 0 1 10 (84995899205686) false = box27686_0_gram66_left := by decide +kernel

private def box27686_0_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram66_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram66_right : Option (Grid 12) := box27686_0_gram66_rightRows.map Grid.ofRows
private theorem box27686_0_gram66_right_eq : splitChild? row27686Orientation.signs box27686_0_gram66_run0 0 0 1 10 (84995899205686) true = box27686_0_gram66_right := by decide +kernel

private def box27686_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram66_left.bind (run row27686Orientation.signs 10 0x807387a18091703173a891a487a3a983a471a341))).map Grid.toRows)
private def box27686_0_gram67_run0 : Option (Grid 12) := box27686_0_gram67_run0Rows.map Grid.ofRows
private theorem box27686_0_gram67_run0_eq : (box27686_0_gram66_left.bind (run row27686Orientation.signs 10 0x807387a18091703173a891a487a3a983a471a341)) = box27686_0_gram67_run0 := by decide +kernel

private theorem box27686_0_gram67_run : box27686_0_gram66_left.bind (run row27686Orientation.signs 10 0x807387a18091703173a891a487a3a983a471a341) = box27686_0_gram67_run0 :=
  box27686_0_gram67_run0_eq

def box27686_0_gram67 : Tree 12 := .close 10 0x807387a18091703173a891a487a3a983a471a341
private theorem box27686_0_gram67_checked : box27686_0_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram66_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram67_run (by decide +kernel)

private def box27686_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram66_right.bind (run row27686Orientation.signs 12 0xa983a341a4909870a94087a380a3a983a083a471a341a041))).map Grid.toRows)
private def box27686_0_gram68_run0 : Option (Grid 12) := box27686_0_gram68_run0Rows.map Grid.ofRows
private theorem box27686_0_gram68_run0_eq : (box27686_0_gram66_right.bind (run row27686Orientation.signs 12 0xa983a341a4909870a94087a380a3a983a083a471a341a041)) = box27686_0_gram68_run0 := by decide +kernel

private theorem box27686_0_gram68_run : box27686_0_gram66_right.bind (run row27686Orientation.signs 12 0xa983a341a4909870a94087a380a3a983a083a471a341a041) = box27686_0_gram68_run0 :=
  box27686_0_gram68_run0_eq

def box27686_0_gram68 : Tree 12 := .close 12 0xa983a341a4909870a94087a380a3a983a083a471a341a041
private theorem box27686_0_gram68_checked : box27686_0_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram66_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram68_run (by decide +kernel)

def box27686_0_gram66 : Tree 12 := .split 16 0xa940879180919831a08391734031974090734371a04143709740a47197417031 1 10 (84995899205686) box27686_0_gram67 box27686_0_gram68
private theorem box27686_0_gram66_checked : box27686_0_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram65_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram66_run box27686_0_gram66_left_eq box27686_0_gram66_right_eq box27686_0_gram67_checked box27686_0_gram68_checked

private def box27686_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram65_right.bind (run row27686Orientation.signs 9 0x917343719740437575a154a1a47197417031))).map Grid.toRows)
private def box27686_0_gram69_run0 : Option (Grid 12) := box27686_0_gram69_run0Rows.map Grid.ofRows
private theorem box27686_0_gram69_run0_eq : (box27686_0_gram65_right.bind (run row27686Orientation.signs 9 0x917343719740437575a154a1a47197417031)) = box27686_0_gram69_run0 := by decide +kernel

private theorem box27686_0_gram69_run : box27686_0_gram65_right.bind (run row27686Orientation.signs 9 0x917343719740437575a154a1a47197417031) = box27686_0_gram69_run0 :=
  box27686_0_gram69_run0_eq

private def box27686_0_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram69_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram69_left : Option (Grid 12) := box27686_0_gram69_leftRows.map Grid.ofRows
private theorem box27686_0_gram69_left_eq : splitChild? row27686Orientation.signs box27686_0_gram69_run0 0 0 1 10 (84995899205686) false = box27686_0_gram69_left := by decide +kernel

private def box27686_0_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram69_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram69_right : Option (Grid 12) := box27686_0_gram69_rightRows.map Grid.ofRows
private theorem box27686_0_gram69_right_eq : splitChild? row27686Orientation.signs box27686_0_gram69_run0 0 0 1 10 (84995899205686) true = box27686_0_gram69_right := by decide +kernel

private def box27686_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram69_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_0_gram70_run0 : Option (Grid 12) := box27686_0_gram70_run0Rows.map Grid.ofRows
private theorem box27686_0_gram70_run0_eq : (box27686_0_gram69_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_0_gram70_run0 := by decide +kernel

private theorem box27686_0_gram70_run : box27686_0_gram69_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_0_gram70_run0 :=
  box27686_0_gram70_run0_eq

def box27686_0_gram70 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_0_gram70_checked : box27686_0_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram69_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram70_run (by decide +kernel)

private def box27686_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram69_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_0_gram71_run0 : Option (Grid 12) := box27686_0_gram71_run0Rows.map Grid.ofRows
private theorem box27686_0_gram71_run0_eq : (box27686_0_gram69_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_0_gram71_run0 := by decide +kernel

private theorem box27686_0_gram71_run : box27686_0_gram69_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_0_gram71_run0 :=
  box27686_0_gram71_run0_eq

def box27686_0_gram71 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_0_gram71_checked : box27686_0_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram69_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram71_run (by decide +kernel)

def box27686_0_gram69 : Tree 12 := .split 9 0x917343719740437575a154a1a47197417031 1 10 (84995899205686) box27686_0_gram70 box27686_0_gram71
private theorem box27686_0_gram69_checked : box27686_0_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram65_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram69_run box27686_0_gram69_left_eq box27686_0_gram69_right_eq box27686_0_gram70_checked box27686_0_gram71_checked

def box27686_0_gram65 : Tree 12 := .split 0 0x0 1 7 (-132586579960204) box27686_0_gram66 box27686_0_gram69
private theorem box27686_0_gram65_checked : box27686_0_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram61_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram65_run box27686_0_gram65_left_eq box27686_0_gram65_right_eq box27686_0_gram66_checked box27686_0_gram69_checked

def box27686_0_gram61 : Tree 12 := .split 2 0xa941a471 3 7 (-14848526844376) box27686_0_gram62 box27686_0_gram65
private theorem box27686_0_gram61_checked : box27686_0_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram53_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram61_run box27686_0_gram61_left_eq box27686_0_gram61_right_eq box27686_0_gram62_checked box27686_0_gram65_checked

def box27686_0_gram53 : Tree 12 := .split 0 0x0 1 10 (61200558828427) box27686_0_gram54 box27686_0_gram61
private theorem box27686_0_gram53_checked : box27686_0_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram35_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram53_run box27686_0_gram53_left_eq box27686_0_gram53_right_eq box27686_0_gram54_checked box27686_0_gram61_checked

def box27686_0_gram35 : Tree 12 := .split 0 0x0 1 7 (-156381920337463) box27686_0_gram36 box27686_0_gram53
private theorem box27686_0_gram35_checked : box27686_0_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram35_run box27686_0_gram35_left_eq box27686_0_gram35_right_eq box27686_0_gram36_checked box27686_0_gram53_checked

def box27686_0_gram17 : Tree 12 := .split 0 0x0 3 7 (-39161985503971) box27686_0_gram18 box27686_0_gram35
theorem box27686_0_gram17_checked : box27686_0_gram17.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram17_run box27686_0_gram17_left_eq box27686_0_gram17_right_eq box27686_0_gram18_checked box27686_0_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
