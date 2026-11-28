module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram509_run : box17503_2_gram489_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram489_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram489_right

private def box17503_2_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram489_right 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram509_left : Option (Grid 11) := box17503_2_gram509_leftRows.map Grid.ofRows
private theorem box17503_2_gram509_left_eq : splitChild? row17503Orientation.signs box17503_2_gram489_right 0 0 1 8 (170531361739392) false = box17503_2_gram509_left := by decide +kernel

private def box17503_2_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram489_right 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram509_right : Option (Grid 11) := box17503_2_gram509_rightRows.map Grid.ofRows
private theorem box17503_2_gram509_right_eq : splitChild? row17503Orientation.signs box17503_2_gram489_right 0 0 1 8 (170531361739392) true = box17503_2_gram509_right := by decide +kernel

private def box17503_2_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram509_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram510_run0 : Option (Grid 11) := box17503_2_gram510_run0Rows.map Grid.ofRows
private theorem box17503_2_gram510_run0_eq : (box17503_2_gram509_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram510_run0 := by decide +kernel

private theorem box17503_2_gram510_run : box17503_2_gram509_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram510_run0 :=
  box17503_2_gram510_run0_eq

private def box17503_2_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram510_run0 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram510_left : Option (Grid 11) := box17503_2_gram510_leftRows.map Grid.ofRows
private theorem box17503_2_gram510_left_eq : splitChild? row17503Orientation.signs box17503_2_gram510_run0 0 0 8 10 (-105126949014550) false = box17503_2_gram510_left := by decide +kernel

private def box17503_2_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram510_run0 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram510_right : Option (Grid 11) := box17503_2_gram510_rightRows.map Grid.ofRows
private theorem box17503_2_gram510_right_eq : splitChild? row17503Orientation.signs box17503_2_gram510_run0 0 0 8 10 (-105126949014550) true = box17503_2_gram510_right := by decide +kernel

private def box17503_2_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram510_left.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_2_gram511_run0 : Option (Grid 11) := box17503_2_gram511_run0Rows.map Grid.ofRows
private theorem box17503_2_gram511_run0_eq : (box17503_2_gram510_left.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_2_gram511_run0 := by decide +kernel

private theorem box17503_2_gram511_run : box17503_2_gram510_left.bind (run row17503Orientation.signs 1 0x75a8) = box17503_2_gram511_run0 :=
  box17503_2_gram511_run0_eq

private def box17503_2_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram511_run0 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram511_left : Option (Grid 11) := box17503_2_gram511_leftRows.map Grid.ofRows
private theorem box17503_2_gram511_left_eq : splitChild? row17503Orientation.signs box17503_2_gram511_run0 0 0 1 10 (105126949014548) false = box17503_2_gram511_left := by decide +kernel

private def box17503_2_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram511_run0 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram511_right : Option (Grid 11) := box17503_2_gram511_rightRows.map Grid.ofRows
private theorem box17503_2_gram511_right_eq : splitChild? row17503Orientation.signs box17503_2_gram511_run0 0 0 1 10 (105126949014548) true = box17503_2_gram511_right := by decide +kernel

private def box17503_2_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram511_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_2_gram512_run0 : Option (Grid 11) := box17503_2_gram512_run0Rows.map Grid.ofRows
private theorem box17503_2_gram512_run0_eq : (box17503_2_gram511_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_2_gram512_run0 := by decide +kernel

private theorem box17503_2_gram512_run : box17503_2_gram511_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_2_gram512_run0 :=
  box17503_2_gram512_run0_eq

private def box17503_2_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram512_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram512_left : Option (Grid 11) := box17503_2_gram512_leftRows.map Grid.ofRows
private theorem box17503_2_gram512_left_eq : splitChild? row17503Orientation.signs box17503_2_gram512_run0 0 0 1 8 (158043378044919) false = box17503_2_gram512_left := by decide +kernel

private def box17503_2_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram512_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram512_right : Option (Grid 11) := box17503_2_gram512_rightRows.map Grid.ofRows
private theorem box17503_2_gram512_right_eq : splitChild? row17503Orientation.signs box17503_2_gram512_run0 0 0 1 8 (158043378044919) true = box17503_2_gram512_right := by decide +kernel

private def box17503_2_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram512_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_2_gram513_run0 : Option (Grid 11) := box17503_2_gram513_run0Rows.map Grid.ofRows
private theorem box17503_2_gram513_run0_eq : (box17503_2_gram512_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a0818031)) = box17503_2_gram513_run0 := by decide +kernel

private def box17503_2_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram513_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a981))).map Grid.toRows)
private def box17503_2_gram513_run8 : Option (Grid 11) := box17503_2_gram513_run8Rows.map Grid.ofRows
private theorem box17503_2_gram513_run8_eq : (box17503_2_gram513_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a981)) = box17503_2_gram513_run8 := by decide +kernel

private theorem box17503_2_gram513_run : box17503_2_gram512_left.bind (run row17503Orientation.signs 13 0x927697a192a172a1a981a251215051a850a8918484a1a0818031) = box17503_2_gram513_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a981a251215051a850a8918484a1a0818031 box17503_2_gram513_run0_eq (box17503_2_gram513_run8_eq)

def box17503_2_gram513 : Tree 11 := .close 13 0x927697a192a172a1a981a251215051a850a8918484a1a0818031
private theorem box17503_2_gram513_checked : box17503_2_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram512_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram513_run (by decide +kernel)

private def box17503_2_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram512_right.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a991a89276a98597a4954374a154a192a172a1748193814381a251a941215053a891a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram514_run0 : Option (Grid 11) := box17503_2_gram514_run0Rows.map Grid.ofRows
private theorem box17503_2_gram514_run0_eq : (box17503_2_gram512_right.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a991a89276a98597a4954374a154a192a172a1748193814381a251a941215053a891a851a850a8918487a384a1a381a0818031)) = box17503_2_gram514_run0 := by decide +kernel

private def box17503_2_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram514_run0.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a991a89276a98597a4954374a154a192a172a1748193814381a251a941215053a891a8))).map Grid.toRows)
private def box17503_2_gram514_run8 : Option (Grid 11) := box17503_2_gram514_run8Rows.map Grid.ofRows
private theorem box17503_2_gram514_run8_eq : (box17503_2_gram514_run0.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a991a89276a98597a4954374a154a192a172a1748193814381a251a941215053a891a8)) = box17503_2_gram514_run8 := by decide +kernel

private def box17503_2_gram514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram514_run8.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a991a89276a98597a4954374a154a192a172a1))).map Grid.toRows)
private def box17503_2_gram514_run16 : Option (Grid 11) := box17503_2_gram514_run16Rows.map Grid.ofRows
private theorem box17503_2_gram514_run16_eq : (box17503_2_gram514_run8.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a991a89276a98597a4954374a154a192a172a1)) = box17503_2_gram514_run16 := by decide +kernel

private def box17503_2_gram514_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram514_run16.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a991a8))).map Grid.toRows)
private def box17503_2_gram514_run24 : Option (Grid 11) := box17503_2_gram514_run24Rows.map Grid.ofRows
private theorem box17503_2_gram514_run24_eq : (box17503_2_gram514_run16.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a991a8)) = box17503_2_gram514_run24 := by decide +kernel

private def box17503_2_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram514_run24.bind (run row17503Orientation.signs 3 0x953292a19381))).map Grid.toRows)
private def box17503_2_gram514_run32 : Option (Grid 11) := box17503_2_gram514_run32Rows.map Grid.ofRows
private theorem box17503_2_gram514_run32_eq : (box17503_2_gram514_run24.bind (run row17503Orientation.signs 3 0x953292a19381)) = box17503_2_gram514_run32 := by decide +kernel

private theorem box17503_2_gram514_run : box17503_2_gram512_right.bind (run row17503Orientation.signs 35 0x953292a19381a251325121a05120a210321021a991a89276a98597a4954374a154a192a172a1748193814381a251a941215053a891a851a850a8918487a384a1a381a0818031) = box17503_2_gram514_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x953292a19381a251325121a05120a210321021a991a89276a98597a4954374a154a192a172a1748193814381a251a941215053a891a851a850a8918487a384a1a381a0818031 box17503_2_gram514_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x953292a19381a251325121a05120a210321021a991a89276a98597a4954374a154a192a172a1748193814381a251a941215053a891a8 box17503_2_gram514_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x953292a19381a251325121a05120a210321021a991a89276a98597a4954374a154a192a172a1 box17503_2_gram514_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x953292a19381a251325121a05120a210321021a991a8 box17503_2_gram514_run24_eq (box17503_2_gram514_run32_eq))))

def box17503_2_gram514 : Tree 11 := .close 35 0x953292a19381a251325121a05120a210321021a991a89276a98597a4954374a154a192a172a1748193814381a251a941215053a891a851a850a8918487a384a1a381a0818031
private theorem box17503_2_gram514_checked : box17503_2_gram514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram512_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram514_run (by decide +kernel)

def box17503_2_gram512 : Tree 11 := .split 2 0xa083a381 1 8 (158043378044919) box17503_2_gram513 box17503_2_gram514
private theorem box17503_2_gram512_checked : box17503_2_gram512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram511_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram512_run box17503_2_gram512_left_eq box17503_2_gram512_right_eq box17503_2_gram513_checked box17503_2_gram514_checked

private def box17503_2_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram511_right.bind (run row17503Orientation.signs 7 0x903154a1938191a851a891a451a4))).map Grid.toRows)
private def box17503_2_gram515_run0 : Option (Grid 11) := box17503_2_gram515_run0Rows.map Grid.ofRows
private theorem box17503_2_gram515_run0_eq : (box17503_2_gram511_right.bind (run row17503Orientation.signs 7 0x903154a1938191a851a891a451a4)) = box17503_2_gram515_run0 := by decide +kernel

private theorem box17503_2_gram515_run : box17503_2_gram511_right.bind (run row17503Orientation.signs 7 0x903154a1938191a851a891a451a4) = box17503_2_gram515_run0 :=
  box17503_2_gram515_run0_eq

private def box17503_2_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram515_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram515_left : Option (Grid 11) := box17503_2_gram515_leftRows.map Grid.ofRows
private theorem box17503_2_gram515_left_eq : splitChild? row17503Orientation.signs box17503_2_gram515_run0 0 0 1 8 (158043378044919) false = box17503_2_gram515_left := by decide +kernel

private def box17503_2_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram515_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram515_right : Option (Grid 11) := box17503_2_gram515_rightRows.map Grid.ofRows
private theorem box17503_2_gram515_right_eq : splitChild? row17503Orientation.signs box17503_2_gram515_run0 0 0 1 8 (158043378044919) true = box17503_2_gram515_right := by decide +kernel

private def box17503_2_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram515_left.bind (run row17503Orientation.signs 8 0xa21021a99276a94397a193814381a2517251a980215075a851a850a89184908487a387a184a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_2_gram516_run0 : Option (Grid 11) := box17503_2_gram516_run0Rows.map Grid.ofRows
private theorem box17503_2_gram516_run0_eq : (box17503_2_gram515_left.bind (run row17503Orientation.signs 8 0xa21021a99276a94397a193814381a2517251a980215075a851a850a89184908487a387a184a190a140a1a981a381a0818031)) = box17503_2_gram516_run0 := by decide +kernel

private def box17503_2_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram516_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a94397a193814381a2517251a980215075a851a850a89184908487a3))).map Grid.toRows)
private def box17503_2_gram516_run8 : Option (Grid 11) := box17503_2_gram516_run8Rows.map Grid.ofRows
private theorem box17503_2_gram516_run8_eq : (box17503_2_gram516_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a94397a193814381a2517251a980215075a851a850a89184908487a3)) = box17503_2_gram516_run8 := by decide +kernel

private def box17503_2_gram516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram516_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a94397a193814381a2517251))).map Grid.toRows)
private def box17503_2_gram516_run16 : Option (Grid 11) := box17503_2_gram516_run16Rows.map Grid.ofRows
private theorem box17503_2_gram516_run16_eq : (box17503_2_gram516_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a94397a193814381a2517251)) = box17503_2_gram516_run16 := by decide +kernel

private def box17503_2_gram516_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram516_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_2_gram516_run24 : Option (Grid 11) := box17503_2_gram516_run24Rows.map Grid.ofRows
private theorem box17503_2_gram516_run24_eq : (box17503_2_gram516_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_2_gram516_run24 := by decide +kernel

private theorem box17503_2_gram516_run : box17503_2_gram515_left.bind (run row17503Orientation.signs 25 0xa21021a99276a94397a193814381a2517251a980215075a851a850a89184908487a387a184a190a140a1a981a381a0818031) = box17503_2_gram516_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a99276a94397a193814381a2517251a980215075a851a850a89184908487a387a184a190a140a1a981a381a0818031 box17503_2_gram516_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a94397a193814381a2517251a980215075a851a850a89184908487a3 box17503_2_gram516_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a94397a193814381a2517251 box17503_2_gram516_run16_eq (box17503_2_gram516_run24_eq)))

def box17503_2_gram516 : Tree 11 := .close 25 0xa21021a99276a94397a193814381a2517251a980215075a851a850a89184908487a387a184a190a140a1a981a381a0818031
private theorem box17503_2_gram516_checked : box17503_2_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram515_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram516_run (by decide +kernel)

private def box17503_2_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram515_right.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a14381a0817451a251a03153a851a8a38193818031))).map Grid.toRows)
private def box17503_2_gram517_run0 : Option (Grid 11) := box17503_2_gram517_run0Rows.map Grid.ofRows
private theorem box17503_2_gram517_run0_eq : (box17503_2_gram515_right.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a14381a0817451a251a03153a851a8a38193818031)) = box17503_2_gram517_run0 := by decide +kernel

private def box17503_2_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram517_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a14381a081))).map Grid.toRows)
private def box17503_2_gram517_run8 : Option (Grid 11) := box17503_2_gram517_run8Rows.map Grid.ofRows
private theorem box17503_2_gram517_run8_eq : (box17503_2_gram517_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a14381a081)) = box17503_2_gram517_run8 := by decide +kernel

private def box17503_2_gram517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram517_run8.bind (run row17503Orientation.signs 7 0x927697a492a1a2517251a94121a0))).map Grid.toRows)
private def box17503_2_gram517_run16 : Option (Grid 11) := box17503_2_gram517_run16Rows.map Grid.ofRows
private theorem box17503_2_gram517_run16_eq : (box17503_2_gram517_run8.bind (run row17503Orientation.signs 7 0x927697a492a1a2517251a94121a0)) = box17503_2_gram517_run16 := by decide +kernel

private theorem box17503_2_gram517_run : box17503_2_gram515_right.bind (run row17503Orientation.signs 23 0x927697a492a1a2517251a94121a091a8a985954375a174a154a14381a0817451a251a03153a851a8a38193818031) = box17503_2_gram517_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x927697a492a1a2517251a94121a091a8a985954375a174a154a14381a0817451a251a03153a851a8a38193818031 box17503_2_gram517_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x927697a492a1a2517251a94121a091a8a985954375a174a154a14381a081 box17503_2_gram517_run8_eq (box17503_2_gram517_run16_eq))

def box17503_2_gram517 : Tree 11 := .close 23 0x927697a492a1a2517251a94121a091a8a985954375a174a154a14381a0817451a251a03153a851a8a38193818031
private theorem box17503_2_gram517_checked : box17503_2_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram515_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram517_run (by decide +kernel)

def box17503_2_gram515 : Tree 11 := .split 7 0x903154a1938191a851a891a451a4 1 8 (158043378044919) box17503_2_gram516 box17503_2_gram517
private theorem box17503_2_gram515_checked : box17503_2_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram511_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram515_run box17503_2_gram515_left_eq box17503_2_gram515_right_eq box17503_2_gram516_checked box17503_2_gram517_checked

def box17503_2_gram511 : Tree 11 := .split 1 0x75a8 1 10 (105126949014548) box17503_2_gram512 box17503_2_gram515
private theorem box17503_2_gram511_checked : box17503_2_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram510_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram511_run box17503_2_gram511_left_eq box17503_2_gram511_right_eq box17503_2_gram512_checked box17503_2_gram515_checked

private def box17503_2_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram510_right.bind (run row17503Orientation.signs 2 0x75a851a8))).map Grid.toRows)
private def box17503_2_gram518_run0 : Option (Grid 11) := box17503_2_gram518_run0Rows.map Grid.ofRows
private theorem box17503_2_gram518_run0_eq : (box17503_2_gram510_right.bind (run row17503Orientation.signs 2 0x75a851a8)) = box17503_2_gram518_run0 := by decide +kernel

private theorem box17503_2_gram518_run : box17503_2_gram510_right.bind (run row17503Orientation.signs 2 0x75a851a8) = box17503_2_gram518_run0 :=
  box17503_2_gram518_run0_eq

private def box17503_2_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram518_run0 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram518_left : Option (Grid 11) := box17503_2_gram518_leftRows.map Grid.ofRows
private theorem box17503_2_gram518_left_eq : splitChild? row17503Orientation.signs box17503_2_gram518_run0 0 0 1 10 (105126949014548) false = box17503_2_gram518_left := by decide +kernel

private def box17503_2_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram518_run0 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram518_right : Option (Grid 11) := box17503_2_gram518_rightRows.map Grid.ofRows
private theorem box17503_2_gram518_right_eq : splitChild? row17503Orientation.signs box17503_2_gram518_run0 0 0 1 10 (105126949014548) true = box17503_2_gram518_right := by decide +kernel

private def box17503_2_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram518_left.bind (run row17503Orientation.signs 8 0x9183934292a142a121a0321021a942989276a285a9747251425182a097a471a4938475a174a14381a0817451a25151a89184a08375a184a154a1a381))).map Grid.toRows)
private def box17503_2_gram519_run0 : Option (Grid 11) := box17503_2_gram519_run0Rows.map Grid.ofRows
private theorem box17503_2_gram519_run0_eq : (box17503_2_gram518_left.bind (run row17503Orientation.signs 8 0x9183934292a142a121a0321021a942989276a285a9747251425182a097a471a4938475a174a14381a0817451a25151a89184a08375a184a154a1a381)) = box17503_2_gram519_run0 := by decide +kernel

private def box17503_2_gram519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram519_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a121a0321021a942989276a285a9747251425182a097a471a4938475a174a14381a0817451))).map Grid.toRows)
private def box17503_2_gram519_run8 : Option (Grid 11) := box17503_2_gram519_run8Rows.map Grid.ofRows
private theorem box17503_2_gram519_run8_eq : (box17503_2_gram519_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a121a0321021a942989276a285a9747251425182a097a471a4938475a174a14381a0817451)) = box17503_2_gram519_run8 := by decide +kernel

private def box17503_2_gram519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram519_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a121a0321021a942989276a285a9747251425182a0))).map Grid.toRows)
private def box17503_2_gram519_run16 : Option (Grid 11) := box17503_2_gram519_run16Rows.map Grid.ofRows
private theorem box17503_2_gram519_run16_eq : (box17503_2_gram519_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a121a0321021a942989276a285a9747251425182a0)) = box17503_2_gram519_run16 := by decide +kernel

private def box17503_2_gram519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram519_run16.bind (run row17503Orientation.signs 6 0x9183934292a142a121a03210))).map Grid.toRows)
private def box17503_2_gram519_run24 : Option (Grid 11) := box17503_2_gram519_run24Rows.map Grid.ofRows
private theorem box17503_2_gram519_run24_eq : (box17503_2_gram519_run16.bind (run row17503Orientation.signs 6 0x9183934292a142a121a03210)) = box17503_2_gram519_run24 := by decide +kernel

private theorem box17503_2_gram519_run : box17503_2_gram518_left.bind (run row17503Orientation.signs 30 0x9183934292a142a121a0321021a942989276a285a9747251425182a097a471a4938475a174a14381a0817451a25151a89184a08375a184a154a1a381) = box17503_2_gram519_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9183934292a142a121a0321021a942989276a285a9747251425182a097a471a4938475a174a14381a0817451a25151a89184a08375a184a154a1a381 box17503_2_gram519_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9183934292a142a121a0321021a942989276a285a9747251425182a097a471a4938475a174a14381a0817451 box17503_2_gram519_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9183934292a142a121a0321021a942989276a285a9747251425182a0 box17503_2_gram519_run16_eq (box17503_2_gram519_run24_eq)))

def box17503_2_gram519 : Tree 11 := .close 30 0x9183934292a142a121a0321021a942989276a285a9747251425182a097a471a4938475a174a14381a0817451a25151a89184a08375a184a154a1a381
private theorem box17503_2_gram519_checked : box17503_2_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram518_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram519_run (by decide +kernel)

private def box17503_2_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram518_right.bind (run row17503Orientation.signs 8 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a071703153a864a797a4708375a174a1a371873171a487a1745187a575a154a1a98193814381a25191a851a891a451a484a1a081))).map Grid.toRows)
private def box17503_2_gram520_run0 : Option (Grid 11) := box17503_2_gram520_run0Rows.map Grid.ofRows
private theorem box17503_2_gram520_run0_eq : (box17503_2_gram518_right.bind (run row17503Orientation.signs 8 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a071703153a864a797a4708375a174a1a371873171a487a1745187a575a154a1a98193814381a25191a851a891a451a484a1a081)) = box17503_2_gram520_run0 := by decide +kernel

private def box17503_2_gram520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram520_run0.bind (run row17503Orientation.signs 8 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a071703153a864a797a4708375a174a1a371873171a487a1745187a575a154a1a9819381))).map Grid.toRows)
private def box17503_2_gram520_run8 : Option (Grid 11) := box17503_2_gram520_run8Rows.map Grid.ofRows
private theorem box17503_2_gram520_run8_eq : (box17503_2_gram520_run0.bind (run row17503Orientation.signs 8 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a071703153a864a797a4708375a174a1a371873171a487a1745187a575a154a1a9819381)) = box17503_2_gram520_run8 := by decide +kernel

private def box17503_2_gram520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram520_run8.bind (run row17503Orientation.signs 8 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a071703153a864a797a4708375a174a1a3718731))).map Grid.toRows)
private def box17503_2_gram520_run16 : Option (Grid 11) := box17503_2_gram520_run16Rows.map Grid.ofRows
private theorem box17503_2_gram520_run16_eq : (box17503_2_gram520_run8.bind (run row17503Orientation.signs 8 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a071703153a864a797a4708375a174a1a3718731)) = box17503_2_gram520_run16 := by decide +kernel

private def box17503_2_gram520_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram520_run16.bind (run row17503Orientation.signs 8 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a0717031))).map Grid.toRows)
private def box17503_2_gram520_run24 : Option (Grid 11) := box17503_2_gram520_run24Rows.map Grid.ofRows
private theorem box17503_2_gram520_run24_eq : (box17503_2_gram520_run16.bind (run row17503Orientation.signs 8 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a0717031)) = box17503_2_gram520_run24 := by decide +kernel

private def box17503_2_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram520_run24.bind (run row17503Orientation.signs 8 0xa941a92121303210927632942194924391a272a142a121a0324042969276a285928572514251))).map Grid.toRows)
private def box17503_2_gram520_run32 : Option (Grid 11) := box17503_2_gram520_run32Rows.map Grid.ofRows
private theorem box17503_2_gram520_run32_eq : (box17503_2_gram520_run24.bind (run row17503Orientation.signs 8 0xa941a92121303210927632942194924391a272a142a121a0324042969276a285928572514251)) = box17503_2_gram520_run32 := by decide +kernel

private def box17503_2_gram520_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram520_run32.bind (run row17503Orientation.signs 8 0xa941a92121303210927632942194924391a272a142a1))).map Grid.toRows)
private def box17503_2_gram520_run40 : Option (Grid 11) := box17503_2_gram520_run40Rows.map Grid.ofRows
private theorem box17503_2_gram520_run40_eq : (box17503_2_gram520_run32.bind (run row17503Orientation.signs 8 0xa941a92121303210927632942194924391a272a142a1)) = box17503_2_gram520_run40 := by decide +kernel

private def box17503_2_gram520_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram520_run40.bind (run row17503Orientation.signs 3 0xa941a9212130))).map Grid.toRows)
private def box17503_2_gram520_run48 : Option (Grid 11) := box17503_2_gram520_run48Rows.map Grid.ofRows
private theorem box17503_2_gram520_run48_eq : (box17503_2_gram520_run40.bind (run row17503Orientation.signs 3 0xa941a9212130)) = box17503_2_gram520_run48 := by decide +kernel

private theorem box17503_2_gram520_run : box17503_2_gram518_right.bind (run row17503Orientation.signs 51 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a071703153a864a797a4708375a174a1a371873171a487a1745187a575a154a1a98193814381a25191a851a891a451a484a1a081) = box17503_2_gram520_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a071703153a864a797a4708375a174a1a371873171a487a1745187a575a154a1a98193814381a25191a851a891a451a484a1a081 box17503_2_gram520_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a071703153a864a797a4708375a174a1a371873171a487a1745187a575a154a1a9819381 box17503_2_gram520_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a071703153a864a797a4708375a174a1a3718731 box17503_2_gram520_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a0717031 box17503_2_gram520_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa941a92121303210927632942194924391a272a142a121a0324042969276a285928572514251 box17503_2_gram520_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa941a92121303210927632942194924391a272a142a1 box17503_2_gram520_run40_eq (box17503_2_gram520_run48_eq))))))

def box17503_2_gram520 : Tree 11 := .close 51 0xa941a92121303210927632942194924391a272a142a121a0324042969276a28592857251425182a021a0a28582a0954340a1a071703153a864a797a4708375a174a1a371873171a487a1745187a575a154a1a98193814381a25191a851a891a451a484a1a081
private theorem box17503_2_gram520_checked : box17503_2_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram518_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram520_run (by decide +kernel)

def box17503_2_gram518 : Tree 11 := .split 2 0x75a851a8 1 10 (105126949014548) box17503_2_gram519 box17503_2_gram520
private theorem box17503_2_gram518_checked : box17503_2_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram510_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram518_run box17503_2_gram518_left_eq box17503_2_gram518_right_eq box17503_2_gram519_checked box17503_2_gram520_checked

def box17503_2_gram510 : Tree 11 := .split 1 0x8031 8 10 (-105126949014550) box17503_2_gram511 box17503_2_gram518
private theorem box17503_2_gram510_checked : box17503_2_gram510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram509_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram510_run box17503_2_gram510_left_eq box17503_2_gram510_right_eq box17503_2_gram511_checked box17503_2_gram518_checked

private def box17503_2_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram509_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_2_gram521_run0 : Option (Grid 11) := box17503_2_gram521_run0Rows.map Grid.ofRows
private theorem box17503_2_gram521_run0_eq : (box17503_2_gram509_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_2_gram521_run0 := by decide +kernel

private theorem box17503_2_gram521_run : box17503_2_gram509_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_2_gram521_run0 :=
  box17503_2_gram521_run0_eq

private def box17503_2_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram521_run0 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram521_left : Option (Grid 11) := box17503_2_gram521_leftRows.map Grid.ofRows
private theorem box17503_2_gram521_left_eq : splitChild? row17503Orientation.signs box17503_2_gram521_run0 0 0 8 10 (-105126949014550) false = box17503_2_gram521_left := by decide +kernel

private def box17503_2_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram521_run0 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram521_right : Option (Grid 11) := box17503_2_gram521_rightRows.map Grid.ofRows
private theorem box17503_2_gram521_right_eq : splitChild? row17503Orientation.signs box17503_2_gram521_run0 0 0 8 10 (-105126949014550) true = box17503_2_gram521_right := by decide +kernel

private def box17503_2_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram521_left.bind (run row17503Orientation.signs 4 0x75a891a851a8a285))).map Grid.toRows)
private def box17503_2_gram522_run0 : Option (Grid 11) := box17503_2_gram522_run0Rows.map Grid.ofRows
private theorem box17503_2_gram522_run0_eq : (box17503_2_gram521_left.bind (run row17503Orientation.signs 4 0x75a891a851a8a285)) = box17503_2_gram522_run0 := by decide +kernel

private theorem box17503_2_gram522_run : box17503_2_gram521_left.bind (run row17503Orientation.signs 4 0x75a891a851a8a285) = box17503_2_gram522_run0 :=
  box17503_2_gram522_run0_eq

private def box17503_2_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram522_run0 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram522_left : Option (Grid 11) := box17503_2_gram522_leftRows.map Grid.ofRows
private theorem box17503_2_gram522_left_eq : splitChild? row17503Orientation.signs box17503_2_gram522_run0 0 0 1 10 (105126949014548) false = box17503_2_gram522_left := by decide +kernel

private def box17503_2_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram522_run0 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram522_right : Option (Grid 11) := box17503_2_gram522_rightRows.map Grid.ofRows
private theorem box17503_2_gram522_right_eq : splitChild? row17503Orientation.signs box17503_2_gram522_run0 0 0 1 10 (105126949014548) true = box17503_2_gram522_right := by decide +kernel

private def box17503_2_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram522_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a154a1745151a875a184a154a1))).map Grid.toRows)
private def box17503_2_gram523_run0 : Option (Grid 11) := box17503_2_gram523_run0Rows.map Grid.ofRows
private theorem box17503_2_gram523_run0_eq : (box17503_2_gram522_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a154a1745151a875a184a154a1)) = box17503_2_gram523_run0 := by decide +kernel

private def box17503_2_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram523_run0.bind (run row17503Orientation.signs 2 0x53a8a371))).map Grid.toRows)
private def box17503_2_gram523_run8 : Option (Grid 11) := box17503_2_gram523_run8Rows.map Grid.ofRows
private theorem box17503_2_gram523_run8_eq : (box17503_2_gram523_run0.bind (run row17503Orientation.signs 2 0x53a8a371)) = box17503_2_gram523_run8 := by decide +kernel

private theorem box17503_2_gram523_run : box17503_2_gram522_left.bind (run row17503Orientation.signs 10 0x53a8a37171a474a154a1745151a875a184a154a1) = box17503_2_gram523_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x53a8a37171a474a154a1745151a875a184a154a1 box17503_2_gram523_run0_eq (box17503_2_gram523_run8_eq)

private def box17503_2_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram523_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram523_left : Option (Grid 11) := box17503_2_gram523_leftRows.map Grid.ofRows
private theorem box17503_2_gram523_left_eq : splitChild? row17503Orientation.signs box17503_2_gram523_run8 0 0 1 8 (183019345433864) false = box17503_2_gram523_left := by decide +kernel

private def box17503_2_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram523_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram523_right : Option (Grid 11) := box17503_2_gram523_rightRows.map Grid.ofRows
private theorem box17503_2_gram523_right_eq : splitChild? row17503Orientation.signs box17503_2_gram523_run8 0 0 1 8 (183019345433864) true = box17503_2_gram523_right := by decide +kernel

private def box17503_2_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram523_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a475a1a081a251a03151a85198a9859543a381938143818031))).map Grid.toRows)
private def box17503_2_gram524_run0 : Option (Grid 11) := box17503_2_gram524_run0Rows.map Grid.ofRows
private theorem box17503_2_gram524_run0_eq : (box17503_2_gram523_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a475a1a081a251a03151a85198a9859543a381938143818031)) = box17503_2_gram524_run0 := by decide +kernel

private def box17503_2_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram524_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a475a1a081a251a031))).map Grid.toRows)
private def box17503_2_gram524_run8 : Option (Grid 11) := box17503_2_gram524_run8Rows.map Grid.ofRows
private theorem box17503_2_gram524_run8_eq : (box17503_2_gram524_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a475a1a081a251a031)) = box17503_2_gram524_run8 := by decide +kernel

private def box17503_2_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram524_run8.bind (run row17503Orientation.signs 4 0x927697a192a1a251))).map Grid.toRows)
private def box17503_2_gram524_run16 : Option (Grid 11) := box17503_2_gram524_run16Rows.map Grid.ofRows
private theorem box17503_2_gram524_run16_eq : (box17503_2_gram524_run8.bind (run row17503Orientation.signs 4 0x927697a192a1a251)) = box17503_2_gram524_run16 := by decide +kernel

private theorem box17503_2_gram524_run : box17503_2_gram523_left.bind (run row17503Orientation.signs 20 0x927697a192a1a2517251a94121a091a475a1a081a251a03151a85198a9859543a381938143818031) = box17503_2_gram524_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x927697a192a1a2517251a94121a091a475a1a081a251a03151a85198a9859543a381938143818031 box17503_2_gram524_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x927697a192a1a2517251a94121a091a475a1a081a251a031 box17503_2_gram524_run8_eq (box17503_2_gram524_run16_eq))

def box17503_2_gram524 : Tree 11 := .close 20 0x927697a192a1a2517251a94121a091a475a1a081a251a03151a85198a9859543a381938143818031
private theorem box17503_2_gram524_checked : box17503_2_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram523_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram524_run (by decide +kernel)

private def box17503_2_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram523_right.bind (run row17503Orientation.signs 8 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251a94121a091a85198a98591a4954354a193814381a041403153a891a851a8a985954387a184a1a38193814381a0818431))).map Grid.toRows)
private def box17503_2_gram525_run0 : Option (Grid 11) := box17503_2_gram525_run0Rows.map Grid.ofRows
private theorem box17503_2_gram525_run0_eq : (box17503_2_gram523_right.bind (run row17503Orientation.signs 8 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251a94121a091a85198a98591a4954354a193814381a041403153a891a851a8a985954387a184a1a38193814381a0818431)) = box17503_2_gram525_run0 := by decide +kernel

private def box17503_2_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram525_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251a94121a091a85198a98591a4954354a193814381a041403153a891a851a8a985))).map Grid.toRows)
private def box17503_2_gram525_run8 : Option (Grid 11) := box17503_2_gram525_run8Rows.map Grid.ofRows
private theorem box17503_2_gram525_run8_eq : (box17503_2_gram525_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251a94121a091a85198a98591a4954354a193814381a041403153a891a851a8a985)) = box17503_2_gram525_run8 := by decide +kernel

private def box17503_2_gram525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram525_run8.bind (run row17503Orientation.signs 8 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251a94121a091a85198a98591a4954354a1))).map Grid.toRows)
private def box17503_2_gram525_run16 : Option (Grid 11) := box17503_2_gram525_run16Rows.map Grid.ofRows
private theorem box17503_2_gram525_run16_eq : (box17503_2_gram525_run8.bind (run row17503Orientation.signs 8 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251a94121a091a85198a98591a4954354a1)) = box17503_2_gram525_run16 := by decide +kernel

private def box17503_2_gram525_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram525_run16.bind (run row17503Orientation.signs 8 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251))).map Grid.toRows)
private def box17503_2_gram525_run24 : Option (Grid 11) := box17503_2_gram525_run24Rows.map Grid.ofRows
private theorem box17503_2_gram525_run24_eq : (box17503_2_gram525_run16.bind (run row17503Orientation.signs 8 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251)) = box17503_2_gram525_run24 := by decide +kernel

private def box17503_2_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram525_run24.bind (run row17503Orientation.signs 5 0x21a9a29882a772969276))).map Grid.toRows)
private def box17503_2_gram525_run32 : Option (Grid 11) := box17503_2_gram525_run32Rows.map Grid.ofRows
private theorem box17503_2_gram525_run32_eq : (box17503_2_gram525_run24.bind (run row17503Orientation.signs 5 0x21a9a29882a772969276)) = box17503_2_gram525_run32 := by decide +kernel

private theorem box17503_2_gram525_run : box17503_2_gram523_right.bind (run row17503Orientation.signs 37 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251a94121a091a85198a98591a4954354a193814381a041403153a891a851a8a985954387a184a1a38193814381a0818431) = box17503_2_gram525_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251a94121a091a85198a98591a4954354a193814381a041403153a891a851a8a985954387a184a1a38193814381a0818431 box17503_2_gram525_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251a94121a091a85198a98591a4954354a193814381a041403153a891a851a8a985 box17503_2_gram525_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251a94121a091a85198a98591a4954354a1 box17503_2_gram525_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251 box17503_2_gram525_run24_eq (box17503_2_gram525_run32_eq))))

def box17503_2_gram525 : Tree 11 := .close 37 0x21a9a29882a77296927687a582a597a491a475a192a1a2517251a94121a091a85198a98591a4954354a193814381a041403153a891a851a8a985954387a184a1a38193814381a0818431
private theorem box17503_2_gram525_checked : box17503_2_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram523_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram525_run (by decide +kernel)

def box17503_2_gram523 : Tree 11 := .split 10 0x53a8a37171a474a154a1745151a875a184a154a1 1 8 (183019345433864) box17503_2_gram524 box17503_2_gram525
private theorem box17503_2_gram523_checked : box17503_2_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram522_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram523_run box17503_2_gram523_left_eq box17503_2_gram523_right_eq box17503_2_gram524_checked box17503_2_gram525_checked

private def box17503_2_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram522_right.bind (run row17503Orientation.signs 8 0x312032a921a9927691a497a19381a2517251a94191a85198a98591a495a891a8a98571a4954375a174a154a1938143817451a94175a853a891a851a891a451a487a184a154a1a371))).map Grid.toRows)
private def box17503_2_gram526_run0 : Option (Grid 11) := box17503_2_gram526_run0Rows.map Grid.ofRows
private theorem box17503_2_gram526_run0_eq : (box17503_2_gram522_right.bind (run row17503Orientation.signs 8 0x312032a921a9927691a497a19381a2517251a94191a85198a98591a495a891a8a98571a4954375a174a154a1938143817451a94175a853a891a851a891a451a487a184a154a1a371)) = box17503_2_gram526_run0 := by decide +kernel

private def box17503_2_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram526_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927691a497a19381a2517251a94191a85198a98591a495a891a8a98571a4954375a174a154a1938143817451a94175a853a8))).map Grid.toRows)
private def box17503_2_gram526_run8 : Option (Grid 11) := box17503_2_gram526_run8Rows.map Grid.ofRows
private theorem box17503_2_gram526_run8_eq : (box17503_2_gram526_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927691a497a19381a2517251a94191a85198a98591a495a891a8a98571a4954375a174a154a1938143817451a94175a853a8)) = box17503_2_gram526_run8 := by decide +kernel

private def box17503_2_gram526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram526_run8.bind (run row17503Orientation.signs 8 0x312032a921a9927691a497a19381a2517251a94191a85198a98591a495a891a8a98571a4954375a1))).map Grid.toRows)
private def box17503_2_gram526_run16 : Option (Grid 11) := box17503_2_gram526_run16Rows.map Grid.ofRows
private theorem box17503_2_gram526_run16_eq : (box17503_2_gram526_run8.bind (run row17503Orientation.signs 8 0x312032a921a9927691a497a19381a2517251a94191a85198a98591a495a891a8a98571a4954375a1)) = box17503_2_gram526_run16 := by decide +kernel

private def box17503_2_gram526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram526_run16.bind (run row17503Orientation.signs 8 0x312032a921a9927691a497a19381a2517251a94191a85198))).map Grid.toRows)
private def box17503_2_gram526_run24 : Option (Grid 11) := box17503_2_gram526_run24Rows.map Grid.ofRows
private theorem box17503_2_gram526_run24_eq : (box17503_2_gram526_run16.bind (run row17503Orientation.signs 8 0x312032a921a9927691a497a19381a2517251a94191a85198)) = box17503_2_gram526_run24 := by decide +kernel

private def box17503_2_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram526_run24.bind (run row17503Orientation.signs 4 0x312032a921a99276))).map Grid.toRows)
private def box17503_2_gram526_run32 : Option (Grid 11) := box17503_2_gram526_run32Rows.map Grid.ofRows
private theorem box17503_2_gram526_run32_eq : (box17503_2_gram526_run24.bind (run row17503Orientation.signs 4 0x312032a921a99276)) = box17503_2_gram526_run32 := by decide +kernel

private theorem box17503_2_gram526_run : box17503_2_gram522_right.bind (run row17503Orientation.signs 36 0x312032a921a9927691a497a19381a2517251a94191a85198a98591a495a891a8a98571a4954375a174a154a1938143817451a94175a853a891a851a891a451a487a184a154a1a371) = box17503_2_gram526_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x312032a921a9927691a497a19381a2517251a94191a85198a98591a495a891a8a98571a4954375a174a154a1938143817451a94175a853a891a851a891a451a487a184a154a1a371 box17503_2_gram526_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a921a9927691a497a19381a2517251a94191a85198a98591a495a891a8a98571a4954375a174a154a1938143817451a94175a853a8 box17503_2_gram526_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a921a9927691a497a19381a2517251a94191a85198a98591a495a891a8a98571a4954375a1 box17503_2_gram526_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a9927691a497a19381a2517251a94191a85198 box17503_2_gram526_run24_eq (box17503_2_gram526_run32_eq))))

def box17503_2_gram526 : Tree 11 := .close 36 0x312032a921a9927691a497a19381a2517251a94191a85198a98591a495a891a8a98571a4954375a174a154a1938143817451a94175a853a891a851a891a451a487a184a154a1a371
private theorem box17503_2_gram526_checked : box17503_2_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram522_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram526_run (by decide +kernel)

def box17503_2_gram522 : Tree 11 := .split 4 0x75a891a851a8a285 1 10 (105126949014548) box17503_2_gram523 box17503_2_gram526
private theorem box17503_2_gram522_checked : box17503_2_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram521_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram522_run box17503_2_gram522_left_eq box17503_2_gram522_right_eq box17503_2_gram523_checked box17503_2_gram526_checked

private def box17503_2_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram521_right.bind (run row17503Orientation.signs 3 0x75a891a851a8))).map Grid.toRows)
private def box17503_2_gram527_run0 : Option (Grid 11) := box17503_2_gram527_run0Rows.map Grid.ofRows
private theorem box17503_2_gram527_run0_eq : (box17503_2_gram521_right.bind (run row17503Orientation.signs 3 0x75a891a851a8)) = box17503_2_gram527_run0 := by decide +kernel

private theorem box17503_2_gram527_run : box17503_2_gram521_right.bind (run row17503Orientation.signs 3 0x75a891a851a8) = box17503_2_gram527_run0 :=
  box17503_2_gram527_run0_eq

private def box17503_2_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram527_run0 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram527_left : Option (Grid 11) := box17503_2_gram527_leftRows.map Grid.ofRows
private theorem box17503_2_gram527_left_eq : splitChild? row17503Orientation.signs box17503_2_gram527_run0 0 0 1 10 (105126949014548) false = box17503_2_gram527_left := by decide +kernel

private def box17503_2_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram527_run0 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram527_right : Option (Grid 11) := box17503_2_gram527_rightRows.map Grid.ofRows
private theorem box17503_2_gram527_right_eq : splitChild? row17503Orientation.signs box17503_2_gram527_run0 0 0 1 10 (105126949014548) true = box17503_2_gram527_right := by decide +kernel

private def box17503_2_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram527_left.bind (run row17503Orientation.signs 8 0x504387a1403164a771a474a14381745153a875a184a154a1a381))).map Grid.toRows)
private def box17503_2_gram528_run0 : Option (Grid 11) := box17503_2_gram528_run0Rows.map Grid.ofRows
private theorem box17503_2_gram528_run0_eq : (box17503_2_gram527_left.bind (run row17503Orientation.signs 8 0x504387a1403164a771a474a14381745153a875a184a154a1a381)) = box17503_2_gram528_run0 := by decide +kernel

private def box17503_2_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram528_run0.bind (run row17503Orientation.signs 5 0x504387a1403164a771a4))).map Grid.toRows)
private def box17503_2_gram528_run8 : Option (Grid 11) := box17503_2_gram528_run8Rows.map Grid.ofRows
private theorem box17503_2_gram528_run8_eq : (box17503_2_gram528_run0.bind (run row17503Orientation.signs 5 0x504387a1403164a771a4)) = box17503_2_gram528_run8 := by decide +kernel

private theorem box17503_2_gram528_run : box17503_2_gram527_left.bind (run row17503Orientation.signs 13 0x504387a1403164a771a474a14381745153a875a184a154a1a381) = box17503_2_gram528_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x504387a1403164a771a474a14381745153a875a184a154a1a381 box17503_2_gram528_run0_eq (box17503_2_gram528_run8_eq)

private def box17503_2_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram528_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram528_left : Option (Grid 11) := box17503_2_gram528_leftRows.map Grid.ofRows
private theorem box17503_2_gram528_left_eq : splitChild? row17503Orientation.signs box17503_2_gram528_run8 0 0 1 8 (183019345433864) false = box17503_2_gram528_left := by decide +kernel

private def box17503_2_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram528_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram528_right : Option (Grid 11) := box17503_2_gram528_rightRows.map Grid.ofRows
private theorem box17503_2_gram528_right_eq : splitChild? row17503Orientation.signs box17503_2_gram528_run8 0 0 1 8 (183019345433864) true = box17503_2_gram528_right := by decide +kernel

private def box17503_2_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram528_left.bind (run row17503Orientation.signs 8 0x943292a142a19381a251425121a05120321021a991a842969276a985a943954397a154a192a193814381a081a2517251a941215075a851a850a8918487a3a08384a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram529_run0 : Option (Grid 11) := box17503_2_gram529_run0Rows.map Grid.ofRows
private theorem box17503_2_gram529_run0_eq : (box17503_2_gram528_left.bind (run row17503Orientation.signs 8 0x943292a142a19381a251425121a05120321021a991a842969276a985a943954397a154a192a193814381a081a2517251a941215075a851a850a8918487a3a08384a1a381a0818031)) = box17503_2_gram529_run0 := by decide +kernel

private def box17503_2_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram529_run0.bind (run row17503Orientation.signs 8 0x943292a142a19381a251425121a05120321021a991a842969276a985a943954397a154a192a193814381a081a2517251a941215075a851a8))).map Grid.toRows)
private def box17503_2_gram529_run8 : Option (Grid 11) := box17503_2_gram529_run8Rows.map Grid.ofRows
private theorem box17503_2_gram529_run8_eq : (box17503_2_gram529_run0.bind (run row17503Orientation.signs 8 0x943292a142a19381a251425121a05120321021a991a842969276a985a943954397a154a192a193814381a081a2517251a941215075a851a8)) = box17503_2_gram529_run8 := by decide +kernel

private def box17503_2_gram529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram529_run8.bind (run row17503Orientation.signs 8 0x943292a142a19381a251425121a05120321021a991a842969276a985a943954397a154a192a19381))).map Grid.toRows)
private def box17503_2_gram529_run16 : Option (Grid 11) := box17503_2_gram529_run16Rows.map Grid.ofRows
private theorem box17503_2_gram529_run16_eq : (box17503_2_gram529_run8.bind (run row17503Orientation.signs 8 0x943292a142a19381a251425121a05120321021a991a842969276a985a943954397a154a192a19381)) = box17503_2_gram529_run16 := by decide +kernel

private def box17503_2_gram529_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram529_run16.bind (run row17503Orientation.signs 8 0x943292a142a19381a251425121a05120321021a991a84296))).map Grid.toRows)
private def box17503_2_gram529_run24 : Option (Grid 11) := box17503_2_gram529_run24Rows.map Grid.ofRows
private theorem box17503_2_gram529_run24_eq : (box17503_2_gram529_run16.bind (run row17503Orientation.signs 8 0x943292a142a19381a251425121a05120321021a991a84296)) = box17503_2_gram529_run24 := by decide +kernel

private def box17503_2_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram529_run24.bind (run row17503Orientation.signs 4 0x943292a142a19381))).map Grid.toRows)
private def box17503_2_gram529_run32 : Option (Grid 11) := box17503_2_gram529_run32Rows.map Grid.ofRows
private theorem box17503_2_gram529_run32_eq : (box17503_2_gram529_run24.bind (run row17503Orientation.signs 4 0x943292a142a19381)) = box17503_2_gram529_run32 := by decide +kernel

private theorem box17503_2_gram529_run : box17503_2_gram528_left.bind (run row17503Orientation.signs 36 0x943292a142a19381a251425121a05120321021a991a842969276a985a943954397a154a192a193814381a081a2517251a941215075a851a850a8918487a3a08384a1a381a0818031) = box17503_2_gram529_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x943292a142a19381a251425121a05120321021a991a842969276a985a943954397a154a192a193814381a081a2517251a941215075a851a850a8918487a3a08384a1a381a0818031 box17503_2_gram529_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x943292a142a19381a251425121a05120321021a991a842969276a985a943954397a154a192a193814381a081a2517251a941215075a851a8 box17503_2_gram529_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x943292a142a19381a251425121a05120321021a991a842969276a985a943954397a154a192a19381 box17503_2_gram529_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x943292a142a19381a251425121a05120321021a991a84296 box17503_2_gram529_run24_eq (box17503_2_gram529_run32_eq))))

def box17503_2_gram529 : Tree 11 := .close 36 0x943292a142a19381a251425121a05120321021a991a842969276a985a943954397a154a192a193814381a081a2517251a941215075a851a850a8918487a3a08384a1a381a0818031
private theorem box17503_2_gram529_checked : box17503_2_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram528_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram529_run (by decide +kernel)

private def box17503_2_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram528_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a2517251a941a041403191a851a85198a985954354a1938153a891a851a8a3814381a0818031))).map Grid.toRows)
private def box17503_2_gram530_run0 : Option (Grid 11) := box17503_2_gram530_run0Rows.map Grid.ofRows
private theorem box17503_2_gram530_run0_eq : (box17503_2_gram528_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a2517251a941a041403191a851a85198a985954354a1938153a891a851a8a3814381a0818031)) = box17503_2_gram530_run0 := by decide +kernel

private def box17503_2_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram530_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a2517251a941a041403191a851a85198a985954354a1))).map Grid.toRows)
private def box17503_2_gram530_run8 : Option (Grid 11) := box17503_2_gram530_run8Rows.map Grid.ofRows
private theorem box17503_2_gram530_run8_eq : (box17503_2_gram530_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a2517251a941a041403191a851a85198a985954354a1)) = box17503_2_gram530_run8 := by decide +kernel

private def box17503_2_gram530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram530_run8.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a2517251a941))).map Grid.toRows)
private def box17503_2_gram530_run16 : Option (Grid 11) := box17503_2_gram530_run16Rows.map Grid.ofRows
private theorem box17503_2_gram530_run16_eq : (box17503_2_gram530_run8.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a2517251a941)) = box17503_2_gram530_run16 := by decide +kernel

private def box17503_2_gram530_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram530_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_2_gram530_run24 : Option (Grid 11) := box17503_2_gram530_run24Rows.map Grid.ofRows
private theorem box17503_2_gram530_run24_eq : (box17503_2_gram530_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_2_gram530_run24 := by decide +kernel

private theorem box17503_2_gram530_run : box17503_2_gram528_right.bind (run row17503Orientation.signs 25 0x512021a950a8927697a491a4a2517251a941a041403191a851a85198a985954354a1938153a891a851a8a3814381a0818031) = box17503_2_gram530_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a950a8927697a491a4a2517251a941a041403191a851a85198a985954354a1938153a891a851a8a3814381a0818031 box17503_2_gram530_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a950a8927697a491a4a2517251a941a041403191a851a85198a985954354a1 box17503_2_gram530_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a950a8927697a491a4a2517251a941 box17503_2_gram530_run16_eq (box17503_2_gram530_run24_eq)))

def box17503_2_gram530 : Tree 11 := .close 25 0x512021a950a8927697a491a4a2517251a941a041403191a851a85198a985954354a1938153a891a851a8a3814381a0818031
private theorem box17503_2_gram530_checked : box17503_2_gram530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram528_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram530_run (by decide +kernel)

def box17503_2_gram528 : Tree 11 := .split 13 0x504387a1403164a771a474a14381745153a875a184a154a1a381 1 8 (183019345433864) box17503_2_gram529 box17503_2_gram530
private theorem box17503_2_gram528_checked : box17503_2_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram527_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram528_run box17503_2_gram528_left_eq box17503_2_gram528_right_eq box17503_2_gram529_checked box17503_2_gram530_checked

private def box17503_2_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram527_right.bind (run row17503Orientation.signs 8 0x75a164a771a474a1745154a1503153a891a851a891a451a484a1a371))).map Grid.toRows)
private def box17503_2_gram531_run0 : Option (Grid 11) := box17503_2_gram531_run0Rows.map Grid.ofRows
private theorem box17503_2_gram531_run0_eq : (box17503_2_gram527_right.bind (run row17503Orientation.signs 8 0x75a164a771a474a1745154a1503153a891a851a891a451a484a1a371)) = box17503_2_gram531_run0 := by decide +kernel

private def box17503_2_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram531_run0.bind (run row17503Orientation.signs 6 0x75a164a771a474a1745154a1))).map Grid.toRows)
private def box17503_2_gram531_run8 : Option (Grid 11) := box17503_2_gram531_run8Rows.map Grid.ofRows
private theorem box17503_2_gram531_run8_eq : (box17503_2_gram531_run0.bind (run row17503Orientation.signs 6 0x75a164a771a474a1745154a1)) = box17503_2_gram531_run8 := by decide +kernel

private theorem box17503_2_gram531_run : box17503_2_gram527_right.bind (run row17503Orientation.signs 14 0x75a164a771a474a1745154a1503153a891a851a891a451a484a1a371) = box17503_2_gram531_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x75a164a771a474a1745154a1503153a891a851a891a451a484a1a371 box17503_2_gram531_run0_eq (box17503_2_gram531_run8_eq)

private def box17503_2_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram531_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram531_left : Option (Grid 11) := box17503_2_gram531_leftRows.map Grid.ofRows
private theorem box17503_2_gram531_left_eq : splitChild? row17503Orientation.signs box17503_2_gram531_run8 0 0 1 8 (183019345433864) false = box17503_2_gram531_left := by decide +kernel

private def box17503_2_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram531_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram531_right : Option (Grid 11) := box17503_2_gram531_rightRows.map Grid.ofRows
private theorem box17503_2_gram531_right_eq : splitChild? row17503Orientation.signs box17503_2_gram531_run8 0 0 1 8 (183019345433864) true = box17503_2_gram531_right := by decide +kernel

private def box17503_2_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram531_left.bind (run row17503Orientation.signs 8 0x512021a99276a98597a491a49543504354a192a143814081a2517251a94153a891a851a8a985954384a1a381938143818031))).map Grid.toRows)
private def box17503_2_gram532_run0 : Option (Grid 11) := box17503_2_gram532_run0Rows.map Grid.ofRows
private theorem box17503_2_gram532_run0_eq : (box17503_2_gram531_left.bind (run row17503Orientation.signs 8 0x512021a99276a98597a491a49543504354a192a143814081a2517251a94153a891a851a8a985954384a1a381938143818031)) = box17503_2_gram532_run0 := by decide +kernel

private def box17503_2_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram532_run0.bind (run row17503Orientation.signs 8 0x512021a99276a98597a491a49543504354a192a143814081a2517251a94153a891a8))).map Grid.toRows)
private def box17503_2_gram532_run8 : Option (Grid 11) := box17503_2_gram532_run8Rows.map Grid.ofRows
private theorem box17503_2_gram532_run8_eq : (box17503_2_gram532_run0.bind (run row17503Orientation.signs 8 0x512021a99276a98597a491a49543504354a192a143814081a2517251a94153a891a8)) = box17503_2_gram532_run8 := by decide +kernel

private def box17503_2_gram532_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram532_run8.bind (run row17503Orientation.signs 8 0x512021a99276a98597a491a49543504354a1))).map Grid.toRows)
private def box17503_2_gram532_run16 : Option (Grid 11) := box17503_2_gram532_run16Rows.map Grid.ofRows
private theorem box17503_2_gram532_run16_eq : (box17503_2_gram532_run8.bind (run row17503Orientation.signs 8 0x512021a99276a98597a491a49543504354a1)) = box17503_2_gram532_run16 := by decide +kernel

private def box17503_2_gram532_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram532_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_2_gram532_run24 : Option (Grid 11) := box17503_2_gram532_run24Rows.map Grid.ofRows
private theorem box17503_2_gram532_run24_eq : (box17503_2_gram532_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_2_gram532_run24 := by decide +kernel

private theorem box17503_2_gram532_run : box17503_2_gram531_left.bind (run row17503Orientation.signs 25 0x512021a99276a98597a491a49543504354a192a143814081a2517251a94153a891a851a8a985954384a1a381938143818031) = box17503_2_gram532_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a99276a98597a491a49543504354a192a143814081a2517251a94153a891a851a8a985954384a1a381938143818031 box17503_2_gram532_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a99276a98597a491a49543504354a192a143814081a2517251a94153a891a8 box17503_2_gram532_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a99276a98597a491a49543504354a1 box17503_2_gram532_run16_eq (box17503_2_gram532_run24_eq)))

def box17503_2_gram532 : Tree 11 := .close 25 0x512021a99276a98597a491a49543504354a192a143814081a2517251a94153a891a851a8a985954384a1a381938143818031
private theorem box17503_2_gram532_checked : box17503_2_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram531_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram532_run (by decide +kernel)

private def box17503_2_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram531_right.bind (run row17503Orientation.signs 8 0x9076605297a16571a9419031612061a991a85198a697a98597a491a46194954360529381a94191a850a8a985954370a193814381a08184318031))).map Grid.toRows)
private def box17503_2_gram533_run0 : Option (Grid 11) := box17503_2_gram533_run0Rows.map Grid.ofRows
private theorem box17503_2_gram533_run0_eq : (box17503_2_gram531_right.bind (run row17503Orientation.signs 8 0x9076605297a16571a9419031612061a991a85198a697a98597a491a46194954360529381a94191a850a8a985954370a193814381a08184318031)) = box17503_2_gram533_run0 := by decide +kernel

private def box17503_2_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram533_run0.bind (run row17503Orientation.signs 8 0x9076605297a16571a9419031612061a991a85198a697a98597a491a46194954360529381a94191a850a8))).map Grid.toRows)
private def box17503_2_gram533_run8 : Option (Grid 11) := box17503_2_gram533_run8Rows.map Grid.ofRows
private theorem box17503_2_gram533_run8_eq : (box17503_2_gram533_run0.bind (run row17503Orientation.signs 8 0x9076605297a16571a9419031612061a991a85198a697a98597a491a46194954360529381a94191a850a8)) = box17503_2_gram533_run8 := by decide +kernel

private def box17503_2_gram533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram533_run8.bind (run row17503Orientation.signs 8 0x9076605297a16571a9419031612061a991a85198a697a98597a4))).map Grid.toRows)
private def box17503_2_gram533_run16 : Option (Grid 11) := box17503_2_gram533_run16Rows.map Grid.ofRows
private theorem box17503_2_gram533_run16_eq : (box17503_2_gram533_run8.bind (run row17503Orientation.signs 8 0x9076605297a16571a9419031612061a991a85198a697a98597a4)) = box17503_2_gram533_run16 := by decide +kernel

private def box17503_2_gram533_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram533_run16.bind (run row17503Orientation.signs 5 0x9076605297a16571a941))).map Grid.toRows)
private def box17503_2_gram533_run24 : Option (Grid 11) := box17503_2_gram533_run24Rows.map Grid.ofRows
private theorem box17503_2_gram533_run24_eq : (box17503_2_gram533_run16.bind (run row17503Orientation.signs 5 0x9076605297a16571a941)) = box17503_2_gram533_run24 := by decide +kernel

private theorem box17503_2_gram533_run : box17503_2_gram531_right.bind (run row17503Orientation.signs 29 0x9076605297a16571a9419031612061a991a85198a697a98597a491a46194954360529381a94191a850a8a985954370a193814381a08184318031) = box17503_2_gram533_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9076605297a16571a9419031612061a991a85198a697a98597a491a46194954360529381a94191a850a8a985954370a193814381a08184318031 box17503_2_gram533_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9076605297a16571a9419031612061a991a85198a697a98597a491a46194954360529381a94191a850a8 box17503_2_gram533_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9076605297a16571a9419031612061a991a85198a697a98597a4 box17503_2_gram533_run16_eq (box17503_2_gram533_run24_eq)))

def box17503_2_gram533 : Tree 11 := .close 29 0x9076605297a16571a9419031612061a991a85198a697a98597a491a46194954360529381a94191a850a8a985954370a193814381a08184318031
private theorem box17503_2_gram533_checked : box17503_2_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram531_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram533_run (by decide +kernel)

def box17503_2_gram531 : Tree 11 := .split 14 0x75a164a771a474a1745154a1503153a891a851a891a451a484a1a371 1 8 (183019345433864) box17503_2_gram532 box17503_2_gram533
private theorem box17503_2_gram531_checked : box17503_2_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram527_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram531_run box17503_2_gram531_left_eq box17503_2_gram531_right_eq box17503_2_gram532_checked box17503_2_gram533_checked

def box17503_2_gram527 : Tree 11 := .split 3 0x75a891a851a8 1 10 (105126949014548) box17503_2_gram528 box17503_2_gram531
private theorem box17503_2_gram527_checked : box17503_2_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram521_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram527_run box17503_2_gram527_left_eq box17503_2_gram527_right_eq box17503_2_gram528_checked box17503_2_gram531_checked

def box17503_2_gram521 : Tree 11 := .split 1 0x8431 8 10 (-105126949014550) box17503_2_gram522 box17503_2_gram527
private theorem box17503_2_gram521_checked : box17503_2_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram509_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram521_run box17503_2_gram521_left_eq box17503_2_gram521_right_eq box17503_2_gram522_checked box17503_2_gram527_checked

def box17503_2_gram509 : Tree 11 := .split 0 0x0 1 8 (170531361739392) box17503_2_gram510 box17503_2_gram521
theorem box17503_2_gram509_checked : box17503_2_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram489_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram509_run box17503_2_gram509_left_eq box17503_2_gram509_right_eq box17503_2_gram510_checked box17503_2_gram521_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
