module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram14_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_0_gram15_run0 : Option (Grid 11) := box17503_0_gram15_run0Rows.map Grid.ofRows
private theorem box17503_0_gram15_run0_eq : (box17503_0_gram14_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_0_gram15_run0 := by decide +kernel

private theorem box17503_0_gram15_run : box17503_0_gram14_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_0_gram15_run0 :=
  box17503_0_gram15_run0_eq

private def box17503_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram15_run0 0 0 8 10 (-142622073275568) false).map Grid.toRows)
private def box17503_0_gram15_left : Option (Grid 11) := box17503_0_gram15_leftRows.map Grid.ofRows
private theorem box17503_0_gram15_left_eq : splitChild? row17503Orientation.signs box17503_0_gram15_run0 0 0 8 10 (-142622073275568) false = box17503_0_gram15_left := by decide +kernel

private def box17503_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram15_run0 0 0 8 10 (-142622073275568) true).map Grid.toRows)
private def box17503_0_gram15_right : Option (Grid 11) := box17503_0_gram15_rightRows.map Grid.ofRows
private theorem box17503_0_gram15_right_eq : splitChild? row17503Orientation.signs box17503_0_gram15_run0 0 0 8 10 (-142622073275568) true = box17503_0_gram15_right := by decide +kernel

private def box17503_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram15_left.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28584a1))).map Grid.toRows)
private def box17503_0_gram16_run0 : Option (Grid 11) := box17503_0_gram16_run0Rows.map Grid.ofRows
private theorem box17503_0_gram16_run0_eq : (box17503_0_gram15_left.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28584a1)) = box17503_0_gram16_run0 := by decide +kernel

private theorem box17503_0_gram16_run : box17503_0_gram15_left.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28584a1) = box17503_0_gram16_run0 :=
  box17503_0_gram16_run0_eq

private def box17503_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram16_run0 0 0 1 8 (144368974824377) false).map Grid.toRows)
private def box17503_0_gram16_left : Option (Grid 11) := box17503_0_gram16_leftRows.map Grid.ofRows
private theorem box17503_0_gram16_left_eq : splitChild? row17503Orientation.signs box17503_0_gram16_run0 0 0 1 8 (144368974824377) false = box17503_0_gram16_left := by decide +kernel

private def box17503_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram16_run0 0 0 1 8 (144368974824377) true).map Grid.toRows)
private def box17503_0_gram16_right : Option (Grid 11) := box17503_0_gram16_rightRows.map Grid.ofRows
private theorem box17503_0_gram16_right_eq : splitChild? row17503Orientation.signs box17503_0_gram16_run0 0 0 1 8 (144368974824377) true = box17503_0_gram16_right := by decide +kernel

private def box17503_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram16_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_0_gram17_run0 : Option (Grid 11) := box17503_0_gram17_run0Rows.map Grid.ofRows
private theorem box17503_0_gram17_run0_eq : (box17503_0_gram16_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_0_gram17_run0 := by decide +kernel

private theorem box17503_0_gram17_run : box17503_0_gram16_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_0_gram17_run0 :=
  box17503_0_gram17_run0_eq

private def box17503_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram17_run0 0 0 1 10 (12558258973617) false).map Grid.toRows)
private def box17503_0_gram17_left : Option (Grid 11) := box17503_0_gram17_leftRows.map Grid.ofRows
private theorem box17503_0_gram17_left_eq : splitChild? row17503Orientation.signs box17503_0_gram17_run0 0 0 1 10 (12558258973617) false = box17503_0_gram17_left := by decide +kernel

private def box17503_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram17_run0 0 0 1 10 (12558258973617) true).map Grid.toRows)
private def box17503_0_gram17_right : Option (Grid 11) := box17503_0_gram17_rightRows.map Grid.ofRows
private theorem box17503_0_gram17_right_eq : splitChild? row17503Orientation.signs box17503_0_gram17_run0 0 0 1 10 (12558258973617) true = box17503_0_gram17_right := by decide +kernel

private def box17503_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram17_left.bind (run row17503Orientation.signs 4 0xa341438184a1a041))).map Grid.toRows)
private def box17503_0_gram18_run0 : Option (Grid 11) := box17503_0_gram18_run0Rows.map Grid.ofRows
private theorem box17503_0_gram18_run0_eq : (box17503_0_gram17_left.bind (run row17503Orientation.signs 4 0xa341438184a1a041)) = box17503_0_gram18_run0 := by decide +kernel

private theorem box17503_0_gram18_run : box17503_0_gram17_left.bind (run row17503Orientation.signs 4 0xa341438184a1a041) = box17503_0_gram18_run0 :=
  box17503_0_gram18_run0_eq

private def box17503_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram18_run0 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram18_left : Option (Grid 11) := box17503_0_gram18_leftRows.map Grid.ofRows
private theorem box17503_0_gram18_left_eq : splitChild? row17503Orientation.signs box17503_0_gram18_run0 0 0 8 10 (-168634836135958) false = box17503_0_gram18_left := by decide +kernel

private def box17503_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram18_run0 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram18_right : Option (Grid 11) := box17503_0_gram18_rightRows.map Grid.ofRows
private theorem box17503_0_gram18_right_eq : splitChild? row17503Orientation.signs box17503_0_gram18_run0 0 0 8 10 (-168634836135958) true = box17503_0_gram18_right := by decide +kernel

private def box17503_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram18_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07397a172a18271a387a9847183708387a184a1))).map Grid.toRows)
private def box17503_0_gram19_run0 : Option (Grid 11) := box17503_0_gram19_run0Rows.map Grid.ofRows
private theorem box17503_0_gram19_run0_eq : (box17503_0_gram18_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07397a172a18271a387a9847183708387a184a1)) = box17503_0_gram19_run0 := by decide +kernel

private def box17503_0_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram19_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a285a07397a1))).map Grid.toRows)
private def box17503_0_gram19_run8 : Option (Grid 11) := box17503_0_gram19_run8Rows.map Grid.ofRows
private theorem box17503_0_gram19_run8_eq : (box17503_0_gram19_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a285a07397a1)) = box17503_0_gram19_run8 := by decide +kernel

private theorem box17503_0_gram19_run : box17503_0_gram18_left.bind (run row17503Orientation.signs 14 0xa21021a99276a285a07397a172a18271a387a9847183708387a184a1) = box17503_0_gram19_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a285a07397a172a18271a387a9847183708387a184a1 box17503_0_gram19_run0_eq (box17503_0_gram19_run8_eq)

def box17503_0_gram19 : Tree 11 := .close 14 0xa21021a99276a285a07397a172a18271a387a9847183708387a184a1
private theorem box17503_0_gram19_checked : box17503_0_gram19.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram19_run (by decide +kernel)

private def box17503_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram18_right.bind (run row17503Orientation.signs 8 0xa2102187a08782a5a2857083a07387a182a1a381))).map Grid.toRows)
private def box17503_0_gram20_run0 : Option (Grid 11) := box17503_0_gram20_run0Rows.map Grid.ofRows
private theorem box17503_0_gram20_run0_eq : (box17503_0_gram18_right.bind (run row17503Orientation.signs 8 0xa2102187a08782a5a2857083a07387a182a1a381)) = box17503_0_gram20_run0 := by decide +kernel

private def box17503_0_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram20_run0.bind (run row17503Orientation.signs 2 0xa2102187))).map Grid.toRows)
private def box17503_0_gram20_run8 : Option (Grid 11) := box17503_0_gram20_run8Rows.map Grid.ofRows
private theorem box17503_0_gram20_run8_eq : (box17503_0_gram20_run0.bind (run row17503Orientation.signs 2 0xa2102187)) = box17503_0_gram20_run8 := by decide +kernel

private theorem box17503_0_gram20_run : box17503_0_gram18_right.bind (run row17503Orientation.signs 10 0xa2102187a08782a5a2857083a07387a182a1a381) = box17503_0_gram20_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa2102187a08782a5a2857083a07387a182a1a381 box17503_0_gram20_run0_eq (box17503_0_gram20_run8_eq)

def box17503_0_gram20 : Tree 11 := .close 10 0xa2102187a08782a5a2857083a07387a182a1a381
private theorem box17503_0_gram20_checked : box17503_0_gram20.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram20_run (by decide +kernel)

def box17503_0_gram18 : Tree 11 := .split 4 0xa341438184a1a041 8 10 (-168634836135958) box17503_0_gram19 box17503_0_gram20
private theorem box17503_0_gram18_checked : box17503_0_gram18.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram18_run box17503_0_gram18_left_eq box17503_0_gram18_right_eq box17503_0_gram19_checked box17503_0_gram20_checked

private def box17503_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram17_right.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_0_gram21_run0 : Option (Grid 11) := box17503_0_gram21_run0Rows.map Grid.ofRows
private theorem box17503_0_gram21_run0_eq : (box17503_0_gram17_right.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_0_gram21_run0 := by decide +kernel

private theorem box17503_0_gram21_run : box17503_0_gram17_right.bind (run row17503Orientation.signs 1 0x72a1) = box17503_0_gram21_run0 :=
  box17503_0_gram21_run0_eq

private def box17503_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram21_run0 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram21_left : Option (Grid 11) := box17503_0_gram21_leftRows.map Grid.ofRows
private theorem box17503_0_gram21_left_eq : splitChild? row17503Orientation.signs box17503_0_gram21_run0 0 0 8 10 (-168634836135958) false = box17503_0_gram21_left := by decide +kernel

private def box17503_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram21_run0 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram21_right : Option (Grid 11) := box17503_0_gram21_rightRows.map Grid.ofRows
private theorem box17503_0_gram21_right_eq : splitChild? row17503Orientation.signs box17503_0_gram21_run0 0 0 8 10 (-168634836135958) true = box17503_0_gram21_right := by decide +kernel

private def box17503_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram21_left.bind (run row17503Orientation.signs 5 0x927697a1a984918484a1))).map Grid.toRows)
private def box17503_0_gram22_run0 : Option (Grid 11) := box17503_0_gram22_run0Rows.map Grid.ofRows
private theorem box17503_0_gram22_run0_eq : (box17503_0_gram21_left.bind (run row17503Orientation.signs 5 0x927697a1a984918484a1)) = box17503_0_gram22_run0 := by decide +kernel

private theorem box17503_0_gram22_run : box17503_0_gram21_left.bind (run row17503Orientation.signs 5 0x927697a1a984918484a1) = box17503_0_gram22_run0 :=
  box17503_0_gram22_run0_eq

private def box17503_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram22_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram22_left : Option (Grid 11) := box17503_0_gram22_leftRows.map Grid.ofRows
private theorem box17503_0_gram22_left_eq : splitChild? row17503Orientation.signs box17503_0_gram22_run0 0 0 1 8 (119229662738392) false = box17503_0_gram22_left := by decide +kernel

private def box17503_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram22_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram22_right : Option (Grid 11) := box17503_0_gram22_rightRows.map Grid.ofRows
private theorem box17503_0_gram22_right_eq : splitChild? row17503Orientation.signs box17503_0_gram22_run0 0 0 1 8 (119229662738392) true = box17503_0_gram22_right := by decide +kernel

private def box17503_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram22_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a981a9212180))).map Grid.toRows)
private def box17503_0_gram23_run0 : Option (Grid 11) := box17503_0_gram23_run0Rows.map Grid.ofRows
private theorem box17503_0_gram23_run0_eq : (box17503_0_gram22_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a981a9212180)) = box17503_0_gram23_run0 := by decide +kernel

private theorem box17503_0_gram23_run : box17503_0_gram22_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a981a9212180) = box17503_0_gram23_run0 :=
  box17503_0_gram23_run0_eq

def box17503_0_gram23 : Tree 11 := .close 8 0x9276976297a192a172a1a981a9212180
private theorem box17503_0_gram23_checked : box17503_0_gram23.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram23_run (by decide +kernel)

private def box17503_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram22_right.bind (run row17503Orientation.signs 8 0xa852a291823121802130321021a9927697a1a9818031))).map Grid.toRows)
private def box17503_0_gram24_run0 : Option (Grid 11) := box17503_0_gram24_run0Rows.map Grid.ofRows
private theorem box17503_0_gram24_run0_eq : (box17503_0_gram22_right.bind (run row17503Orientation.signs 8 0xa852a291823121802130321021a9927697a1a9818031)) = box17503_0_gram24_run0 := by decide +kernel

private def box17503_0_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram24_run0.bind (run row17503Orientation.signs 3 0xa852a2918231))).map Grid.toRows)
private def box17503_0_gram24_run8 : Option (Grid 11) := box17503_0_gram24_run8Rows.map Grid.ofRows
private theorem box17503_0_gram24_run8_eq : (box17503_0_gram24_run0.bind (run row17503Orientation.signs 3 0xa852a2918231)) = box17503_0_gram24_run8 := by decide +kernel

private theorem box17503_0_gram24_run : box17503_0_gram22_right.bind (run row17503Orientation.signs 11 0xa852a291823121802130321021a9927697a1a9818031) = box17503_0_gram24_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa852a291823121802130321021a9927697a1a9818031 box17503_0_gram24_run0_eq (box17503_0_gram24_run8_eq)

def box17503_0_gram24 : Tree 11 := .close 11 0xa852a291823121802130321021a9927697a1a9818031
private theorem box17503_0_gram24_checked : box17503_0_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram24_run (by decide +kernel)

def box17503_0_gram22 : Tree 11 := .split 5 0x927697a1a984918484a1 1 8 (119229662738392) box17503_0_gram23 box17503_0_gram24
private theorem box17503_0_gram22_checked : box17503_0_gram22.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram22_run box17503_0_gram22_left_eq box17503_0_gram22_right_eq box17503_0_gram23_checked box17503_0_gram24_checked

private def box17503_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram21_right.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_0_gram25_run0 : Option (Grid 11) := box17503_0_gram25_run0Rows.map Grid.ofRows
private theorem box17503_0_gram25_run0_eq : (box17503_0_gram21_right.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_0_gram25_run0 := by decide +kernel

private theorem box17503_0_gram25_run : box17503_0_gram21_right.bind (run row17503Orientation.signs 1 0x82a5) = box17503_0_gram25_run0 :=
  box17503_0_gram25_run0_eq

private def box17503_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram25_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram25_left : Option (Grid 11) := box17503_0_gram25_leftRows.map Grid.ofRows
private theorem box17503_0_gram25_left_eq : splitChild? row17503Orientation.signs box17503_0_gram25_run0 0 0 1 8 (119229662738392) false = box17503_0_gram25_left := by decide +kernel

private def box17503_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram25_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram25_right : Option (Grid 11) := box17503_0_gram25_rightRows.map Grid.ofRows
private theorem box17503_0_gram25_right_eq : splitChild? row17503Orientation.signs box17503_0_gram25_run0 0 0 1 8 (119229662738392) true = box17503_0_gram25_right := by decide +kernel

private def box17503_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram25_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_0_gram26_run0 : Option (Grid 11) := box17503_0_gram26_run0Rows.map Grid.ofRows
private theorem box17503_0_gram26_run0_eq : (box17503_0_gram25_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_0_gram26_run0 := by decide +kernel

private theorem box17503_0_gram26_run : box17503_0_gram25_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_0_gram26_run0 :=
  box17503_0_gram26_run0_eq

def box17503_0_gram26 : Tree 11 := .close 2 0x817387a1
private theorem box17503_0_gram26_checked : box17503_0_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram26_run (by decide +kernel)

private def box17503_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram25_right.bind (run row17503Orientation.signs 8 0xa85282a1a281a271218082702130321021877183708387a18031))).map Grid.toRows)
private def box17503_0_gram27_run0 : Option (Grid 11) := box17503_0_gram27_run0Rows.map Grid.ofRows
private theorem box17503_0_gram27_run0_eq : (box17503_0_gram25_right.bind (run row17503Orientation.signs 8 0xa85282a1a281a271218082702130321021877183708387a18031)) = box17503_0_gram27_run0 := by decide +kernel

private def box17503_0_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram27_run0.bind (run row17503Orientation.signs 5 0xa85282a1a281a2712180))).map Grid.toRows)
private def box17503_0_gram27_run8 : Option (Grid 11) := box17503_0_gram27_run8Rows.map Grid.ofRows
private theorem box17503_0_gram27_run8_eq : (box17503_0_gram27_run0.bind (run row17503Orientation.signs 5 0xa85282a1a281a2712180)) = box17503_0_gram27_run8 := by decide +kernel

private theorem box17503_0_gram27_run : box17503_0_gram25_right.bind (run row17503Orientation.signs 13 0xa85282a1a281a271218082702130321021877183708387a18031) = box17503_0_gram27_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa85282a1a281a271218082702130321021877183708387a18031 box17503_0_gram27_run0_eq (box17503_0_gram27_run8_eq)

def box17503_0_gram27 : Tree 11 := .close 13 0xa85282a1a281a271218082702130321021877183708387a18031
private theorem box17503_0_gram27_checked : box17503_0_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram27_run (by decide +kernel)

def box17503_0_gram25 : Tree 11 := .split 1 0x82a5 1 8 (119229662738392) box17503_0_gram26 box17503_0_gram27
private theorem box17503_0_gram25_checked : box17503_0_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram25_run box17503_0_gram25_left_eq box17503_0_gram25_right_eq box17503_0_gram26_checked box17503_0_gram27_checked

def box17503_0_gram21 : Tree 11 := .split 1 0x72a1 8 10 (-168634836135958) box17503_0_gram22 box17503_0_gram25
private theorem box17503_0_gram21_checked : box17503_0_gram21.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram21_run box17503_0_gram21_left_eq box17503_0_gram21_right_eq box17503_0_gram22_checked box17503_0_gram25_checked

def box17503_0_gram17 : Tree 11 := .split 2 0x40818031 1 10 (12558258973617) box17503_0_gram18 box17503_0_gram21
private theorem box17503_0_gram17_checked : box17503_0_gram17.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram17_run box17503_0_gram17_left_eq box17503_0_gram17_right_eq box17503_0_gram18_checked box17503_0_gram21_checked

private def box17503_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram16_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_0_gram28_run0 : Option (Grid 11) := box17503_0_gram28_run0Rows.map Grid.ofRows
private theorem box17503_0_gram28_run0_eq : (box17503_0_gram16_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_0_gram28_run0 := by decide +kernel

private theorem box17503_0_gram28_run : box17503_0_gram16_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_0_gram28_run0 :=
  box17503_0_gram28_run0_eq

private def box17503_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram28_run0 0 0 1 10 (12558258973617) false).map Grid.toRows)
private def box17503_0_gram28_left : Option (Grid 11) := box17503_0_gram28_leftRows.map Grid.ofRows
private theorem box17503_0_gram28_left_eq : splitChild? row17503Orientation.signs box17503_0_gram28_run0 0 0 1 10 (12558258973617) false = box17503_0_gram28_left := by decide +kernel

private def box17503_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram28_run0 0 0 1 10 (12558258973617) true).map Grid.toRows)
private def box17503_0_gram28_right : Option (Grid 11) := box17503_0_gram28_rightRows.map Grid.ofRows
private theorem box17503_0_gram28_right_eq : splitChild? row17503Orientation.signs box17503_0_gram28_run0 0 0 1 10 (12558258973617) true = box17503_0_gram28_right := by decide +kernel

private def box17503_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram28_left.bind (run row17503Orientation.signs 2 0x72a1a371))).map Grid.toRows)
private def box17503_0_gram29_run0 : Option (Grid 11) := box17503_0_gram29_run0Rows.map Grid.ofRows
private theorem box17503_0_gram29_run0_eq : (box17503_0_gram28_left.bind (run row17503Orientation.signs 2 0x72a1a371)) = box17503_0_gram29_run0 := by decide +kernel

private theorem box17503_0_gram29_run : box17503_0_gram28_left.bind (run row17503Orientation.signs 2 0x72a1a371) = box17503_0_gram29_run0 :=
  box17503_0_gram29_run0_eq

private def box17503_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram29_run0 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram29_left : Option (Grid 11) := box17503_0_gram29_leftRows.map Grid.ofRows
private theorem box17503_0_gram29_left_eq : splitChild? row17503Orientation.signs box17503_0_gram29_run0 0 0 8 10 (-168634836135958) false = box17503_0_gram29_left := by decide +kernel

private def box17503_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram29_run0 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram29_right : Option (Grid 11) := box17503_0_gram29_rightRows.map Grid.ofRows
private theorem box17503_0_gram29_right_eq : splitChild? row17503Orientation.signs box17503_0_gram29_run0 0 0 8 10 (-168634836135958) true = box17503_0_gram29_right := by decide +kernel

private def box17503_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram29_left.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285a2918231a3212130321021a9927697a1a98484a1))).map Grid.toRows)
private def box17503_0_gram30_run0 : Option (Grid 11) := box17503_0_gram30_run0Rows.map Grid.ofRows
private theorem box17503_0_gram30_run0_eq : (box17503_0_gram29_left.bind (run row17503Orientation.signs 8 0x321021a932a882a5a285a2918231a3212130321021a9927697a1a98484a1)) = box17503_0_gram30_run0 := by decide +kernel

private def box17503_0_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram30_run0.bind (run row17503Orientation.signs 7 0x321021a932a882a5a285a2918231))).map Grid.toRows)
private def box17503_0_gram30_run8 : Option (Grid 11) := box17503_0_gram30_run8Rows.map Grid.ofRows
private theorem box17503_0_gram30_run8_eq : (box17503_0_gram30_run0.bind (run row17503Orientation.signs 7 0x321021a932a882a5a285a2918231)) = box17503_0_gram30_run8 := by decide +kernel

private theorem box17503_0_gram30_run : box17503_0_gram29_left.bind (run row17503Orientation.signs 15 0x321021a932a882a5a285a2918231a3212130321021a9927697a1a98484a1) = box17503_0_gram30_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x321021a932a882a5a285a2918231a3212130321021a9927697a1a98484a1 box17503_0_gram30_run0_eq (box17503_0_gram30_run8_eq)

def box17503_0_gram30 : Tree 11 := .close 15 0x321021a932a882a5a285a2918231a3212130321021a9927697a1a98484a1
private theorem box17503_0_gram30_checked : box17503_0_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram30_run (by decide +kernel)

private def box17503_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram29_right.bind (run row17503Orientation.signs 7 0x75a1a04140315183438153a884a1))).map Grid.toRows)
private def box17503_0_gram31_run0 : Option (Grid 11) := box17503_0_gram31_run0Rows.map Grid.ofRows
private theorem box17503_0_gram31_run0_eq : (box17503_0_gram29_right.bind (run row17503Orientation.signs 7 0x75a1a04140315183438153a884a1)) = box17503_0_gram31_run0 := by decide +kernel

private theorem box17503_0_gram31_run : box17503_0_gram29_right.bind (run row17503Orientation.signs 7 0x75a1a04140315183438153a884a1) = box17503_0_gram31_run0 :=
  box17503_0_gram31_run0_eq

private def box17503_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram31_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram31_left : Option (Grid 11) := box17503_0_gram31_leftRows.map Grid.ofRows
private theorem box17503_0_gram31_left_eq : splitChild? row17503Orientation.signs box17503_0_gram31_run0 0 0 1 8 (169508286910362) false = box17503_0_gram31_left := by decide +kernel

private def box17503_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram31_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram31_right : Option (Grid 11) := box17503_0_gram31_rightRows.map Grid.ofRows
private theorem box17503_0_gram31_right_eq : splitChild? row17503Orientation.signs box17503_0_gram31_run0 0 0 1 8 (169508286910362) true = box17503_0_gram31_right := by decide +kernel

private def box17503_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram31_left.bind (run row17503Orientation.signs 8 0xa94242a1a9814281a271a92142a021a0a280a087927687a582a5a285708387a175a182a172a19781a25151a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_0_gram32_run0 : Option (Grid 11) := box17503_0_gram32_run0Rows.map Grid.ofRows
private theorem box17503_0_gram32_run0_eq : (box17503_0_gram31_left.bind (run row17503Orientation.signs 8 0xa94242a1a9814281a271a92142a021a0a280a087927687a582a5a285708387a175a182a172a19781a25151a85187918487a384a1a381a0818031)) = box17503_0_gram32_run0 := by decide +kernel

private def box17503_0_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram32_run0.bind (run row17503Orientation.signs 8 0xa94242a1a9814281a271a92142a021a0a280a087927687a582a5a285708387a175a182a172a19781a251))).map Grid.toRows)
private def box17503_0_gram32_run8 : Option (Grid 11) := box17503_0_gram32_run8Rows.map Grid.ofRows
private theorem box17503_0_gram32_run8_eq : (box17503_0_gram32_run0.bind (run row17503Orientation.signs 8 0xa94242a1a9814281a271a92142a021a0a280a087927687a582a5a285708387a175a182a172a19781a251)) = box17503_0_gram32_run8 := by decide +kernel

private def box17503_0_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram32_run8.bind (run row17503Orientation.signs 8 0xa94242a1a9814281a271a92142a021a0a280a087927687a582a5))).map Grid.toRows)
private def box17503_0_gram32_run16 : Option (Grid 11) := box17503_0_gram32_run16Rows.map Grid.ofRows
private theorem box17503_0_gram32_run16_eq : (box17503_0_gram32_run8.bind (run row17503Orientation.signs 8 0xa94242a1a9814281a271a92142a021a0a280a087927687a582a5)) = box17503_0_gram32_run16 := by decide +kernel

private def box17503_0_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram32_run16.bind (run row17503Orientation.signs 5 0xa94242a1a9814281a271))).map Grid.toRows)
private def box17503_0_gram32_run24 : Option (Grid 11) := box17503_0_gram32_run24Rows.map Grid.ofRows
private theorem box17503_0_gram32_run24_eq : (box17503_0_gram32_run16.bind (run row17503Orientation.signs 5 0xa94242a1a9814281a271)) = box17503_0_gram32_run24 := by decide +kernel

private theorem box17503_0_gram32_run : box17503_0_gram31_left.bind (run row17503Orientation.signs 29 0xa94242a1a9814281a271a92142a021a0a280a087927687a582a5a285708387a175a182a172a19781a25151a85187918487a384a1a381a0818031) = box17503_0_gram32_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa94242a1a9814281a271a92142a021a0a280a087927687a582a5a285708387a175a182a172a19781a25151a85187918487a384a1a381a0818031 box17503_0_gram32_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa94242a1a9814281a271a92142a021a0a280a087927687a582a5a285708387a175a182a172a19781a251 box17503_0_gram32_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa94242a1a9814281a271a92142a021a0a280a087927687a582a5 box17503_0_gram32_run16_eq (box17503_0_gram32_run24_eq)))

def box17503_0_gram32 : Tree 11 := .close 29 0xa94242a1a9814281a271a92142a021a0a280a087927687a582a5a285708387a175a182a172a19781a25151a85187918487a384a1a381a0818031
private theorem box17503_0_gram32_checked : box17503_0_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram32_run (by decide +kernel)

private def box17503_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram31_right.bind (run row17503Orientation.signs 8 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a31051a851879384a07375a170a140a14381a0414031512051a850a8a984918487a3a07384a170a1a3814381a08184318031))).map Grid.toRows)
private def box17503_0_gram33_run0 : Option (Grid 11) := box17503_0_gram33_run0Rows.map Grid.ofRows
private theorem box17503_0_gram33_run0_eq : (box17503_0_gram31_right.bind (run row17503Orientation.signs 8 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a31051a851879384a07375a170a140a14381a0414031512051a850a8a984918487a3a07384a170a1a3814381a08184318031)) = box17503_0_gram33_run0 := by decide +kernel

private def box17503_0_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram33_run0.bind (run row17503Orientation.signs 8 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a31051a851879384a07375a170a140a14381a0414031512051a850a8a984918487a3))).map Grid.toRows)
private def box17503_0_gram33_run8 : Option (Grid 11) := box17503_0_gram33_run8Rows.map Grid.ofRows
private theorem box17503_0_gram33_run8_eq : (box17503_0_gram33_run0.bind (run row17503Orientation.signs 8 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a31051a851879384a07375a170a140a14381a0414031512051a850a8a984918487a3)) = box17503_0_gram33_run8 := by decide +kernel

private def box17503_0_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram33_run8.bind (run row17503Orientation.signs 8 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a31051a851879384a07375a170a140a14381))).map Grid.toRows)
private def box17503_0_gram33_run16 : Option (Grid 11) := box17503_0_gram33_run16Rows.map Grid.ofRows
private theorem box17503_0_gram33_run16_eq : (box17503_0_gram33_run8.bind (run row17503Orientation.signs 8 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a31051a851879384a07375a170a140a14381)) = box17503_0_gram33_run16 := by decide +kernel

private def box17503_0_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram33_run16.bind (run row17503Orientation.signs 8 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a310))).map Grid.toRows)
private def box17503_0_gram33_run24 : Option (Grid 11) := box17503_0_gram33_run24Rows.map Grid.ofRows
private theorem box17503_0_gram33_run24_eq : (box17503_0_gram33_run16.bind (run row17503Orientation.signs 8 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a310)) = box17503_0_gram33_run24 := by decide +kernel

private def box17503_0_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram33_run24.bind (run row17503Orientation.signs 8 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073))).map Grid.toRows)
private def box17503_0_gram33_run32 : Option (Grid 11) := box17503_0_gram33_run32Rows.map Grid.ofRows
private theorem box17503_0_gram33_run32_eq : (box17503_0_gram33_run24.bind (run row17503Orientation.signs 8 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073)) = box17503_0_gram33_run32 := by decide +kernel

private def box17503_0_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram33_run32.bind (run row17503Orientation.signs 7 0x809490a2a092a082905292a1a271))).map Grid.toRows)
private def box17503_0_gram33_run40 : Option (Grid 11) := box17503_0_gram33_run40Rows.map Grid.ofRows
private theorem box17503_0_gram33_run40_eq : (box17503_0_gram33_run32.bind (run row17503Orientation.signs 7 0x809490a2a092a082905292a1a271)) = box17503_0_gram33_run40 := by decide +kernel

private theorem box17503_0_gram33_run : box17503_0_gram31_right.bind (run row17503Orientation.signs 47 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a31051a851879384a07375a170a140a14381a0414031512051a850a8a984918487a3a07384a170a1a3814381a08184318031) = box17503_0_gram33_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a31051a851879384a07375a170a140a14381a0414031512051a850a8a984918487a3a07384a170a1a3814381a08184318031 box17503_0_gram33_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a31051a851879384a07375a170a140a14381a0414031512051a850a8a984918487a3 box17503_0_gram33_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a31051a851879384a07375a170a140a14381 box17503_0_gram33_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a310 box17503_0_gram33_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073 box17503_0_gram33_run32_eq (box17503_0_gram33_run40_eq)))))

def box17503_0_gram33 : Tree 11 := .close 47 0x809490a2a092a082905292a1a271a25182a021a05187927682a59084a073975375a172a140a1a251904121a0a31051a851879384a07375a170a140a14381a0414031512051a850a8a984918487a3a07384a170a1a3814381a08184318031
private theorem box17503_0_gram33_checked : box17503_0_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram33_run (by decide +kernel)

def box17503_0_gram31 : Tree 11 := .split 7 0x75a1a04140315183438153a884a1 1 8 (169508286910362) box17503_0_gram32 box17503_0_gram33
private theorem box17503_0_gram31_checked : box17503_0_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram31_run box17503_0_gram31_left_eq box17503_0_gram31_right_eq box17503_0_gram32_checked box17503_0_gram33_checked

def box17503_0_gram29 : Tree 11 := .split 2 0x72a1a371 8 10 (-168634836135958) box17503_0_gram30 box17503_0_gram31
private theorem box17503_0_gram29_checked : box17503_0_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram29_run box17503_0_gram29_left_eq box17503_0_gram29_right_eq box17503_0_gram30_checked box17503_0_gram31_checked

private def box17503_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram28_right.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_0_gram34_run0 : Option (Grid 11) := box17503_0_gram34_run0Rows.map Grid.ofRows
private theorem box17503_0_gram34_run0_eq : (box17503_0_gram28_right.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_0_gram34_run0 := by decide +kernel

private theorem box17503_0_gram34_run : box17503_0_gram28_right.bind (run row17503Orientation.signs 1 0x72a1) = box17503_0_gram34_run0 :=
  box17503_0_gram34_run0_eq

private def box17503_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram34_run0 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram34_left : Option (Grid 11) := box17503_0_gram34_leftRows.map Grid.ofRows
private theorem box17503_0_gram34_left_eq : splitChild? row17503Orientation.signs box17503_0_gram34_run0 0 0 8 10 (-168634836135958) false = box17503_0_gram34_left := by decide +kernel

private def box17503_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram34_run0 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram34_right : Option (Grid 11) := box17503_0_gram34_rightRows.map Grid.ofRows
private theorem box17503_0_gram34_right_eq : splitChild? row17503Orientation.signs box17503_0_gram34_run0 0 0 8 10 (-168634836135958) true = box17503_0_gram34_right := by decide +kernel

private def box17503_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram34_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_0_gram35_run0 : Option (Grid 11) := box17503_0_gram35_run0Rows.map Grid.ofRows
private theorem box17503_0_gram35_run0_eq : (box17503_0_gram34_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_0_gram35_run0 := by decide +kernel

private theorem box17503_0_gram35_run : box17503_0_gram34_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_0_gram35_run0 :=
  box17503_0_gram35_run0_eq

private def box17503_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram35_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram35_left : Option (Grid 11) := box17503_0_gram35_leftRows.map Grid.ofRows
private theorem box17503_0_gram35_left_eq : splitChild? row17503Orientation.signs box17503_0_gram35_run0 0 0 1 8 (169508286910362) false = box17503_0_gram35_left := by decide +kernel

private def box17503_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram35_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram35_right : Option (Grid 11) := box17503_0_gram35_rightRows.map Grid.ofRows
private theorem box17503_0_gram35_right_eq : splitChild? row17503Orientation.signs box17503_0_gram35_run0 0 0 1 8 (169508286910362) true = box17503_0_gram35_right := by decide +kernel

private def box17503_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram35_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a99276a984918497a184a1a981))).map Grid.toRows)
private def box17503_0_gram36_run0 : Option (Grid 11) := box17503_0_gram36_run0Rows.map Grid.ofRows
private theorem box17503_0_gram36_run0_eq : (box17503_0_gram35_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a99276a984918497a184a1a981)) = box17503_0_gram36_run0 := by decide +kernel

private def box17503_0_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram36_run0.bind (run row17503Orientation.signs 6 0x21a77296a28592a182312130))).map Grid.toRows)
private def box17503_0_gram36_run8 : Option (Grid 11) := box17503_0_gram36_run8Rows.map Grid.ofRows
private theorem box17503_0_gram36_run8_eq : (box17503_0_gram36_run0.bind (run row17503Orientation.signs 6 0x21a77296a28592a182312130)) = box17503_0_gram36_run8 := by decide +kernel

private theorem box17503_0_gram36_run : box17503_0_gram35_left.bind (run row17503Orientation.signs 14 0x21a77296a28592a182312130321021a99276a984918497a184a1a981) = box17503_0_gram36_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a28592a182312130321021a99276a984918497a184a1a981 box17503_0_gram36_run0_eq (box17503_0_gram36_run8_eq)

def box17503_0_gram36 : Tree 11 := .close 14 0x21a77296a28592a182312130321021a99276a984918497a184a1a981
private theorem box17503_0_gram36_checked : box17503_0_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram35_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram36_run (by decide +kernel)

private def box17503_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram35_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a951a850a89276a98497a184a1a981a08184318031))).map Grid.toRows)
private def box17503_0_gram37_run0 : Option (Grid 11) := box17503_0_gram37_run0Rows.map Grid.ofRows
private theorem box17503_0_gram37_run0_eq : (box17503_0_gram35_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a951a850a89276a98497a184a1a981a08184318031)) = box17503_0_gram37_run0 := by decide +kernel

private def box17503_0_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram37_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a951a850a8))).map Grid.toRows)
private def box17503_0_gram37_run8 : Option (Grid 11) := box17503_0_gram37_run8Rows.map Grid.ofRows
private theorem box17503_0_gram37_run8_eq : (box17503_0_gram37_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a951a850a8)) = box17503_0_gram37_run8 := by decide +kernel

private theorem box17503_0_gram37_run : box17503_0_gram35_right.bind (run row17503Orientation.signs 16 0xa52121305120a210321021a951a850a89276a98497a184a1a981a08184318031) = box17503_0_gram37_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa52121305120a210321021a951a850a89276a98497a184a1a981a08184318031 box17503_0_gram37_run0_eq (box17503_0_gram37_run8_eq)

def box17503_0_gram37 : Tree 11 := .close 16 0xa52121305120a210321021a951a850a89276a98497a184a1a981a08184318031
private theorem box17503_0_gram37_checked : box17503_0_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram37_run (by decide +kernel)

def box17503_0_gram35 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (169508286910362) box17503_0_gram36 box17503_0_gram37
private theorem box17503_0_gram35_checked : box17503_0_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram34_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram35_run box17503_0_gram35_left_eq box17503_0_gram35_right_eq box17503_0_gram36_checked box17503_0_gram37_checked

private theorem box17503_0_gram38_run : box17503_0_gram34_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram34_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram34_right

private def box17503_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram34_right 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram38_left : Option (Grid 11) := box17503_0_gram38_leftRows.map Grid.ofRows
private theorem box17503_0_gram38_left_eq : splitChild? row17503Orientation.signs box17503_0_gram34_right 0 0 1 8 (169508286910362) false = box17503_0_gram38_left := by decide +kernel

private def box17503_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram34_right 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram38_right : Option (Grid 11) := box17503_0_gram38_rightRows.map Grid.ofRows
private theorem box17503_0_gram38_right_eq : splitChild? row17503Orientation.signs box17503_0_gram34_right 0 0 1 8 (169508286910362) true = box17503_0_gram38_right := by decide +kernel

private def box17503_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram38_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a07397a175a172a19781a2515187708387a175a1512050a887a3a381a081a341a041403151a8918484a1a98143818031))).map Grid.toRows)
private def box17503_0_gram39_run0 : Option (Grid 11) := box17503_0_gram39_run0Rows.map Grid.ofRows
private theorem box17503_0_gram39_run0_eq : (box17503_0_gram38_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a07397a175a172a19781a2515187708387a175a1512050a887a3a381a081a341a041403151a8918484a1a98143818031)) = box17503_0_gram39_run0 := by decide +kernel

private def box17503_0_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram39_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a07397a175a172a19781a2515187708387a175a1512050a887a3a381a081a341))).map Grid.toRows)
private def box17503_0_gram39_run8 : Option (Grid 11) := box17503_0_gram39_run8Rows.map Grid.ofRows
private theorem box17503_0_gram39_run8_eq : (box17503_0_gram39_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a07397a175a172a19781a2515187708387a175a1512050a887a3a381a081a341)) = box17503_0_gram39_run8 := by decide +kernel

private def box17503_0_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram39_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a07397a175a172a19781a25151877083))).map Grid.toRows)
private def box17503_0_gram39_run16 : Option (Grid 11) := box17503_0_gram39_run16Rows.map Grid.ofRows
private theorem box17503_0_gram39_run16_eq : (box17503_0_gram39_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a07397a175a172a19781a25151877083)) = box17503_0_gram39_run16 := by decide +kernel

private def box17503_0_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram39_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276))).map Grid.toRows)
private def box17503_0_gram39_run24 : Option (Grid 11) := box17503_0_gram39_run24Rows.map Grid.ofRows
private theorem box17503_0_gram39_run24_eq : (box17503_0_gram39_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276)) = box17503_0_gram39_run24 := by decide +kernel

private theorem box17503_0_gram39_run : box17503_0_gram38_left.bind (run row17503Orientation.signs 32 0xa25121a05120a21021a9518750879276a07397a175a172a19781a2515187708387a175a1512050a887a3a381a081a341a041403151a8918484a1a98143818031) = box17503_0_gram39_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa25121a05120a21021a9518750879276a07397a175a172a19781a2515187708387a175a1512050a887a3a381a081a341a041403151a8918484a1a98143818031 box17503_0_gram39_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa25121a05120a21021a9518750879276a07397a175a172a19781a2515187708387a175a1512050a887a3a381a081a341 box17503_0_gram39_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121a05120a21021a9518750879276a07397a175a172a19781a25151877083 box17503_0_gram39_run16_eq (box17503_0_gram39_run24_eq)))

def box17503_0_gram39 : Tree 11 := .close 32 0xa25121a05120a21021a9518750879276a07397a175a172a19781a2515187708387a175a1512050a887a3a381a081a341a041403151a8918484a1a98143818031
private theorem box17503_0_gram39_checked : box17503_0_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram38_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram39_run (by decide +kernel)

private def box17503_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram38_right.bind (run row17503Orientation.signs 7 0xa0414031438184a1a08184318031))).map Grid.toRows)
private def box17503_0_gram40_run0 : Option (Grid 11) := box17503_0_gram40_run0Rows.map Grid.ofRows
private theorem box17503_0_gram40_run0_eq : (box17503_0_gram38_right.bind (run row17503Orientation.signs 7 0xa0414031438184a1a08184318031)) = box17503_0_gram40_run0 := by decide +kernel

private theorem box17503_0_gram40_run : box17503_0_gram38_right.bind (run row17503Orientation.signs 7 0xa0414031438184a1a08184318031) = box17503_0_gram40_run0 :=
  box17503_0_gram40_run0_eq

private def box17503_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram40_run0 0 0 1 10 (25564640403812) false).map Grid.toRows)
private def box17503_0_gram40_left : Option (Grid 11) := box17503_0_gram40_leftRows.map Grid.ofRows
private theorem box17503_0_gram40_left_eq : splitChild? row17503Orientation.signs box17503_0_gram40_run0 0 0 1 10 (25564640403812) false = box17503_0_gram40_left := by decide +kernel

private def box17503_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram40_run0 0 0 1 10 (25564640403812) true).map Grid.toRows)
private def box17503_0_gram40_right : Option (Grid 11) := box17503_0_gram40_rightRows.map Grid.ofRows
private theorem box17503_0_gram40_right_eq : splitChild? row17503Orientation.signs box17503_0_gram40_run0 0 0 1 10 (25564640403812) true = box17503_0_gram40_right := by decide +kernel

private def box17503_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram40_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a151a850a8a984918484a172a1a041))).map Grid.toRows)
private def box17503_0_gram41_run0 : Option (Grid 11) := box17503_0_gram41_run0Rows.map Grid.ofRows
private theorem box17503_0_gram41_run0_eq : (box17503_0_gram40_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a151a850a8a984918484a172a1a041)) = box17503_0_gram41_run0 := by decide +kernel

private def box17503_0_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram41_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a99276))).map Grid.toRows)
private def box17503_0_gram41_run8 : Option (Grid 11) := box17503_0_gram41_run8Rows.map Grid.ofRows
private theorem box17503_0_gram41_run8_eq : (box17503_0_gram41_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a99276)) = box17503_0_gram41_run8 := by decide +kernel

private def box17503_0_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram41_run8.bind (run row17503Orientation.signs 3 0x976297a192a1))).map Grid.toRows)
private def box17503_0_gram41_run16 : Option (Grid 11) := box17503_0_gram41_run16Rows.map Grid.ofRows
private theorem box17503_0_gram41_run16_eq : (box17503_0_gram41_run8.bind (run row17503Orientation.signs 3 0x976297a192a1)) = box17503_0_gram41_run16 := by decide +kernel

private theorem box17503_0_gram41_run : box17503_0_gram40_left.bind (run row17503Orientation.signs 19 0x976297a192a172a1a251a92121305120321021a9927697a151a850a8a984918484a172a1a041) = box17503_0_gram41_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x976297a192a172a1a251a92121305120321021a9927697a151a850a8a984918484a172a1a041 box17503_0_gram41_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x976297a192a172a1a251a92121305120321021a99276 box17503_0_gram41_run8_eq (box17503_0_gram41_run16_eq))

def box17503_0_gram41 : Tree 11 := .close 19 0x976297a192a172a1a251a92121305120321021a9927697a151a850a8a984918484a172a1a041
private theorem box17503_0_gram41_checked : box17503_0_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram40_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram41_run (by decide +kernel)

private def box17503_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram40_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a172a1a94121a051a850a8918484a1a081))).map Grid.toRows)
private def box17503_0_gram42_run0 : Option (Grid 11) := box17503_0_gram42_run0Rows.map Grid.ofRows
private theorem box17503_0_gram42_run0_eq : (box17503_0_gram40_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a172a1a94121a051a850a8918484a1a081)) = box17503_0_gram42_run0 := by decide +kernel

private def box17503_0_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram42_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a1))).map Grid.toRows)
private def box17503_0_gram42_run8 : Option (Grid 11) := box17503_0_gram42_run8Rows.map Grid.ofRows
private theorem box17503_0_gram42_run8_eq : (box17503_0_gram42_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a1)) = box17503_0_gram42_run8 := by decide +kernel

private def box17503_0_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram42_run8.bind (run row17503Orientation.signs 4 0x976297a192a172a1))).map Grid.toRows)
private def box17503_0_gram42_run16 : Option (Grid 11) := box17503_0_gram42_run16Rows.map Grid.ofRows
private theorem box17503_0_gram42_run16_eq : (box17503_0_gram42_run8.bind (run row17503Orientation.signs 4 0x976297a192a172a1)) = box17503_0_gram42_run16 := by decide +kernel

private theorem box17503_0_gram42_run : box17503_0_gram40_right.bind (run row17503Orientation.signs 20 0x976297a192a172a1a251a92121305120321021a9927697a172a1a94121a051a850a8918484a1a081) = box17503_0_gram42_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x976297a192a172a1a251a92121305120321021a9927697a172a1a94121a051a850a8918484a1a081 box17503_0_gram42_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x976297a192a172a1a251a92121305120321021a9927697a1 box17503_0_gram42_run8_eq (box17503_0_gram42_run16_eq))

def box17503_0_gram42 : Tree 11 := .close 20 0x976297a192a172a1a251a92121305120321021a9927697a172a1a94121a051a850a8918484a1a081
private theorem box17503_0_gram42_checked : box17503_0_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram40_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram42_run (by decide +kernel)

def box17503_0_gram40 : Tree 11 := .split 7 0xa0414031438184a1a08184318031 1 10 (25564640403812) box17503_0_gram41 box17503_0_gram42
private theorem box17503_0_gram40_checked : box17503_0_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram38_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram40_run box17503_0_gram40_left_eq box17503_0_gram40_right_eq box17503_0_gram41_checked box17503_0_gram42_checked

def box17503_0_gram38 : Tree 11 := .split 0 0x0 1 8 (169508286910362) box17503_0_gram39 box17503_0_gram40
private theorem box17503_0_gram38_checked : box17503_0_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram34_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram38_run box17503_0_gram38_left_eq box17503_0_gram38_right_eq box17503_0_gram39_checked box17503_0_gram40_checked

def box17503_0_gram34 : Tree 11 := .split 1 0x72a1 8 10 (-168634836135958) box17503_0_gram35 box17503_0_gram38
private theorem box17503_0_gram34_checked : box17503_0_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram34_run box17503_0_gram34_left_eq box17503_0_gram34_right_eq box17503_0_gram35_checked box17503_0_gram38_checked

def box17503_0_gram28 : Tree 11 := .split 1 0x8431 1 10 (12558258973617) box17503_0_gram29 box17503_0_gram34
private theorem box17503_0_gram28_checked : box17503_0_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram28_run box17503_0_gram28_left_eq box17503_0_gram28_right_eq box17503_0_gram29_checked box17503_0_gram34_checked

def box17503_0_gram16 : Tree 11 := .split 6 0xa28582a5a28582a5a28584a1 1 8 (144368974824377) box17503_0_gram17 box17503_0_gram28
private theorem box17503_0_gram16_checked : box17503_0_gram16.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram16_run box17503_0_gram16_left_eq box17503_0_gram16_right_eq box17503_0_gram17_checked box17503_0_gram28_checked

private theorem box17503_0_gram43_run : box17503_0_gram15_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram15_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram15_right

private def box17503_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram15_right 0 0 1 8 (144368974824377) false).map Grid.toRows)
private def box17503_0_gram43_left : Option (Grid 11) := box17503_0_gram43_leftRows.map Grid.ofRows
private theorem box17503_0_gram43_left_eq : splitChild? row17503Orientation.signs box17503_0_gram15_right 0 0 1 8 (144368974824377) false = box17503_0_gram43_left := by decide +kernel

private def box17503_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram15_right 0 0 1 8 (144368974824377) true).map Grid.toRows)
private def box17503_0_gram43_right : Option (Grid 11) := box17503_0_gram43_rightRows.map Grid.ofRows
private theorem box17503_0_gram43_right_eq : splitChild? row17503Orientation.signs box17503_0_gram15_right 0 0 1 8 (144368974824377) true = box17503_0_gram43_right := by decide +kernel

private theorem box17503_0_gram44_run : box17503_0_gram43_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram43_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram43_left

private def box17503_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram43_left 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram44_left : Option (Grid 11) := box17503_0_gram44_leftRows.map Grid.ofRows
private theorem box17503_0_gram44_left_eq : splitChild? row17503Orientation.signs box17503_0_gram43_left 0 0 8 10 (-116609310415178) false = box17503_0_gram44_left := by decide +kernel

private def box17503_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram43_left 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram44_right : Option (Grid 11) := box17503_0_gram44_rightRows.map Grid.ofRows
private theorem box17503_0_gram44_right_eq : splitChild? row17503Orientation.signs box17503_0_gram43_left 0 0 8 10 (-116609310415178) true = box17503_0_gram44_right := by decide +kernel

private def box17503_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram44_left.bind (run row17503Orientation.signs 8 0xa21021a7a285a073703282a172a1a3212130321021a8a28582a182a5a285))).map Grid.toRows)
private def box17503_0_gram45_run0 : Option (Grid 11) := box17503_0_gram45_run0Rows.map Grid.ofRows
private theorem box17503_0_gram45_run0_eq : (box17503_0_gram44_left.bind (run row17503Orientation.signs 8 0xa21021a7a285a073703282a172a1a3212130321021a8a28582a182a5a285)) = box17503_0_gram45_run0 := by decide +kernel

private def box17503_0_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram45_run0.bind (run row17503Orientation.signs 7 0xa21021a7a285a073703282a172a1))).map Grid.toRows)
private def box17503_0_gram45_run8 : Option (Grid 11) := box17503_0_gram45_run8Rows.map Grid.ofRows
private theorem box17503_0_gram45_run8_eq : (box17503_0_gram45_run0.bind (run row17503Orientation.signs 7 0xa21021a7a285a073703282a172a1)) = box17503_0_gram45_run8 := by decide +kernel

private theorem box17503_0_gram45_run : box17503_0_gram44_left.bind (run row17503Orientation.signs 15 0xa21021a7a285a073703282a172a1a3212130321021a8a28582a182a5a285) = box17503_0_gram45_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a7a285a073703282a172a1a3212130321021a8a28582a182a5a285 box17503_0_gram45_run0_eq (box17503_0_gram45_run8_eq)

def box17503_0_gram45 : Tree 11 := .close 15 0xa21021a7a285a073703282a172a1a3212130321021a8a28582a182a5a285
private theorem box17503_0_gram45_checked : box17503_0_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram45_run (by decide +kernel)

private def box17503_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram44_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_0_gram46_run0 : Option (Grid 11) := box17503_0_gram46_run0Rows.map Grid.ofRows
private theorem box17503_0_gram46_run0_eq : (box17503_0_gram44_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_0_gram46_run0 := by decide +kernel

private theorem box17503_0_gram46_run : box17503_0_gram44_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_0_gram46_run0 :=
  box17503_0_gram46_run0_eq

def box17503_0_gram46 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_0_gram46_checked : box17503_0_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram46_run (by decide +kernel)

def box17503_0_gram44 : Tree 11 := .split 0 0x0 8 10 (-116609310415178) box17503_0_gram45 box17503_0_gram46
private theorem box17503_0_gram44_checked : box17503_0_gram44.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram43_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram44_run box17503_0_gram44_left_eq box17503_0_gram44_right_eq box17503_0_gram45_checked box17503_0_gram46_checked

private def box17503_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram43_right.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_0_gram47_run0 : Option (Grid 11) := box17503_0_gram47_run0Rows.map Grid.ofRows
private theorem box17503_0_gram47_run0_eq : (box17503_0_gram43_right.bind (run row17503Orientation.signs 1 0x9183)) = box17503_0_gram47_run0 := by decide +kernel

private theorem box17503_0_gram47_run : box17503_0_gram43_right.bind (run row17503Orientation.signs 1 0x9183) = box17503_0_gram47_run0 :=
  box17503_0_gram47_run0_eq

private def box17503_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram47_run0 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram47_left : Option (Grid 11) := box17503_0_gram47_leftRows.map Grid.ofRows
private theorem box17503_0_gram47_left_eq : splitChild? row17503Orientation.signs box17503_0_gram47_run0 0 0 8 10 (-116609310415178) false = box17503_0_gram47_left := by decide +kernel

private def box17503_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram47_run0 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram47_right : Option (Grid 11) := box17503_0_gram47_rightRows.map Grid.ofRows
private theorem box17503_0_gram47_right_eq : splitChild? row17503Orientation.signs box17503_0_gram47_run0 0 0 8 10 (-116609310415178) true = box17503_0_gram47_right := by decide +kernel

private def box17503_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram47_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_0_gram48_run0 : Option (Grid 11) := box17503_0_gram48_run0Rows.map Grid.ofRows
private theorem box17503_0_gram48_run0_eq : (box17503_0_gram47_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_0_gram48_run0 := by decide +kernel

private theorem box17503_0_gram48_run : box17503_0_gram47_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_0_gram48_run0 :=
  box17503_0_gram48_run0_eq

private def box17503_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram48_run0 0 0 1 10 (12558258973617) false).map Grid.toRows)
private def box17503_0_gram48_left : Option (Grid 11) := box17503_0_gram48_leftRows.map Grid.ofRows
private theorem box17503_0_gram48_left_eq : splitChild? row17503Orientation.signs box17503_0_gram48_run0 0 0 1 10 (12558258973617) false = box17503_0_gram48_left := by decide +kernel

private def box17503_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram48_run0 0 0 1 10 (12558258973617) true).map Grid.toRows)
private def box17503_0_gram48_right : Option (Grid 11) := box17503_0_gram48_rightRows.map Grid.ofRows
private theorem box17503_0_gram48_right_eq : splitChild? row17503Orientation.signs box17503_0_gram48_run0 0 0 1 10 (12558258973617) true = box17503_0_gram48_right := by decide +kernel

private def box17503_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram48_left.bind (run row17503Orientation.signs 8 0xa152a27121a05187a285a071827075a8a087708387a187a3a07372a1a381))).map Grid.toRows)
private def box17503_0_gram49_run0 : Option (Grid 11) := box17503_0_gram49_run0Rows.map Grid.ofRows
private theorem box17503_0_gram49_run0_eq : (box17503_0_gram48_left.bind (run row17503Orientation.signs 8 0xa152a27121a05187a285a071827075a8a087708387a187a3a07372a1a381)) = box17503_0_gram49_run0 := by decide +kernel

private def box17503_0_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram49_run0.bind (run row17503Orientation.signs 7 0xa152a27121a05187a285a0718270))).map Grid.toRows)
private def box17503_0_gram49_run8 : Option (Grid 11) := box17503_0_gram49_run8Rows.map Grid.ofRows
private theorem box17503_0_gram49_run8_eq : (box17503_0_gram49_run0.bind (run row17503Orientation.signs 7 0xa152a27121a05187a285a0718270)) = box17503_0_gram49_run8 := by decide +kernel

private theorem box17503_0_gram49_run : box17503_0_gram48_left.bind (run row17503Orientation.signs 15 0xa152a27121a05187a285a071827075a8a087708387a187a3a07372a1a381) = box17503_0_gram49_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa152a27121a05187a285a071827075a8a087708387a187a3a07372a1a381 box17503_0_gram49_run0_eq (box17503_0_gram49_run8_eq)

def box17503_0_gram49 : Tree 11 := .close 15 0xa152a27121a05187a285a071827075a8a087708387a187a3a07372a1a381
private theorem box17503_0_gram49_checked : box17503_0_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram48_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram49_run (by decide +kernel)

private def box17503_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram48_right.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_0_gram50_run0 : Option (Grid 11) := box17503_0_gram50_run0Rows.map Grid.ofRows
private theorem box17503_0_gram50_run0_eq : (box17503_0_gram48_right.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_0_gram50_run0 := by decide +kernel

private theorem box17503_0_gram50_run : box17503_0_gram48_right.bind (run row17503Orientation.signs 1 0x72a1) = box17503_0_gram50_run0 :=
  box17503_0_gram50_run0_eq

private def box17503_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram50_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram50_left : Option (Grid 11) := box17503_0_gram50_leftRows.map Grid.ofRows
private theorem box17503_0_gram50_left_eq : splitChild? row17503Orientation.signs box17503_0_gram50_run0 0 0 1 8 (169508286910362) false = box17503_0_gram50_left := by decide +kernel

private def box17503_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram50_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram50_right : Option (Grid 11) := box17503_0_gram50_rightRows.map Grid.ofRows
private theorem box17503_0_gram50_right_eq : splitChild? row17503Orientation.signs box17503_0_gram50_run0 0 0 1 8 (169508286910362) true = box17503_0_gram50_right := by decide +kernel

private def box17503_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram50_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859781a980827075a8a087708387a1a08187a3a083a3818031))).map Grid.toRows)
private def box17503_0_gram51_run0 : Option (Grid 11) := box17503_0_gram51_run0Rows.map Grid.ofRows
private theorem box17503_0_gram51_run0_eq : (box17503_0_gram50_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859781a980827075a8a087708387a1a08187a3a083a3818031)) = box17503_0_gram51_run0 := by decide +kernel

private def box17503_0_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram51_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859781a980827075a8))).map Grid.toRows)
private def box17503_0_gram51_run8 : Option (Grid 11) := box17503_0_gram51_run8Rows.map Grid.ofRows
private theorem box17503_0_gram51_run8_eq : (box17503_0_gram51_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859781a980827075a8)) = box17503_0_gram51_run8 := by decide +kernel

private def box17503_0_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram51_run8.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_0_gram51_run16 : Option (Grid 11) := box17503_0_gram51_run16Rows.map Grid.ofRows
private theorem box17503_0_gram51_run16_eq : (box17503_0_gram51_run8.bind (run row17503Orientation.signs 1 0xa210)) = box17503_0_gram51_run16 := by decide +kernel

private theorem box17503_0_gram51_run : box17503_0_gram50_left.bind (run row17503Orientation.signs 17 0xa21021a99276a28572859781a980827075a8a087708387a1a08187a3a083a3818031) = box17503_0_gram51_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a28572859781a980827075a8a087708387a1a08187a3a083a3818031 box17503_0_gram51_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a28572859781a980827075a8 box17503_0_gram51_run8_eq (box17503_0_gram51_run16_eq))

def box17503_0_gram51 : Tree 11 := .close 17 0xa21021a99276a28572859781a980827075a8a087708387a1a08187a3a083a3818031
private theorem box17503_0_gram51_checked : box17503_0_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram50_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram51_run (by decide +kernel)

private def box17503_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram50_right.bind (run row17503Orientation.signs 8 0x50a8a07370a1a07370a1a07370a170a8a04190414031438151a887a384a1a381a08184318031))).map Grid.toRows)
private def box17503_0_gram52_run0 : Option (Grid 11) := box17503_0_gram52_run0Rows.map Grid.ofRows
private theorem box17503_0_gram52_run0_eq : (box17503_0_gram50_right.bind (run row17503Orientation.signs 8 0x50a8a07370a1a07370a1a07370a170a8a04190414031438151a887a384a1a381a08184318031)) = box17503_0_gram52_run0 := by decide +kernel

private def box17503_0_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram52_run0.bind (run row17503Orientation.signs 8 0x50a8a07370a1a07370a1a07370a170a8a04190414031))).map Grid.toRows)
private def box17503_0_gram52_run8 : Option (Grid 11) := box17503_0_gram52_run8Rows.map Grid.ofRows
private theorem box17503_0_gram52_run8_eq : (box17503_0_gram52_run0.bind (run row17503Orientation.signs 8 0x50a8a07370a1a07370a1a07370a170a8a04190414031)) = box17503_0_gram52_run8 := by decide +kernel

private def box17503_0_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram52_run8.bind (run row17503Orientation.signs 3 0x50a8a07370a1))).map Grid.toRows)
private def box17503_0_gram52_run16 : Option (Grid 11) := box17503_0_gram52_run16Rows.map Grid.ofRows
private theorem box17503_0_gram52_run16_eq : (box17503_0_gram52_run8.bind (run row17503Orientation.signs 3 0x50a8a07370a1)) = box17503_0_gram52_run16 := by decide +kernel

private theorem box17503_0_gram52_run : box17503_0_gram50_right.bind (run row17503Orientation.signs 19 0x50a8a07370a1a07370a1a07370a170a8a04190414031438151a887a384a1a381a08184318031) = box17503_0_gram52_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x50a8a07370a1a07370a1a07370a170a8a04190414031438151a887a384a1a381a08184318031 box17503_0_gram52_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x50a8a07370a1a07370a1a07370a170a8a04190414031 box17503_0_gram52_run8_eq (box17503_0_gram52_run16_eq))

private def box17503_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram52_run16 0 0 1 10 (25564640403812) false).map Grid.toRows)
private def box17503_0_gram52_left : Option (Grid 11) := box17503_0_gram52_leftRows.map Grid.ofRows
private theorem box17503_0_gram52_left_eq : splitChild? row17503Orientation.signs box17503_0_gram52_run16 0 0 1 10 (25564640403812) false = box17503_0_gram52_left := by decide +kernel

private def box17503_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram52_run16 0 0 1 10 (25564640403812) true).map Grid.toRows)
private def box17503_0_gram52_right : Option (Grid 11) := box17503_0_gram52_rightRows.map Grid.ofRows
private theorem box17503_0_gram52_right_eq : splitChild? row17503Orientation.signs box17503_0_gram52_run16 0 0 1 10 (25564640403812) true = box17503_0_gram52_right := by decide +kernel

private def box17503_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram52_left.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951875087927675a172a19781a251a9805187a087918487a175a184a1a0415120))).map Grid.toRows)
private def box17503_0_gram53_run0 : Option (Grid 11) := box17503_0_gram53_run0Rows.map Grid.ofRows
private theorem box17503_0_gram53_run0_eq : (box17503_0_gram52_left.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951875087927675a172a19781a251a9805187a087918487a175a184a1a0415120)) = box17503_0_gram53_run0 := by decide +kernel

private def box17503_0_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram53_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951875087927675a172a19781a251a980))).map Grid.toRows)
private def box17503_0_gram53_run8 : Option (Grid 11) := box17503_0_gram53_run8Rows.map Grid.ofRows
private theorem box17503_0_gram53_run8_eq : (box17503_0_gram53_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a951875087927675a172a19781a251a980)) = box17503_0_gram53_run8 := by decide +kernel

private def box17503_0_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram53_run8.bind (run row17503Orientation.signs 5 0x8051502121a0512021a9))).map Grid.toRows)
private def box17503_0_gram53_run16 : Option (Grid 11) := box17503_0_gram53_run16Rows.map Grid.ofRows
private theorem box17503_0_gram53_run16_eq : (box17503_0_gram53_run8.bind (run row17503Orientation.signs 5 0x8051502121a0512021a9)) = box17503_0_gram53_run16 := by decide +kernel

private theorem box17503_0_gram53_run : box17503_0_gram52_left.bind (run row17503Orientation.signs 21 0x8051502121a0512021a951875087927675a172a19781a251a9805187a087918487a175a184a1a0415120) = box17503_0_gram53_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8051502121a0512021a951875087927675a172a19781a251a9805187a087918487a175a184a1a0415120 box17503_0_gram53_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8051502121a0512021a951875087927675a172a19781a251a980 box17503_0_gram53_run8_eq (box17503_0_gram53_run16_eq))

def box17503_0_gram53 : Tree 11 := .close 21 0x8051502121a0512021a951875087927675a172a19781a251a9805187a087918487a175a184a1a0415120
private theorem box17503_0_gram53_checked : box17503_0_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram52_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram53_run (by decide +kernel)

private def box17503_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram52_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a951875087927697a4a974a07375a174a172a197817481a25151a851879184708387a175a184a15120))).map Grid.toRows)
private def box17503_0_gram54_run0 : Option (Grid 11) := box17503_0_gram54_run0Rows.map Grid.ofRows
private theorem box17503_0_gram54_run0_eq : (box17503_0_gram52_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a951875087927697a4a974a07375a174a172a197817481a25151a851879184708387a175a184a15120)) = box17503_0_gram54_run0 := by decide +kernel

private def box17503_0_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram54_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a951875087927697a4a974a07375a174a172a197817481a251))).map Grid.toRows)
private def box17503_0_gram54_run8 : Option (Grid 11) := box17503_0_gram54_run8Rows.map Grid.ofRows
private theorem box17503_0_gram54_run8_eq : (box17503_0_gram54_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a951875087927697a4a974a07375a174a172a197817481a251)) = box17503_0_gram54_run8 := by decide +kernel

private def box17503_0_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram54_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a951875087927697a4))).map Grid.toRows)
private def box17503_0_gram54_run16 : Option (Grid 11) := box17503_0_gram54_run16Rows.map Grid.ofRows
private theorem box17503_0_gram54_run16_eq : (box17503_0_gram54_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a951875087927697a4)) = box17503_0_gram54_run16 := by decide +kernel

private def box17503_0_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram54_run16.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251))).map Grid.toRows)
private def box17503_0_gram54_run24 : Option (Grid 11) := box17503_0_gram54_run24Rows.map Grid.ofRows
private theorem box17503_0_gram54_run24_eq : (box17503_0_gram54_run16.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251)) = box17503_0_gram54_run24 := by decide +kernel

private theorem box17503_0_gram54_run : box17503_0_gram52_right.bind (run row17503Orientation.signs 29 0x976297a192a172a1a251a92121a0512021a951875087927697a4a974a07375a174a172a197817481a25151a851879184708387a175a184a15120) = box17503_0_gram54_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x976297a192a172a1a251a92121a0512021a951875087927697a4a974a07375a174a172a197817481a25151a851879184708387a175a184a15120 box17503_0_gram54_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x976297a192a172a1a251a92121a0512021a951875087927697a4a974a07375a174a172a197817481a251 box17503_0_gram54_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a172a1a251a92121a0512021a951875087927697a4 box17503_0_gram54_run16_eq (box17503_0_gram54_run24_eq)))

def box17503_0_gram54 : Tree 11 := .close 29 0x976297a192a172a1a251a92121a0512021a951875087927697a4a974a07375a174a172a197817481a25151a851879184708387a175a184a15120
private theorem box17503_0_gram54_checked : box17503_0_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram52_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram54_run (by decide +kernel)

def box17503_0_gram52 : Tree 11 := .split 19 0x50a8a07370a1a07370a1a07370a170a8a04190414031438151a887a384a1a381a08184318031 1 10 (25564640403812) box17503_0_gram53 box17503_0_gram54
private theorem box17503_0_gram52_checked : box17503_0_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram50_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram52_run box17503_0_gram52_left_eq box17503_0_gram52_right_eq box17503_0_gram53_checked box17503_0_gram54_checked

def box17503_0_gram50 : Tree 11 := .split 1 0x72a1 1 8 (169508286910362) box17503_0_gram51 box17503_0_gram52
private theorem box17503_0_gram50_checked : box17503_0_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram48_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram50_run box17503_0_gram50_left_eq box17503_0_gram50_right_eq box17503_0_gram51_checked box17503_0_gram52_checked

def box17503_0_gram48 : Tree 11 := .split 1 0xa285 1 10 (12558258973617) box17503_0_gram49 box17503_0_gram50
private theorem box17503_0_gram48_checked : box17503_0_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram47_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram48_run box17503_0_gram48_left_eq box17503_0_gram48_right_eq box17503_0_gram49_checked box17503_0_gram50_checked

private def box17503_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram47_right.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_0_gram55_run0 : Option (Grid 11) := box17503_0_gram55_run0Rows.map Grid.ofRows
private theorem box17503_0_gram55_run0_eq : (box17503_0_gram47_right.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_0_gram55_run0 := by decide +kernel

private theorem box17503_0_gram55_run : box17503_0_gram47_right.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_0_gram55_run0 :=
  box17503_0_gram55_run0_eq

private def box17503_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram55_run0 0 0 1 10 (12558258973617) false).map Grid.toRows)
private def box17503_0_gram55_left : Option (Grid 11) := box17503_0_gram55_leftRows.map Grid.ofRows
private theorem box17503_0_gram55_left_eq : splitChild? row17503Orientation.signs box17503_0_gram55_run0 0 0 1 10 (12558258973617) false = box17503_0_gram55_left := by decide +kernel

private def box17503_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram55_run0 0 0 1 10 (12558258973617) true).map Grid.toRows)
private def box17503_0_gram55_right : Option (Grid 11) := box17503_0_gram55_rightRows.map Grid.ofRows
private theorem box17503_0_gram55_right_eq : splitChild? row17503Orientation.signs box17503_0_gram55_run0 0 0 1 10 (12558258973617) true = box17503_0_gram55_right := by decide +kernel

private def box17503_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram55_left.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a2857285a98487a175a184a182a197817081a871a25187318431803171a851a881a787a3a381))).map Grid.toRows)
private def box17503_0_gram56_run0 : Option (Grid 11) := box17503_0_gram56_run0Rows.map Grid.ofRows
private theorem box17503_0_gram56_run0_eq : (box17503_0_gram55_left.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a2857285a98487a175a184a182a197817081a871a25187318431803171a851a881a787a3a381)) = box17503_0_gram56_run0 := by decide +kernel

private def box17503_0_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram56_run0.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a2857285a98487a175a184a182a197817081a871a251))).map Grid.toRows)
private def box17503_0_gram56_run8 : Option (Grid 11) := box17503_0_gram56_run8Rows.map Grid.ofRows
private theorem box17503_0_gram56_run8_eq : (box17503_0_gram56_run0.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a2857285a98487a175a184a182a197817081a871a251)) = box17503_0_gram56_run8 := by decide +kernel

private def box17503_0_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram56_run8.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a2857285a984))).map Grid.toRows)
private def box17503_0_gram56_run16 : Option (Grid 11) := box17503_0_gram56_run16Rows.map Grid.ofRows
private theorem box17503_0_gram56_run16_eq : (box17503_0_gram56_run8.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a2857285a984)) = box17503_0_gram56_run16 := by decide +kernel

private theorem box17503_0_gram56_run : box17503_0_gram55_left.bind (run row17503Orientation.signs 24 0xa21021a9a187a0879276a2857285a98487a175a184a182a197817081a871a25187318431803171a851a881a787a3a381) = box17503_0_gram56_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa21021a9a187a0879276a2857285a98487a175a184a182a197817081a871a25187318431803171a851a881a787a3a381 box17503_0_gram56_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a9a187a0879276a2857285a98487a175a184a182a197817081a871a251 box17503_0_gram56_run8_eq (box17503_0_gram56_run16_eq))

def box17503_0_gram56 : Tree 11 := .close 24 0xa21021a9a187a0879276a2857285a98487a175a184a182a197817081a871a25187318431803171a851a881a787a3a381
private theorem box17503_0_gram56_checked : box17503_0_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram55_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram56_run (by decide +kernel)

private def box17503_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram55_right.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a75187a087508791837083a07387a175a151a881a787a35183a3819041403153a881a787a3a3814381843181a787a3a381))).map Grid.toRows)
private def box17503_0_gram57_run0 : Option (Grid 11) := box17503_0_gram57_run0Rows.map Grid.ofRows
private theorem box17503_0_gram57_run0_eq : (box17503_0_gram55_right.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a75187a087508791837083a07387a175a151a881a787a35183a3819041403153a881a787a3a3814381843181a787a3a381)) = box17503_0_gram57_run0 := by decide +kernel

private def box17503_0_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram57_run0.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a75187a087508791837083a07387a175a151a881a787a35183a3819041403153a8))).map Grid.toRows)
private def box17503_0_gram57_run8 : Option (Grid 11) := box17503_0_gram57_run8Rows.map Grid.ofRows
private theorem box17503_0_gram57_run8_eq : (box17503_0_gram57_run0.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a75187a087508791837083a07387a175a151a881a787a35183a3819041403153a8)) = box17503_0_gram57_run8 := by decide +kernel

private def box17503_0_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram57_run8.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a75187a087508791837083a07387a175a1))).map Grid.toRows)
private def box17503_0_gram57_run16 : Option (Grid 11) := box17503_0_gram57_run16Rows.map Grid.ofRows
private theorem box17503_0_gram57_run16_eq : (box17503_0_gram57_run8.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a75187a087508791837083a07387a175a1)) = box17503_0_gram57_run16 := by decide +kernel

private def box17503_0_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram57_run16.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a7))).map Grid.toRows)
private def box17503_0_gram57_run24 : Option (Grid 11) := box17503_0_gram57_run24Rows.map Grid.ofRows
private theorem box17503_0_gram57_run24_eq : (box17503_0_gram57_run16.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a7)) = box17503_0_gram57_run24 := by decide +kernel

private def box17503_0_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram57_run24.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a271a2514251a92121a0a980518742969276))).map Grid.toRows)
private def box17503_0_gram57_run32 : Option (Grid 11) := box17503_0_gram57_run32Rows.map Grid.ofRows
private theorem box17503_0_gram57_run32_eq : (box17503_0_gram57_run24.bind (run row17503Orientation.signs 8 0x94a2a94292a142a1a271a2514251a92121a0a980518742969276)) = box17503_0_gram57_run32 := by decide +kernel

private def box17503_0_gram57_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram57_run32.bind (run row17503Orientation.signs 5 0x94a2a94292a142a1a271))).map Grid.toRows)
private def box17503_0_gram57_run40 : Option (Grid 11) := box17503_0_gram57_run40Rows.map Grid.ofRows
private theorem box17503_0_gram57_run40_eq : (box17503_0_gram57_run32.bind (run row17503Orientation.signs 5 0x94a2a94292a142a1a271)) = box17503_0_gram57_run40 := by decide +kernel

private theorem box17503_0_gram57_run : box17503_0_gram55_right.bind (run row17503Orientation.signs 45 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a75187a087508791837083a07387a175a151a881a787a35183a3819041403153a881a787a3a3814381843181a787a3a381) = box17503_0_gram57_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a75187a087508791837083a07387a175a151a881a787a35183a3819041403153a881a787a3a3814381843181a787a3a381 box17503_0_gram57_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a75187a087508791837083a07387a175a151a881a787a35183a3819041403153a8 box17503_0_gram57_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a75187a087508791837083a07387a175a1 box17503_0_gram57_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a7 box17503_0_gram57_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x94a2a94292a142a1a271a2514251a92121a0a980518742969276 box17503_0_gram57_run32_eq (box17503_0_gram57_run40_eq)))))

def box17503_0_gram57 : Tree 11 := .close 45 0x94a2a94292a142a1a271a2514251a92121a0a98051874296927654a172a19781a071a251215071a881a75187a087508791837083a07387a175a151a881a787a35183a3819041403153a881a787a3a3814381843181a787a3a381
private theorem box17503_0_gram57_checked : box17503_0_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram55_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram57_run (by decide +kernel)

def box17503_0_gram55 : Tree 11 := .split 3 0x518353a8a381 1 10 (12558258973617) box17503_0_gram56 box17503_0_gram57
private theorem box17503_0_gram55_checked : box17503_0_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram47_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram55_run box17503_0_gram55_left_eq box17503_0_gram55_right_eq box17503_0_gram56_checked box17503_0_gram57_checked

def box17503_0_gram47 : Tree 11 := .split 1 0x9183 8 10 (-116609310415178) box17503_0_gram48 box17503_0_gram55
private theorem box17503_0_gram47_checked : box17503_0_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram43_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram47_run box17503_0_gram47_left_eq box17503_0_gram47_right_eq box17503_0_gram48_checked box17503_0_gram55_checked

def box17503_0_gram43 : Tree 11 := .split 0 0x0 1 8 (144368974824377) box17503_0_gram44 box17503_0_gram47
private theorem box17503_0_gram43_checked : box17503_0_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram43_run box17503_0_gram43_left_eq box17503_0_gram43_right_eq box17503_0_gram44_checked box17503_0_gram47_checked

def box17503_0_gram15 : Tree 11 := .split 1 0xa371 8 10 (-142622073275568) box17503_0_gram16 box17503_0_gram43
theorem box17503_0_gram15_checked : box17503_0_gram15.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram15_run box17503_0_gram15_left_eq box17503_0_gram15_right_eq box17503_0_gram16_checked box17503_0_gram43_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
