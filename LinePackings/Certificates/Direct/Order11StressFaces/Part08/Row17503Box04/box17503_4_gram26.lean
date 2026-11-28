module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram25_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a28584a1))).map Grid.toRows)
private def box17503_4_gram26_run0 : Option (Grid 11) := box17503_4_gram26_run0Rows.map Grid.ofRows
private theorem box17503_4_gram26_run0_eq : (box17503_4_gram25_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a28584a1)) = box17503_4_gram26_run0 := by decide +kernel

private def box17503_4_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram26_run0.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_4_gram26_run8 : Option (Grid 11) := box17503_4_gram26_run8Rows.map Grid.ofRows
private theorem box17503_4_gram26_run8_eq : (box17503_4_gram26_run0.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5)) = box17503_4_gram26_run8 := by decide +kernel

private theorem box17503_4_gram26_run : box17503_4_gram25_left.bind (run row17503Orientation.signs 16 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a28584a1) = box17503_4_gram26_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a28584a1 box17503_4_gram26_run0_eq (box17503_4_gram26_run8_eq)

private def box17503_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram26_run8 0 0 1 8 (146745554032128) false).map Grid.toRows)
private def box17503_4_gram26_left : Option (Grid 11) := box17503_4_gram26_leftRows.map Grid.ofRows
private theorem box17503_4_gram26_left_eq : splitChild? row17503Orientation.signs box17503_4_gram26_run8 0 0 1 8 (146745554032128) false = box17503_4_gram26_left := by decide +kernel

private def box17503_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram26_run8 0 0 1 8 (146745554032128) true).map Grid.toRows)
private def box17503_4_gram26_right : Option (Grid 11) := box17503_4_gram26_rightRows.map Grid.ofRows
private theorem box17503_4_gram26_right_eq : splitChild? row17503Orientation.signs box17503_4_gram26_run8 0 0 1 8 (146745554032128) true = box17503_4_gram26_right := by decide +kernel

private def box17503_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram26_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_4_gram27_run0 : Option (Grid 11) := box17503_4_gram27_run0Rows.map Grid.ofRows
private theorem box17503_4_gram27_run0_eq : (box17503_4_gram26_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_4_gram27_run0 := by decide +kernel

private theorem box17503_4_gram27_run : box17503_4_gram26_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_4_gram27_run0 :=
  box17503_4_gram27_run0_eq

private def box17503_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram27_run0 0 0 1 10 (16944069611682) false).map Grid.toRows)
private def box17503_4_gram27_left : Option (Grid 11) := box17503_4_gram27_leftRows.map Grid.ofRows
private theorem box17503_4_gram27_left_eq : splitChild? row17503Orientation.signs box17503_4_gram27_run0 0 0 1 10 (16944069611682) false = box17503_4_gram27_left := by decide +kernel

private def box17503_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram27_run0 0 0 1 10 (16944069611682) true).map Grid.toRows)
private def box17503_4_gram27_right : Option (Grid 11) := box17503_4_gram27_rightRows.map Grid.ofRows
private theorem box17503_4_gram27_right_eq : splitChild? row17503Orientation.signs box17503_4_gram27_run0 0 0 1 10 (16944069611682) true = box17503_4_gram27_right := by decide +kernel

private def box17503_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram27_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_4_gram28_run0 : Option (Grid 11) := box17503_4_gram28_run0Rows.map Grid.ofRows
private theorem box17503_4_gram28_run0_eq : (box17503_4_gram27_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_4_gram28_run0 := by decide +kernel

private theorem box17503_4_gram28_run : box17503_4_gram27_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_4_gram28_run0 :=
  box17503_4_gram28_run0_eq

private def box17503_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram28_run0 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram28_left : Option (Grid 11) := box17503_4_gram28_leftRows.map Grid.ofRows
private theorem box17503_4_gram28_left_eq : splitChild? row17503Orientation.signs box17503_4_gram28_run0 0 0 8 10 (-170735203596236) false = box17503_4_gram28_left := by decide +kernel

private def box17503_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram28_run0 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram28_right : Option (Grid 11) := box17503_4_gram28_rightRows.map Grid.ofRows
private theorem box17503_4_gram28_right_eq : splitChild? row17503Orientation.signs box17503_4_gram28_run0 0 0 8 10 (-170735203596236) true = box17503_4_gram28_right := by decide +kernel

private def box17503_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram28_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a3818231a3212130321021a9927697a1a98484a1))).map Grid.toRows)
private def box17503_4_gram29_run0 : Option (Grid 11) := box17503_4_gram29_run0Rows.map Grid.ofRows
private theorem box17503_4_gram29_run0_eq : (box17503_4_gram28_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a3818231a3212130321021a9927697a1a98484a1)) = box17503_4_gram29_run0 := by decide +kernel

private def box17503_4_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram29_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a3818231))).map Grid.toRows)
private def box17503_4_gram29_run8 : Option (Grid 11) := box17503_4_gram29_run8Rows.map Grid.ofRows
private theorem box17503_4_gram29_run8_eq : (box17503_4_gram29_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a3818231)) = box17503_4_gram29_run8 := by decide +kernel

private def box17503_4_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram29_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_4_gram29_run16 : Option (Grid 11) := box17503_4_gram29_run16Rows.map Grid.ofRows
private theorem box17503_4_gram29_run16_eq : (box17503_4_gram29_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_4_gram29_run16 := by decide +kernel

private theorem box17503_4_gram29_run : box17503_4_gram28_left.bind (run row17503Orientation.signs 17 0x321021a932a8927682a5a28572a1a3818231a3212130321021a9927697a1a98484a1) = box17503_4_gram29_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321021a932a8927682a5a28572a1a3818231a3212130321021a9927697a1a98484a1 box17503_4_gram29_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a932a8927682a5a28572a1a3818231 box17503_4_gram29_run8_eq (box17503_4_gram29_run16_eq))

def box17503_4_gram29 : Tree 11 := .close 17 0x321021a932a8927682a5a28572a1a3818231a3212130321021a9927697a1a98484a1
private theorem box17503_4_gram29_checked : box17503_4_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram29_run (by decide +kernel)

private def box17503_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram28_right.bind (run row17503Orientation.signs 8 0x81322130321032a821a8a38782a5a28587a182a1))).map Grid.toRows)
private def box17503_4_gram30_run0 : Option (Grid 11) := box17503_4_gram30_run0Rows.map Grid.ofRows
private theorem box17503_4_gram30_run0_eq : (box17503_4_gram28_right.bind (run row17503Orientation.signs 8 0x81322130321032a821a8a38782a5a28587a182a1)) = box17503_4_gram30_run0 := by decide +kernel

private def box17503_4_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram30_run0.bind (run row17503Orientation.signs 2 0x81322130))).map Grid.toRows)
private def box17503_4_gram30_run8 : Option (Grid 11) := box17503_4_gram30_run8Rows.map Grid.ofRows
private theorem box17503_4_gram30_run8_eq : (box17503_4_gram30_run0.bind (run row17503Orientation.signs 2 0x81322130)) = box17503_4_gram30_run8 := by decide +kernel

private theorem box17503_4_gram30_run : box17503_4_gram28_right.bind (run row17503Orientation.signs 10 0x81322130321032a821a8a38782a5a28587a182a1) = box17503_4_gram30_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x81322130321032a821a8a38782a5a28587a182a1 box17503_4_gram30_run0_eq (box17503_4_gram30_run8_eq)

def box17503_4_gram30 : Tree 11 := .close 10 0x81322130321032a821a8a38782a5a28587a182a1
private theorem box17503_4_gram30_checked : box17503_4_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram30_run (by decide +kernel)

def box17503_4_gram28 : Tree 11 := .split 1 0x72a1 8 10 (-170735203596236) box17503_4_gram29 box17503_4_gram30
private theorem box17503_4_gram28_checked : box17503_4_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram28_run box17503_4_gram28_left_eq box17503_4_gram28_right_eq box17503_4_gram29_checked box17503_4_gram30_checked

private def box17503_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram27_right.bind (run row17503Orientation.signs 5 0xa341438184a172a1a041))).map Grid.toRows)
private def box17503_4_gram31_run0 : Option (Grid 11) := box17503_4_gram31_run0Rows.map Grid.ofRows
private theorem box17503_4_gram31_run0_eq : (box17503_4_gram27_right.bind (run row17503Orientation.signs 5 0xa341438184a172a1a041)) = box17503_4_gram31_run0 := by decide +kernel

private theorem box17503_4_gram31_run : box17503_4_gram27_right.bind (run row17503Orientation.signs 5 0xa341438184a172a1a041) = box17503_4_gram31_run0 :=
  box17503_4_gram31_run0_eq

private def box17503_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram31_run0 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram31_left : Option (Grid 11) := box17503_4_gram31_leftRows.map Grid.ofRows
private theorem box17503_4_gram31_left_eq : splitChild? row17503Orientation.signs box17503_4_gram31_run0 0 0 8 10 (-170735203596236) false = box17503_4_gram31_left := by decide +kernel

private def box17503_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram31_run0 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram31_right : Option (Grid 11) := box17503_4_gram31_rightRows.map Grid.ofRows
private theorem box17503_4_gram31_right_eq : splitChild? row17503Orientation.signs box17503_4_gram31_run0 0 0 8 10 (-170735203596236) true = box17503_4_gram31_right := by decide +kernel

private def box17503_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram31_left.bind (run row17503Orientation.signs 8 0x9052a0414031927697a1438150a8a984918484a1a081))).map Grid.toRows)
private def box17503_4_gram32_run0 : Option (Grid 11) := box17503_4_gram32_run0Rows.map Grid.ofRows
private theorem box17503_4_gram32_run0_eq : (box17503_4_gram31_left.bind (run row17503Orientation.signs 8 0x9052a0414031927697a1438150a8a984918484a1a081)) = box17503_4_gram32_run0 := by decide +kernel

private def box17503_4_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram32_run0.bind (run row17503Orientation.signs 3 0x9052a0414031))).map Grid.toRows)
private def box17503_4_gram32_run8 : Option (Grid 11) := box17503_4_gram32_run8Rows.map Grid.ofRows
private theorem box17503_4_gram32_run8_eq : (box17503_4_gram32_run0.bind (run row17503Orientation.signs 3 0x9052a0414031)) = box17503_4_gram32_run8 := by decide +kernel

private theorem box17503_4_gram32_run : box17503_4_gram31_left.bind (run row17503Orientation.signs 11 0x9052a0414031927697a1438150a8a984918484a1a081) = box17503_4_gram32_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9052a0414031927697a1438150a8a984918484a1a081 box17503_4_gram32_run0_eq (box17503_4_gram32_run8_eq)

private def box17503_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram32_run8 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram32_left : Option (Grid 11) := box17503_4_gram32_leftRows.map Grid.ofRows
private theorem box17503_4_gram32_left_eq : splitChild? row17503Orientation.signs box17503_4_gram32_run8 0 0 1 8 (121934801418028) false = box17503_4_gram32_left := by decide +kernel

private def box17503_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram32_run8 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram32_right : Option (Grid 11) := box17503_4_gram32_rightRows.map Grid.ofRows
private theorem box17503_4_gram32_right_eq : splitChild? row17503Orientation.signs box17503_4_gram32_run8 0 0 1 8 (121934801418028) true = box17503_4_gram32_right := by decide +kernel

private def box17503_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram32_left.bind (run row17503Orientation.signs 8 0xa85282a1a291a28182712180a984718387a184a18031))).map Grid.toRows)
private def box17503_4_gram33_run0 : Option (Grid 11) := box17503_4_gram33_run0Rows.map Grid.ofRows
private theorem box17503_4_gram33_run0_eq : (box17503_4_gram32_left.bind (run row17503Orientation.signs 8 0xa85282a1a291a28182712180a984718387a184a18031)) = box17503_4_gram33_run0 := by decide +kernel

private def box17503_4_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram33_run0.bind (run row17503Orientation.signs 3 0xa85282a1a291))).map Grid.toRows)
private def box17503_4_gram33_run8 : Option (Grid 11) := box17503_4_gram33_run8Rows.map Grid.ofRows
private theorem box17503_4_gram33_run8_eq : (box17503_4_gram33_run0.bind (run row17503Orientation.signs 3 0xa85282a1a291)) = box17503_4_gram33_run8 := by decide +kernel

private theorem box17503_4_gram33_run : box17503_4_gram32_left.bind (run row17503Orientation.signs 11 0xa85282a1a291a28182712180a984718387a184a18031) = box17503_4_gram33_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa85282a1a291a28182712180a984718387a184a18031 box17503_4_gram33_run0_eq (box17503_4_gram33_run8_eq)

def box17503_4_gram33 : Tree 11 := .close 11 0xa85282a1a291a28182712180a984718387a184a18031
private theorem box17503_4_gram33_checked : box17503_4_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram33_run (by decide +kernel)

private def box17503_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram32_right.bind (run row17503Orientation.signs 8 0xa285a852a2918231a921a98021802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a98050a892769184908397a184a1a9819381a0818031))).map Grid.toRows)
private def box17503_4_gram34_run0 : Option (Grid 11) := box17503_4_gram34_run0Rows.map Grid.ofRows
private theorem box17503_4_gram34_run0_eq : (box17503_4_gram32_right.bind (run row17503Orientation.signs 8 0xa285a852a2918231a921a98021802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a98050a892769184908397a184a1a9819381a0818031)) = box17503_4_gram34_run0 := by decide +kernel

private def box17503_4_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram34_run0.bind (run row17503Orientation.signs 8 0xa285a852a2918231a921a98021802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a98050a89276))).map Grid.toRows)
private def box17503_4_gram34_run8 : Option (Grid 11) := box17503_4_gram34_run8Rows.map Grid.ofRows
private theorem box17503_4_gram34_run8_eq : (box17503_4_gram34_run0.bind (run row17503Orientation.signs 8 0xa285a852a2918231a921a98021802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a98050a89276)) = box17503_4_gram34_run8 := by decide +kernel

private def box17503_4_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram34_run8.bind (run row17503Orientation.signs 8 0xa285a852a2918231a921a98021802130321021a99276905297a192a172a1a98021303210))).map Grid.toRows)
private def box17503_4_gram34_run16 : Option (Grid 11) := box17503_4_gram34_run16Rows.map Grid.ofRows
private theorem box17503_4_gram34_run16_eq : (box17503_4_gram34_run8.bind (run row17503Orientation.signs 8 0xa285a852a2918231a921a98021802130321021a99276905297a192a172a1a98021303210)) = box17503_4_gram34_run16 := by decide +kernel

private def box17503_4_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram34_run16.bind (run row17503Orientation.signs 8 0xa285a852a2918231a921a98021802130321021a9))).map Grid.toRows)
private def box17503_4_gram34_run24 : Option (Grid 11) := box17503_4_gram34_run24Rows.map Grid.ofRows
private theorem box17503_4_gram34_run24_eq : (box17503_4_gram34_run16.bind (run row17503Orientation.signs 8 0xa285a852a2918231a921a98021802130321021a9)) = box17503_4_gram34_run24 := by decide +kernel

private def box17503_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram34_run24.bind (run row17503Orientation.signs 2 0xa285a852))).map Grid.toRows)
private def box17503_4_gram34_run32 : Option (Grid 11) := box17503_4_gram34_run32Rows.map Grid.ofRows
private theorem box17503_4_gram34_run32_eq : (box17503_4_gram34_run24.bind (run row17503Orientation.signs 2 0xa285a852)) = box17503_4_gram34_run32 := by decide +kernel

private theorem box17503_4_gram34_run : box17503_4_gram32_right.bind (run row17503Orientation.signs 34 0xa285a852a2918231a921a98021802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a98050a892769184908397a184a1a9819381a0818031) = box17503_4_gram34_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa285a852a2918231a921a98021802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a98050a892769184908397a184a1a9819381a0818031 box17503_4_gram34_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa285a852a2918231a921a98021802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a98050a89276 box17503_4_gram34_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa285a852a2918231a921a98021802130321021a99276905297a192a172a1a98021303210 box17503_4_gram34_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa285a852a2918231a921a98021802130321021a9 box17503_4_gram34_run24_eq (box17503_4_gram34_run32_eq))))

def box17503_4_gram34 : Tree 11 := .close 34 0xa285a852a2918231a921a98021802130321021a99276905297a192a172a1a9802130321021a99276905297a190a1a98050a892769184908397a184a1a9819381a0818031
private theorem box17503_4_gram34_checked : box17503_4_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram34_run (by decide +kernel)

def box17503_4_gram32 : Tree 11 := .split 11 0x9052a0414031927697a1438150a8a984918484a1a081 1 8 (121934801418028) box17503_4_gram33 box17503_4_gram34
private theorem box17503_4_gram32_checked : box17503_4_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram32_run box17503_4_gram32_left_eq box17503_4_gram32_right_eq box17503_4_gram33_checked box17503_4_gram34_checked

private def box17503_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram31_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_4_gram35_run0 : Option (Grid 11) := box17503_4_gram35_run0Rows.map Grid.ofRows
private theorem box17503_4_gram35_run0_eq : (box17503_4_gram31_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_4_gram35_run0 := by decide +kernel

private theorem box17503_4_gram35_run : box17503_4_gram31_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_4_gram35_run0 :=
  box17503_4_gram35_run0_eq

private def box17503_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram35_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram35_left : Option (Grid 11) := box17503_4_gram35_leftRows.map Grid.ofRows
private theorem box17503_4_gram35_left_eq : splitChild? row17503Orientation.signs box17503_4_gram35_run0 0 0 1 8 (121934801418028) false = box17503_4_gram35_left := by decide +kernel

private def box17503_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram35_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram35_right : Option (Grid 11) := box17503_4_gram35_rightRows.map Grid.ofRows
private theorem box17503_4_gram35_right_eq : splitChild? row17503Orientation.signs box17503_4_gram35_run0 0 0 1 8 (121934801418028) true = box17503_4_gram35_right := by decide +kernel

private def box17503_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram35_left.bind (run row17503Orientation.signs 7 0x312032a821a882a5a28582a1a381))).map Grid.toRows)
private def box17503_4_gram36_run0 : Option (Grid 11) := box17503_4_gram36_run0Rows.map Grid.ofRows
private theorem box17503_4_gram36_run0_eq : (box17503_4_gram35_left.bind (run row17503Orientation.signs 7 0x312032a821a882a5a28582a1a381)) = box17503_4_gram36_run0 := by decide +kernel

private theorem box17503_4_gram36_run : box17503_4_gram35_left.bind (run row17503Orientation.signs 7 0x312032a821a882a5a28582a1a381) = box17503_4_gram36_run0 :=
  box17503_4_gram36_run0_eq

def box17503_4_gram36 : Tree 11 := .close 7 0x312032a821a882a5a28582a1a381
private theorem box17503_4_gram36_checked : box17503_4_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram36_run (by decide +kernel)

private def box17503_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram35_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a97474a182a172a197817481a2515187718387a175a175a851a887a35183a381))).map Grid.toRows)
private def box17503_4_gram37_run0 : Option (Grid 11) := box17503_4_gram37_run0Rows.map Grid.ofRows
private theorem box17503_4_gram37_run0_eq : (box17503_4_gram35_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a97474a182a172a197817481a2515187718387a175a175a851a887a35183a381)) = box17503_4_gram37_run0 := by decide +kernel

private def box17503_4_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram37_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a97474a182a172a197817481a2515187))).map Grid.toRows)
private def box17503_4_gram37_run8 : Option (Grid 11) := box17503_4_gram37_run8Rows.map Grid.ofRows
private theorem box17503_4_gram37_run8_eq : (box17503_4_gram37_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285a97474a182a172a197817481a2515187)) = box17503_4_gram37_run8 := by decide +kernel

private def box17503_4_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram37_run8.bind (run row17503Orientation.signs 6 0x312021a932a8927682a5a285))).map Grid.toRows)
private def box17503_4_gram37_run16 : Option (Grid 11) := box17503_4_gram37_run16Rows.map Grid.ofRows
private theorem box17503_4_gram37_run16_eq : (box17503_4_gram37_run8.bind (run row17503Orientation.signs 6 0x312021a932a8927682a5a285)) = box17503_4_gram37_run16 := by decide +kernel

private theorem box17503_4_gram37_run : box17503_4_gram35_right.bind (run row17503Orientation.signs 22 0x312021a932a8927682a5a285a97474a182a172a197817481a2515187718387a175a175a851a887a35183a381) = box17503_4_gram37_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312021a932a8927682a5a285a97474a182a172a197817481a2515187718387a175a175a851a887a35183a381 box17503_4_gram37_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a932a8927682a5a285a97474a182a172a197817481a2515187 box17503_4_gram37_run8_eq (box17503_4_gram37_run16_eq))

def box17503_4_gram37 : Tree 11 := .close 22 0x312021a932a8927682a5a285a97474a182a172a197817481a2515187718387a175a175a851a887a35183a381
private theorem box17503_4_gram37_checked : box17503_4_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram37_run (by decide +kernel)

def box17503_4_gram35 : Tree 11 := .split 1 0x53a8 1 8 (121934801418028) box17503_4_gram36 box17503_4_gram37
private theorem box17503_4_gram35_checked : box17503_4_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram35_run box17503_4_gram35_left_eq box17503_4_gram35_right_eq box17503_4_gram36_checked box17503_4_gram37_checked

def box17503_4_gram31 : Tree 11 := .split 5 0xa341438184a172a1a041 8 10 (-170735203596236) box17503_4_gram32 box17503_4_gram35
private theorem box17503_4_gram31_checked : box17503_4_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram31_run box17503_4_gram31_left_eq box17503_4_gram31_right_eq box17503_4_gram32_checked box17503_4_gram35_checked

def box17503_4_gram27 : Tree 11 := .split 2 0x40818031 1 10 (16944069611682) box17503_4_gram28 box17503_4_gram31
private theorem box17503_4_gram27_checked : box17503_4_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram27_run box17503_4_gram27_left_eq box17503_4_gram27_right_eq box17503_4_gram28_checked box17503_4_gram31_checked

private def box17503_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram26_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_4_gram38_run0 : Option (Grid 11) := box17503_4_gram38_run0Rows.map Grid.ofRows
private theorem box17503_4_gram38_run0_eq : (box17503_4_gram26_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_4_gram38_run0 := by decide +kernel

private theorem box17503_4_gram38_run : box17503_4_gram26_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_4_gram38_run0 :=
  box17503_4_gram38_run0_eq

private def box17503_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram38_run0 0 0 1 10 (16944069611682) false).map Grid.toRows)
private def box17503_4_gram38_left : Option (Grid 11) := box17503_4_gram38_leftRows.map Grid.ofRows
private theorem box17503_4_gram38_left_eq : splitChild? row17503Orientation.signs box17503_4_gram38_run0 0 0 1 10 (16944069611682) false = box17503_4_gram38_left := by decide +kernel

private def box17503_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram38_run0 0 0 1 10 (16944069611682) true).map Grid.toRows)
private def box17503_4_gram38_right : Option (Grid 11) := box17503_4_gram38_rightRows.map Grid.ofRows
private theorem box17503_4_gram38_right_eq : splitChild? row17503Orientation.signs box17503_4_gram38_run0 0 0 1 10 (16944069611682) true = box17503_4_gram38_right := by decide +kernel

private def box17503_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram38_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_4_gram39_run0 : Option (Grid 11) := box17503_4_gram39_run0Rows.map Grid.ofRows
private theorem box17503_4_gram39_run0_eq : (box17503_4_gram38_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_4_gram39_run0 := by decide +kernel

private theorem box17503_4_gram39_run : box17503_4_gram38_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_4_gram39_run0 :=
  box17503_4_gram39_run0_eq

private def box17503_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram39_run0 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram39_left : Option (Grid 11) := box17503_4_gram39_leftRows.map Grid.ofRows
private theorem box17503_4_gram39_left_eq : splitChild? row17503Orientation.signs box17503_4_gram39_run0 0 0 8 10 (-170735203596236) false = box17503_4_gram39_left := by decide +kernel

private def box17503_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram39_run0 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram39_right : Option (Grid 11) := box17503_4_gram39_rightRows.map Grid.ofRows
private theorem box17503_4_gram39_right_eq : splitChild? row17503Orientation.signs box17503_4_gram39_run0 0 0 8 10 (-170735203596236) true = box17503_4_gram39_right := by decide +kernel

private def box17503_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram39_left.bind (run row17503Orientation.signs 8 0x312021a932a882a5a2858231a3212130321021a9927672a12130321021a9927697a1a98484a1))).map Grid.toRows)
private def box17503_4_gram40_run0 : Option (Grid 11) := box17503_4_gram40_run0Rows.map Grid.ofRows
private theorem box17503_4_gram40_run0_eq : (box17503_4_gram39_left.bind (run row17503Orientation.signs 8 0x312021a932a882a5a2858231a3212130321021a9927672a12130321021a9927697a1a98484a1)) = box17503_4_gram40_run0 := by decide +kernel

private def box17503_4_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram40_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a5a2858231a3212130321021a99276))).map Grid.toRows)
private def box17503_4_gram40_run8 : Option (Grid 11) := box17503_4_gram40_run8Rows.map Grid.ofRows
private theorem box17503_4_gram40_run8_eq : (box17503_4_gram40_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a5a2858231a3212130321021a99276)) = box17503_4_gram40_run8 := by decide +kernel

private def box17503_4_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram40_run8.bind (run row17503Orientation.signs 3 0x312021a932a8))).map Grid.toRows)
private def box17503_4_gram40_run16 : Option (Grid 11) := box17503_4_gram40_run16Rows.map Grid.ofRows
private theorem box17503_4_gram40_run16_eq : (box17503_4_gram40_run8.bind (run row17503Orientation.signs 3 0x312021a932a8)) = box17503_4_gram40_run16 := by decide +kernel

private theorem box17503_4_gram40_run : box17503_4_gram39_left.bind (run row17503Orientation.signs 19 0x312021a932a882a5a2858231a3212130321021a9927672a12130321021a9927697a1a98484a1) = box17503_4_gram40_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312021a932a882a5a2858231a3212130321021a9927672a12130321021a9927697a1a98484a1 box17503_4_gram40_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a932a882a5a2858231a3212130321021a99276 box17503_4_gram40_run8_eq (box17503_4_gram40_run16_eq))

def box17503_4_gram40 : Tree 11 := .close 19 0x312021a932a882a5a2858231a3212130321021a9927672a12130321021a9927697a1a98484a1
private theorem box17503_4_gram40_checked : box17503_4_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram40_run (by decide +kernel)

private def box17503_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram39_right.bind (run row17503Orientation.signs 4 0xa341438153a884a1))).map Grid.toRows)
private def box17503_4_gram41_run0 : Option (Grid 11) := box17503_4_gram41_run0Rows.map Grid.ofRows
private theorem box17503_4_gram41_run0_eq : (box17503_4_gram39_right.bind (run row17503Orientation.signs 4 0xa341438153a884a1)) = box17503_4_gram41_run0 := by decide +kernel

private theorem box17503_4_gram41_run : box17503_4_gram39_right.bind (run row17503Orientation.signs 4 0xa341438153a884a1) = box17503_4_gram41_run0 :=
  box17503_4_gram41_run0_eq

private def box17503_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram41_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram41_left : Option (Grid 11) := box17503_4_gram41_leftRows.map Grid.ofRows
private theorem box17503_4_gram41_left_eq : splitChild? row17503Orientation.signs box17503_4_gram41_run0 0 0 1 8 (171556306646228) false = box17503_4_gram41_left := by decide +kernel

private def box17503_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram41_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram41_right : Option (Grid 11) := box17503_4_gram41_rightRows.map Grid.ofRows
private theorem box17503_4_gram41_right_eq : splitChild? row17503Orientation.signs box17503_4_gram41_run0 0 0 1 8 (171556306646228) true = box17503_4_gram41_right := by decide +kernel

private def box17503_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram41_left.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230a210321021a9927682a5a07372a19781a251a04140315187708387a175a1a984918487a3518384a1a38143818031))).map Grid.toRows)
private def box17503_4_gram42_run0 : Option (Grid 11) := box17503_4_gram42_run0Rows.map Grid.ofRows
private theorem box17503_4_gram42_run0_eq : (box17503_4_gram41_left.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230a210321021a9927682a5a07372a19781a251a04140315187708387a175a1a984918487a3518384a1a38143818031)) = box17503_4_gram42_run0 := by decide +kernel

private def box17503_4_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram42_run0.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230a210321021a9927682a5a07372a19781a251a04140315187708387a175a1))).map Grid.toRows)
private def box17503_4_gram42_run8 : Option (Grid 11) := box17503_4_gram42_run8Rows.map Grid.ofRows
private theorem box17503_4_gram42_run8_eq : (box17503_4_gram42_run0.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230a210321021a9927682a5a07372a19781a251a04140315187708387a175a1)) = box17503_4_gram42_run8 := by decide +kernel

private def box17503_4_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram42_run8.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230a210321021a9927682a5a07372a1))).map Grid.toRows)
private def box17503_4_gram42_run16 : Option (Grid 11) := box17503_4_gram42_run16Rows.map Grid.ofRows
private theorem box17503_4_gram42_run16_eq : (box17503_4_gram42_run8.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230a210321021a9927682a5a07372a1)) = box17503_4_gram42_run16 := by decide +kernel

private def box17503_4_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram42_run16.bind (run row17503Orientation.signs 4 0x802182a021a0a280))).map Grid.toRows)
private def box17503_4_gram42_run24 : Option (Grid 11) := box17503_4_gram42_run24Rows.map Grid.ofRows
private theorem box17503_4_gram42_run24_eq : (box17503_4_gram42_run16.bind (run row17503Orientation.signs 4 0x802182a021a0a280)) = box17503_4_gram42_run24 := by decide +kernel

private theorem box17503_4_gram42_run : box17503_4_gram41_left.bind (run row17503Orientation.signs 28 0x802182a021a0a2808230a210321021a9927682a5a07372a19781a251a04140315187708387a175a1a984918487a3518384a1a38143818031) = box17503_4_gram42_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x802182a021a0a2808230a210321021a9927682a5a07372a19781a251a04140315187708387a175a1a984918487a3518384a1a38143818031 box17503_4_gram42_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x802182a021a0a2808230a210321021a9927682a5a07372a19781a251a04140315187708387a175a1 box17503_4_gram42_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x802182a021a0a2808230a210321021a9927682a5a07372a1 box17503_4_gram42_run16_eq (box17503_4_gram42_run24_eq)))

def box17503_4_gram42 : Tree 11 := .close 28 0x802182a021a0a2808230a210321021a9927682a5a07372a19781a251a04140315187708387a175a1a984918487a3518384a1a38143818031
private theorem box17503_4_gram42_checked : box17503_4_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram42_run (by decide +kernel)

private def box17503_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram41_right.bind (run row17503Orientation.signs 8 0x50a8a073a310a07340a1a31051a84293a07390a170a1a04140315120a31050a842989276a07397a170a14381a341a04190414031a9849384918484a14381a08184318031))).map Grid.toRows)
private def box17503_4_gram43_run0 : Option (Grid 11) := box17503_4_gram43_run0Rows.map Grid.ofRows
private theorem box17503_4_gram43_run0_eq : (box17503_4_gram41_right.bind (run row17503Orientation.signs 8 0x50a8a073a310a07340a1a31051a84293a07390a170a1a04140315120a31050a842989276a07397a170a14381a341a04190414031a9849384918484a14381a08184318031)) = box17503_4_gram43_run0 := by decide +kernel

private def box17503_4_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram43_run0.bind (run row17503Orientation.signs 8 0x50a8a073a310a07340a1a31051a84293a07390a170a1a04140315120a31050a842989276a07397a170a14381a341a04190414031))).map Grid.toRows)
private def box17503_4_gram43_run8 : Option (Grid 11) := box17503_4_gram43_run8Rows.map Grid.ofRows
private theorem box17503_4_gram43_run8_eq : (box17503_4_gram43_run0.bind (run row17503Orientation.signs 8 0x50a8a073a310a07340a1a31051a84293a07390a170a1a04140315120a31050a842989276a07397a170a14381a341a04190414031)) = box17503_4_gram43_run8 := by decide +kernel

private def box17503_4_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram43_run8.bind (run row17503Orientation.signs 8 0x50a8a073a310a07340a1a31051a84293a07390a170a1a04140315120a31050a842989276))).map Grid.toRows)
private def box17503_4_gram43_run16 : Option (Grid 11) := box17503_4_gram43_run16Rows.map Grid.ofRows
private theorem box17503_4_gram43_run16_eq : (box17503_4_gram43_run8.bind (run row17503Orientation.signs 8 0x50a8a073a310a07340a1a31051a84293a07390a170a1a04140315120a31050a842989276)) = box17503_4_gram43_run16 := by decide +kernel

private def box17503_4_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram43_run16.bind (run row17503Orientation.signs 8 0x50a8a073a310a07340a1a31051a84293a07390a1))).map Grid.toRows)
private def box17503_4_gram43_run24 : Option (Grid 11) := box17503_4_gram43_run24Rows.map Grid.ofRows
private theorem box17503_4_gram43_run24_eq : (box17503_4_gram43_run16.bind (run row17503Orientation.signs 8 0x50a8a073a310a07340a1a31051a84293a07390a1)) = box17503_4_gram43_run24 := by decide +kernel

private def box17503_4_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram43_run24.bind (run row17503Orientation.signs 2 0x50a8a073))).map Grid.toRows)
private def box17503_4_gram43_run32 : Option (Grid 11) := box17503_4_gram43_run32Rows.map Grid.ofRows
private theorem box17503_4_gram43_run32_eq : (box17503_4_gram43_run24.bind (run row17503Orientation.signs 2 0x50a8a073)) = box17503_4_gram43_run32 := by decide +kernel

private theorem box17503_4_gram43_run : box17503_4_gram41_right.bind (run row17503Orientation.signs 34 0x50a8a073a310a07340a1a31051a84293a07390a170a1a04140315120a31050a842989276a07397a170a14381a341a04190414031a9849384918484a14381a08184318031) = box17503_4_gram43_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x50a8a073a310a07340a1a31051a84293a07390a170a1a04140315120a31050a842989276a07397a170a14381a341a04190414031a9849384918484a14381a08184318031 box17503_4_gram43_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x50a8a073a310a07340a1a31051a84293a07390a170a1a04140315120a31050a842989276a07397a170a14381a341a04190414031 box17503_4_gram43_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x50a8a073a310a07340a1a31051a84293a07390a170a1a04140315120a31050a842989276 box17503_4_gram43_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x50a8a073a310a07340a1a31051a84293a07390a1 box17503_4_gram43_run24_eq (box17503_4_gram43_run32_eq))))

private def box17503_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram43_run32 0 0 1 10 (4128141779636) false).map Grid.toRows)
private def box17503_4_gram43_left : Option (Grid 11) := box17503_4_gram43_leftRows.map Grid.ofRows
private theorem box17503_4_gram43_left_eq : splitChild? row17503Orientation.signs box17503_4_gram43_run32 0 0 1 10 (4128141779636) false = box17503_4_gram43_left := by decide +kernel

private def box17503_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram43_run32 0 0 1 10 (4128141779636) true).map Grid.toRows)
private def box17503_4_gram43_right : Option (Grid 11) := box17503_4_gram43_rightRows.map Grid.ofRows
private theorem box17503_4_gram43_right_eq : splitChild? row17503Orientation.signs box17503_4_gram43_run32 0 0 1 10 (4128141779636) true = box17503_4_gram43_right := by decide +kernel

private def box17503_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram43_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a951879276a98487a3a08397a175a184a172a1a381a251a94121a0))).map Grid.toRows)
private def box17503_4_gram44_run0 : Option (Grid 11) := box17503_4_gram44_run0Rows.map Grid.ofRows
private theorem box17503_4_gram44_run0_eq : (box17503_4_gram43_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a951879276a98487a3a08397a175a184a172a1a381a251a94121a0)) = box17503_4_gram44_run0 := by decide +kernel

private def box17503_4_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram44_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a951879276a98487a3a083))).map Grid.toRows)
private def box17503_4_gram44_run8 : Option (Grid 11) := box17503_4_gram44_run8Rows.map Grid.ofRows
private theorem box17503_4_gram44_run8_eq : (box17503_4_gram44_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a951879276a98487a3a083)) = box17503_4_gram44_run8 := by decide +kernel

private def box17503_4_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram44_run8.bind (run row17503Orientation.signs 3 0xa52121305120))).map Grid.toRows)
private def box17503_4_gram44_run16 : Option (Grid 11) := box17503_4_gram44_run16Rows.map Grid.ofRows
private theorem box17503_4_gram44_run16_eq : (box17503_4_gram44_run8.bind (run row17503Orientation.signs 3 0xa52121305120)) = box17503_4_gram44_run16 := by decide +kernel

private theorem box17503_4_gram44_run : box17503_4_gram43_left.bind (run row17503Orientation.signs 19 0xa52121305120a210321021a951879276a98487a3a08397a175a184a172a1a381a251a94121a0) = box17503_4_gram44_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa52121305120a210321021a951879276a98487a3a08397a175a184a172a1a381a251a94121a0 box17503_4_gram44_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121305120a210321021a951879276a98487a3a083 box17503_4_gram44_run8_eq (box17503_4_gram44_run16_eq))

def box17503_4_gram44 : Tree 11 := .close 19 0xa52121305120a210321021a951879276a98487a3a08397a175a184a172a1a381a251a94121a0
private theorem box17503_4_gram44_checked : box17503_4_gram44.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram43_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram44_run (by decide +kernel)

private def box17503_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram43_right.bind (run row17503Orientation.signs 8 0x9052504254a192a1a25195804280213054205120321021a951a89276a984908497a184a172a140a1a9414280))).map Grid.toRows)
private def box17503_4_gram45_run0 : Option (Grid 11) := box17503_4_gram45_run0Rows.map Grid.ofRows
private theorem box17503_4_gram45_run0_eq : (box17503_4_gram43_right.bind (run row17503Orientation.signs 8 0x9052504254a192a1a25195804280213054205120321021a951a89276a984908497a184a172a140a1a9414280)) = box17503_4_gram45_run0 := by decide +kernel

private def box17503_4_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram45_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a1a25195804280213054205120321021a951a89276))).map Grid.toRows)
private def box17503_4_gram45_run8 : Option (Grid 11) := box17503_4_gram45_run8Rows.map Grid.ofRows
private theorem box17503_4_gram45_run8_eq : (box17503_4_gram45_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a1a25195804280213054205120321021a951a89276)) = box17503_4_gram45_run8 := by decide +kernel

private def box17503_4_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram45_run8.bind (run row17503Orientation.signs 6 0x9052504254a192a1a2519580))).map Grid.toRows)
private def box17503_4_gram45_run16 : Option (Grid 11) := box17503_4_gram45_run16Rows.map Grid.ofRows
private theorem box17503_4_gram45_run16_eq : (box17503_4_gram45_run8.bind (run row17503Orientation.signs 6 0x9052504254a192a1a2519580)) = box17503_4_gram45_run16 := by decide +kernel

private theorem box17503_4_gram45_run : box17503_4_gram43_right.bind (run row17503Orientation.signs 22 0x9052504254a192a1a25195804280213054205120321021a951a89276a984908497a184a172a140a1a9414280) = box17503_4_gram45_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9052504254a192a1a25195804280213054205120321021a951a89276a984908497a184a172a140a1a9414280 box17503_4_gram45_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9052504254a192a1a25195804280213054205120321021a951a89276 box17503_4_gram45_run8_eq (box17503_4_gram45_run16_eq))

def box17503_4_gram45 : Tree 11 := .close 22 0x9052504254a192a1a25195804280213054205120321021a951a89276a984908497a184a172a140a1a9414280
private theorem box17503_4_gram45_checked : box17503_4_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram45_run (by decide +kernel)

def box17503_4_gram43 : Tree 11 := .split 34 0x50a8a073a310a07340a1a31051a84293a07390a170a1a04140315120a31050a842989276a07397a170a14381a341a04190414031a9849384918484a14381a08184318031 1 10 (4128141779636) box17503_4_gram44 box17503_4_gram45
private theorem box17503_4_gram43_checked : box17503_4_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram41_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram43_run box17503_4_gram43_left_eq box17503_4_gram43_right_eq box17503_4_gram44_checked box17503_4_gram45_checked

def box17503_4_gram41 : Tree 11 := .split 4 0xa341438153a884a1 1 8 (171556306646228) box17503_4_gram42 box17503_4_gram43
private theorem box17503_4_gram41_checked : box17503_4_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram41_run box17503_4_gram41_left_eq box17503_4_gram41_right_eq box17503_4_gram42_checked box17503_4_gram43_checked

def box17503_4_gram39 : Tree 11 := .split 1 0x72a1 8 10 (-170735203596236) box17503_4_gram40 box17503_4_gram41
private theorem box17503_4_gram39_checked : box17503_4_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram38_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram39_run box17503_4_gram39_left_eq box17503_4_gram39_right_eq box17503_4_gram40_checked box17503_4_gram41_checked

private def box17503_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram38_right.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_4_gram46_run0 : Option (Grid 11) := box17503_4_gram46_run0Rows.map Grid.ofRows
private theorem box17503_4_gram46_run0_eq : (box17503_4_gram38_right.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_4_gram46_run0 := by decide +kernel

private theorem box17503_4_gram46_run : box17503_4_gram38_right.bind (run row17503Orientation.signs 1 0x72a1) = box17503_4_gram46_run0 :=
  box17503_4_gram46_run0_eq

private def box17503_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram46_run0 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram46_left : Option (Grid 11) := box17503_4_gram46_leftRows.map Grid.ofRows
private theorem box17503_4_gram46_left_eq : splitChild? row17503Orientation.signs box17503_4_gram46_run0 0 0 8 10 (-170735203596236) false = box17503_4_gram46_left := by decide +kernel

private def box17503_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram46_run0 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram46_right : Option (Grid 11) := box17503_4_gram46_rightRows.map Grid.ofRows
private theorem box17503_4_gram46_right_eq : splitChild? row17503Orientation.signs box17503_4_gram46_run0 0 0 8 10 (-170735203596236) true = box17503_4_gram46_right := by decide +kernel

private def box17503_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram46_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_4_gram47_run0 : Option (Grid 11) := box17503_4_gram47_run0Rows.map Grid.ofRows
private theorem box17503_4_gram47_run0_eq : (box17503_4_gram46_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_4_gram47_run0 := by decide +kernel

private theorem box17503_4_gram47_run : box17503_4_gram46_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_4_gram47_run0 :=
  box17503_4_gram47_run0_eq

private def box17503_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram47_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram47_left : Option (Grid 11) := box17503_4_gram47_leftRows.map Grid.ofRows
private theorem box17503_4_gram47_left_eq : splitChild? row17503Orientation.signs box17503_4_gram47_run0 0 0 1 8 (171556306646228) false = box17503_4_gram47_left := by decide +kernel

private def box17503_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram47_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram47_right : Option (Grid 11) := box17503_4_gram47_rightRows.map Grid.ofRows
private theorem box17503_4_gram47_right_eq : splitChild? row17503Orientation.signs box17503_4_gram47_run0 0 0 1 8 (171556306646228) true = box17503_4_gram47_right := by decide +kernel

private def box17503_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram47_left.bind (run row17503Orientation.signs 8 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a55183905297a192a190a1a341a98053a850a8927697a190a193814381a341a04190414031a984918484a14381a0818031))).map Grid.toRows)
private def box17503_4_gram48_run0 : Option (Grid 11) := box17503_4_gram48_run0Rows.map Grid.ofRows
private theorem box17503_4_gram48_run0_eq : (box17503_4_gram47_left.bind (run row17503Orientation.signs 8 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a55183905297a192a190a1a341a98053a850a8927697a190a193814381a341a04190414031a984918484a14381a0818031)) = box17503_4_gram48_run0 := by decide +kernel

private def box17503_4_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram48_run0.bind (run row17503Orientation.signs 8 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a55183905297a192a190a1a341a98053a850a8927697a190a193814381a341a041))).map Grid.toRows)
private def box17503_4_gram48_run8 : Option (Grid 11) := box17503_4_gram48_run8Rows.map Grid.ofRows
private theorem box17503_4_gram48_run8_eq : (box17503_4_gram48_run0.bind (run row17503Orientation.signs 8 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a55183905297a192a190a1a341a98053a850a8927697a190a193814381a341a041)) = box17503_4_gram48_run8 := by decide +kernel

private def box17503_4_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram48_run8.bind (run row17503Orientation.signs 8 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a55183905297a192a190a1a341a98053a8))).map Grid.toRows)
private def box17503_4_gram48_run16 : Option (Grid 11) := box17503_4_gram48_run16Rows.map Grid.ofRows
private theorem box17503_4_gram48_run16_eq : (box17503_4_gram48_run8.bind (run row17503Orientation.signs 8 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a55183905297a192a190a1a341a98053a8)) = box17503_4_gram48_run16 := by decide +kernel

private def box17503_4_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram48_run16.bind (run row17503Orientation.signs 8 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a5))).map Grid.toRows)
private def box17503_4_gram48_run24 : Option (Grid 11) := box17503_4_gram48_run24Rows.map Grid.ofRows
private theorem box17503_4_gram48_run24_eq : (box17503_4_gram48_run16.bind (run row17503Orientation.signs 8 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a5)) = box17503_4_gram48_run24 := by decide +kernel

private def box17503_4_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram48_run24.bind (run row17503Orientation.signs 8 0x9276728587535392958297a175a192a1a2518231a980))).map Grid.toRows)
private def box17503_4_gram48_run32 : Option (Grid 11) := box17503_4_gram48_run32Rows.map Grid.ofRows
private theorem box17503_4_gram48_run32_eq : (box17503_4_gram48_run24.bind (run row17503Orientation.signs 8 0x9276728587535392958297a175a192a1a2518231a980)) = box17503_4_gram48_run32 := by decide +kernel

private def box17503_4_gram48_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram48_run32.bind (run row17503Orientation.signs 3 0x927672858753))).map Grid.toRows)
private def box17503_4_gram48_run40 : Option (Grid 11) := box17503_4_gram48_run40Rows.map Grid.ofRows
private theorem box17503_4_gram48_run40_eq : (box17503_4_gram48_run32.bind (run row17503Orientation.signs 3 0x927672858753)) = box17503_4_gram48_run40 := by decide +kernel

private theorem box17503_4_gram48_run : box17503_4_gram47_left.bind (run row17503Orientation.signs 43 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a55183905297a192a190a1a341a98053a850a8927697a190a193814381a341a04190414031a984918484a14381a0818031) = box17503_4_gram48_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a55183905297a192a190a1a341a98053a850a8927697a190a193814381a341a04190414031a984918484a14381a0818031 box17503_4_gram48_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a55183905297a192a190a1a341a98053a850a8927697a190a193814381a341a041 box17503_4_gram48_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a55183905297a192a190a1a341a98053a8 box17503_4_gram48_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a5 box17503_4_gram48_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9276728587535392958297a175a192a1a2518231a980 box17503_4_gram48_run32_eq (box17503_4_gram48_run40_eq)))))

def box17503_4_gram48 : Tree 11 := .close 43 0x9276728587535392958297a175a192a1a2518231a98021305120321021a953a87296927687a55183905297a192a190a1a341a98053a850a8927697a190a193814381a341a04190414031a984918484a14381a0818031
private theorem box17503_4_gram48_checked : box17503_4_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram48_run (by decide +kernel)

private def box17503_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram47_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_4_gram49_run0 : Option (Grid 11) := box17503_4_gram49_run0Rows.map Grid.ofRows
private theorem box17503_4_gram49_run0_eq : (box17503_4_gram47_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_4_gram49_run0 := by decide +kernel

private theorem box17503_4_gram49_run : box17503_4_gram47_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_4_gram49_run0 :=
  box17503_4_gram49_run0_eq

def box17503_4_gram49 : Tree 11 := .close 2 0xa0848431
private theorem box17503_4_gram49_checked : box17503_4_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram49_run (by decide +kernel)

def box17503_4_gram47 : Tree 11 := .split 1 0x84a1 1 8 (171556306646228) box17503_4_gram48 box17503_4_gram49
private theorem box17503_4_gram47_checked : box17503_4_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram46_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram47_run box17503_4_gram47_left_eq box17503_4_gram47_right_eq box17503_4_gram48_checked box17503_4_gram49_checked

private def box17503_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram46_right.bind (run row17503Orientation.signs 4 0xa28572a182a5a285))).map Grid.toRows)
private def box17503_4_gram50_run0 : Option (Grid 11) := box17503_4_gram50_run0Rows.map Grid.ofRows
private theorem box17503_4_gram50_run0_eq : (box17503_4_gram46_right.bind (run row17503Orientation.signs 4 0xa28572a182a5a285)) = box17503_4_gram50_run0 := by decide +kernel

private theorem box17503_4_gram50_run : box17503_4_gram46_right.bind (run row17503Orientation.signs 4 0xa28572a182a5a285) = box17503_4_gram50_run0 :=
  box17503_4_gram50_run0_eq

private def box17503_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram50_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram50_left : Option (Grid 11) := box17503_4_gram50_leftRows.map Grid.ofRows
private theorem box17503_4_gram50_left_eq : splitChild? row17503Orientation.signs box17503_4_gram50_run0 0 0 1 8 (171556306646228) false = box17503_4_gram50_left := by decide +kernel

private def box17503_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram50_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram50_right : Option (Grid 11) := box17503_4_gram50_rightRows.map Grid.ofRows
private theorem box17503_4_gram50_right_eq : splitChild? row17503Orientation.signs box17503_4_gram50_run0 0 0 1 8 (171556306646228) true = box17503_4_gram50_right := by decide +kernel

private def box17503_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram50_left.bind (run row17503Orientation.signs 7 0x518353a8a341a041403143818031))).map Grid.toRows)
private def box17503_4_gram51_run0 : Option (Grid 11) := box17503_4_gram51_run0Rows.map Grid.ofRows
private theorem box17503_4_gram51_run0_eq : (box17503_4_gram50_left.bind (run row17503Orientation.signs 7 0x518353a8a341a041403143818031)) = box17503_4_gram51_run0 := by decide +kernel

private theorem box17503_4_gram51_run : box17503_4_gram50_left.bind (run row17503Orientation.signs 7 0x518353a8a341a041403143818031) = box17503_4_gram51_run0 :=
  box17503_4_gram51_run0_eq

private def box17503_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram51_run0 0 0 1 10 (29759997443728) false).map Grid.toRows)
private def box17503_4_gram51_left : Option (Grid 11) := box17503_4_gram51_leftRows.map Grid.ofRows
private theorem box17503_4_gram51_left_eq : splitChild? row17503Orientation.signs box17503_4_gram51_run0 0 0 1 10 (29759997443728) false = box17503_4_gram51_left := by decide +kernel

private def box17503_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram51_run0 0 0 1 10 (29759997443728) true).map Grid.toRows)
private def box17503_4_gram51_right : Option (Grid 11) := box17503_4_gram51_rightRows.map Grid.ofRows
private theorem box17503_4_gram51_right_eq : splitChild? row17503Orientation.signs box17503_4_gram51_run0 0 0 1 10 (29759997443728) true = box17503_4_gram51_right := by decide +kernel

private def box17503_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram51_left.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a19781a251725121a051877083a07387a175a170a1a25151a85187918487a375a184a1a981a381a081))).map Grid.toRows)
private def box17503_4_gram52_run0 : Option (Grid 11) := box17503_4_gram52_run0Rows.map Grid.ofRows
private theorem box17503_4_gram52_run0_eq : (box17503_4_gram51_left.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a19781a251725121a051877083a07387a175a170a1a25151a85187918487a375a184a1a981a381a081)) = box17503_4_gram52_run0 := by decide +kernel

private def box17503_4_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram52_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a19781a251725121a051877083a07387a175a170a1a25151a8))).map Grid.toRows)
private def box17503_4_gram52_run8 : Option (Grid 11) := box17503_4_gram52_run8Rows.map Grid.ofRows
private theorem box17503_4_gram52_run8_eq : (box17503_4_gram52_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a19781a251725121a051877083a07387a175a170a1a25151a8)) = box17503_4_gram52_run8 := by decide +kernel

private def box17503_4_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram52_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a19781a251725121a0))).map Grid.toRows)
private def box17503_4_gram52_run16 : Option (Grid 11) := box17503_4_gram52_run16Rows.map Grid.ofRows
private theorem box17503_4_gram52_run16_eq : (box17503_4_gram52_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a19781a251725121a0)) = box17503_4_gram52_run16 := by decide +kernel

private def box17503_4_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram52_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_4_gram52_run24 : Option (Grid 11) := box17503_4_gram52_run24Rows.map Grid.ofRows
private theorem box17503_4_gram52_run24_eq : (box17503_4_gram52_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_4_gram52_run24 := by decide +kernel

private theorem box17503_4_gram52_run : box17503_4_gram51_left.bind (run row17503Orientation.signs 25 0xa21021a99276a07397a19781a251725121a051877083a07387a175a170a1a25151a85187918487a375a184a1a981a381a081) = box17503_4_gram52_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a99276a07397a19781a251725121a051877083a07387a175a170a1a25151a85187918487a375a184a1a981a381a081 box17503_4_gram52_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a07397a19781a251725121a051877083a07387a175a170a1a25151a8 box17503_4_gram52_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a07397a19781a251725121a0 box17503_4_gram52_run16_eq (box17503_4_gram52_run24_eq)))

def box17503_4_gram52 : Tree 11 := .close 25 0xa21021a99276a07397a19781a251725121a051877083a07387a175a170a1a25151a85187918487a375a184a1a981a381a081
private theorem box17503_4_gram52_checked : box17503_4_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram51_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram52_run (by decide +kernel)

private def box17503_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram51_right.bind (run row17503Orientation.signs 8 0x4031908393814381512050a8918484a172a1a081))).map Grid.toRows)
private def box17503_4_gram53_run0 : Option (Grid 11) := box17503_4_gram53_run0Rows.map Grid.ofRows
private theorem box17503_4_gram53_run0_eq : (box17503_4_gram51_right.bind (run row17503Orientation.signs 8 0x4031908393814381512050a8918484a172a1a081)) = box17503_4_gram53_run0 := by decide +kernel

private def box17503_4_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram53_run0.bind (run row17503Orientation.signs 2 0x40319083))).map Grid.toRows)
private def box17503_4_gram53_run8 : Option (Grid 11) := box17503_4_gram53_run8Rows.map Grid.ofRows
private theorem box17503_4_gram53_run8_eq : (box17503_4_gram53_run0.bind (run row17503Orientation.signs 2 0x40319083)) = box17503_4_gram53_run8 := by decide +kernel

private theorem box17503_4_gram53_run : box17503_4_gram51_right.bind (run row17503Orientation.signs 10 0x4031908393814381512050a8918484a172a1a081) = box17503_4_gram53_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x4031908393814381512050a8918484a172a1a081 box17503_4_gram53_run0_eq (box17503_4_gram53_run8_eq)

private def box17503_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram53_run8 0 0 8 10 (-157919275764190) false).map Grid.toRows)
private def box17503_4_gram53_left : Option (Grid 11) := box17503_4_gram53_leftRows.map Grid.ofRows
private theorem box17503_4_gram53_left_eq : splitChild? row17503Orientation.signs box17503_4_gram53_run8 0 0 8 10 (-157919275764190) false = box17503_4_gram53_left := by decide +kernel

private def box17503_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram53_run8 0 0 8 10 (-157919275764190) true).map Grid.toRows)
private def box17503_4_gram53_right : Option (Grid 11) := box17503_4_gram53_rightRows.map Grid.ofRows
private theorem box17503_4_gram53_right_eq : splitChild? row17503Orientation.signs box17503_4_gram53_run8 0 0 8 10 (-157919275764190) true = box17503_4_gram53_right := by decide +kernel

private def box17503_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram53_left.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a190a1a980512050a892769184908487a397a184a190a140a1a981a381a081))).map Grid.toRows)
private def box17503_4_gram54_run0 : Option (Grid 11) := box17503_4_gram54_run0Rows.map Grid.ofRows
private theorem box17503_4_gram54_run0_eq : (box17503_4_gram53_left.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a190a1a980512050a892769184908487a397a184a190a140a1a981a381a081)) = box17503_4_gram54_run0 := by decide +kernel

private def box17503_4_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram54_run0.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a190a1a980512050a8927691849084))).map Grid.toRows)
private def box17503_4_gram54_run8 : Option (Grid 11) := box17503_4_gram54_run8Rows.map Grid.ofRows
private theorem box17503_4_gram54_run8_eq : (box17503_4_gram54_run0.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a190a1a980512050a8927691849084)) = box17503_4_gram54_run8 := by decide +kernel

private def box17503_4_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram54_run8.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a951a85187927687a59062605297a187a1))).map Grid.toRows)
private def box17503_4_gram54_run16 : Option (Grid 11) := box17503_4_gram54_run16Rows.map Grid.ofRows
private theorem box17503_4_gram54_run16_eq : (box17503_4_gram54_run8.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a951a85187927687a59062605297a187a1)) = box17503_4_gram54_run16 := by decide +kernel

private def box17503_4_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram54_run16.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a9))).map Grid.toRows)
private def box17503_4_gram54_run24 : Option (Grid 11) := box17503_4_gram54_run24Rows.map Grid.ofRows
private theorem box17503_4_gram54_run24_eq : (box17503_4_gram54_run16.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a9)) = box17503_4_gram54_run24 := by decide +kernel

private def box17503_4_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram54_run24.bind (run row17503Orientation.signs 1 0x7296))).map Grid.toRows)
private def box17503_4_gram54_run32 : Option (Grid 11) := box17503_4_gram54_run32Rows.map Grid.ofRows
private theorem box17503_4_gram54_run32_eq : (box17503_4_gram54_run24.bind (run row17503Orientation.signs 1 0x7296)) = box17503_4_gram54_run32 := by decide +kernel

private theorem box17503_4_gram54_run : box17503_4_gram53_left.bind (run row17503Orientation.signs 33 0x729697a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a190a1a980512050a892769184908487a397a184a190a140a1a981a381a081) = box17503_4_gram54_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x729697a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a190a1a980512050a892769184908487a397a184a190a140a1a981a381a081 box17503_4_gram54_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x729697a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a190a1a980512050a8927691849084 box17503_4_gram54_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x729697a192a172a1a251a9802130321021a951a85187927687a59062605297a187a1 box17503_4_gram54_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x729697a192a172a1a251a9802130321021a9 box17503_4_gram54_run24_eq (box17503_4_gram54_run32_eq))))

def box17503_4_gram54 : Tree 11 := .close 33 0x729697a192a172a1a251a9802130321021a951a85187927687a59062605297a187a175a190a1a980512050a892769184908487a397a184a190a140a1a981a381a081
private theorem box17503_4_gram54_checked : box17503_4_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram53_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram54_run (by decide +kernel)

private def box17503_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram53_right.bind (run row17503Orientation.signs 8 0x512021a95187927697a187a175a172a1a25151a850a8a98487a384a1a381))).map Grid.toRows)
private def box17503_4_gram55_run0 : Option (Grid 11) := box17503_4_gram55_run0Rows.map Grid.ofRows
private theorem box17503_4_gram55_run0_eq : (box17503_4_gram53_right.bind (run row17503Orientation.signs 8 0x512021a95187927697a187a175a172a1a25151a850a8a98487a384a1a381)) = box17503_4_gram55_run0 := by decide +kernel

private def box17503_4_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram55_run0.bind (run row17503Orientation.signs 7 0x512021a95187927697a187a175a1))).map Grid.toRows)
private def box17503_4_gram55_run8 : Option (Grid 11) := box17503_4_gram55_run8Rows.map Grid.ofRows
private theorem box17503_4_gram55_run8_eq : (box17503_4_gram55_run0.bind (run row17503Orientation.signs 7 0x512021a95187927697a187a175a1)) = box17503_4_gram55_run8 := by decide +kernel

private theorem box17503_4_gram55_run : box17503_4_gram53_right.bind (run row17503Orientation.signs 15 0x512021a95187927697a187a175a172a1a25151a850a8a98487a384a1a381) = box17503_4_gram55_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x512021a95187927697a187a175a172a1a25151a850a8a98487a384a1a381 box17503_4_gram55_run0_eq (box17503_4_gram55_run8_eq)

def box17503_4_gram55 : Tree 11 := .close 15 0x512021a95187927697a187a175a172a1a25151a850a8a98487a384a1a381
private theorem box17503_4_gram55_checked : box17503_4_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram53_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram55_run (by decide +kernel)

def box17503_4_gram53 : Tree 11 := .split 10 0x4031908393814381512050a8918484a172a1a081 8 10 (-157919275764190) box17503_4_gram54 box17503_4_gram55
private theorem box17503_4_gram53_checked : box17503_4_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram51_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram53_run box17503_4_gram53_left_eq box17503_4_gram53_right_eq box17503_4_gram54_checked box17503_4_gram55_checked

def box17503_4_gram51 : Tree 11 := .split 7 0x518353a8a341a041403143818031 1 10 (29759997443728) box17503_4_gram52 box17503_4_gram53
private theorem box17503_4_gram51_checked : box17503_4_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram50_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram51_run box17503_4_gram51_left_eq box17503_4_gram51_right_eq box17503_4_gram52_checked box17503_4_gram53_checked

private def box17503_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram50_right.bind (run row17503Orientation.signs 8 0x9052a041403150a8927697a14381a04190414031a984918484a14381a08184318031))).map Grid.toRows)
private def box17503_4_gram56_run0 : Option (Grid 11) := box17503_4_gram56_run0Rows.map Grid.ofRows
private theorem box17503_4_gram56_run0_eq : (box17503_4_gram50_right.bind (run row17503Orientation.signs 8 0x9052a041403150a8927697a14381a04190414031a984918484a14381a08184318031)) = box17503_4_gram56_run0 := by decide +kernel

private def box17503_4_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram56_run0.bind (run row17503Orientation.signs 8 0x9052a041403150a8927697a14381a0419041))).map Grid.toRows)
private def box17503_4_gram56_run8 : Option (Grid 11) := box17503_4_gram56_run8Rows.map Grid.ofRows
private theorem box17503_4_gram56_run8_eq : (box17503_4_gram56_run0.bind (run row17503Orientation.signs 8 0x9052a041403150a8927697a14381a0419041)) = box17503_4_gram56_run8 := by decide +kernel

private def box17503_4_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram56_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_4_gram56_run16 : Option (Grid 11) := box17503_4_gram56_run16Rows.map Grid.ofRows
private theorem box17503_4_gram56_run16_eq : (box17503_4_gram56_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_4_gram56_run16 := by decide +kernel

private theorem box17503_4_gram56_run : box17503_4_gram50_right.bind (run row17503Orientation.signs 17 0x9052a041403150a8927697a14381a04190414031a984918484a14381a08184318031) = box17503_4_gram56_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9052a041403150a8927697a14381a04190414031a984918484a14381a08184318031 box17503_4_gram56_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9052a041403150a8927697a14381a0419041 box17503_4_gram56_run8_eq (box17503_4_gram56_run16_eq))

private def box17503_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram56_run16 0 0 1 10 (29759997443728) false).map Grid.toRows)
private def box17503_4_gram56_left : Option (Grid 11) := box17503_4_gram56_leftRows.map Grid.ofRows
private theorem box17503_4_gram56_left_eq : splitChild? row17503Orientation.signs box17503_4_gram56_run16 0 0 1 10 (29759997443728) false = box17503_4_gram56_left := by decide +kernel

private def box17503_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram56_run16 0 0 1 10 (29759997443728) true).map Grid.toRows)
private def box17503_4_gram56_right : Option (Grid 11) := box17503_4_gram56_rightRows.map Grid.ofRows
private theorem box17503_4_gram56_right_eq : splitChild? row17503Orientation.signs box17503_4_gram56_run16 0 0 1 10 (29759997443728) true = box17503_4_gram56_right := by decide +kernel

private def box17503_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram56_left.bind (run row17503Orientation.signs 8 0xa21021a77296a28592a1a251823121305120321021a9927697a172a121a051a850a8a984918484a1a041))).map Grid.toRows)
private def box17503_4_gram57_run0 : Option (Grid 11) := box17503_4_gram57_run0Rows.map Grid.ofRows
private theorem box17503_4_gram57_run0_eq : (box17503_4_gram56_left.bind (run row17503Orientation.signs 8 0xa21021a77296a28592a1a251823121305120321021a9927697a172a121a051a850a8a984918484a1a041)) = box17503_4_gram57_run0 := by decide +kernel

private def box17503_4_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram57_run0.bind (run row17503Orientation.signs 8 0xa21021a77296a28592a1a251823121305120321021a9927697a1))).map Grid.toRows)
private def box17503_4_gram57_run8 : Option (Grid 11) := box17503_4_gram57_run8Rows.map Grid.ofRows
private theorem box17503_4_gram57_run8_eq : (box17503_4_gram57_run0.bind (run row17503Orientation.signs 8 0xa21021a77296a28592a1a251823121305120321021a9927697a1)) = box17503_4_gram57_run8 := by decide +kernel

private def box17503_4_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram57_run8.bind (run row17503Orientation.signs 5 0xa21021a77296a28592a1))).map Grid.toRows)
private def box17503_4_gram57_run16 : Option (Grid 11) := box17503_4_gram57_run16Rows.map Grid.ofRows
private theorem box17503_4_gram57_run16_eq : (box17503_4_gram57_run8.bind (run row17503Orientation.signs 5 0xa21021a77296a28592a1)) = box17503_4_gram57_run16 := by decide +kernel

private theorem box17503_4_gram57_run : box17503_4_gram56_left.bind (run row17503Orientation.signs 21 0xa21021a77296a28592a1a251823121305120321021a9927697a172a121a051a850a8a984918484a1a041) = box17503_4_gram57_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a77296a28592a1a251823121305120321021a9927697a172a121a051a850a8a984918484a1a041 box17503_4_gram57_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a77296a28592a1a251823121305120321021a9927697a1 box17503_4_gram57_run8_eq (box17503_4_gram57_run16_eq))

def box17503_4_gram57 : Tree 11 := .close 21 0xa21021a77296a28592a1a251823121305120321021a9927697a172a121a051a850a8a984918484a1a041
private theorem box17503_4_gram57_checked : box17503_4_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram56_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram57_run (by decide +kernel)

private def box17503_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram56_right.bind (run row17503Orientation.signs 8 0xa852a271a251823121305120321021a97296927697a192a172a121a0a98051a850a89184908484a190a140a1a081))).map Grid.toRows)
private def box17503_4_gram58_run0 : Option (Grid 11) := box17503_4_gram58_run0Rows.map Grid.ofRows
private theorem box17503_4_gram58_run0_eq : (box17503_4_gram56_right.bind (run row17503Orientation.signs 8 0xa852a271a251823121305120321021a97296927697a192a172a121a0a98051a850a89184908484a190a140a1a081)) = box17503_4_gram58_run0 := by decide +kernel

private def box17503_4_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram58_run0.bind (run row17503Orientation.signs 8 0xa852a271a251823121305120321021a97296927697a192a172a121a0a980))).map Grid.toRows)
private def box17503_4_gram58_run8 : Option (Grid 11) := box17503_4_gram58_run8Rows.map Grid.ofRows
private theorem box17503_4_gram58_run8_eq : (box17503_4_gram58_run0.bind (run row17503Orientation.signs 8 0xa852a271a251823121305120321021a97296927697a192a172a121a0a980)) = box17503_4_gram58_run8 := by decide +kernel

private def box17503_4_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram58_run8.bind (run row17503Orientation.signs 7 0xa852a271a2518231213051203210))).map Grid.toRows)
private def box17503_4_gram58_run16 : Option (Grid 11) := box17503_4_gram58_run16Rows.map Grid.ofRows
private theorem box17503_4_gram58_run16_eq : (box17503_4_gram58_run8.bind (run row17503Orientation.signs 7 0xa852a271a2518231213051203210)) = box17503_4_gram58_run16 := by decide +kernel

private theorem box17503_4_gram58_run : box17503_4_gram56_right.bind (run row17503Orientation.signs 23 0xa852a271a251823121305120321021a97296927697a192a172a121a0a98051a850a89184908484a190a140a1a081) = box17503_4_gram58_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa852a271a251823121305120321021a97296927697a192a172a121a0a98051a850a89184908484a190a140a1a081 box17503_4_gram58_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa852a271a251823121305120321021a97296927697a192a172a121a0a980 box17503_4_gram58_run8_eq (box17503_4_gram58_run16_eq))

def box17503_4_gram58 : Tree 11 := .close 23 0xa852a271a251823121305120321021a97296927697a192a172a121a0a98051a850a89184908484a190a140a1a081
private theorem box17503_4_gram58_checked : box17503_4_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram56_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram58_run (by decide +kernel)

def box17503_4_gram56 : Tree 11 := .split 17 0x9052a041403150a8927697a14381a04190414031a984918484a14381a08184318031 1 10 (29759997443728) box17503_4_gram57 box17503_4_gram58
private theorem box17503_4_gram56_checked : box17503_4_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram50_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram56_run box17503_4_gram56_left_eq box17503_4_gram56_right_eq box17503_4_gram57_checked box17503_4_gram58_checked

def box17503_4_gram50 : Tree 11 := .split 4 0xa28572a182a5a285 1 8 (171556306646228) box17503_4_gram51 box17503_4_gram56
private theorem box17503_4_gram50_checked : box17503_4_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram46_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram50_run box17503_4_gram50_left_eq box17503_4_gram50_right_eq box17503_4_gram51_checked box17503_4_gram56_checked

def box17503_4_gram46 : Tree 11 := .split 1 0x72a1 8 10 (-170735203596236) box17503_4_gram47 box17503_4_gram50
private theorem box17503_4_gram46_checked : box17503_4_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram38_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram46_run box17503_4_gram46_left_eq box17503_4_gram46_right_eq box17503_4_gram47_checked box17503_4_gram50_checked

def box17503_4_gram38 : Tree 11 := .split 1 0x8431 1 10 (16944069611682) box17503_4_gram39 box17503_4_gram46
private theorem box17503_4_gram38_checked : box17503_4_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram38_run box17503_4_gram38_left_eq box17503_4_gram38_right_eq box17503_4_gram39_checked box17503_4_gram46_checked

def box17503_4_gram26 : Tree 11 := .split 16 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a28584a1 1 8 (146745554032128) box17503_4_gram27 box17503_4_gram38
theorem box17503_4_gram26_checked : box17503_4_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram26_run box17503_4_gram26_left_eq box17503_4_gram26_right_eq box17503_4_gram27_checked box17503_4_gram38_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
