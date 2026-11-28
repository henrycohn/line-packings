module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram25_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_5_gram26_run0 : Option (Grid 11) := box17503_5_gram26_run0Rows.map Grid.ofRows
private theorem box17503_5_gram26_run0_eq : (box17503_5_gram25_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5)) = box17503_5_gram26_run0 := by decide +kernel

private theorem box17503_5_gram26_run : box17503_5_gram25_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5) = box17503_5_gram26_run0 :=
  box17503_5_gram26_run0_eq

private def box17503_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram26_run0 0 0 1 8 (147342032273129) false).map Grid.toRows)
private def box17503_5_gram26_left : Option (Grid 11) := box17503_5_gram26_leftRows.map Grid.ofRows
private theorem box17503_5_gram26_left_eq : splitChild? row17503Orientation.signs box17503_5_gram26_run0 0 0 1 8 (147342032273129) false = box17503_5_gram26_left := by decide +kernel

private def box17503_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram26_run0 0 0 1 8 (147342032273129) true).map Grid.toRows)
private def box17503_5_gram26_right : Option (Grid 11) := box17503_5_gram26_rightRows.map Grid.ofRows
private theorem box17503_5_gram26_right_eq : splitChild? row17503Orientation.signs box17503_5_gram26_run0 0 0 1 8 (147342032273129) true = box17503_5_gram26_right := by decide +kernel

private theorem box17503_5_gram27_run : box17503_5_gram26_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram26_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram26_left

private def box17503_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram26_left 0 0 1 10 (18046266511059) false).map Grid.toRows)
private def box17503_5_gram27_left : Option (Grid 11) := box17503_5_gram27_leftRows.map Grid.ofRows
private theorem box17503_5_gram27_left_eq : splitChild? row17503Orientation.signs box17503_5_gram26_left 0 0 1 10 (18046266511059) false = box17503_5_gram27_left := by decide +kernel

private def box17503_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram26_left 0 0 1 10 (18046266511059) true).map Grid.toRows)
private def box17503_5_gram27_right : Option (Grid 11) := box17503_5_gram27_rightRows.map Grid.ofRows
private theorem box17503_5_gram27_right_eq : splitChild? row17503Orientation.signs box17503_5_gram26_left 0 0 1 10 (18046266511059) true = box17503_5_gram27_right := by decide +kernel

private def box17503_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram27_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_5_gram28_run0 : Option (Grid 11) := box17503_5_gram28_run0Rows.map Grid.ofRows
private theorem box17503_5_gram28_run0_eq : (box17503_5_gram27_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_5_gram28_run0 := by decide +kernel

private theorem box17503_5_gram28_run : box17503_5_gram27_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_5_gram28_run0 :=
  box17503_5_gram28_run0_eq

private def box17503_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram28_run0 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram28_left : Option (Grid 11) := box17503_5_gram28_leftRows.map Grid.ofRows
private theorem box17503_5_gram28_left_eq : splitChild? row17503Orientation.signs box17503_5_gram28_run0 0 0 8 10 (-171261116067001) false = box17503_5_gram28_left := by decide +kernel

private def box17503_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram28_run0 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram28_right : Option (Grid 11) := box17503_5_gram28_rightRows.map Grid.ofRows
private theorem box17503_5_gram28_right_eq : splitChild? row17503Orientation.signs box17503_5_gram28_run0 0 0 8 10 (-171261116067001) true = box17503_5_gram28_right := by decide +kernel

private def box17503_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram28_left.bind (run row17503Orientation.signs 8 0x312021a932a882a5a28582a1a381a34182312130321021a9927697a14381a98484a1))).map Grid.toRows)
private def box17503_5_gram29_run0 : Option (Grid 11) := box17503_5_gram29_run0Rows.map Grid.ofRows
private theorem box17503_5_gram29_run0_eq : (box17503_5_gram28_left.bind (run row17503Orientation.signs 8 0x312021a932a882a5a28582a1a381a34182312130321021a9927697a14381a98484a1)) = box17503_5_gram29_run0 := by decide +kernel

private def box17503_5_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram29_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a5a28582a1a381a3418231))).map Grid.toRows)
private def box17503_5_gram29_run8 : Option (Grid 11) := box17503_5_gram29_run8Rows.map Grid.ofRows
private theorem box17503_5_gram29_run8_eq : (box17503_5_gram29_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a5a28582a1a381a3418231)) = box17503_5_gram29_run8 := by decide +kernel

private def box17503_5_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram29_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_5_gram29_run16 : Option (Grid 11) := box17503_5_gram29_run16Rows.map Grid.ofRows
private theorem box17503_5_gram29_run16_eq : (box17503_5_gram29_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_5_gram29_run16 := by decide +kernel

private theorem box17503_5_gram29_run : box17503_5_gram28_left.bind (run row17503Orientation.signs 17 0x312021a932a882a5a28582a1a381a34182312130321021a9927697a14381a98484a1) = box17503_5_gram29_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312021a932a882a5a28582a1a381a34182312130321021a9927697a14381a98484a1 box17503_5_gram29_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a932a882a5a28582a1a381a3418231 box17503_5_gram29_run8_eq (box17503_5_gram29_run16_eq))

def box17503_5_gram29 : Tree 11 := .close 17 0x312021a932a882a5a28582a1a381a34182312130321021a9927697a14381a98484a1
private theorem box17503_5_gram29_checked : box17503_5_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram29_run (by decide +kernel)

private def box17503_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram28_right.bind (run row17503Orientation.signs 8 0x81322130321032a821a8a38782a5a285817387a182a1))).map Grid.toRows)
private def box17503_5_gram30_run0 : Option (Grid 11) := box17503_5_gram30_run0Rows.map Grid.ofRows
private theorem box17503_5_gram30_run0_eq : (box17503_5_gram28_right.bind (run row17503Orientation.signs 8 0x81322130321032a821a8a38782a5a285817387a182a1)) = box17503_5_gram30_run0 := by decide +kernel

private def box17503_5_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram30_run0.bind (run row17503Orientation.signs 3 0x813221303210))).map Grid.toRows)
private def box17503_5_gram30_run8 : Option (Grid 11) := box17503_5_gram30_run8Rows.map Grid.ofRows
private theorem box17503_5_gram30_run8_eq : (box17503_5_gram30_run0.bind (run row17503Orientation.signs 3 0x813221303210)) = box17503_5_gram30_run8 := by decide +kernel

private theorem box17503_5_gram30_run : box17503_5_gram28_right.bind (run row17503Orientation.signs 11 0x81322130321032a821a8a38782a5a285817387a182a1) = box17503_5_gram30_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x81322130321032a821a8a38782a5a285817387a182a1 box17503_5_gram30_run0_eq (box17503_5_gram30_run8_eq)

def box17503_5_gram30 : Tree 11 := .close 11 0x81322130321032a821a8a38782a5a285817387a182a1
private theorem box17503_5_gram30_checked : box17503_5_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram30_run (by decide +kernel)

def box17503_5_gram28 : Tree 11 := .split 1 0x72a1 8 10 (-171261116067001) box17503_5_gram29 box17503_5_gram30
private theorem box17503_5_gram28_checked : box17503_5_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram28_run box17503_5_gram28_left_eq box17503_5_gram28_right_eq box17503_5_gram29_checked box17503_5_gram30_checked

private def box17503_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram27_right.bind (run row17503Orientation.signs 4 0xa341438184a172a1))).map Grid.toRows)
private def box17503_5_gram31_run0 : Option (Grid 11) := box17503_5_gram31_run0Rows.map Grid.ofRows
private theorem box17503_5_gram31_run0_eq : (box17503_5_gram27_right.bind (run row17503Orientation.signs 4 0xa341438184a172a1)) = box17503_5_gram31_run0 := by decide +kernel

private theorem box17503_5_gram31_run : box17503_5_gram27_right.bind (run row17503Orientation.signs 4 0xa341438184a172a1) = box17503_5_gram31_run0 :=
  box17503_5_gram31_run0_eq

private def box17503_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram31_run0 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram31_left : Option (Grid 11) := box17503_5_gram31_leftRows.map Grid.ofRows
private theorem box17503_5_gram31_left_eq : splitChild? row17503Orientation.signs box17503_5_gram31_run0 0 0 8 10 (-171261116067001) false = box17503_5_gram31_left := by decide +kernel

private def box17503_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram31_run0 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram31_right : Option (Grid 11) := box17503_5_gram31_rightRows.map Grid.ofRows
private theorem box17503_5_gram31_right_eq : splitChild? row17503Orientation.signs box17503_5_gram31_run0 0 0 8 10 (-171261116067001) true = box17503_5_gram31_right := by decide +kernel

private def box17503_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram31_left.bind (run row17503Orientation.signs 3 0xa04140319184))).map Grid.toRows)
private def box17503_5_gram32_run0 : Option (Grid 11) := box17503_5_gram32_run0Rows.map Grid.ofRows
private theorem box17503_5_gram32_run0_eq : (box17503_5_gram31_left.bind (run row17503Orientation.signs 3 0xa04140319184)) = box17503_5_gram32_run0 := by decide +kernel

private theorem box17503_5_gram32_run : box17503_5_gram31_left.bind (run row17503Orientation.signs 3 0xa04140319184) = box17503_5_gram32_run0 :=
  box17503_5_gram32_run0_eq

private def box17503_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram32_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram32_left : Option (Grid 11) := box17503_5_gram32_leftRows.map Grid.ofRows
private theorem box17503_5_gram32_left_eq : splitChild? row17503Orientation.signs box17503_5_gram32_run0 0 0 1 8 (122614586246532) false = box17503_5_gram32_left := by decide +kernel

private def box17503_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram32_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram32_right : Option (Grid 11) := box17503_5_gram32_rightRows.map Grid.ofRows
private theorem box17503_5_gram32_right_eq : splitChild? row17503Orientation.signs box17503_5_gram32_run0 0 0 1 8 (122614586246532) true = box17503_5_gram32_right := by decide +kernel

private def box17503_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram32_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172812180a984918487a184a18031))).map Grid.toRows)
private def box17503_5_gram33_run0 : Option (Grid 11) := box17503_5_gram33_run0Rows.map Grid.ofRows
private theorem box17503_5_gram33_run0_eq : (box17503_5_gram32_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172812180a984918487a184a18031)) = box17503_5_gram33_run0 := by decide +kernel

private def box17503_5_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram33_run0.bind (run row17503Orientation.signs 3 0x9276976297a1))).map Grid.toRows)
private def box17503_5_gram33_run8 : Option (Grid 11) := box17503_5_gram33_run8Rows.map Grid.ofRows
private theorem box17503_5_gram33_run8_eq : (box17503_5_gram33_run0.bind (run row17503Orientation.signs 3 0x9276976297a1)) = box17503_5_gram33_run8 := by decide +kernel

private theorem box17503_5_gram33_run : box17503_5_gram32_left.bind (run row17503Orientation.signs 11 0x9276976297a192a172812180a984918487a184a18031) = box17503_5_gram33_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9276976297a192a172812180a984918487a184a18031 box17503_5_gram33_run0_eq (box17503_5_gram33_run8_eq)

def box17503_5_gram33 : Tree 11 := .close 11 0x9276976297a192a172812180a984918487a184a18031
private theorem box17503_5_gram33_checked : box17503_5_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram33_run (by decide +kernel)

private def box17503_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram32_right.bind (run row17503Orientation.signs 8 0x9052927697a1a98090a1a980905250a892769184908397a184a1a9819381a0818031))).map Grid.toRows)
private def box17503_5_gram34_run0 : Option (Grid 11) := box17503_5_gram34_run0Rows.map Grid.ofRows
private theorem box17503_5_gram34_run0_eq : (box17503_5_gram32_right.bind (run row17503Orientation.signs 8 0x9052927697a1a98090a1a980905250a892769184908397a184a1a9819381a0818031)) = box17503_5_gram34_run0 := by decide +kernel

private def box17503_5_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram34_run0.bind (run row17503Orientation.signs 8 0x9052927697a1a98090a1a980905250a89276))).map Grid.toRows)
private def box17503_5_gram34_run8 : Option (Grid 11) := box17503_5_gram34_run8Rows.map Grid.ofRows
private theorem box17503_5_gram34_run8_eq : (box17503_5_gram34_run0.bind (run row17503Orientation.signs 8 0x9052927697a1a98090a1a980905250a89276)) = box17503_5_gram34_run8 := by decide +kernel

private def box17503_5_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram34_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_5_gram34_run16 : Option (Grid 11) := box17503_5_gram34_run16Rows.map Grid.ofRows
private theorem box17503_5_gram34_run16_eq : (box17503_5_gram34_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_5_gram34_run16 := by decide +kernel

private theorem box17503_5_gram34_run : box17503_5_gram32_right.bind (run row17503Orientation.signs 17 0x9052927697a1a98090a1a980905250a892769184908397a184a1a9819381a0818031) = box17503_5_gram34_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9052927697a1a98090a1a980905250a892769184908397a184a1a9819381a0818031 box17503_5_gram34_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9052927697a1a98090a1a980905250a89276 box17503_5_gram34_run8_eq (box17503_5_gram34_run16_eq))

private def box17503_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram34_run16 0 0 1 10 (30814170640721) false).map Grid.toRows)
private def box17503_5_gram34_left : Option (Grid 11) := box17503_5_gram34_leftRows.map Grid.ofRows
private theorem box17503_5_gram34_left_eq : splitChild? row17503Orientation.signs box17503_5_gram34_run16 0 0 1 10 (30814170640721) false = box17503_5_gram34_left := by decide +kernel

private def box17503_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram34_run16 0 0 1 10 (30814170640721) true).map Grid.toRows)
private def box17503_5_gram34_right : Option (Grid 11) := box17503_5_gram34_rightRows.map Grid.ofRows
private theorem box17503_5_gram34_right_eq : splitChild? row17503Orientation.signs box17503_5_gram34_run16 0 0 1 10 (30814170640721) true = box17503_5_gram34_right := by decide +kernel

private def box17503_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram34_left.bind (run row17503Orientation.signs 8 0xa152a291a9802180823021305120321021a951a850a892769184908497a184a172a1a081a980))).map Grid.toRows)
private def box17503_5_gram35_run0 : Option (Grid 11) := box17503_5_gram35_run0Rows.map Grid.ofRows
private theorem box17503_5_gram35_run0_eq : (box17503_5_gram34_left.bind (run row17503Orientation.signs 8 0xa152a291a9802180823021305120321021a951a850a892769184908497a184a172a1a081a980)) = box17503_5_gram35_run0 := by decide +kernel

private def box17503_5_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram35_run0.bind (run row17503Orientation.signs 8 0xa152a291a9802180823021305120321021a951a850a8))).map Grid.toRows)
private def box17503_5_gram35_run8 : Option (Grid 11) := box17503_5_gram35_run8Rows.map Grid.ofRows
private theorem box17503_5_gram35_run8_eq : (box17503_5_gram35_run0.bind (run row17503Orientation.signs 8 0xa152a291a9802180823021305120321021a951a850a8)) = box17503_5_gram35_run8 := by decide +kernel

private def box17503_5_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram35_run8.bind (run row17503Orientation.signs 3 0xa152a291a980))).map Grid.toRows)
private def box17503_5_gram35_run16 : Option (Grid 11) := box17503_5_gram35_run16Rows.map Grid.ofRows
private theorem box17503_5_gram35_run16_eq : (box17503_5_gram35_run8.bind (run row17503Orientation.signs 3 0xa152a291a980)) = box17503_5_gram35_run16 := by decide +kernel

private theorem box17503_5_gram35_run : box17503_5_gram34_left.bind (run row17503Orientation.signs 19 0xa152a291a9802180823021305120321021a951a850a892769184908497a184a172a1a081a980) = box17503_5_gram35_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa152a291a9802180823021305120321021a951a850a892769184908497a184a172a1a081a980 box17503_5_gram35_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa152a291a9802180823021305120321021a951a850a8 box17503_5_gram35_run8_eq (box17503_5_gram35_run16_eq))

def box17503_5_gram35 : Tree 11 := .close 19 0xa152a291a9802180823021305120321021a951a850a892769184908497a184a172a1a081a980
private theorem box17503_5_gram35_checked : box17503_5_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram35_run (by decide +kernel)

private def box17503_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram34_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9802130321021a99276918497a184a172a1a081a980))).map Grid.toRows)
private def box17503_5_gram36_run0 : Option (Grid 11) := box17503_5_gram36_run0Rows.map Grid.ofRows
private theorem box17503_5_gram36_run0_eq : (box17503_5_gram34_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9802130321021a99276918497a184a172a1a081a980)) = box17503_5_gram36_run0 := by decide +kernel

private def box17503_5_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram36_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a98021303210))).map Grid.toRows)
private def box17503_5_gram36_run8 : Option (Grid 11) := box17503_5_gram36_run8Rows.map Grid.ofRows
private theorem box17503_5_gram36_run8_eq : (box17503_5_gram36_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a98021303210)) = box17503_5_gram36_run8 := by decide +kernel

private def box17503_5_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram36_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_5_gram36_run16 : Option (Grid 11) := box17503_5_gram36_run16Rows.map Grid.ofRows
private theorem box17503_5_gram36_run16_eq : (box17503_5_gram36_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_5_gram36_run16 := by decide +kernel

private theorem box17503_5_gram36_run : box17503_5_gram34_right.bind (run row17503Orientation.signs 17 0x21a77296a28597a192a18231a9802130321021a99276918497a184a172a1a081a980) = box17503_5_gram36_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28597a192a18231a9802130321021a99276918497a184a172a1a081a980 box17503_5_gram36_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28597a192a18231a98021303210 box17503_5_gram36_run8_eq (box17503_5_gram36_run16_eq))

def box17503_5_gram36 : Tree 11 := .close 17 0x21a77296a28597a192a18231a9802130321021a99276918497a184a172a1a081a980
private theorem box17503_5_gram36_checked : box17503_5_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram36_run (by decide +kernel)

def box17503_5_gram34 : Tree 11 := .split 17 0x9052927697a1a98090a1a980905250a892769184908397a184a1a9819381a0818031 1 10 (30814170640721) box17503_5_gram35 box17503_5_gram36
private theorem box17503_5_gram34_checked : box17503_5_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram34_run box17503_5_gram34_left_eq box17503_5_gram34_right_eq box17503_5_gram35_checked box17503_5_gram36_checked

def box17503_5_gram32 : Tree 11 := .split 3 0xa04140319184 1 8 (122614586246532) box17503_5_gram33 box17503_5_gram34
private theorem box17503_5_gram32_checked : box17503_5_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram32_run box17503_5_gram32_left_eq box17503_5_gram32_right_eq box17503_5_gram33_checked box17503_5_gram34_checked

private def box17503_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram31_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_5_gram37_run0 : Option (Grid 11) := box17503_5_gram37_run0Rows.map Grid.ofRows
private theorem box17503_5_gram37_run0_eq : (box17503_5_gram31_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_5_gram37_run0 := by decide +kernel

private theorem box17503_5_gram37_run : box17503_5_gram31_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_5_gram37_run0 :=
  box17503_5_gram37_run0_eq

private def box17503_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram37_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram37_left : Option (Grid 11) := box17503_5_gram37_leftRows.map Grid.ofRows
private theorem box17503_5_gram37_left_eq : splitChild? row17503Orientation.signs box17503_5_gram37_run0 0 0 1 8 (122614586246532) false = box17503_5_gram37_left := by decide +kernel

private def box17503_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram37_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram37_right : Option (Grid 11) := box17503_5_gram37_rightRows.map Grid.ofRows
private theorem box17503_5_gram37_right_eq : splitChild? row17503Orientation.signs box17503_5_gram37_run0 0 0 1 8 (122614586246532) true = box17503_5_gram37_right := by decide +kernel

private def box17503_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram37_left.bind (run row17503Orientation.signs 7 0x312032a821a882a5a28582a1a381))).map Grid.toRows)
private def box17503_5_gram38_run0 : Option (Grid 11) := box17503_5_gram38_run0Rows.map Grid.ofRows
private theorem box17503_5_gram38_run0_eq : (box17503_5_gram37_left.bind (run row17503Orientation.signs 7 0x312032a821a882a5a28582a1a381)) = box17503_5_gram38_run0 := by decide +kernel

private theorem box17503_5_gram38_run : box17503_5_gram37_left.bind (run row17503Orientation.signs 7 0x312032a821a882a5a28582a1a381) = box17503_5_gram38_run0 :=
  box17503_5_gram38_run0_eq

def box17503_5_gram38 : Tree 11 := .close 7 0x312032a821a882a5a28582a1a381
private theorem box17503_5_gram38_checked : box17503_5_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram38_run (by decide +kernel)

private def box17503_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram37_right.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a28582a172a19781a2515187718387a175a175a851a8918487a3518384a1a981a3818031))).map Grid.toRows)
private def box17503_5_gram39_run0 : Option (Grid 11) := box17503_5_gram39_run0Rows.map Grid.ofRows
private theorem box17503_5_gram39_run0_eq : (box17503_5_gram37_right.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a28582a172a19781a2515187718387a175a175a851a8918487a3518384a1a981a3818031)) = box17503_5_gram39_run0 := by decide +kernel

private def box17503_5_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram39_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a28582a172a19781a2515187718387a175a175a8))).map Grid.toRows)
private def box17503_5_gram39_run8 : Option (Grid 11) := box17503_5_gram39_run8Rows.map Grid.ofRows
private theorem box17503_5_gram39_run8_eq : (box17503_5_gram39_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a28582a172a19781a2515187718387a175a175a8)) = box17503_5_gram39_run8 := by decide +kernel

private def box17503_5_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram39_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a28582a1))).map Grid.toRows)
private def box17503_5_gram39_run16 : Option (Grid 11) := box17503_5_gram39_run16Rows.map Grid.ofRows
private theorem box17503_5_gram39_run16_eq : (box17503_5_gram39_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a28582a1)) = box17503_5_gram39_run16 := by decide +kernel

private def box17503_5_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram39_run16.bind (run row17503Orientation.signs 1 0x8021))).map Grid.toRows)
private def box17503_5_gram39_run24 : Option (Grid 11) := box17503_5_gram39_run24Rows.map Grid.ofRows
private theorem box17503_5_gram39_run24_eq : (box17503_5_gram39_run16.bind (run row17503Orientation.signs 1 0x8021)) = box17503_5_gram39_run24 := by decide +kernel

private theorem box17503_5_gram39_run : box17503_5_gram37_right.bind (run row17503Orientation.signs 25 0x8021218021308210321021a99276a28582a172a19781a2515187718387a175a175a851a8918487a3518384a1a981a3818031) = box17503_5_gram39_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8021218021308210321021a99276a28582a172a19781a2515187718387a175a175a851a8918487a3518384a1a981a3818031 box17503_5_gram39_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8021218021308210321021a99276a28582a172a19781a2515187718387a175a175a8 box17503_5_gram39_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8021218021308210321021a99276a28582a1 box17503_5_gram39_run16_eq (box17503_5_gram39_run24_eq)))

def box17503_5_gram39 : Tree 11 := .close 25 0x8021218021308210321021a99276a28582a172a19781a2515187718387a175a175a851a8918487a3518384a1a981a3818031
private theorem box17503_5_gram39_checked : box17503_5_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram39_run (by decide +kernel)

def box17503_5_gram37 : Tree 11 := .split 1 0x53a8 1 8 (122614586246532) box17503_5_gram38 box17503_5_gram39
private theorem box17503_5_gram37_checked : box17503_5_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram37_run box17503_5_gram37_left_eq box17503_5_gram37_right_eq box17503_5_gram38_checked box17503_5_gram39_checked

def box17503_5_gram31 : Tree 11 := .split 4 0xa341438184a172a1 8 10 (-171261116067001) box17503_5_gram32 box17503_5_gram37
private theorem box17503_5_gram31_checked : box17503_5_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram31_run box17503_5_gram31_left_eq box17503_5_gram31_right_eq box17503_5_gram32_checked box17503_5_gram37_checked

def box17503_5_gram27 : Tree 11 := .split 0 0x0 1 10 (18046266511059) box17503_5_gram28 box17503_5_gram31
private theorem box17503_5_gram27_checked : box17503_5_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram27_run box17503_5_gram27_left_eq box17503_5_gram27_right_eq box17503_5_gram28_checked box17503_5_gram31_checked

private def box17503_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram26_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_5_gram40_run0 : Option (Grid 11) := box17503_5_gram40_run0Rows.map Grid.ofRows
private theorem box17503_5_gram40_run0_eq : (box17503_5_gram26_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram40_run0 := by decide +kernel

private theorem box17503_5_gram40_run : box17503_5_gram26_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram40_run0 :=
  box17503_5_gram40_run0_eq

private def box17503_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram40_run0 0 0 1 10 (18046266511059) false).map Grid.toRows)
private def box17503_5_gram40_left : Option (Grid 11) := box17503_5_gram40_leftRows.map Grid.ofRows
private theorem box17503_5_gram40_left_eq : splitChild? row17503Orientation.signs box17503_5_gram40_run0 0 0 1 10 (18046266511059) false = box17503_5_gram40_left := by decide +kernel

private def box17503_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram40_run0 0 0 1 10 (18046266511059) true).map Grid.toRows)
private def box17503_5_gram40_right : Option (Grid 11) := box17503_5_gram40_rightRows.map Grid.ofRows
private theorem box17503_5_gram40_right_eq : splitChild? row17503Orientation.signs box17503_5_gram40_run0 0 0 1 10 (18046266511059) true = box17503_5_gram40_right := by decide +kernel

private def box17503_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram40_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_5_gram41_run0 : Option (Grid 11) := box17503_5_gram41_run0Rows.map Grid.ofRows
private theorem box17503_5_gram41_run0_eq : (box17503_5_gram40_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_5_gram41_run0 := by decide +kernel

private theorem box17503_5_gram41_run : box17503_5_gram40_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_5_gram41_run0 :=
  box17503_5_gram41_run0_eq

private def box17503_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram41_run0 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram41_left : Option (Grid 11) := box17503_5_gram41_leftRows.map Grid.ofRows
private theorem box17503_5_gram41_left_eq : splitChild? row17503Orientation.signs box17503_5_gram41_run0 0 0 8 10 (-171261116067001) false = box17503_5_gram41_left := by decide +kernel

private def box17503_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram41_run0 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram41_right : Option (Grid 11) := box17503_5_gram41_rightRows.map Grid.ofRows
private theorem box17503_5_gram41_right_eq : splitChild? row17503Orientation.signs box17503_5_gram41_run0 0 0 8 10 (-171261116067001) true = box17503_5_gram41_right := by decide +kernel

private def box17503_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram41_left.bind (run row17503Orientation.signs 8 0xa852a271823172312130321021a99276a28572a182312130321021a9927672a12130321021a9927697a1a98484a1))).map Grid.toRows)
private def box17503_5_gram42_run0 : Option (Grid 11) := box17503_5_gram42_run0Rows.map Grid.ofRows
private theorem box17503_5_gram42_run0_eq : (box17503_5_gram41_left.bind (run row17503Orientation.signs 8 0xa852a271823172312130321021a99276a28572a182312130321021a9927672a12130321021a9927697a1a98484a1)) = box17503_5_gram42_run0 := by decide +kernel

private def box17503_5_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram42_run0.bind (run row17503Orientation.signs 8 0xa852a271823172312130321021a99276a28572a182312130321021a99276))).map Grid.toRows)
private def box17503_5_gram42_run8 : Option (Grid 11) := box17503_5_gram42_run8Rows.map Grid.ofRows
private theorem box17503_5_gram42_run8_eq : (box17503_5_gram42_run0.bind (run row17503Orientation.signs 8 0xa852a271823172312130321021a99276a28572a182312130321021a99276)) = box17503_5_gram42_run8 := by decide +kernel

private def box17503_5_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram42_run8.bind (run row17503Orientation.signs 7 0xa852a271823172312130321021a9))).map Grid.toRows)
private def box17503_5_gram42_run16 : Option (Grid 11) := box17503_5_gram42_run16Rows.map Grid.ofRows
private theorem box17503_5_gram42_run16_eq : (box17503_5_gram42_run8.bind (run row17503Orientation.signs 7 0xa852a271823172312130321021a9)) = box17503_5_gram42_run16 := by decide +kernel

private theorem box17503_5_gram42_run : box17503_5_gram41_left.bind (run row17503Orientation.signs 23 0xa852a271823172312130321021a99276a28572a182312130321021a9927672a12130321021a9927697a1a98484a1) = box17503_5_gram42_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa852a271823172312130321021a99276a28572a182312130321021a9927672a12130321021a9927697a1a98484a1 box17503_5_gram42_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa852a271823172312130321021a99276a28572a182312130321021a99276 box17503_5_gram42_run8_eq (box17503_5_gram42_run16_eq))

def box17503_5_gram42 : Tree 11 := .close 23 0xa852a271823172312130321021a99276a28572a182312130321021a9927672a12130321021a9927697a1a98484a1
private theorem box17503_5_gram42_checked : box17503_5_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram42_run (by decide +kernel)

private def box17503_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram41_right.bind (run row17503Orientation.signs 8 0x75a1a3415183438175a853a851a884a1))).map Grid.toRows)
private def box17503_5_gram43_run0 : Option (Grid 11) := box17503_5_gram43_run0Rows.map Grid.ofRows
private theorem box17503_5_gram43_run0_eq : (box17503_5_gram41_right.bind (run row17503Orientation.signs 8 0x75a1a3415183438175a853a851a884a1)) = box17503_5_gram43_run0 := by decide +kernel

private theorem box17503_5_gram43_run : box17503_5_gram41_right.bind (run row17503Orientation.signs 8 0x75a1a3415183438175a853a851a884a1) = box17503_5_gram43_run0 :=
  box17503_5_gram43_run0_eq

private def box17503_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram43_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram43_left : Option (Grid 11) := box17503_5_gram43_leftRows.map Grid.ofRows
private theorem box17503_5_gram43_left_eq : splitChild? row17503Orientation.signs box17503_5_gram43_run0 0 0 1 8 (172069478299726) false = box17503_5_gram43_left := by decide +kernel

private def box17503_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram43_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram43_right : Option (Grid 11) := box17503_5_gram43_rightRows.map Grid.ofRows
private theorem box17503_5_gram43_right_eq : splitChild? row17503Orientation.signs box17503_5_gram43_run0 0 0 1 8 (172069478299726) true = box17503_5_gram43_right := by decide +kernel

private def box17503_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram43_left.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230a210321021a9927682a5a07397a172a19781a251a04140315187708387a175a143815187a984918487a3518384a1a3818031))).map Grid.toRows)
private def box17503_5_gram44_run0 : Option (Grid 11) := box17503_5_gram44_run0Rows.map Grid.ofRows
private theorem box17503_5_gram44_run0_eq : (box17503_5_gram43_left.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230a210321021a9927682a5a07397a172a19781a251a04140315187708387a175a143815187a984918487a3518384a1a3818031)) = box17503_5_gram44_run0 := by decide +kernel

private def box17503_5_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram44_run0.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230a210321021a9927682a5a07397a172a19781a251a04140315187708387a175a14381))).map Grid.toRows)
private def box17503_5_gram44_run8 : Option (Grid 11) := box17503_5_gram44_run8Rows.map Grid.ofRows
private theorem box17503_5_gram44_run8_eq : (box17503_5_gram44_run0.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230a210321021a9927682a5a07397a172a19781a251a04140315187708387a175a14381)) = box17503_5_gram44_run8 := by decide +kernel

private def box17503_5_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram44_run8.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230a210321021a9927682a5a07397a172a19781))).map Grid.toRows)
private def box17503_5_gram44_run16 : Option (Grid 11) := box17503_5_gram44_run16Rows.map Grid.ofRows
private theorem box17503_5_gram44_run16_eq : (box17503_5_gram44_run8.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230a210321021a9927682a5a07397a172a19781)) = box17503_5_gram44_run16 := by decide +kernel

private def box17503_5_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram44_run16.bind (run row17503Orientation.signs 6 0x802182a021a0a2808230a210))).map Grid.toRows)
private def box17503_5_gram44_run24 : Option (Grid 11) := box17503_5_gram44_run24Rows.map Grid.ofRows
private theorem box17503_5_gram44_run24_eq : (box17503_5_gram44_run16.bind (run row17503Orientation.signs 6 0x802182a021a0a2808230a210)) = box17503_5_gram44_run24 := by decide +kernel

private theorem box17503_5_gram44_run : box17503_5_gram43_left.bind (run row17503Orientation.signs 30 0x802182a021a0a2808230a210321021a9927682a5a07397a172a19781a251a04140315187708387a175a143815187a984918487a3518384a1a3818031) = box17503_5_gram44_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x802182a021a0a2808230a210321021a9927682a5a07397a172a19781a251a04140315187708387a175a143815187a984918487a3518384a1a3818031 box17503_5_gram44_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x802182a021a0a2808230a210321021a9927682a5a07397a172a19781a251a04140315187708387a175a14381 box17503_5_gram44_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x802182a021a0a2808230a210321021a9927682a5a07397a172a19781 box17503_5_gram44_run16_eq (box17503_5_gram44_run24_eq)))

def box17503_5_gram44 : Tree 11 := .close 30 0x802182a021a0a2808230a210321021a9927682a5a07397a172a19781a251a04140315187708387a175a143815187a984918487a3518384a1a3818031
private theorem box17503_5_gram44_checked : box17503_5_gram44.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram44_run (by decide +kernel)

private def box17503_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram43_right.bind (run row17503Orientation.signs 8 0xa07370a1a3109084a07350a2905290a170a140a1a04140315120a31050a89276a07350a297a170a14381a341a04190414031a984918484a14381a08184318031))).map Grid.toRows)
private def box17503_5_gram45_run0 : Option (Grid 11) := box17503_5_gram45_run0Rows.map Grid.ofRows
private theorem box17503_5_gram45_run0_eq : (box17503_5_gram43_right.bind (run row17503Orientation.signs 8 0xa07370a1a3109084a07350a2905290a170a140a1a04140315120a31050a89276a07350a297a170a14381a341a04190414031a984918484a14381a08184318031)) = box17503_5_gram45_run0 := by decide +kernel

private def box17503_5_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram45_run0.bind (run row17503Orientation.signs 8 0xa07370a1a3109084a07350a2905290a170a140a1a04140315120a31050a89276a07350a297a170a14381a341a0419041))).map Grid.toRows)
private def box17503_5_gram45_run8 : Option (Grid 11) := box17503_5_gram45_run8Rows.map Grid.ofRows
private theorem box17503_5_gram45_run8_eq : (box17503_5_gram45_run0.bind (run row17503Orientation.signs 8 0xa07370a1a3109084a07350a2905290a170a140a1a04140315120a31050a89276a07350a297a170a14381a341a0419041)) = box17503_5_gram45_run8 := by decide +kernel

private def box17503_5_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram45_run8.bind (run row17503Orientation.signs 8 0xa07370a1a3109084a07350a2905290a170a140a1a04140315120a31050a89276))).map Grid.toRows)
private def box17503_5_gram45_run16 : Option (Grid 11) := box17503_5_gram45_run16Rows.map Grid.ofRows
private theorem box17503_5_gram45_run16_eq : (box17503_5_gram45_run8.bind (run row17503Orientation.signs 8 0xa07370a1a3109084a07350a2905290a170a140a1a04140315120a31050a89276)) = box17503_5_gram45_run16 := by decide +kernel

private def box17503_5_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram45_run16.bind (run row17503Orientation.signs 8 0xa07370a1a3109084a07350a2905290a1))).map Grid.toRows)
private def box17503_5_gram45_run24 : Option (Grid 11) := box17503_5_gram45_run24Rows.map Grid.ofRows
private theorem box17503_5_gram45_run24_eq : (box17503_5_gram45_run16.bind (run row17503Orientation.signs 8 0xa07370a1a3109084a07350a2905290a1)) = box17503_5_gram45_run24 := by decide +kernel

private theorem box17503_5_gram45_run : box17503_5_gram43_right.bind (run row17503Orientation.signs 32 0xa07370a1a3109084a07350a2905290a170a140a1a04140315120a31050a89276a07350a297a170a14381a341a04190414031a984918484a14381a08184318031) = box17503_5_gram45_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa07370a1a3109084a07350a2905290a170a140a1a04140315120a31050a89276a07350a297a170a14381a341a04190414031a984918484a14381a08184318031 box17503_5_gram45_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa07370a1a3109084a07350a2905290a170a140a1a04140315120a31050a89276a07350a297a170a14381a341a0419041 box17503_5_gram45_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa07370a1a3109084a07350a2905290a170a140a1a04140315120a31050a89276 box17503_5_gram45_run16_eq (box17503_5_gram45_run24_eq)))

private def box17503_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram45_run24 0 0 8 10 (-158493211937339) false).map Grid.toRows)
private def box17503_5_gram45_left : Option (Grid 11) := box17503_5_gram45_leftRows.map Grid.ofRows
private theorem box17503_5_gram45_left_eq : splitChild? row17503Orientation.signs box17503_5_gram45_run24 0 0 8 10 (-158493211937339) false = box17503_5_gram45_left := by decide +kernel

private def box17503_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram45_run24 0 0 8 10 (-158493211937339) true).map Grid.toRows)
private def box17503_5_gram45_right : Option (Grid 11) := box17503_5_gram45_rightRows.map Grid.ofRows
private theorem box17503_5_gram45_right_eq : splitChild? row17503Orientation.signs box17503_5_gram45_run24 0 0 8 10 (-158493211937339) true = box17503_5_gram45_right := by decide +kernel

private def box17503_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram45_left.bind (run row17503Orientation.signs 8 0x9052953295a192a1a2515021958021305120321021a953a851a850a8927691a4a9849384908497a184a140a1438184a0a980))).map Grid.toRows)
private def box17503_5_gram46_run0 : Option (Grid 11) := box17503_5_gram46_run0Rows.map Grid.ofRows
private theorem box17503_5_gram46_run0_eq : (box17503_5_gram45_left.bind (run row17503Orientation.signs 8 0x9052953295a192a1a2515021958021305120321021a953a851a850a8927691a4a9849384908497a184a140a1438184a0a980)) = box17503_5_gram46_run0 := by decide +kernel

private def box17503_5_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram46_run0.bind (run row17503Orientation.signs 8 0x9052953295a192a1a2515021958021305120321021a953a851a850a8927691a4a984))).map Grid.toRows)
private def box17503_5_gram46_run8 : Option (Grid 11) := box17503_5_gram46_run8Rows.map Grid.ofRows
private theorem box17503_5_gram46_run8_eq : (box17503_5_gram46_run0.bind (run row17503Orientation.signs 8 0x9052953295a192a1a2515021958021305120321021a953a851a850a8927691a4a984)) = box17503_5_gram46_run8 := by decide +kernel

private def box17503_5_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram46_run8.bind (run row17503Orientation.signs 8 0x9052953295a192a1a2515021958021305120))).map Grid.toRows)
private def box17503_5_gram46_run16 : Option (Grid 11) := box17503_5_gram46_run16Rows.map Grid.ofRows
private theorem box17503_5_gram46_run16_eq : (box17503_5_gram46_run8.bind (run row17503Orientation.signs 8 0x9052953295a192a1a2515021958021305120)) = box17503_5_gram46_run16 := by decide +kernel

private def box17503_5_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram46_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_5_gram46_run24 : Option (Grid 11) := box17503_5_gram46_run24Rows.map Grid.ofRows
private theorem box17503_5_gram46_run24_eq : (box17503_5_gram46_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_5_gram46_run24 := by decide +kernel

private theorem box17503_5_gram46_run : box17503_5_gram45_left.bind (run row17503Orientation.signs 25 0x9052953295a192a1a2515021958021305120321021a953a851a850a8927691a4a9849384908497a184a140a1438184a0a980) = box17503_5_gram46_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9052953295a192a1a2515021958021305120321021a953a851a850a8927691a4a9849384908497a184a140a1438184a0a980 box17503_5_gram46_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9052953295a192a1a2515021958021305120321021a953a851a850a8927691a4a984 box17503_5_gram46_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9052953295a192a1a2515021958021305120 box17503_5_gram46_run16_eq (box17503_5_gram46_run24_eq)))

def box17503_5_gram46 : Tree 11 := .close 25 0x9052953295a192a1a2515021958021305120321021a953a851a850a8927691a4a9849384908497a184a140a1438184a0a980
private theorem box17503_5_gram46_checked : box17503_5_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram46_run (by decide +kernel)

private def box17503_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram45_right.bind (run row17503Orientation.signs 8 0xa21021a9927672a1a25121a051a8a083a381))).map Grid.toRows)
private def box17503_5_gram47_run0 : Option (Grid 11) := box17503_5_gram47_run0Rows.map Grid.ofRows
private theorem box17503_5_gram47_run0_eq : (box17503_5_gram45_right.bind (run row17503Orientation.signs 8 0xa21021a9927672a1a25121a051a8a083a381)) = box17503_5_gram47_run0 := by decide +kernel

private def box17503_5_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram47_run0.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_5_gram47_run8 : Option (Grid 11) := box17503_5_gram47_run8Rows.map Grid.ofRows
private theorem box17503_5_gram47_run8_eq : (box17503_5_gram47_run0.bind (run row17503Orientation.signs 1 0xa210)) = box17503_5_gram47_run8 := by decide +kernel

private theorem box17503_5_gram47_run : box17503_5_gram45_right.bind (run row17503Orientation.signs 9 0xa21021a9927672a1a25121a051a8a083a381) = box17503_5_gram47_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa21021a9927672a1a25121a051a8a083a381 box17503_5_gram47_run0_eq (box17503_5_gram47_run8_eq)

def box17503_5_gram47 : Tree 11 := .close 9 0xa21021a9927672a1a25121a051a8a083a381
private theorem box17503_5_gram47_checked : box17503_5_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram47_run (by decide +kernel)

def box17503_5_gram45 : Tree 11 := .split 32 0xa07370a1a3109084a07350a2905290a170a140a1a04140315120a31050a89276a07350a297a170a14381a341a04190414031a984918484a14381a08184318031 8 10 (-158493211937339) box17503_5_gram46 box17503_5_gram47
private theorem box17503_5_gram45_checked : box17503_5_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram43_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram45_run box17503_5_gram45_left_eq box17503_5_gram45_right_eq box17503_5_gram46_checked box17503_5_gram47_checked

def box17503_5_gram43 : Tree 11 := .split 8 0x75a1a3415183438175a853a851a884a1 1 8 (172069478299726) box17503_5_gram44 box17503_5_gram45
private theorem box17503_5_gram43_checked : box17503_5_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram43_run box17503_5_gram43_left_eq box17503_5_gram43_right_eq box17503_5_gram44_checked box17503_5_gram45_checked

def box17503_5_gram41 : Tree 11 := .split 1 0x72a1 8 10 (-171261116067001) box17503_5_gram42 box17503_5_gram43
private theorem box17503_5_gram41_checked : box17503_5_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram41_run box17503_5_gram41_left_eq box17503_5_gram41_right_eq box17503_5_gram42_checked box17503_5_gram43_checked

private def box17503_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram40_right.bind (run row17503Orientation.signs 2 0x84a172a1))).map Grid.toRows)
private def box17503_5_gram48_run0 : Option (Grid 11) := box17503_5_gram48_run0Rows.map Grid.ofRows
private theorem box17503_5_gram48_run0_eq : (box17503_5_gram40_right.bind (run row17503Orientation.signs 2 0x84a172a1)) = box17503_5_gram48_run0 := by decide +kernel

private theorem box17503_5_gram48_run : box17503_5_gram40_right.bind (run row17503Orientation.signs 2 0x84a172a1) = box17503_5_gram48_run0 :=
  box17503_5_gram48_run0_eq

private def box17503_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram48_run0 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram48_left : Option (Grid 11) := box17503_5_gram48_leftRows.map Grid.ofRows
private theorem box17503_5_gram48_left_eq : splitChild? row17503Orientation.signs box17503_5_gram48_run0 0 0 8 10 (-171261116067001) false = box17503_5_gram48_left := by decide +kernel

private def box17503_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram48_run0 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram48_right : Option (Grid 11) := box17503_5_gram48_rightRows.map Grid.ofRows
private theorem box17503_5_gram48_right_eq : splitChild? row17503Orientation.signs box17503_5_gram48_run0 0 0 8 10 (-171261116067001) true = box17503_5_gram48_right := by decide +kernel

private theorem box17503_5_gram49_run : box17503_5_gram48_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram48_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram48_left

private def box17503_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram48_left 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram49_left : Option (Grid 11) := box17503_5_gram49_leftRows.map Grid.ofRows
private theorem box17503_5_gram49_left_eq : splitChild? row17503Orientation.signs box17503_5_gram48_left 0 0 1 8 (172069478299726) false = box17503_5_gram49_left := by decide +kernel

private def box17503_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram48_left 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram49_right : Option (Grid 11) := box17503_5_gram49_rightRows.map Grid.ofRows
private theorem box17503_5_gram49_right_eq : splitChild? row17503Orientation.signs box17503_5_gram48_left 0 0 1 8 (172069478299726) true = box17503_5_gram49_right := by decide +kernel

private def box17503_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram49_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a1a98090a1a04190414031a984918484a14381a0818031))).map Grid.toRows)
private def box17503_5_gram50_run0 : Option (Grid 11) := box17503_5_gram50_run0Rows.map Grid.ofRows
private theorem box17503_5_gram50_run0_eq : (box17503_5_gram49_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a1a98090a1a04190414031a984918484a14381a0818031)) = box17503_5_gram50_run0 := by decide +kernel

private def box17503_5_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram50_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a1a98090a1a041))).map Grid.toRows)
private def box17503_5_gram50_run8 : Option (Grid 11) := box17503_5_gram50_run8Rows.map Grid.ofRows
private theorem box17503_5_gram50_run8_eq : (box17503_5_gram50_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a1a98090a1a041)) = box17503_5_gram50_run8 := by decide +kernel

private def box17503_5_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram50_run8.bind (run row17503Orientation.signs 5 0x21a77296a28592a18231))).map Grid.toRows)
private def box17503_5_gram50_run16 : Option (Grid 11) := box17503_5_gram50_run16Rows.map Grid.ofRows
private theorem box17503_5_gram50_run16_eq : (box17503_5_gram50_run8.bind (run row17503Orientation.signs 5 0x21a77296a28592a18231)) = box17503_5_gram50_run16 := by decide +kernel

private theorem box17503_5_gram50_run : box17503_5_gram49_left.bind (run row17503Orientation.signs 21 0x21a77296a28592a182312130321021a9927697a1a98090a1a04190414031a984918484a14381a0818031) = box17503_5_gram50_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a77296a28592a182312130321021a9927697a1a98090a1a04190414031a984918484a14381a0818031 box17503_5_gram50_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a28592a182312130321021a9927697a1a98090a1a041 box17503_5_gram50_run8_eq (box17503_5_gram50_run16_eq))

def box17503_5_gram50 : Tree 11 := .close 21 0x21a77296a28592a182312130321021a9927697a1a98090a1a04190414031a984918484a14381a0818031
private theorem box17503_5_gram50_checked : box17503_5_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram49_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram50_run (by decide +kernel)

private def box17503_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram49_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_5_gram51_run0 : Option (Grid 11) := box17503_5_gram51_run0Rows.map Grid.ofRows
private theorem box17503_5_gram51_run0_eq : (box17503_5_gram49_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_5_gram51_run0 := by decide +kernel

private theorem box17503_5_gram51_run : box17503_5_gram49_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_5_gram51_run0 :=
  box17503_5_gram51_run0_eq

def box17503_5_gram51 : Tree 11 := .close 2 0xa0848431
private theorem box17503_5_gram51_checked : box17503_5_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram51_run (by decide +kernel)

def box17503_5_gram49 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram50 box17503_5_gram51
private theorem box17503_5_gram49_checked : box17503_5_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram48_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram49_run box17503_5_gram49_left_eq box17503_5_gram49_right_eq box17503_5_gram50_checked box17503_5_gram51_checked

private def box17503_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram48_right.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_5_gram52_run0 : Option (Grid 11) := box17503_5_gram52_run0Rows.map Grid.ofRows
private theorem box17503_5_gram52_run0_eq : (box17503_5_gram48_right.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_5_gram52_run0 := by decide +kernel

private theorem box17503_5_gram52_run : box17503_5_gram48_right.bind (run row17503Orientation.signs 2 0xa28582a5) = box17503_5_gram52_run0 :=
  box17503_5_gram52_run0_eq

private def box17503_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram52_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram52_left : Option (Grid 11) := box17503_5_gram52_leftRows.map Grid.ofRows
private theorem box17503_5_gram52_left_eq : splitChild? row17503Orientation.signs box17503_5_gram52_run0 0 0 1 8 (172069478299726) false = box17503_5_gram52_left := by decide +kernel

private def box17503_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram52_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram52_right : Option (Grid 11) := box17503_5_gram52_rightRows.map Grid.ofRows
private theorem box17503_5_gram52_right_eq : splitChild? row17503Orientation.signs box17503_5_gram52_run0 0 0 1 8 (172069478299726) true = box17503_5_gram52_right := by decide +kernel

private def box17503_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram52_left.bind (run row17503Orientation.signs 4 0xa341403143818031))).map Grid.toRows)
private def box17503_5_gram53_run0 : Option (Grid 11) := box17503_5_gram53_run0Rows.map Grid.ofRows
private theorem box17503_5_gram53_run0_eq : (box17503_5_gram52_left.bind (run row17503Orientation.signs 4 0xa341403143818031)) = box17503_5_gram53_run0 := by decide +kernel

private theorem box17503_5_gram53_run : box17503_5_gram52_left.bind (run row17503Orientation.signs 4 0xa341403143818031) = box17503_5_gram53_run0 :=
  box17503_5_gram53_run0_eq

private def box17503_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram53_run0 0 0 1 10 (30814170640721) false).map Grid.toRows)
private def box17503_5_gram53_left : Option (Grid 11) := box17503_5_gram53_leftRows.map Grid.ofRows
private theorem box17503_5_gram53_left_eq : splitChild? row17503Orientation.signs box17503_5_gram53_run0 0 0 1 10 (30814170640721) false = box17503_5_gram53_left := by decide +kernel

private def box17503_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram53_run0 0 0 1 10 (30814170640721) true).map Grid.toRows)
private def box17503_5_gram53_right : Option (Grid 11) := box17503_5_gram53_rightRows.map Grid.ofRows
private theorem box17503_5_gram53_right_eq : splitChild? row17503Orientation.signs box17503_5_gram53_run0 0 0 1 10 (30814170640721) true = box17503_5_gram53_right := by decide +kernel

private def box17503_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram53_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951879276a07397a175a172a19781a2515187708387a175a1512051a850a8918487a3a981a381a081a041))).map Grid.toRows)
private def box17503_5_gram54_run0 : Option (Grid 11) := box17503_5_gram54_run0Rows.map Grid.ofRows
private theorem box17503_5_gram54_run0_eq : (box17503_5_gram53_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951879276a07397a175a172a19781a2515187708387a175a1512051a850a8918487a3a981a381a081a041)) = box17503_5_gram54_run0 := by decide +kernel

private def box17503_5_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram54_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951879276a07397a175a172a19781a2515187708387a175a15120))).map Grid.toRows)
private def box17503_5_gram54_run8 : Option (Grid 11) := box17503_5_gram54_run8Rows.map Grid.ofRows
private theorem box17503_5_gram54_run8_eq : (box17503_5_gram54_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951879276a07397a175a172a19781a2515187708387a175a15120)) = box17503_5_gram54_run8 := by decide +kernel

private def box17503_5_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram54_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951879276a07397a175a1))).map Grid.toRows)
private def box17503_5_gram54_run16 : Option (Grid 11) := box17503_5_gram54_run16Rows.map Grid.ofRows
private theorem box17503_5_gram54_run16_eq : (box17503_5_gram54_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951879276a07397a175a1)) = box17503_5_gram54_run16 := by decide +kernel

private def box17503_5_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram54_run16.bind (run row17503Orientation.signs 2 0xa52121a0))).map Grid.toRows)
private def box17503_5_gram54_run24 : Option (Grid 11) := box17503_5_gram54_run24Rows.map Grid.ofRows
private theorem box17503_5_gram54_run24_eq : (box17503_5_gram54_run16.bind (run row17503Orientation.signs 2 0xa52121a0)) = box17503_5_gram54_run24 := by decide +kernel

private theorem box17503_5_gram54_run : box17503_5_gram53_left.bind (run row17503Orientation.signs 26 0xa52121a05120a21021a951879276a07397a175a172a19781a2515187708387a175a1512051a850a8918487a3a981a381a081a041) = box17503_5_gram54_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa52121a05120a21021a951879276a07397a175a172a19781a2515187708387a175a1512051a850a8918487a3a981a381a081a041 box17503_5_gram54_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa52121a05120a21021a951879276a07397a175a172a19781a2515187708387a175a15120 box17503_5_gram54_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa52121a05120a21021a951879276a07397a175a1 box17503_5_gram54_run16_eq (box17503_5_gram54_run24_eq)))

def box17503_5_gram54 : Tree 11 := .close 26 0xa52121a05120a21021a951879276a07397a175a172a19781a2515187708387a175a1512051a850a8918487a3a981a381a081a041
private theorem box17503_5_gram54_checked : box17503_5_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram53_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram54_run (by decide +kernel)

private def box17503_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram53_right.bind (run row17503Orientation.signs 8 0x512050a8a0414031908393814381918484a1a081))).map Grid.toRows)
private def box17503_5_gram55_run0 : Option (Grid 11) := box17503_5_gram55_run0Rows.map Grid.ofRows
private theorem box17503_5_gram55_run0_eq : (box17503_5_gram53_right.bind (run row17503Orientation.signs 8 0x512050a8a0414031908393814381918484a1a081)) = box17503_5_gram55_run0 := by decide +kernel

private def box17503_5_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram55_run0.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_5_gram55_run8 : Option (Grid 11) := box17503_5_gram55_run8Rows.map Grid.ofRows
private theorem box17503_5_gram55_run8_eq : (box17503_5_gram55_run0.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_5_gram55_run8 := by decide +kernel

private theorem box17503_5_gram55_run : box17503_5_gram53_right.bind (run row17503Orientation.signs 10 0x512050a8a0414031908393814381918484a1a081) = box17503_5_gram55_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x512050a8a0414031908393814381918484a1a081 box17503_5_gram55_run0_eq (box17503_5_gram55_run8_eq)

private def box17503_5_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram55_run8 0 0 8 10 (-158493211937339) false).map Grid.toRows)
private def box17503_5_gram55_left : Option (Grid 11) := box17503_5_gram55_leftRows.map Grid.ofRows
private theorem box17503_5_gram55_left_eq : splitChild? row17503Orientation.signs box17503_5_gram55_run8 0 0 8 10 (-158493211937339) false = box17503_5_gram55_left := by decide +kernel

private def box17503_5_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram55_run8 0 0 8 10 (-158493211937339) true).map Grid.toRows)
private def box17503_5_gram55_right : Option (Grid 11) := box17503_5_gram55_rightRows.map Grid.ofRows
private theorem box17503_5_gram55_right_eq : splitChild? row17503Orientation.signs box17503_5_gram55_run8 0 0 8 10 (-158493211937339) true = box17503_5_gram55_right := by decide +kernel

private def box17503_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram55_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a98051a890a1a980512050a8a081))).map Grid.toRows)
private def box17503_5_gram56_run0 : Option (Grid 11) := box17503_5_gram56_run0Rows.map Grid.ofRows
private theorem box17503_5_gram56_run0_eq : (box17503_5_gram55_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a98051a890a1a980512050a8a081)) = box17503_5_gram56_run0 := by decide +kernel

private def box17503_5_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram56_run0.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1))).map Grid.toRows)
private def box17503_5_gram56_run8 : Option (Grid 11) := box17503_5_gram56_run8Rows.map Grid.ofRows
private theorem box17503_5_gram56_run8_eq : (box17503_5_gram56_run0.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1)) = box17503_5_gram56_run8 := by decide +kernel

private theorem box17503_5_gram56_run : box17503_5_gram55_left.bind (run row17503Orientation.signs 13 0xa21021a9927697a172a1a251a98051a890a1a980512050a8a081) = box17503_5_gram56_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa21021a9927697a172a1a251a98051a890a1a980512050a8a081 box17503_5_gram56_run0_eq (box17503_5_gram56_run8_eq)

def box17503_5_gram56 : Tree 11 := .close 13 0xa21021a9927697a172a1a251a98051a890a1a980512050a8a081
private theorem box17503_5_gram56_checked : box17503_5_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram55_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram56_run (by decide +kernel)

private def box17503_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram55_right.bind (run row17503Orientation.signs 8 0x512021a95187927697a187a175a172a1a25151a850a8a98487a384a1a381a081))).map Grid.toRows)
private def box17503_5_gram57_run0 : Option (Grid 11) := box17503_5_gram57_run0Rows.map Grid.ofRows
private theorem box17503_5_gram57_run0_eq : (box17503_5_gram55_right.bind (run row17503Orientation.signs 8 0x512021a95187927697a187a175a172a1a25151a850a8a98487a384a1a381a081)) = box17503_5_gram57_run0 := by decide +kernel

private def box17503_5_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram57_run0.bind (run row17503Orientation.signs 8 0x512021a95187927697a187a175a172a1))).map Grid.toRows)
private def box17503_5_gram57_run8 : Option (Grid 11) := box17503_5_gram57_run8Rows.map Grid.ofRows
private theorem box17503_5_gram57_run8_eq : (box17503_5_gram57_run0.bind (run row17503Orientation.signs 8 0x512021a95187927697a187a175a172a1)) = box17503_5_gram57_run8 := by decide +kernel

private theorem box17503_5_gram57_run : box17503_5_gram55_right.bind (run row17503Orientation.signs 16 0x512021a95187927697a187a175a172a1a25151a850a8a98487a384a1a381a081) = box17503_5_gram57_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x512021a95187927697a187a175a172a1a25151a850a8a98487a384a1a381a081 box17503_5_gram57_run0_eq (box17503_5_gram57_run8_eq)

def box17503_5_gram57 : Tree 11 := .close 16 0x512021a95187927697a187a175a172a1a25151a850a8a98487a384a1a381a081
private theorem box17503_5_gram57_checked : box17503_5_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram55_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram57_run (by decide +kernel)

def box17503_5_gram55 : Tree 11 := .split 10 0x512050a8a0414031908393814381918484a1a081 8 10 (-158493211937339) box17503_5_gram56 box17503_5_gram57
private theorem box17503_5_gram55_checked : box17503_5_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram53_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram55_run box17503_5_gram55_left_eq box17503_5_gram55_right_eq box17503_5_gram56_checked box17503_5_gram57_checked

def box17503_5_gram53 : Tree 11 := .split 4 0xa341403143818031 1 10 (30814170640721) box17503_5_gram54 box17503_5_gram55
private theorem box17503_5_gram53_checked : box17503_5_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram52_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram53_run box17503_5_gram53_left_eq box17503_5_gram53_right_eq box17503_5_gram54_checked box17503_5_gram55_checked

private def box17503_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram52_right.bind (run row17503Orientation.signs 8 0x40314381a04190414031a984918484a14381a08184318031))).map Grid.toRows)
private def box17503_5_gram58_run0 : Option (Grid 11) := box17503_5_gram58_run0Rows.map Grid.ofRows
private theorem box17503_5_gram58_run0_eq : (box17503_5_gram52_right.bind (run row17503Orientation.signs 8 0x40314381a04190414031a984918484a14381a08184318031)) = box17503_5_gram58_run0 := by decide +kernel

private def box17503_5_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram58_run0.bind (run row17503Orientation.signs 4 0x40314381a0419041))).map Grid.toRows)
private def box17503_5_gram58_run8 : Option (Grid 11) := box17503_5_gram58_run8Rows.map Grid.ofRows
private theorem box17503_5_gram58_run8_eq : (box17503_5_gram58_run0.bind (run row17503Orientation.signs 4 0x40314381a0419041)) = box17503_5_gram58_run8 := by decide +kernel

private theorem box17503_5_gram58_run : box17503_5_gram52_right.bind (run row17503Orientation.signs 12 0x40314381a04190414031a984918484a14381a08184318031) = box17503_5_gram58_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x40314381a04190414031a984918484a14381a08184318031 box17503_5_gram58_run0_eq (box17503_5_gram58_run8_eq)

private def box17503_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram58_run8 0 0 1 10 (30814170640721) false).map Grid.toRows)
private def box17503_5_gram58_left : Option (Grid 11) := box17503_5_gram58_leftRows.map Grid.ofRows
private theorem box17503_5_gram58_left_eq : splitChild? row17503Orientation.signs box17503_5_gram58_run8 0 0 1 10 (30814170640721) false = box17503_5_gram58_left := by decide +kernel

private def box17503_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram58_run8 0 0 1 10 (30814170640721) true).map Grid.toRows)
private def box17503_5_gram58_right : Option (Grid 11) := box17503_5_gram58_rightRows.map Grid.ofRows
private theorem box17503_5_gram58_right_eq : splitChild? row17503Orientation.signs box17503_5_gram58_run8 0 0 1 10 (30814170640721) true = box17503_5_gram58_right := by decide +kernel

private def box17503_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram58_left.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a28572a1a251a0418231403121305120321021a9927697a172a1438121a051a850a8a984918484a1a041))).map Grid.toRows)
private def box17503_5_gram59_run0 : Option (Grid 11) := box17503_5_gram59_run0Rows.map Grid.ofRows
private theorem box17503_5_gram59_run0_eq : (box17503_5_gram58_left.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a28572a1a251a0418231403121305120321021a9927697a172a1438121a051a850a8a984918484a1a041)) = box17503_5_gram59_run0 := by decide +kernel

private def box17503_5_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram59_run0.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a28572a1a251a0418231403121305120321021a9927697a172a1))).map Grid.toRows)
private def box17503_5_gram59_run8 : Option (Grid 11) := box17503_5_gram59_run8Rows.map Grid.ofRows
private theorem box17503_5_gram59_run8_eq : (box17503_5_gram59_run0.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a28572a1a251a0418231403121305120321021a9927697a172a1)) = box17503_5_gram59_run8 := by decide +kernel

private def box17503_5_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram59_run8.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a28572a1a251a0418231))).map Grid.toRows)
private def box17503_5_gram59_run16 : Option (Grid 11) := box17503_5_gram59_run16Rows.map Grid.ofRows
private theorem box17503_5_gram59_run16_eq : (box17503_5_gram59_run8.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a28572a1a251a0418231)) = box17503_5_gram59_run16 := by decide +kernel

private def box17503_5_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram59_run16.bind (run row17503Orientation.signs 2 0x80515120))).map Grid.toRows)
private def box17503_5_gram59_run24 : Option (Grid 11) := box17503_5_gram59_run24Rows.map Grid.ofRows
private theorem box17503_5_gram59_run24_eq : (box17503_5_gram59_run16.bind (run row17503Orientation.signs 2 0x80515120)) = box17503_5_gram59_run24 := by decide +kernel

private theorem box17503_5_gram59_run : box17503_5_gram58_left.bind (run row17503Orientation.signs 26 0x8051512021a950a89276a28572a1a251a0418231403121305120321021a9927697a172a1438121a051a850a8a984918484a1a041) = box17503_5_gram59_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8051512021a950a89276a28572a1a251a0418231403121305120321021a9927697a172a1438121a051a850a8a984918484a1a041 box17503_5_gram59_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8051512021a950a89276a28572a1a251a0418231403121305120321021a9927697a172a1 box17503_5_gram59_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8051512021a950a89276a28572a1a251a0418231 box17503_5_gram59_run16_eq (box17503_5_gram59_run24_eq)))

def box17503_5_gram59 : Tree 11 := .close 26 0x8051512021a950a89276a28572a1a251a0418231403121305120321021a9927697a172a1438121a051a850a8a984918484a1a041
private theorem box17503_5_gram59_checked : box17503_5_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram58_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram59_run (by decide +kernel)

private def box17503_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram58_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a98021305120321021a972969276905297a192a172a121a0a98051a850a892769184908497a184a190a140a1a081))).map Grid.toRows)
private def box17503_5_gram60_run0 : Option (Grid 11) := box17503_5_gram60_run0Rows.map Grid.ofRows
private theorem box17503_5_gram60_run0_eq : (box17503_5_gram58_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a98021305120321021a972969276905297a192a172a121a0a98051a850a892769184908497a184a190a140a1a081)) = box17503_5_gram60_run0 := by decide +kernel

private def box17503_5_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram60_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a98021305120321021a972969276905297a192a172a121a0a98051a850a8))).map Grid.toRows)
private def box17503_5_gram60_run8 : Option (Grid 11) := box17503_5_gram60_run8Rows.map Grid.ofRows
private theorem box17503_5_gram60_run8_eq : (box17503_5_gram60_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a98021305120321021a972969276905297a192a172a121a0a98051a850a8)) = box17503_5_gram60_run8 := by decide +kernel

private def box17503_5_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram60_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a98021305120321021a972969276))).map Grid.toRows)
private def box17503_5_gram60_run16 : Option (Grid 11) := box17503_5_gram60_run16Rows.map Grid.ofRows
private theorem box17503_5_gram60_run16_eq : (box17503_5_gram60_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a98021305120321021a972969276)) = box17503_5_gram60_run16 := by decide +kernel

private def box17503_5_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram60_run16.bind (run row17503Orientation.signs 4 0x976297a192a172a1))).map Grid.toRows)
private def box17503_5_gram60_run24 : Option (Grid 11) := box17503_5_gram60_run24Rows.map Grid.ofRows
private theorem box17503_5_gram60_run24_eq : (box17503_5_gram60_run16.bind (run row17503Orientation.signs 4 0x976297a192a172a1)) = box17503_5_gram60_run24 := by decide +kernel

private theorem box17503_5_gram60_run : box17503_5_gram58_right.bind (run row17503Orientation.signs 28 0x976297a192a172a1a251a98021305120321021a972969276905297a192a172a121a0a98051a850a892769184908497a184a190a140a1a081) = box17503_5_gram60_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x976297a192a172a1a251a98021305120321021a972969276905297a192a172a121a0a98051a850a892769184908497a184a190a140a1a081 box17503_5_gram60_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x976297a192a172a1a251a98021305120321021a972969276905297a192a172a121a0a98051a850a8 box17503_5_gram60_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x976297a192a172a1a251a98021305120321021a972969276 box17503_5_gram60_run16_eq (box17503_5_gram60_run24_eq)))

def box17503_5_gram60 : Tree 11 := .close 28 0x976297a192a172a1a251a98021305120321021a972969276905297a192a172a121a0a98051a850a892769184908497a184a190a140a1a081
private theorem box17503_5_gram60_checked : box17503_5_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram58_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram60_run (by decide +kernel)

def box17503_5_gram58 : Tree 11 := .split 12 0x40314381a04190414031a984918484a14381a08184318031 1 10 (30814170640721) box17503_5_gram59 box17503_5_gram60
private theorem box17503_5_gram58_checked : box17503_5_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram52_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram58_run box17503_5_gram58_left_eq box17503_5_gram58_right_eq box17503_5_gram59_checked box17503_5_gram60_checked

def box17503_5_gram52 : Tree 11 := .split 2 0xa28582a5 1 8 (172069478299726) box17503_5_gram53 box17503_5_gram58
private theorem box17503_5_gram52_checked : box17503_5_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram48_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram52_run box17503_5_gram52_left_eq box17503_5_gram52_right_eq box17503_5_gram53_checked box17503_5_gram58_checked

def box17503_5_gram48 : Tree 11 := .split 2 0x84a172a1 8 10 (-171261116067001) box17503_5_gram49 box17503_5_gram52
private theorem box17503_5_gram48_checked : box17503_5_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram48_run box17503_5_gram48_left_eq box17503_5_gram48_right_eq box17503_5_gram49_checked box17503_5_gram52_checked

def box17503_5_gram40 : Tree 11 := .split 1 0x8431 1 10 (18046266511059) box17503_5_gram41 box17503_5_gram48
private theorem box17503_5_gram40_checked : box17503_5_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram40_run box17503_5_gram40_left_eq box17503_5_gram40_right_eq box17503_5_gram41_checked box17503_5_gram48_checked

def box17503_5_gram26 : Tree 11 := .split 8 0xa28582a5a28582a5a28582a5a28582a5 1 8 (147342032273129) box17503_5_gram27 box17503_5_gram40
theorem box17503_5_gram26_checked : box17503_5_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram26_run box17503_5_gram26_left_eq box17503_5_gram26_right_eq box17503_5_gram27_checked box17503_5_gram40_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
