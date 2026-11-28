module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram33_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5))).map Grid.toRows)
private def box17503_8_gram34_run0 : Option (Grid 11) := box17503_8_gram34_run0Rows.map Grid.ofRows
private theorem box17503_8_gram34_run0_eq : (box17503_8_gram33_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5)) = box17503_8_gram34_run0 := by decide +kernel

private def box17503_8_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram34_run0.bind (run row17503Orientation.signs 3 0xa28582a5a285))).map Grid.toRows)
private def box17503_8_gram34_run8 : Option (Grid 11) := box17503_8_gram34_run8Rows.map Grid.ofRows
private theorem box17503_8_gram34_run8_eq : (box17503_8_gram34_run0.bind (run row17503Orientation.signs 3 0xa28582a5a285)) = box17503_8_gram34_run8 := by decide +kernel

private theorem box17503_8_gram34_run : box17503_8_gram33_left.bind (run row17503Orientation.signs 11 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5) = box17503_8_gram34_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5 box17503_8_gram34_run0_eq (box17503_8_gram34_run8_eq)

private def box17503_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram34_run8 0 0 1 8 (149137040706825) false).map Grid.toRows)
private def box17503_8_gram34_left : Option (Grid 11) := box17503_8_gram34_leftRows.map Grid.ofRows
private theorem box17503_8_gram34_left_eq : splitChild? row17503Orientation.signs box17503_8_gram34_run8 0 0 1 8 (149137040706825) false = box17503_8_gram34_left := by decide +kernel

private def box17503_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram34_run8 0 0 1 8 (149137040706825) true).map Grid.toRows)
private def box17503_8_gram34_right : Option (Grid 11) := box17503_8_gram34_rightRows.map Grid.ofRows
private theorem box17503_8_gram34_right_eq : splitChild? row17503Orientation.signs box17503_8_gram34_run8 0 0 1 8 (149137040706825) true = box17503_8_gram34_right := by decide +kernel

private def box17503_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram34_left.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_8_gram35_run0 : Option (Grid 11) := box17503_8_gram35_run0Rows.map Grid.ofRows
private theorem box17503_8_gram35_run0_eq : (box17503_8_gram34_left.bind (run row17503Orientation.signs 1 0x4081)) = box17503_8_gram35_run0 := by decide +kernel

private theorem box17503_8_gram35_run : box17503_8_gram34_left.bind (run row17503Orientation.signs 1 0x4081) = box17503_8_gram35_run0 :=
  box17503_8_gram35_run0_eq

private def box17503_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram35_run0 0 0 1 10 (21366643384856) false).map Grid.toRows)
private def box17503_8_gram35_left : Option (Grid 11) := box17503_8_gram35_leftRows.map Grid.ofRows
private theorem box17503_8_gram35_left_eq : splitChild? row17503Orientation.signs box17503_8_gram35_run0 0 0 1 10 (21366643384856) false = box17503_8_gram35_left := by decide +kernel

private def box17503_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram35_run0 0 0 1 10 (21366643384856) true).map Grid.toRows)
private def box17503_8_gram35_right : Option (Grid 11) := box17503_8_gram35_rightRows.map Grid.ofRows
private theorem box17503_8_gram35_right_eq : splitChild? row17503Orientation.signs box17503_8_gram35_run0 0 0 1 10 (21366643384856) true = box17503_8_gram35_right := by decide +kernel

private def box17503_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram35_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_8_gram36_run0 : Option (Grid 11) := box17503_8_gram36_run0Rows.map Grid.ofRows
private theorem box17503_8_gram36_run0_eq : (box17503_8_gram35_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_8_gram36_run0 := by decide +kernel

private theorem box17503_8_gram36_run : box17503_8_gram35_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_8_gram36_run0 :=
  box17503_8_gram36_run0_eq

private def box17503_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram36_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram36_left : Option (Grid 11) := box17503_8_gram36_leftRows.map Grid.ofRows
private theorem box17503_8_gram36_left_eq : splitChild? row17503Orientation.signs box17503_8_gram36_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram36_left := by decide +kernel

private def box17503_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram36_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram36_right : Option (Grid 11) := box17503_8_gram36_rightRows.map Grid.ofRows
private theorem box17503_8_gram36_right_eq : splitChild? row17503Orientation.signs box17503_8_gram36_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram36_right := by decide +kernel

private def box17503_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram36_left.bind (run row17503Orientation.signs 7 0x53a8a341927697a14381a98484a1))).map Grid.toRows)
private def box17503_8_gram37_run0 : Option (Grid 11) := box17503_8_gram37_run0Rows.map Grid.ofRows
private theorem box17503_8_gram37_run0_eq : (box17503_8_gram36_left.bind (run row17503Orientation.signs 7 0x53a8a341927697a14381a98484a1)) = box17503_8_gram37_run0 := by decide +kernel

private theorem box17503_8_gram37_run : box17503_8_gram36_left.bind (run row17503Orientation.signs 7 0x53a8a341927697a14381a98484a1) = box17503_8_gram37_run0 :=
  box17503_8_gram37_run0_eq

private def box17503_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram37_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram37_left : Option (Grid 11) := box17503_8_gram37_leftRows.map Grid.ofRows
private theorem box17503_8_gram37_left_eq : splitChild? row17503Orientation.signs box17503_8_gram37_run0 0 0 1 8 (124662301298082) false = box17503_8_gram37_left := by decide +kernel

private def box17503_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram37_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram37_right : Option (Grid 11) := box17503_8_gram37_rightRows.map Grid.ofRows
private theorem box17503_8_gram37_right_eq : splitChild? row17503Orientation.signs box17503_8_gram37_run0 0 0 1 8 (124662301298082) true = box17503_8_gram37_right := by decide +kernel

private def box17503_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram37_left.bind (run row17503Orientation.signs 8 0xa291a28182712180827091a4a984708387a184a18031))).map Grid.toRows)
private def box17503_8_gram38_run0 : Option (Grid 11) := box17503_8_gram38_run0Rows.map Grid.ofRows
private theorem box17503_8_gram38_run0_eq : (box17503_8_gram37_left.bind (run row17503Orientation.signs 8 0xa291a28182712180827091a4a984708387a184a18031)) = box17503_8_gram38_run0 := by decide +kernel

private def box17503_8_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram38_run0.bind (run row17503Orientation.signs 3 0xa291a2818271))).map Grid.toRows)
private def box17503_8_gram38_run8 : Option (Grid 11) := box17503_8_gram38_run8Rows.map Grid.ofRows
private theorem box17503_8_gram38_run8_eq : (box17503_8_gram38_run0.bind (run row17503Orientation.signs 3 0xa291a2818271)) = box17503_8_gram38_run8 := by decide +kernel

private theorem box17503_8_gram38_run : box17503_8_gram37_left.bind (run row17503Orientation.signs 11 0xa291a28182712180827091a4a984708387a184a18031) = box17503_8_gram38_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa291a28182712180827091a4a984708387a184a18031 box17503_8_gram38_run0_eq (box17503_8_gram38_run8_eq)

def box17503_8_gram38 : Tree 11 := .close 11 0xa291a28182712180827091a4a984708387a184a18031
private theorem box17503_8_gram38_checked : box17503_8_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram38_run (by decide +kernel)

private def box17503_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram37_right.bind (run row17503Orientation.signs 8 0x21a7729692a1a2512130321021a95187927687a597a187a175a172a12130321021a975a851a887a5a98487a3518384a1a381))).map Grid.toRows)
private def box17503_8_gram39_run0 : Option (Grid 11) := box17503_8_gram39_run0Rows.map Grid.ofRows
private theorem box17503_8_gram39_run0_eq : (box17503_8_gram37_right.bind (run row17503Orientation.signs 8 0x21a7729692a1a2512130321021a95187927687a597a187a175a172a12130321021a975a851a887a5a98487a3518384a1a381)) = box17503_8_gram39_run0 := by decide +kernel

private def box17503_8_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram39_run0.bind (run row17503Orientation.signs 8 0x21a7729692a1a2512130321021a95187927687a597a187a175a172a12130321021a9))).map Grid.toRows)
private def box17503_8_gram39_run8 : Option (Grid 11) := box17503_8_gram39_run8Rows.map Grid.ofRows
private theorem box17503_8_gram39_run8_eq : (box17503_8_gram39_run0.bind (run row17503Orientation.signs 8 0x21a7729692a1a2512130321021a95187927687a597a187a175a172a12130321021a9)) = box17503_8_gram39_run8 := by decide +kernel

private def box17503_8_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram39_run8.bind (run row17503Orientation.signs 8 0x21a7729692a1a2512130321021a951879276))).map Grid.toRows)
private def box17503_8_gram39_run16 : Option (Grid 11) := box17503_8_gram39_run16Rows.map Grid.ofRows
private theorem box17503_8_gram39_run16_eq : (box17503_8_gram39_run8.bind (run row17503Orientation.signs 8 0x21a7729692a1a2512130321021a951879276)) = box17503_8_gram39_run16 := by decide +kernel

private def box17503_8_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram39_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_8_gram39_run24 : Option (Grid 11) := box17503_8_gram39_run24Rows.map Grid.ofRows
private theorem box17503_8_gram39_run24_eq : (box17503_8_gram39_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_8_gram39_run24 := by decide +kernel

private theorem box17503_8_gram39_run : box17503_8_gram37_right.bind (run row17503Orientation.signs 25 0x21a7729692a1a2512130321021a95187927687a597a187a175a172a12130321021a975a851a887a5a98487a3518384a1a381) = box17503_8_gram39_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a7729692a1a2512130321021a95187927687a597a187a175a172a12130321021a975a851a887a5a98487a3518384a1a381 box17503_8_gram39_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a7729692a1a2512130321021a95187927687a597a187a175a172a12130321021a9 box17503_8_gram39_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7729692a1a2512130321021a951879276 box17503_8_gram39_run16_eq (box17503_8_gram39_run24_eq)))

def box17503_8_gram39 : Tree 11 := .close 25 0x21a7729692a1a2512130321021a95187927687a597a187a175a172a12130321021a975a851a887a5a98487a3518384a1a381
private theorem box17503_8_gram39_checked : box17503_8_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram39_run (by decide +kernel)

def box17503_8_gram37 : Tree 11 := .split 7 0x53a8a341927697a14381a98484a1 1 8 (124662301298082) box17503_8_gram38 box17503_8_gram39
private theorem box17503_8_gram37_checked : box17503_8_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram37_run box17503_8_gram37_left_eq box17503_8_gram37_right_eq box17503_8_gram38_checked box17503_8_gram39_checked

private def box17503_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram36_right.bind (run row17503Orientation.signs 8 0x21a77296a285718397a192a182a172a197812130321021a882a5a285a98487a184a182a1))).map Grid.toRows)
private def box17503_8_gram40_run0 : Option (Grid 11) := box17503_8_gram40_run0Rows.map Grid.ofRows
private theorem box17503_8_gram40_run0_eq : (box17503_8_gram36_right.bind (run row17503Orientation.signs 8 0x21a77296a285718397a192a182a172a197812130321021a882a5a285a98487a184a182a1)) = box17503_8_gram40_run0 := by decide +kernel

private def box17503_8_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram40_run0.bind (run row17503Orientation.signs 8 0x21a77296a285718397a192a182a172a197812130))).map Grid.toRows)
private def box17503_8_gram40_run8 : Option (Grid 11) := box17503_8_gram40_run8Rows.map Grid.ofRows
private theorem box17503_8_gram40_run8_eq : (box17503_8_gram40_run0.bind (run row17503Orientation.signs 8 0x21a77296a285718397a192a182a172a197812130)) = box17503_8_gram40_run8 := by decide +kernel

private def box17503_8_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram40_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_8_gram40_run16 : Option (Grid 11) := box17503_8_gram40_run16Rows.map Grid.ofRows
private theorem box17503_8_gram40_run16_eq : (box17503_8_gram40_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_8_gram40_run16 := by decide +kernel

private theorem box17503_8_gram40_run : box17503_8_gram36_right.bind (run row17503Orientation.signs 18 0x21a77296a285718397a192a182a172a197812130321021a882a5a285a98487a184a182a1) = box17503_8_gram40_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a77296a285718397a192a182a172a197812130321021a882a5a285a98487a184a182a1 box17503_8_gram40_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a285718397a192a182a172a197812130 box17503_8_gram40_run8_eq (box17503_8_gram40_run16_eq))

def box17503_8_gram40 : Tree 11 := .close 18 0x21a77296a285718397a192a182a172a197812130321021a882a5a285a98487a184a182a1
private theorem box17503_8_gram40_checked : box17503_8_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram40_run (by decide +kernel)

def box17503_8_gram36 : Tree 11 := .split 1 0x72a1 8 10 (-172840822932960) box17503_8_gram37 box17503_8_gram40
private theorem box17503_8_gram36_checked : box17503_8_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram36_run box17503_8_gram36_left_eq box17503_8_gram36_right_eq box17503_8_gram37_checked box17503_8_gram40_checked

private def box17503_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram35_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041))).map Grid.toRows)
private def box17503_8_gram41_run0 : Option (Grid 11) := box17503_8_gram41_run0Rows.map Grid.ofRows
private theorem box17503_8_gram41_run0_eq : (box17503_8_gram35_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041)) = box17503_8_gram41_run0 := by decide +kernel

private theorem box17503_8_gram41_run : box17503_8_gram35_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041) = box17503_8_gram41_run0 :=
  box17503_8_gram41_run0_eq

private def box17503_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram41_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram41_left : Option (Grid 11) := box17503_8_gram41_leftRows.map Grid.ofRows
private theorem box17503_8_gram41_left_eq : splitChild? row17503Orientation.signs box17503_8_gram41_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram41_left := by decide +kernel

private def box17503_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram41_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram41_right : Option (Grid 11) := box17503_8_gram41_rightRows.map Grid.ofRows
private theorem box17503_8_gram41_right_eq : splitChild? row17503Orientation.signs box17503_8_gram41_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram41_right := by decide +kernel

private def box17503_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram41_left.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_8_gram42_run0 : Option (Grid 11) := box17503_8_gram42_run0Rows.map Grid.ofRows
private theorem box17503_8_gram42_run0_eq : (box17503_8_gram41_left.bind (run row17503Orientation.signs 1 0x9041)) = box17503_8_gram42_run0 := by decide +kernel

private theorem box17503_8_gram42_run : box17503_8_gram41_left.bind (run row17503Orientation.signs 1 0x9041) = box17503_8_gram42_run0 :=
  box17503_8_gram42_run0_eq

private def box17503_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram42_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram42_left : Option (Grid 11) := box17503_8_gram42_leftRows.map Grid.ofRows
private theorem box17503_8_gram42_left_eq : splitChild? row17503Orientation.signs box17503_8_gram42_run0 0 0 1 8 (124662301298082) false = box17503_8_gram42_left := by decide +kernel

private def box17503_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram42_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram42_right : Option (Grid 11) := box17503_8_gram42_rightRows.map Grid.ofRows
private theorem box17503_8_gram42_right_eq : splitChild? row17503Orientation.signs box17503_8_gram42_run0 0 0 1 8 (124662301298082) true = box17503_8_gram42_right := by decide +kernel

private def box17503_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram42_left.bind (run row17503Orientation.signs 8 0x2187729682a5a28592a182712180a984918497a187a184a1a9818031))).map Grid.toRows)
private def box17503_8_gram43_run0 : Option (Grid 11) := box17503_8_gram43_run0Rows.map Grid.ofRows
private theorem box17503_8_gram43_run0_eq : (box17503_8_gram42_left.bind (run row17503Orientation.signs 8 0x2187729682a5a28592a182712180a984918497a187a184a1a9818031)) = box17503_8_gram43_run0 := by decide +kernel

private def box17503_8_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram43_run0.bind (run row17503Orientation.signs 6 0x2187729682a5a28592a18271))).map Grid.toRows)
private def box17503_8_gram43_run8 : Option (Grid 11) := box17503_8_gram43_run8Rows.map Grid.ofRows
private theorem box17503_8_gram43_run8_eq : (box17503_8_gram43_run0.bind (run row17503Orientation.signs 6 0x2187729682a5a28592a18271)) = box17503_8_gram43_run8 := by decide +kernel

private theorem box17503_8_gram43_run : box17503_8_gram42_left.bind (run row17503Orientation.signs 14 0x2187729682a5a28592a182712180a984918497a187a184a1a9818031) = box17503_8_gram43_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x2187729682a5a28592a182712180a984918497a187a184a1a9818031 box17503_8_gram43_run0_eq (box17503_8_gram43_run8_eq)

def box17503_8_gram43 : Tree 11 := .close 14 0x2187729682a5a28592a182712180a984918497a187a184a1a9818031
private theorem box17503_8_gram43_checked : box17503_8_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram43_run (by decide +kernel)

private def box17503_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram42_right.bind (run row17503Orientation.signs 8 0xa98090a1a980908190a14031a98090a1a980918484a14381a0818031))).map Grid.toRows)
private def box17503_8_gram44_run0 : Option (Grid 11) := box17503_8_gram44_run0Rows.map Grid.ofRows
private theorem box17503_8_gram44_run0_eq : (box17503_8_gram42_right.bind (run row17503Orientation.signs 8 0xa98090a1a980908190a14031a98090a1a980918484a14381a0818031)) = box17503_8_gram44_run0 := by decide +kernel

private def box17503_8_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram44_run0.bind (run row17503Orientation.signs 6 0xa98090a1a980908190a14031))).map Grid.toRows)
private def box17503_8_gram44_run8 : Option (Grid 11) := box17503_8_gram44_run8Rows.map Grid.ofRows
private theorem box17503_8_gram44_run8_eq : (box17503_8_gram44_run0.bind (run row17503Orientation.signs 6 0xa98090a1a980908190a14031)) = box17503_8_gram44_run8 := by decide +kernel

private theorem box17503_8_gram44_run : box17503_8_gram42_right.bind (run row17503Orientation.signs 14 0xa98090a1a980908190a14031a98090a1a980918484a14381a0818031) = box17503_8_gram44_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa98090a1a980908190a14031a98090a1a980918484a14381a0818031 box17503_8_gram44_run0_eq (box17503_8_gram44_run8_eq)

private def box17503_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram44_run8 0 0 1 10 (33989491680531) false).map Grid.toRows)
private def box17503_8_gram44_left : Option (Grid 11) := box17503_8_gram44_leftRows.map Grid.ofRows
private theorem box17503_8_gram44_left_eq : splitChild? row17503Orientation.signs box17503_8_gram44_run8 0 0 1 10 (33989491680531) false = box17503_8_gram44_left := by decide +kernel

private def box17503_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram44_run8 0 0 1 10 (33989491680531) true).map Grid.toRows)
private def box17503_8_gram44_right : Option (Grid 11) := box17503_8_gram44_rightRows.map Grid.ofRows
private theorem box17503_8_gram44_right_eq : splitChild? row17503Orientation.signs box17503_8_gram44_run8 0 0 1 10 (33989491680531) true = box17503_8_gram44_right := by decide +kernel

private def box17503_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram44_left.bind (run row17503Orientation.signs 8 0xa21021a77296a28597a192a18231a9802130321021a992769184908497a184a172a140a1))).map Grid.toRows)
private def box17503_8_gram45_run0 : Option (Grid 11) := box17503_8_gram45_run0Rows.map Grid.ofRows
private theorem box17503_8_gram45_run0_eq : (box17503_8_gram44_left.bind (run row17503Orientation.signs 8 0xa21021a77296a28597a192a18231a9802130321021a992769184908497a184a172a140a1)) = box17503_8_gram45_run0 := by decide +kernel

private def box17503_8_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram45_run0.bind (run row17503Orientation.signs 8 0xa21021a77296a28597a192a18231a98021303210))).map Grid.toRows)
private def box17503_8_gram45_run8 : Option (Grid 11) := box17503_8_gram45_run8Rows.map Grid.ofRows
private theorem box17503_8_gram45_run8_eq : (box17503_8_gram45_run0.bind (run row17503Orientation.signs 8 0xa21021a77296a28597a192a18231a98021303210)) = box17503_8_gram45_run8 := by decide +kernel

private def box17503_8_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram45_run8.bind (run row17503Orientation.signs 2 0xa21021a7))).map Grid.toRows)
private def box17503_8_gram45_run16 : Option (Grid 11) := box17503_8_gram45_run16Rows.map Grid.ofRows
private theorem box17503_8_gram45_run16_eq : (box17503_8_gram45_run8.bind (run row17503Orientation.signs 2 0xa21021a7)) = box17503_8_gram45_run16 := by decide +kernel

private theorem box17503_8_gram45_run : box17503_8_gram44_left.bind (run row17503Orientation.signs 18 0xa21021a77296a28597a192a18231a9802130321021a992769184908497a184a172a140a1) = box17503_8_gram45_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a77296a28597a192a18231a9802130321021a992769184908497a184a172a140a1 box17503_8_gram45_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a77296a28597a192a18231a98021303210 box17503_8_gram45_run8_eq (box17503_8_gram45_run16_eq))

def box17503_8_gram45 : Tree 11 := .close 18 0xa21021a77296a28597a192a18231a9802130321021a992769184908497a184a172a140a1
private theorem box17503_8_gram45_checked : box17503_8_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram45_run (by decide +kernel)

private def box17503_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram44_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28572a182312130321021a9927697a1a9809184908484a172a140a1a081))).map Grid.toRows)
private def box17503_8_gram46_run0 : Option (Grid 11) := box17503_8_gram46_run0Rows.map Grid.ofRows
private theorem box17503_8_gram46_run0_eq : (box17503_8_gram44_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28572a182312130321021a9927697a1a9809184908484a172a140a1a081)) = box17503_8_gram46_run0 := by decide +kernel

private def box17503_8_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram46_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28572a182312130321021a99276))).map Grid.toRows)
private def box17503_8_gram46_run8 : Option (Grid 11) := box17503_8_gram46_run8Rows.map Grid.ofRows
private theorem box17503_8_gram46_run8_eq : (box17503_8_gram46_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28572a182312130321021a99276)) = box17503_8_gram46_run8 := by decide +kernel

private def box17503_8_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram46_run8.bind (run row17503Orientation.signs 6 0x218021308210321021a99276))).map Grid.toRows)
private def box17503_8_gram46_run16 : Option (Grid 11) := box17503_8_gram46_run16Rows.map Grid.ofRows
private theorem box17503_8_gram46_run16_eq : (box17503_8_gram46_run8.bind (run row17503Orientation.signs 6 0x218021308210321021a99276)) = box17503_8_gram46_run16 := by decide +kernel

private theorem box17503_8_gram46_run : box17503_8_gram44_right.bind (run row17503Orientation.signs 22 0x218021308210321021a9927682a5a28572a182312130321021a9927697a1a9809184908484a172a140a1a081) = box17503_8_gram46_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x218021308210321021a9927682a5a28572a182312130321021a9927697a1a9809184908484a172a140a1a081 box17503_8_gram46_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x218021308210321021a9927682a5a28572a182312130321021a99276 box17503_8_gram46_run8_eq (box17503_8_gram46_run16_eq))

def box17503_8_gram46 : Tree 11 := .close 22 0x218021308210321021a9927682a5a28572a182312130321021a9927697a1a9809184908484a172a140a1a081
private theorem box17503_8_gram46_checked : box17503_8_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram46_run (by decide +kernel)

def box17503_8_gram44 : Tree 11 := .split 14 0xa98090a1a980908190a14031a98090a1a980918484a14381a0818031 1 10 (33989491680531) box17503_8_gram45 box17503_8_gram46
private theorem box17503_8_gram44_checked : box17503_8_gram44.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram42_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram44_run box17503_8_gram44_left_eq box17503_8_gram44_right_eq box17503_8_gram45_checked box17503_8_gram46_checked

def box17503_8_gram42 : Tree 11 := .split 1 0x9041 1 8 (124662301298082) box17503_8_gram43 box17503_8_gram44
private theorem box17503_8_gram42_checked : box17503_8_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram42_run box17503_8_gram42_left_eq box17503_8_gram42_right_eq box17503_8_gram43_checked box17503_8_gram44_checked

private def box17503_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram41_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_8_gram47_run0 : Option (Grid 11) := box17503_8_gram47_run0Rows.map Grid.ofRows
private theorem box17503_8_gram47_run0_eq : (box17503_8_gram41_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_8_gram47_run0 := by decide +kernel

private theorem box17503_8_gram47_run : box17503_8_gram41_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_8_gram47_run0 :=
  box17503_8_gram47_run0_eq

private def box17503_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram47_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram47_left : Option (Grid 11) := box17503_8_gram47_leftRows.map Grid.ofRows
private theorem box17503_8_gram47_left_eq : splitChild? row17503Orientation.signs box17503_8_gram47_run0 0 0 1 8 (124662301298082) false = box17503_8_gram47_left := by decide +kernel

private def box17503_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram47_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram47_right : Option (Grid 11) := box17503_8_gram47_rightRows.map Grid.ofRows
private theorem box17503_8_gram47_right_eq : splitChild? row17503Orientation.signs box17503_8_gram47_run0 0 0 1 8 (124662301298082) true = box17503_8_gram47_right := by decide +kernel

private def box17503_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram47_left.bind (run row17503Orientation.signs 8 0xa280a08782a5a285708387a182a1a08187318031))).map Grid.toRows)
private def box17503_8_gram48_run0 : Option (Grid 11) := box17503_8_gram48_run0Rows.map Grid.ofRows
private theorem box17503_8_gram48_run0_eq : (box17503_8_gram47_left.bind (run row17503Orientation.signs 8 0xa280a08782a5a285708387a182a1a08187318031)) = box17503_8_gram48_run0 := by decide +kernel

private def box17503_8_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram48_run0.bind (run row17503Orientation.signs 2 0xa280a087))).map Grid.toRows)
private def box17503_8_gram48_run8 : Option (Grid 11) := box17503_8_gram48_run8Rows.map Grid.ofRows
private theorem box17503_8_gram48_run8_eq : (box17503_8_gram48_run0.bind (run row17503Orientation.signs 2 0xa280a087)) = box17503_8_gram48_run8 := by decide +kernel

private theorem box17503_8_gram48_run : box17503_8_gram47_left.bind (run row17503Orientation.signs 10 0xa280a08782a5a285708387a182a1a08187318031) = box17503_8_gram48_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa280a08782a5a285708387a182a1a08187318031 box17503_8_gram48_run0_eq (box17503_8_gram48_run8_eq)

def box17503_8_gram48 : Tree 11 := .close 10 0xa280a08782a5a285708387a182a1a08187318031
private theorem box17503_8_gram48_checked : box17503_8_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram48_run (by decide +kernel)

private def box17503_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram47_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a182a0a980728082a5a285a07382a172a19781a2515187708387a175a175a851a8918487a35183a381a0818031))).map Grid.toRows)
private def box17503_8_gram49_run0 : Option (Grid 11) := box17503_8_gram49_run0Rows.map Grid.ofRows
private theorem box17503_8_gram49_run0_eq : (box17503_8_gram47_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a182a0a980728082a5a285a07382a172a19781a2515187708387a175a175a851a8918487a35183a381a0818031)) = box17503_8_gram49_run0 := by decide +kernel

private def box17503_8_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram49_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a182a0a980728082a5a285a07382a172a19781a2515187708387a175a1))).map Grid.toRows)
private def box17503_8_gram49_run8 : Option (Grid 11) := box17503_8_gram49_run8Rows.map Grid.ofRows
private theorem box17503_8_gram49_run8_eq : (box17503_8_gram49_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a182a0a980728082a5a285a07382a172a19781a2515187708387a175a1)) = box17503_8_gram49_run8 := by decide +kernel

private def box17503_8_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram49_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a182a0a980728082a5a285a073))).map Grid.toRows)
private def box17503_8_gram49_run16 : Option (Grid 11) := box17503_8_gram49_run16Rows.map Grid.ofRows
private theorem box17503_8_gram49_run16_eq : (box17503_8_gram49_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a182a0a980728082a5a285a073)) = box17503_8_gram49_run16 := by decide +kernel

private def box17503_8_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram49_run16.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_8_gram49_run24 : Option (Grid 11) := box17503_8_gram49_run24Rows.map Grid.ofRows
private theorem box17503_8_gram49_run24_eq : (box17503_8_gram49_run16.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_8_gram49_run24 := by decide +kernel

private theorem box17503_8_gram49_run : box17503_8_gram47_right.bind (run row17503Orientation.signs 27 0xa21021a99276a28597a182a0a980728082a5a285a07382a172a19781a2515187708387a175a175a851a8918487a35183a381a0818031) = box17503_8_gram49_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa21021a99276a28597a182a0a980728082a5a285a07382a172a19781a2515187708387a175a175a851a8918487a35183a381a0818031 box17503_8_gram49_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a99276a28597a182a0a980728082a5a285a07382a172a19781a2515187708387a175a1 box17503_8_gram49_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a99276a28597a182a0a980728082a5a285a073 box17503_8_gram49_run16_eq (box17503_8_gram49_run24_eq)))

def box17503_8_gram49 : Tree 11 := .close 27 0xa21021a99276a28597a182a0a980728082a5a285a07382a172a19781a2515187708387a175a175a851a8918487a35183a381a0818031
private theorem box17503_8_gram49_checked : box17503_8_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram49_run (by decide +kernel)

def box17503_8_gram47 : Tree 11 := .split 1 0x53a8 1 8 (124662301298082) box17503_8_gram48 box17503_8_gram49
private theorem box17503_8_gram47_checked : box17503_8_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram47_run box17503_8_gram47_left_eq box17503_8_gram47_right_eq box17503_8_gram48_checked box17503_8_gram49_checked

def box17503_8_gram41 : Tree 11 := .split 4 0xa341438184a1a041 8 10 (-172840822932960) box17503_8_gram42 box17503_8_gram47
private theorem box17503_8_gram41_checked : box17503_8_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram41_run box17503_8_gram41_left_eq box17503_8_gram41_right_eq box17503_8_gram42_checked box17503_8_gram47_checked

def box17503_8_gram35 : Tree 11 := .split 1 0x4081 1 10 (21366643384856) box17503_8_gram36 box17503_8_gram41
private theorem box17503_8_gram35_checked : box17503_8_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram35_run box17503_8_gram35_left_eq box17503_8_gram35_right_eq box17503_8_gram36_checked box17503_8_gram41_checked

private def box17503_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram34_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_8_gram50_run0 : Option (Grid 11) := box17503_8_gram50_run0Rows.map Grid.ofRows
private theorem box17503_8_gram50_run0_eq : (box17503_8_gram34_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram50_run0 := by decide +kernel

private theorem box17503_8_gram50_run : box17503_8_gram34_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram50_run0 :=
  box17503_8_gram50_run0_eq

private def box17503_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram50_run0 0 0 1 10 (21366643384856) false).map Grid.toRows)
private def box17503_8_gram50_left : Option (Grid 11) := box17503_8_gram50_leftRows.map Grid.ofRows
private theorem box17503_8_gram50_left_eq : splitChild? row17503Orientation.signs box17503_8_gram50_run0 0 0 1 10 (21366643384856) false = box17503_8_gram50_left := by decide +kernel

private def box17503_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram50_run0 0 0 1 10 (21366643384856) true).map Grid.toRows)
private def box17503_8_gram50_right : Option (Grid 11) := box17503_8_gram50_rightRows.map Grid.ofRows
private theorem box17503_8_gram50_right_eq : splitChild? row17503Orientation.signs box17503_8_gram50_run0 0 0 1 10 (21366643384856) true = box17503_8_gram50_right := by decide +kernel

private def box17503_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram50_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_8_gram51_run0 : Option (Grid 11) := box17503_8_gram51_run0Rows.map Grid.ofRows
private theorem box17503_8_gram51_run0_eq : (box17503_8_gram50_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_8_gram51_run0 := by decide +kernel

private theorem box17503_8_gram51_run : box17503_8_gram50_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_8_gram51_run0 :=
  box17503_8_gram51_run0_eq

private def box17503_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram51_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram51_left : Option (Grid 11) := box17503_8_gram51_leftRows.map Grid.ofRows
private theorem box17503_8_gram51_left_eq : splitChild? row17503Orientation.signs box17503_8_gram51_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram51_left := by decide +kernel

private def box17503_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram51_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram51_right : Option (Grid 11) := box17503_8_gram51_rightRows.map Grid.ofRows
private theorem box17503_8_gram51_right_eq : splitChild? row17503Orientation.signs box17503_8_gram51_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram51_right := by decide +kernel

private def box17503_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram51_left.bind (run row17503Orientation.signs 8 0x53a8a310a0414031927697a14381a98484a1a081))).map Grid.toRows)
private def box17503_8_gram52_run0 : Option (Grid 11) := box17503_8_gram52_run0Rows.map Grid.ofRows
private theorem box17503_8_gram52_run0_eq : (box17503_8_gram51_left.bind (run row17503Orientation.signs 8 0x53a8a310a0414031927697a14381a98484a1a081)) = box17503_8_gram52_run0 := by decide +kernel

private def box17503_8_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram52_run0.bind (run row17503Orientation.signs 2 0x53a8a310))).map Grid.toRows)
private def box17503_8_gram52_run8 : Option (Grid 11) := box17503_8_gram52_run8Rows.map Grid.ofRows
private theorem box17503_8_gram52_run8_eq : (box17503_8_gram52_run0.bind (run row17503Orientation.signs 2 0x53a8a310)) = box17503_8_gram52_run8 := by decide +kernel

private theorem box17503_8_gram52_run : box17503_8_gram51_left.bind (run row17503Orientation.signs 10 0x53a8a310a0414031927697a14381a98484a1a081) = box17503_8_gram52_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x53a8a310a0414031927697a14381a98484a1a081 box17503_8_gram52_run0_eq (box17503_8_gram52_run8_eq)

private def box17503_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram52_run8 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram52_left : Option (Grid 11) := box17503_8_gram52_leftRows.map Grid.ofRows
private theorem box17503_8_gram52_left_eq : splitChild? row17503Orientation.signs box17503_8_gram52_run8 0 0 1 8 (173611780115567) false = box17503_8_gram52_left := by decide +kernel

private def box17503_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram52_run8 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram52_right : Option (Grid 11) := box17503_8_gram52_rightRows.map Grid.ofRows
private theorem box17503_8_gram52_right_eq : splitChild? row17503Orientation.signs box17503_8_gram52_run8 0 0 1 8 (173611780115567) true = box17503_8_gram52_right := by decide +kernel

private def box17503_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram52_left.bind (run row17503Orientation.signs 8 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a872969276a07397a192a172a170a1a3814381a341a041903140312130321021a9a98493849184518384a14381a0818031))).map Grid.toRows)
private def box17503_8_gram53_run0 : Option (Grid 11) := box17503_8_gram53_run0Rows.map Grid.ofRows
private theorem box17503_8_gram53_run0_eq : (box17503_8_gram52_left.bind (run row17503Orientation.signs 8 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a872969276a07397a192a172a170a1a3814381a341a041903140312130321021a9a98493849184518384a14381a0818031)) = box17503_8_gram53_run0 := by decide +kernel

private def box17503_8_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram53_run0.bind (run row17503Orientation.signs 8 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a872969276a07397a192a172a170a1a3814381a341a041903140312130321021a9))).map Grid.toRows)
private def box17503_8_gram53_run8 : Option (Grid 11) := box17503_8_gram53_run8Rows.map Grid.ofRows
private theorem box17503_8_gram53_run8_eq : (box17503_8_gram53_run0.bind (run row17503Orientation.signs 8 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a872969276a07397a192a172a170a1a3814381a341a041903140312130321021a9)) = box17503_8_gram53_run8 := by decide +kernel

private def box17503_8_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram53_run8.bind (run row17503Orientation.signs 8 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a872969276a07397a192a172a170a1a381))).map Grid.toRows)
private def box17503_8_gram53_run16 : Option (Grid 11) := box17503_8_gram53_run16Rows.map Grid.ofRows
private theorem box17503_8_gram53_run16_eq : (box17503_8_gram53_run8.bind (run row17503Orientation.signs 8 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a872969276a07397a192a172a170a1a381)) = box17503_8_gram53_run16 := by decide +kernel

private def box17503_8_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram53_run16.bind (run row17503Orientation.signs 8 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a8))).map Grid.toRows)
private def box17503_8_gram53_run24 : Option (Grid 11) := box17503_8_gram53_run24Rows.map Grid.ofRows
private theorem box17503_8_gram53_run24_eq : (box17503_8_gram53_run16.bind (run row17503Orientation.signs 8 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a8)) = box17503_8_gram53_run24 := by decide +kernel

private def box17503_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram53_run24.bind (run row17503Orientation.signs 8 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a041))).map Grid.toRows)
private def box17503_8_gram53_run32 : Option (Grid 11) := box17503_8_gram53_run32Rows.map Grid.ofRows
private theorem box17503_8_gram53_run32_eq : (box17503_8_gram53_run24.bind (run row17503Orientation.signs 8 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a041)) = box17503_8_gram53_run32 := by decide +kernel

private def box17503_8_gram53_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram53_run32.bind (run row17503Orientation.signs 8 0xa085507350a25392a092709295829762a852))).map Grid.toRows)
private def box17503_8_gram53_run40 : Option (Grid 11) := box17503_8_gram53_run40Rows.map Grid.ofRows
private theorem box17503_8_gram53_run40_eq : (box17503_8_gram53_run32.bind (run row17503Orientation.signs 8 0xa085507350a25392a092709295829762a852)) = box17503_8_gram53_run40 := by decide +kernel

private def box17503_8_gram53_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram53_run40.bind (run row17503Orientation.signs 1 0xa085))).map Grid.toRows)
private def box17503_8_gram53_run48 : Option (Grid 11) := box17503_8_gram53_run48Rows.map Grid.ofRows
private theorem box17503_8_gram53_run48_eq : (box17503_8_gram53_run40.bind (run row17503Orientation.signs 1 0xa085)) = box17503_8_gram53_run48 := by decide +kernel

private theorem box17503_8_gram53_run : box17503_8_gram52_left.bind (run row17503Orientation.signs 49 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a872969276a07397a192a172a170a1a3814381a341a041903140312130321021a9a98493849184518384a14381a0818031) = box17503_8_gram53_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a872969276a07397a192a172a170a1a3814381a341a041903140312130321021a9a98493849184518384a14381a0818031 box17503_8_gram53_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a872969276a07397a192a172a170a1a3814381a341a041903140312130321021a9 box17503_8_gram53_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a872969276a07397a192a172a170a1a381 box17503_8_gram53_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a8 box17503_8_gram53_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a041 box17503_8_gram53_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa085507350a25392a092709295829762a852 box17503_8_gram53_run40_eq (box17503_8_gram53_run48_eq))))))

def box17503_8_gram53 : Tree 11 := .close 49 0xa085507350a25392a092709295829762a852a05275a192a172a190a1a271a251a0418231403121305120321021a953a850a872969276a07397a192a172a170a1a3814381a341a041903140312130321021a9a98493849184518384a14381a0818031
private theorem box17503_8_gram53_checked : box17503_8_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram53_run (by decide +kernel)

private def box17503_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram52_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_8_gram54_run0 : Option (Grid 11) := box17503_8_gram54_run0Rows.map Grid.ofRows
private theorem box17503_8_gram54_run0_eq : (box17503_8_gram52_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_8_gram54_run0 := by decide +kernel

private theorem box17503_8_gram54_run : box17503_8_gram52_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_8_gram54_run0 :=
  box17503_8_gram54_run0_eq

def box17503_8_gram54 : Tree 11 := .close 2 0xa0848431
private theorem box17503_8_gram54_checked : box17503_8_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram54_run (by decide +kernel)

def box17503_8_gram52 : Tree 11 := .split 10 0x53a8a310a0414031927697a14381a98484a1a081 1 8 (173611780115567) box17503_8_gram53 box17503_8_gram54
private theorem box17503_8_gram52_checked : box17503_8_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram52_run box17503_8_gram52_left_eq box17503_8_gram52_right_eq box17503_8_gram53_checked box17503_8_gram54_checked

private def box17503_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram51_right.bind (run row17503Orientation.signs 7 0x75a1518353a8a341438175a884a1))).map Grid.toRows)
private def box17503_8_gram55_run0 : Option (Grid 11) := box17503_8_gram55_run0Rows.map Grid.ofRows
private theorem box17503_8_gram55_run0_eq : (box17503_8_gram51_right.bind (run row17503Orientation.signs 7 0x75a1518353a8a341438175a884a1)) = box17503_8_gram55_run0 := by decide +kernel

private theorem box17503_8_gram55_run : box17503_8_gram51_right.bind (run row17503Orientation.signs 7 0x75a1518353a8a341438175a884a1) = box17503_8_gram55_run0 :=
  box17503_8_gram55_run0_eq

private def box17503_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram55_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram55_left : Option (Grid 11) := box17503_8_gram55_leftRows.map Grid.ofRows
private theorem box17503_8_gram55_left_eq : splitChild? row17503Orientation.signs box17503_8_gram55_run0 0 0 1 8 (173611780115567) false = box17503_8_gram55_left := by decide +kernel

private def box17503_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram55_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram55_right : Option (Grid 11) := box17503_8_gram55_rightRows.map Grid.ofRows
private theorem box17503_8_gram55_right_eq : splitChild? row17503Orientation.signs box17503_8_gram55_run0 0 0 1 8 (173611780115567) true = box17503_8_gram55_right := by decide +kernel

private def box17503_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram55_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a951875087927687a5a07375a172a1a251a04140315187708397a187a175a1438151a85187a98487a3518384a1a381))).map Grid.toRows)
private def box17503_8_gram56_run0 : Option (Grid 11) := box17503_8_gram56_run0Rows.map Grid.ofRows
private theorem box17503_8_gram56_run0_eq : (box17503_8_gram55_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a951875087927687a5a07375a172a1a251a04140315187708397a187a175a1438151a85187a98487a3518384a1a381)) = box17503_8_gram56_run0 := by decide +kernel

private def box17503_8_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram56_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a951875087927687a5a07375a172a1a251a04140315187708397a187a175a1))).map Grid.toRows)
private def box17503_8_gram56_run8 : Option (Grid 11) := box17503_8_gram56_run8Rows.map Grid.ofRows
private theorem box17503_8_gram56_run8_eq : (box17503_8_gram56_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a951875087927687a5a07375a172a1a251a04140315187708397a187a175a1)) = box17503_8_gram56_run8 := by decide +kernel

private def box17503_8_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram56_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a951875087927687a5a07375a172a1))).map Grid.toRows)
private def box17503_8_gram56_run16 : Option (Grid 11) := box17503_8_gram56_run16Rows.map Grid.ofRows
private theorem box17503_8_gram56_run16_eq : (box17503_8_gram56_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a951875087927687a5a07375a172a1)) = box17503_8_gram56_run16 := by decide +kernel

private def box17503_8_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram56_run16.bind (run row17503Orientation.signs 4 0xa25121a05120a210))).map Grid.toRows)
private def box17503_8_gram56_run24 : Option (Grid 11) := box17503_8_gram56_run24Rows.map Grid.ofRows
private theorem box17503_8_gram56_run24_eq : (box17503_8_gram56_run16.bind (run row17503Orientation.signs 4 0xa25121a05120a210)) = box17503_8_gram56_run24 := by decide +kernel

private theorem box17503_8_gram56_run : box17503_8_gram55_left.bind (run row17503Orientation.signs 28 0xa25121a05120a21021a951875087927687a5a07375a172a1a251a04140315187708397a187a175a1438151a85187a98487a3518384a1a381) = box17503_8_gram56_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa25121a05120a21021a951875087927687a5a07375a172a1a251a04140315187708397a187a175a1438151a85187a98487a3518384a1a381 box17503_8_gram56_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121a05120a21021a951875087927687a5a07375a172a1a251a04140315187708397a187a175a1 box17503_8_gram56_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a05120a21021a951875087927687a5a07375a172a1 box17503_8_gram56_run16_eq (box17503_8_gram56_run24_eq)))

def box17503_8_gram56 : Tree 11 := .close 28 0xa25121a05120a21021a951875087927687a5a07375a172a1a251a04140315187708397a187a175a1438151a85187a98487a3518384a1a381
private theorem box17503_8_gram56_checked : box17503_8_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram55_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram56_run (by decide +kernel)

private def box17503_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram55_right.bind (run row17503Orientation.signs 8 0x512050a8927697a1a0414031a98484a14381a08184318031))).map Grid.toRows)
private def box17503_8_gram57_run0 : Option (Grid 11) := box17503_8_gram57_run0Rows.map Grid.ofRows
private theorem box17503_8_gram57_run0_eq : (box17503_8_gram55_right.bind (run row17503Orientation.signs 8 0x512050a8927697a1a0414031a98484a14381a08184318031)) = box17503_8_gram57_run0 := by decide +kernel

private def box17503_8_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram57_run0.bind (run row17503Orientation.signs 4 0x512050a8927697a1))).map Grid.toRows)
private def box17503_8_gram57_run8 : Option (Grid 11) := box17503_8_gram57_run8Rows.map Grid.ofRows
private theorem box17503_8_gram57_run8_eq : (box17503_8_gram57_run0.bind (run row17503Orientation.signs 4 0x512050a8927697a1)) = box17503_8_gram57_run8 := by decide +kernel

private theorem box17503_8_gram57_run : box17503_8_gram55_right.bind (run row17503Orientation.signs 12 0x512050a8927697a1a0414031a98484a14381a08184318031) = box17503_8_gram57_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x512050a8927697a1a0414031a98484a14381a08184318031 box17503_8_gram57_run0_eq (box17503_8_gram57_run8_eq)

private def box17503_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram57_run8 0 0 8 10 (-160217974637285) false).map Grid.toRows)
private def box17503_8_gram57_left : Option (Grid 11) := box17503_8_gram57_leftRows.map Grid.ofRows
private theorem box17503_8_gram57_left_eq : splitChild? row17503Orientation.signs box17503_8_gram57_run8 0 0 8 10 (-160217974637285) false = box17503_8_gram57_left := by decide +kernel

private def box17503_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram57_run8 0 0 8 10 (-160217974637285) true).map Grid.toRows)
private def box17503_8_gram57_right : Option (Grid 11) := box17503_8_gram57_rightRows.map Grid.ofRows
private theorem box17503_8_gram57_right_eq : splitChild? row17503Orientation.signs box17503_8_gram57_run8 0 0 8 10 (-160217974637285) true = box17503_8_gram57_right := by decide +kernel

private def box17503_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram57_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121305120321021a951a850a8a98484a1a081))).map Grid.toRows)
private def box17503_8_gram58_run0 : Option (Grid 11) := box17503_8_gram58_run0Rows.map Grid.ofRows
private theorem box17503_8_gram58_run0_eq : (box17503_8_gram57_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121305120321021a951a850a8a98484a1a081)) = box17503_8_gram58_run0 := by decide +kernel

private def box17503_8_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram58_run0.bind (run row17503Orientation.signs 6 0x976297a192a172a1a2512130))).map Grid.toRows)
private def box17503_8_gram58_run8 : Option (Grid 11) := box17503_8_gram58_run8Rows.map Grid.ofRows
private theorem box17503_8_gram58_run8_eq : (box17503_8_gram58_run0.bind (run row17503Orientation.signs 6 0x976297a192a172a1a2512130)) = box17503_8_gram58_run8 := by decide +kernel

private theorem box17503_8_gram58_run : box17503_8_gram57_left.bind (run row17503Orientation.signs 14 0x976297a192a172a1a25121305120321021a951a850a8a98484a1a081) = box17503_8_gram58_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x976297a192a172a1a25121305120321021a951a850a8a98484a1a081 box17503_8_gram58_run0_eq (box17503_8_gram58_run8_eq)

def box17503_8_gram58 : Tree 11 := .close 14 0x976297a192a172a1a25121305120321021a951a850a8a98484a1a081
private theorem box17503_8_gram58_checked : box17503_8_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram58_run (by decide +kernel)

private def box17503_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram57_right.bind (run row17503Orientation.signs 8 0x8051512021a950a8927672a1a25151a8))).map Grid.toRows)
private def box17503_8_gram59_run0 : Option (Grid 11) := box17503_8_gram59_run0Rows.map Grid.ofRows
private theorem box17503_8_gram59_run0_eq : (box17503_8_gram57_right.bind (run row17503Orientation.signs 8 0x8051512021a950a8927672a1a25151a8)) = box17503_8_gram59_run0 := by decide +kernel

private theorem box17503_8_gram59_run : box17503_8_gram57_right.bind (run row17503Orientation.signs 8 0x8051512021a950a8927672a1a25151a8) = box17503_8_gram59_run0 :=
  box17503_8_gram59_run0_eq

def box17503_8_gram59 : Tree 11 := .close 8 0x8051512021a950a8927672a1a25151a8
private theorem box17503_8_gram59_checked : box17503_8_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram59_run (by decide +kernel)

def box17503_8_gram57 : Tree 11 := .split 12 0x512050a8927697a1a0414031a98484a14381a08184318031 8 10 (-160217974637285) box17503_8_gram58 box17503_8_gram59
private theorem box17503_8_gram57_checked : box17503_8_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram55_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram57_run box17503_8_gram57_left_eq box17503_8_gram57_right_eq box17503_8_gram58_checked box17503_8_gram59_checked

def box17503_8_gram55 : Tree 11 := .split 7 0x75a1518353a8a341438175a884a1 1 8 (173611780115567) box17503_8_gram56 box17503_8_gram57
private theorem box17503_8_gram55_checked : box17503_8_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram55_run box17503_8_gram55_left_eq box17503_8_gram55_right_eq box17503_8_gram56_checked box17503_8_gram57_checked

def box17503_8_gram51 : Tree 11 := .split 1 0x72a1 8 10 (-172840822932960) box17503_8_gram52 box17503_8_gram55
private theorem box17503_8_gram51_checked : box17503_8_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram51_run box17503_8_gram51_left_eq box17503_8_gram51_right_eq box17503_8_gram52_checked box17503_8_gram55_checked

private theorem box17503_8_gram60_run : box17503_8_gram50_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram50_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram50_right

private def box17503_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram50_right 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram60_left : Option (Grid 11) := box17503_8_gram60_leftRows.map Grid.ofRows
private theorem box17503_8_gram60_left_eq : splitChild? row17503Orientation.signs box17503_8_gram50_right 0 0 8 10 (-172840822932960) false = box17503_8_gram60_left := by decide +kernel

private def box17503_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram50_right 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram60_right : Option (Grid 11) := box17503_8_gram60_rightRows.map Grid.ofRows
private theorem box17503_8_gram60_right_eq : splitChild? row17503Orientation.signs box17503_8_gram50_right 0 0 8 10 (-172840822932960) true = box17503_8_gram60_right := by decide +kernel

private def box17503_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram60_left.bind (run row17503Orientation.signs 3 0x904140314381))).map Grid.toRows)
private def box17503_8_gram61_run0 : Option (Grid 11) := box17503_8_gram61_run0Rows.map Grid.ofRows
private theorem box17503_8_gram61_run0_eq : (box17503_8_gram60_left.bind (run row17503Orientation.signs 3 0x904140314381)) = box17503_8_gram61_run0 := by decide +kernel

private theorem box17503_8_gram61_run : box17503_8_gram60_left.bind (run row17503Orientation.signs 3 0x904140314381) = box17503_8_gram61_run0 :=
  box17503_8_gram61_run0_eq

private def box17503_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram61_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram61_left : Option (Grid 11) := box17503_8_gram61_leftRows.map Grid.ofRows
private theorem box17503_8_gram61_left_eq : splitChild? row17503Orientation.signs box17503_8_gram61_run0 0 0 1 8 (173611780115567) false = box17503_8_gram61_left := by decide +kernel

private def box17503_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram61_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram61_right : Option (Grid 11) := box17503_8_gram61_rightRows.map Grid.ofRows
private theorem box17503_8_gram61_right_eq : splitChild? row17503Orientation.signs box17503_8_gram61_run0 0 0 1 8 (173611780115567) true = box17503_8_gram61_right := by decide +kernel

private def box17503_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram61_left.bind (run row17503Orientation.signs 8 0xa98090a14031a98090a14381a04140319184518384a1a9814381a0818031))).map Grid.toRows)
private def box17503_8_gram62_run0 : Option (Grid 11) := box17503_8_gram62_run0Rows.map Grid.ofRows
private theorem box17503_8_gram62_run0_eq : (box17503_8_gram61_left.bind (run row17503Orientation.signs 8 0xa98090a14031a98090a14381a04140319184518384a1a9814381a0818031)) = box17503_8_gram62_run0 := by decide +kernel

private def box17503_8_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram62_run0.bind (run row17503Orientation.signs 7 0xa98090a14031a98090a14381a041))).map Grid.toRows)
private def box17503_8_gram62_run8 : Option (Grid 11) := box17503_8_gram62_run8Rows.map Grid.ofRows
private theorem box17503_8_gram62_run8_eq : (box17503_8_gram62_run0.bind (run row17503Orientation.signs 7 0xa98090a14031a98090a14381a041)) = box17503_8_gram62_run8 := by decide +kernel

private theorem box17503_8_gram62_run : box17503_8_gram61_left.bind (run row17503Orientation.signs 15 0xa98090a14031a98090a14381a04140319184518384a1a9814381a0818031) = box17503_8_gram62_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa98090a14031a98090a14381a04140319184518384a1a9814381a0818031 box17503_8_gram62_run0_eq (box17503_8_gram62_run8_eq)

private def box17503_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram62_run8 0 0 1 10 (33989491680531) false).map Grid.toRows)
private def box17503_8_gram62_left : Option (Grid 11) := box17503_8_gram62_leftRows.map Grid.ofRows
private theorem box17503_8_gram62_left_eq : splitChild? row17503Orientation.signs box17503_8_gram62_run8 0 0 1 10 (33989491680531) false = box17503_8_gram62_left := by decide +kernel

private def box17503_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram62_run8 0 0 1 10 (33989491680531) true).map Grid.toRows)
private def box17503_8_gram62_right : Option (Grid 11) := box17503_8_gram62_rightRows.map Grid.ofRows
private theorem box17503_8_gram62_right_eq : splitChild? row17503Orientation.signs box17503_8_gram62_run8 0 0 1 10 (33989491680531) true = box17503_8_gram62_right := by decide +kernel

private def box17503_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram62_left.bind (run row17503Orientation.signs 8 0xa852a251823121305120a210321021a950a8927697a172a1a041))).map Grid.toRows)
private def box17503_8_gram63_run0 : Option (Grid 11) := box17503_8_gram63_run0Rows.map Grid.ofRows
private theorem box17503_8_gram63_run0_eq : (box17503_8_gram62_left.bind (run row17503Orientation.signs 8 0xa852a251823121305120a210321021a950a8927697a172a1a041)) = box17503_8_gram63_run0 := by decide +kernel

private def box17503_8_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram63_run0.bind (run row17503Orientation.signs 5 0xa852a251823121305120))).map Grid.toRows)
private def box17503_8_gram63_run8 : Option (Grid 11) := box17503_8_gram63_run8Rows.map Grid.ofRows
private theorem box17503_8_gram63_run8_eq : (box17503_8_gram63_run0.bind (run row17503Orientation.signs 5 0xa852a251823121305120)) = box17503_8_gram63_run8 := by decide +kernel

private theorem box17503_8_gram63_run : box17503_8_gram62_left.bind (run row17503Orientation.signs 13 0xa852a251823121305120a210321021a950a8927697a172a1a041) = box17503_8_gram63_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa852a251823121305120a210321021a950a8927697a172a1a041 box17503_8_gram63_run0_eq (box17503_8_gram63_run8_eq)

def box17503_8_gram63 : Tree 11 := .close 13 0xa852a251823121305120a210321021a950a8927697a172a1a041
private theorem box17503_8_gram63_checked : box17503_8_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram62_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram63_run (by decide +kernel)

private def box17503_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram62_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a021a0a980321021a9927697a184a172a142a190a1a081))).map Grid.toRows)
private def box17503_8_gram64_run0 : Option (Grid 11) := box17503_8_gram64_run0Rows.map Grid.ofRows
private theorem box17503_8_gram64_run0_eq : (box17503_8_gram62_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a021a0a980321021a9927697a184a172a142a190a1a081)) = box17503_8_gram64_run0 := by decide +kernel

private def box17503_8_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram64_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a021a0a9803210))).map Grid.toRows)
private def box17503_8_gram64_run8 : Option (Grid 11) := box17503_8_gram64_run8Rows.map Grid.ofRows
private theorem box17503_8_gram64_run8_eq : (box17503_8_gram64_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a021a0a9803210)) = box17503_8_gram64_run8 := by decide +kernel

private def box17503_8_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram64_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_8_gram64_run16 : Option (Grid 11) := box17503_8_gram64_run16Rows.map Grid.ofRows
private theorem box17503_8_gram64_run16_eq : (box17503_8_gram64_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_8_gram64_run16 := by decide +kernel

private theorem box17503_8_gram64_run : box17503_8_gram62_right.bind (run row17503Orientation.signs 17 0x21a77296a285824392a142a021a0a980321021a9927697a184a172a142a190a1a081) = box17503_8_gram64_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a285824392a142a021a0a980321021a9927697a184a172a142a190a1a081 box17503_8_gram64_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a285824392a142a021a0a9803210 box17503_8_gram64_run8_eq (box17503_8_gram64_run16_eq))

def box17503_8_gram64 : Tree 11 := .close 17 0x21a77296a285824392a142a021a0a980321021a9927697a184a172a142a190a1a081
private theorem box17503_8_gram64_checked : box17503_8_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram62_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram64_run (by decide +kernel)

def box17503_8_gram62 : Tree 11 := .split 15 0xa98090a14031a98090a14381a04140319184518384a1a9814381a0818031 1 10 (33989491680531) box17503_8_gram63 box17503_8_gram64
private theorem box17503_8_gram62_checked : box17503_8_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram61_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram62_run box17503_8_gram62_left_eq box17503_8_gram62_right_eq box17503_8_gram63_checked box17503_8_gram64_checked

private def box17503_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram61_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_8_gram65_run0 : Option (Grid 11) := box17503_8_gram65_run0Rows.map Grid.ofRows
private theorem box17503_8_gram65_run0_eq : (box17503_8_gram61_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_8_gram65_run0 := by decide +kernel

private theorem box17503_8_gram65_run : box17503_8_gram61_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_8_gram65_run0 :=
  box17503_8_gram65_run0_eq

def box17503_8_gram65 : Tree 11 := .close 2 0xa0848431
private theorem box17503_8_gram65_checked : box17503_8_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram61_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram65_run (by decide +kernel)

def box17503_8_gram61 : Tree 11 := .split 3 0x904140314381 1 8 (173611780115567) box17503_8_gram62 box17503_8_gram65
private theorem box17503_8_gram61_checked : box17503_8_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram60_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram61_run box17503_8_gram61_left_eq box17503_8_gram61_right_eq box17503_8_gram62_checked box17503_8_gram65_checked

private def box17503_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram60_right.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_8_gram66_run0 : Option (Grid 11) := box17503_8_gram66_run0Rows.map Grid.ofRows
private theorem box17503_8_gram66_run0_eq : (box17503_8_gram60_right.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28582a5)) = box17503_8_gram66_run0 := by decide +kernel

private theorem box17503_8_gram66_run : box17503_8_gram60_right.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28582a5) = box17503_8_gram66_run0 :=
  box17503_8_gram66_run0_eq

private def box17503_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram66_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram66_left : Option (Grid 11) := box17503_8_gram66_leftRows.map Grid.ofRows
private theorem box17503_8_gram66_left_eq : splitChild? row17503Orientation.signs box17503_8_gram66_run0 0 0 1 8 (173611780115567) false = box17503_8_gram66_left := by decide +kernel

private def box17503_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram66_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram66_right : Option (Grid 11) := box17503_8_gram66_rightRows.map Grid.ofRows
private theorem box17503_8_gram66_right_eq : splitChild? row17503Orientation.signs box17503_8_gram66_run0 0 0 1 8 (173611780115567) true = box17503_8_gram66_right := by decide +kernel

private def box17503_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram66_left.bind (run row17503Orientation.signs 4 0xa3414381a0818031))).map Grid.toRows)
private def box17503_8_gram67_run0 : Option (Grid 11) := box17503_8_gram67_run0Rows.map Grid.ofRows
private theorem box17503_8_gram67_run0_eq : (box17503_8_gram66_left.bind (run row17503Orientation.signs 4 0xa3414381a0818031)) = box17503_8_gram67_run0 := by decide +kernel

private theorem box17503_8_gram67_run : box17503_8_gram66_left.bind (run row17503Orientation.signs 4 0xa3414381a0818031) = box17503_8_gram67_run0 :=
  box17503_8_gram67_run0_eq

private def box17503_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram67_run0 0 0 1 10 (33989491680531) false).map Grid.toRows)
private def box17503_8_gram67_left : Option (Grid 11) := box17503_8_gram67_leftRows.map Grid.ofRows
private theorem box17503_8_gram67_left_eq : splitChild? row17503Orientation.signs box17503_8_gram67_run0 0 0 1 10 (33989491680531) false = box17503_8_gram67_left := by decide +kernel

private def box17503_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram67_run0 0 0 1 10 (33989491680531) true).map Grid.toRows)
private def box17503_8_gram67_right : Option (Grid 11) := box17503_8_gram67_rightRows.map Grid.ofRows
private theorem box17503_8_gram67_right_eq : splitChild? row17503Orientation.signs box17503_8_gram67_run0 0 0 1 10 (33989491680531) true = box17503_8_gram67_right := by decide +kernel

private def box17503_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram67_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a04190414031438151a887a384a1a381))).map Grid.toRows)
private def box17503_8_gram68_run0 : Option (Grid 11) := box17503_8_gram68_run0Rows.map Grid.ofRows
private theorem box17503_8_gram68_run0_eq : (box17503_8_gram67_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a04190414031438151a887a384a1a381)) = box17503_8_gram68_run0 := by decide +kernel

private def box17503_8_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram68_run0.bind (run row17503Orientation.signs 3 0x75a1512050a8))).map Grid.toRows)
private def box17503_8_gram68_run8 : Option (Grid 11) := box17503_8_gram68_run8Rows.map Grid.ofRows
private theorem box17503_8_gram68_run8_eq : (box17503_8_gram68_run0.bind (run row17503Orientation.signs 3 0x75a1512050a8)) = box17503_8_gram68_run8 := by decide +kernel

private theorem box17503_8_gram68_run : box17503_8_gram67_left.bind (run row17503Orientation.signs 11 0x75a1512050a8a04190414031438151a887a384a1a381) = box17503_8_gram68_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x75a1512050a8a04190414031438151a887a384a1a381 box17503_8_gram68_run0_eq (box17503_8_gram68_run8_eq)

private def box17503_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram68_run8 0 0 8 10 (-160217974637285) false).map Grid.toRows)
private def box17503_8_gram68_left : Option (Grid 11) := box17503_8_gram68_leftRows.map Grid.ofRows
private theorem box17503_8_gram68_left_eq : splitChild? row17503Orientation.signs box17503_8_gram68_run8 0 0 8 10 (-160217974637285) false = box17503_8_gram68_left := by decide +kernel

private def box17503_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram68_run8 0 0 8 10 (-160217974637285) true).map Grid.toRows)
private def box17503_8_gram68_right : Option (Grid 11) := box17503_8_gram68_rightRows.map Grid.ofRows
private theorem box17503_8_gram68_right_eq : splitChild? row17503Orientation.signs box17503_8_gram68_run8 0 0 8 10 (-160217974637285) true = box17503_8_gram68_right := by decide +kernel

private def box17503_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram68_left.bind (run row17503Orientation.signs 8 0x312021a9927697a172a1a251a98051a8518787a190a1a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram69_run0 : Option (Grid 11) := box17503_8_gram69_run0Rows.map Grid.ofRows
private theorem box17503_8_gram69_run0_eq : (box17503_8_gram68_left.bind (run row17503Orientation.signs 8 0x312021a9927697a172a1a251a98051a8518787a190a1a984918487a384a1a381a081)) = box17503_8_gram69_run0 := by decide +kernel

private def box17503_8_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram69_run0.bind (run row17503Orientation.signs 8 0x312021a9927697a172a1a251a98051a85187))).map Grid.toRows)
private def box17503_8_gram69_run8 : Option (Grid 11) := box17503_8_gram69_run8Rows.map Grid.ofRows
private theorem box17503_8_gram69_run8_eq : (box17503_8_gram69_run0.bind (run row17503Orientation.signs 8 0x312021a9927697a172a1a251a98051a85187)) = box17503_8_gram69_run8 := by decide +kernel

private def box17503_8_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram69_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_8_gram69_run16 : Option (Grid 11) := box17503_8_gram69_run16Rows.map Grid.ofRows
private theorem box17503_8_gram69_run16_eq : (box17503_8_gram69_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_8_gram69_run16 := by decide +kernel

private theorem box17503_8_gram69_run : box17503_8_gram68_left.bind (run row17503Orientation.signs 17 0x312021a9927697a172a1a251a98051a8518787a190a1a984918487a384a1a381a081) = box17503_8_gram69_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312021a9927697a172a1a251a98051a8518787a190a1a984918487a384a1a381a081 box17503_8_gram69_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a9927697a172a1a251a98051a85187 box17503_8_gram69_run8_eq (box17503_8_gram69_run16_eq))

def box17503_8_gram69 : Tree 11 := .close 17 0x312021a9927697a172a1a251a98051a8518787a190a1a984918487a384a1a381a081
private theorem box17503_8_gram69_checked : box17503_8_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram68_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram69_run (by decide +kernel)

private def box17503_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram68_right.bind (run row17503Orientation.signs 8 0x512021a951875087927697a175a172a1a25151a85187a9849184708387a184a1))).map Grid.toRows)
private def box17503_8_gram70_run0 : Option (Grid 11) := box17503_8_gram70_run0Rows.map Grid.ofRows
private theorem box17503_8_gram70_run0_eq : (box17503_8_gram68_right.bind (run row17503Orientation.signs 8 0x512021a951875087927697a175a172a1a25151a85187a9849184708387a184a1)) = box17503_8_gram70_run0 := by decide +kernel

private def box17503_8_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram70_run0.bind (run row17503Orientation.signs 8 0x512021a951875087927697a175a172a1))).map Grid.toRows)
private def box17503_8_gram70_run8 : Option (Grid 11) := box17503_8_gram70_run8Rows.map Grid.ofRows
private theorem box17503_8_gram70_run8_eq : (box17503_8_gram70_run0.bind (run row17503Orientation.signs 8 0x512021a951875087927697a175a172a1)) = box17503_8_gram70_run8 := by decide +kernel

private theorem box17503_8_gram70_run : box17503_8_gram68_right.bind (run row17503Orientation.signs 16 0x512021a951875087927697a175a172a1a25151a85187a9849184708387a184a1) = box17503_8_gram70_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x512021a951875087927697a175a172a1a25151a85187a9849184708387a184a1 box17503_8_gram70_run0_eq (box17503_8_gram70_run8_eq)

def box17503_8_gram70 : Tree 11 := .close 16 0x512021a951875087927697a175a172a1a25151a85187a9849184708387a184a1
private theorem box17503_8_gram70_checked : box17503_8_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram68_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram70_run (by decide +kernel)

def box17503_8_gram68 : Tree 11 := .split 11 0x75a1512050a8a04190414031438151a887a384a1a381 8 10 (-160217974637285) box17503_8_gram69 box17503_8_gram70
private theorem box17503_8_gram68_checked : box17503_8_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram67_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram68_run box17503_8_gram68_left_eq box17503_8_gram68_right_eq box17503_8_gram69_checked box17503_8_gram70_checked

private def box17503_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram67_right.bind (run row17503Orientation.signs 7 0xa0414031908393814381918484a1))).map Grid.toRows)
private def box17503_8_gram71_run0 : Option (Grid 11) := box17503_8_gram71_run0Rows.map Grid.ofRows
private theorem box17503_8_gram71_run0_eq : (box17503_8_gram67_right.bind (run row17503Orientation.signs 7 0xa0414031908393814381918484a1)) = box17503_8_gram71_run0 := by decide +kernel

private theorem box17503_8_gram71_run : box17503_8_gram67_right.bind (run row17503Orientation.signs 7 0xa0414031908393814381918484a1) = box17503_8_gram71_run0 :=
  box17503_8_gram71_run0_eq

private def box17503_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram71_run0 0 0 8 10 (-160217974637285) false).map Grid.toRows)
private def box17503_8_gram71_left : Option (Grid 11) := box17503_8_gram71_leftRows.map Grid.ofRows
private theorem box17503_8_gram71_left_eq : splitChild? row17503Orientation.signs box17503_8_gram71_run0 0 0 8 10 (-160217974637285) false = box17503_8_gram71_left := by decide +kernel

private def box17503_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram71_run0 0 0 8 10 (-160217974637285) true).map Grid.toRows)
private def box17503_8_gram71_right : Option (Grid 11) := box17503_8_gram71_rightRows.map Grid.ofRows
private theorem box17503_8_gram71_right_eq : splitChild? row17503Orientation.signs box17503_8_gram71_run0 0 0 8 10 (-160217974637285) true = box17503_8_gram71_right := by decide +kernel

private def box17503_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram71_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927697a172a1a251a98051a890a1a980512050a8918484a1a081))).map Grid.toRows)
private def box17503_8_gram72_run0 : Option (Grid 11) := box17503_8_gram72_run0Rows.map Grid.ofRows
private theorem box17503_8_gram72_run0_eq : (box17503_8_gram71_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927697a172a1a251a98051a890a1a980512050a8918484a1a081)) = box17503_8_gram72_run0 := by decide +kernel

private def box17503_8_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram72_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927697a172a1a251a980))).map Grid.toRows)
private def box17503_8_gram72_run8 : Option (Grid 11) := box17503_8_gram72_run8Rows.map Grid.ofRows
private theorem box17503_8_gram72_run8_eq : (box17503_8_gram72_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9927697a172a1a251a980)) = box17503_8_gram72_run8 := by decide +kernel

private def box17503_8_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram72_run8.bind (run row17503Orientation.signs 3 0xa52121305120))).map Grid.toRows)
private def box17503_8_gram72_run16 : Option (Grid 11) := box17503_8_gram72_run16Rows.map Grid.ofRows
private theorem box17503_8_gram72_run16_eq : (box17503_8_gram72_run8.bind (run row17503Orientation.signs 3 0xa52121305120)) = box17503_8_gram72_run16 := by decide +kernel

private theorem box17503_8_gram72_run : box17503_8_gram71_left.bind (run row17503Orientation.signs 19 0xa52121305120a210321021a9927697a172a1a251a98051a890a1a980512050a8918484a1a081) = box17503_8_gram72_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa52121305120a210321021a9927697a172a1a251a98051a890a1a980512050a8918484a1a081 box17503_8_gram72_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121305120a210321021a9927697a172a1a251a980 box17503_8_gram72_run8_eq (box17503_8_gram72_run16_eq))

def box17503_8_gram72 : Tree 11 := .close 19 0xa52121305120a210321021a9927697a172a1a251a98051a890a1a980512050a8918484a1a081
private theorem box17503_8_gram72_checked : box17503_8_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram71_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram72_run (by decide +kernel)

private def box17503_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram71_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a172a1a251a98051a890a1a980512050a8a081))).map Grid.toRows)
private def box17503_8_gram73_run0 : Option (Grid 11) := box17503_8_gram73_run0Rows.map Grid.ofRows
private theorem box17503_8_gram73_run0_eq : (box17503_8_gram71_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a172a1a251a98051a890a1a980512050a8a081)) = box17503_8_gram73_run0 := by decide +kernel

private def box17503_8_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram73_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a172a1))).map Grid.toRows)
private def box17503_8_gram73_run8 : Option (Grid 11) := box17503_8_gram73_run8Rows.map Grid.ofRows
private theorem box17503_8_gram73_run8_eq : (box17503_8_gram73_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121305120321021a9927697a172a1)) = box17503_8_gram73_run8 := by decide +kernel

private def box17503_8_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram73_run8.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251))).map Grid.toRows)
private def box17503_8_gram73_run16 : Option (Grid 11) := box17503_8_gram73_run16Rows.map Grid.ofRows
private theorem box17503_8_gram73_run16_eq : (box17503_8_gram73_run8.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251)) = box17503_8_gram73_run16 := by decide +kernel

private theorem box17503_8_gram73_run : box17503_8_gram71_right.bind (run row17503Orientation.signs 21 0x976297a192a172a1a251a92121305120321021a9927697a172a1a251a98051a890a1a980512050a8a081) = box17503_8_gram73_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x976297a192a172a1a251a92121305120321021a9927697a172a1a251a98051a890a1a980512050a8a081 box17503_8_gram73_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a172a1a251a92121305120321021a9927697a172a1 box17503_8_gram73_run8_eq (box17503_8_gram73_run16_eq))

def box17503_8_gram73 : Tree 11 := .close 21 0x976297a192a172a1a251a92121305120321021a9927697a172a1a251a98051a890a1a980512050a8a081
private theorem box17503_8_gram73_checked : box17503_8_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram71_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram73_run (by decide +kernel)

def box17503_8_gram71 : Tree 11 := .split 7 0xa0414031908393814381918484a1 8 10 (-160217974637285) box17503_8_gram72 box17503_8_gram73
private theorem box17503_8_gram71_checked : box17503_8_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram67_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram71_run box17503_8_gram71_left_eq box17503_8_gram71_right_eq box17503_8_gram72_checked box17503_8_gram73_checked

def box17503_8_gram67 : Tree 11 := .split 4 0xa3414381a0818031 1 10 (33989491680531) box17503_8_gram68 box17503_8_gram71
private theorem box17503_8_gram67_checked : box17503_8_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram66_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram67_run box17503_8_gram67_left_eq box17503_8_gram67_right_eq box17503_8_gram68_checked box17503_8_gram71_checked

private def box17503_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram66_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a981a08184318031))).map Grid.toRows)
private def box17503_8_gram74_run0 : Option (Grid 11) := box17503_8_gram74_run0Rows.map Grid.ofRows
private theorem box17503_8_gram74_run0_eq : (box17503_8_gram66_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a981a08184318031)) = box17503_8_gram74_run0 := by decide +kernel

private def box17503_8_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram74_run0.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_8_gram74_run8 : Option (Grid 11) := box17503_8_gram74_run8Rows.map Grid.ofRows
private theorem box17503_8_gram74_run8_eq : (box17503_8_gram74_run0.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_8_gram74_run8 := by decide +kernel

private theorem box17503_8_gram74_run : box17503_8_gram66_right.bind (run row17503Orientation.signs 11 0xa041403143819041918484a140a1a981a08184318031) = box17503_8_gram74_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa041403143819041918484a140a1a981a08184318031 box17503_8_gram74_run0_eq (box17503_8_gram74_run8_eq)

private def box17503_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram74_run8 0 0 1 10 (33989491680531) false).map Grid.toRows)
private def box17503_8_gram74_left : Option (Grid 11) := box17503_8_gram74_leftRows.map Grid.ofRows
private theorem box17503_8_gram74_left_eq : splitChild? row17503Orientation.signs box17503_8_gram74_run8 0 0 1 10 (33989491680531) false = box17503_8_gram74_left := by decide +kernel

private def box17503_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram74_run8 0 0 1 10 (33989491680531) true).map Grid.toRows)
private def box17503_8_gram74_right : Option (Grid 11) := box17503_8_gram74_rightRows.map Grid.ofRows
private theorem box17503_8_gram74_right_eq : splitChild? row17503Orientation.signs box17503_8_gram74_run8 0 0 1 10 (33989491680531) true = box17503_8_gram74_right := by decide +kernel

private def box17503_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram74_left.bind (run row17503Orientation.signs 8 0xa852a251823121a05120a210321021a99276a28572a121a0824021a9429882a5a285824042988240429882404298927672a142a021a050a8a041403197a1438151a8a984918484a140a1))).map Grid.toRows)
private def box17503_8_gram75_run0 : Option (Grid 11) := box17503_8_gram75_run0Rows.map Grid.ofRows
private theorem box17503_8_gram75_run0_eq : (box17503_8_gram74_left.bind (run row17503Orientation.signs 8 0xa852a251823121a05120a210321021a99276a28572a121a0824021a9429882a5a285824042988240429882404298927672a142a021a050a8a041403197a1438151a8a984918484a140a1)) = box17503_8_gram75_run0 := by decide +kernel

private def box17503_8_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram75_run0.bind (run row17503Orientation.signs 8 0xa852a251823121a05120a210321021a99276a28572a121a0824021a9429882a5a285824042988240429882404298927672a142a021a050a8a041))).map Grid.toRows)
private def box17503_8_gram75_run8 : Option (Grid 11) := box17503_8_gram75_run8Rows.map Grid.ofRows
private theorem box17503_8_gram75_run8_eq : (box17503_8_gram75_run0.bind (run row17503Orientation.signs 8 0xa852a251823121a05120a210321021a99276a28572a121a0824021a9429882a5a285824042988240429882404298927672a142a021a050a8a041)) = box17503_8_gram75_run8 := by decide +kernel

private def box17503_8_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram75_run8.bind (run row17503Orientation.signs 8 0xa852a251823121a05120a210321021a99276a28572a121a0824021a9429882a5a2858240429882404298))).map Grid.toRows)
private def box17503_8_gram75_run16 : Option (Grid 11) := box17503_8_gram75_run16Rows.map Grid.ofRows
private theorem box17503_8_gram75_run16_eq : (box17503_8_gram75_run8.bind (run row17503Orientation.signs 8 0xa852a251823121a05120a210321021a99276a28572a121a0824021a9429882a5a2858240429882404298)) = box17503_8_gram75_run16 := by decide +kernel

private def box17503_8_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram75_run16.bind (run row17503Orientation.signs 8 0xa852a251823121a05120a210321021a99276a28572a121a08240))).map Grid.toRows)
private def box17503_8_gram75_run24 : Option (Grid 11) := box17503_8_gram75_run24Rows.map Grid.ofRows
private theorem box17503_8_gram75_run24_eq : (box17503_8_gram75_run16.bind (run row17503Orientation.signs 8 0xa852a251823121a05120a210321021a99276a28572a121a08240)) = box17503_8_gram75_run24 := by decide +kernel

private def box17503_8_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram75_run24.bind (run row17503Orientation.signs 5 0xa852a251823121a05120))).map Grid.toRows)
private def box17503_8_gram75_run32 : Option (Grid 11) := box17503_8_gram75_run32Rows.map Grid.ofRows
private theorem box17503_8_gram75_run32_eq : (box17503_8_gram75_run24.bind (run row17503Orientation.signs 5 0xa852a251823121a05120)) = box17503_8_gram75_run32 := by decide +kernel

private theorem box17503_8_gram75_run : box17503_8_gram74_left.bind (run row17503Orientation.signs 37 0xa852a251823121a05120a210321021a99276a28572a121a0824021a9429882a5a285824042988240429882404298927672a142a021a050a8a041403197a1438151a8a984918484a140a1) = box17503_8_gram75_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa852a251823121a05120a210321021a99276a28572a121a0824021a9429882a5a285824042988240429882404298927672a142a021a050a8a041403197a1438151a8a984918484a140a1 box17503_8_gram75_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa852a251823121a05120a210321021a99276a28572a121a0824021a9429882a5a285824042988240429882404298927672a142a021a050a8a041 box17503_8_gram75_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa852a251823121a05120a210321021a99276a28572a121a0824021a9429882a5a2858240429882404298 box17503_8_gram75_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa852a251823121a05120a210321021a99276a28572a121a08240 box17503_8_gram75_run24_eq (box17503_8_gram75_run32_eq))))

def box17503_8_gram75 : Tree 11 := .close 37 0xa852a251823121a05120a210321021a99276a28572a121a0824021a9429882a5a285824042988240429882404298927672a142a021a050a8a041403197a1438151a8a984918484a140a1
private theorem box17503_8_gram75_checked : box17503_8_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram74_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram75_run (by decide +kernel)

private def box17503_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram74_right.bind (run row17503Orientation.signs 8 0xa092a052905295a192a1a271a251a980512021a97296927697a192a172a190a121a0a98051a850a89184908484a190a140a1a081))).map Grid.toRows)
private def box17503_8_gram76_run0 : Option (Grid 11) := box17503_8_gram76_run0Rows.map Grid.ofRows
private theorem box17503_8_gram76_run0_eq : (box17503_8_gram74_right.bind (run row17503Orientation.signs 8 0xa092a052905295a192a1a271a251a980512021a97296927697a192a172a190a121a0a98051a850a89184908484a190a140a1a081)) = box17503_8_gram76_run0 := by decide +kernel

private def box17503_8_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram76_run0.bind (run row17503Orientation.signs 8 0xa092a052905295a192a1a271a251a980512021a97296927697a192a172a190a121a0a980))).map Grid.toRows)
private def box17503_8_gram76_run8 : Option (Grid 11) := box17503_8_gram76_run8Rows.map Grid.ofRows
private theorem box17503_8_gram76_run8_eq : (box17503_8_gram76_run0.bind (run row17503Orientation.signs 8 0xa092a052905295a192a1a271a251a980512021a97296927697a192a172a190a121a0a980)) = box17503_8_gram76_run8 := by decide +kernel

private def box17503_8_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram76_run8.bind (run row17503Orientation.signs 8 0xa092a052905295a192a1a271a251a980512021a9))).map Grid.toRows)
private def box17503_8_gram76_run16 : Option (Grid 11) := box17503_8_gram76_run16Rows.map Grid.ofRows
private theorem box17503_8_gram76_run16_eq : (box17503_8_gram76_run8.bind (run row17503Orientation.signs 8 0xa092a052905295a192a1a271a251a980512021a9)) = box17503_8_gram76_run16 := by decide +kernel

private def box17503_8_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram76_run16.bind (run row17503Orientation.signs 2 0xa092a052))).map Grid.toRows)
private def box17503_8_gram76_run24 : Option (Grid 11) := box17503_8_gram76_run24Rows.map Grid.ofRows
private theorem box17503_8_gram76_run24_eq : (box17503_8_gram76_run16.bind (run row17503Orientation.signs 2 0xa092a052)) = box17503_8_gram76_run24 := by decide +kernel

private theorem box17503_8_gram76_run : box17503_8_gram74_right.bind (run row17503Orientation.signs 26 0xa092a052905295a192a1a271a251a980512021a97296927697a192a172a190a121a0a98051a850a89184908484a190a140a1a081) = box17503_8_gram76_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa092a052905295a192a1a271a251a980512021a97296927697a192a172a190a121a0a98051a850a89184908484a190a140a1a081 box17503_8_gram76_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa092a052905295a192a1a271a251a980512021a97296927697a192a172a190a121a0a980 box17503_8_gram76_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa092a052905295a192a1a271a251a980512021a9 box17503_8_gram76_run16_eq (box17503_8_gram76_run24_eq)))

def box17503_8_gram76 : Tree 11 := .close 26 0xa092a052905295a192a1a271a251a980512021a97296927697a192a172a190a121a0a98051a850a89184908484a190a140a1a081
private theorem box17503_8_gram76_checked : box17503_8_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram74_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram76_run (by decide +kernel)

def box17503_8_gram74 : Tree 11 := .split 11 0xa041403143819041918484a140a1a981a08184318031 1 10 (33989491680531) box17503_8_gram75 box17503_8_gram76
private theorem box17503_8_gram74_checked : box17503_8_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram66_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram74_run box17503_8_gram74_left_eq box17503_8_gram74_right_eq box17503_8_gram75_checked box17503_8_gram76_checked

def box17503_8_gram66 : Tree 11 := .split 6 0xa28582a5a28582a5a28582a5 1 8 (173611780115567) box17503_8_gram67 box17503_8_gram74
private theorem box17503_8_gram66_checked : box17503_8_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram60_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram66_run box17503_8_gram66_left_eq box17503_8_gram66_right_eq box17503_8_gram67_checked box17503_8_gram74_checked

def box17503_8_gram60 : Tree 11 := .split 0 0x0 8 10 (-172840822932960) box17503_8_gram61 box17503_8_gram66
private theorem box17503_8_gram60_checked : box17503_8_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram60_run box17503_8_gram60_left_eq box17503_8_gram60_right_eq box17503_8_gram61_checked box17503_8_gram66_checked

def box17503_8_gram50 : Tree 11 := .split 1 0x8431 1 10 (21366643384856) box17503_8_gram51 box17503_8_gram60
private theorem box17503_8_gram50_checked : box17503_8_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram50_run box17503_8_gram50_left_eq box17503_8_gram50_right_eq box17503_8_gram51_checked box17503_8_gram60_checked

def box17503_8_gram34 : Tree 11 := .split 11 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5 1 8 (149137040706825) box17503_8_gram35 box17503_8_gram50
theorem box17503_8_gram34_checked : box17503_8_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram34_run box17503_8_gram34_left_eq box17503_8_gram34_right_eq box17503_8_gram35_checked box17503_8_gram50_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
