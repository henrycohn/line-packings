module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram31_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28584a582a5a285))).map Grid.toRows)
private def box17503_7_gram32_run0 : Option (Grid 11) := box17503_7_gram32_run0Rows.map Grid.ofRows
private theorem box17503_7_gram32_run0_eq : (box17503_7_gram31_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28584a582a5a285)) = box17503_7_gram32_run0 := by decide +kernel

private def box17503_7_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram32_run0.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_7_gram32_run8 : Option (Grid 11) := box17503_7_gram32_run8Rows.map Grid.ofRows
private theorem box17503_7_gram32_run8_eq : (box17503_7_gram32_run0.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_7_gram32_run8 := by decide +kernel

private theorem box17503_7_gram32_run : box17503_7_gram31_left.bind (run row17503Orientation.signs 10 0xa28582a5a28582a5a28582a5a28584a582a5a285) = box17503_7_gram32_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a5a28582a5a28582a5a28584a582a5a285 box17503_7_gram32_run0_eq (box17503_7_gram32_run8_eq)

private def box17503_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram32_run8 0 0 1 8 (148537777264360) false).map Grid.toRows)
private def box17503_7_gram32_left : Option (Grid 11) := box17503_7_gram32_leftRows.map Grid.ofRows
private theorem box17503_7_gram32_left_eq : splitChild? row17503Orientation.signs box17503_7_gram32_run8 0 0 1 8 (148537777264360) false = box17503_7_gram32_left := by decide +kernel

private def box17503_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram32_run8 0 0 1 8 (148537777264360) true).map Grid.toRows)
private def box17503_7_gram32_right : Option (Grid 11) := box17503_7_gram32_rightRows.map Grid.ofRows
private theorem box17503_7_gram32_right_eq : splitChild? row17503Orientation.signs box17503_7_gram32_run8 0 0 1 8 (148537777264360) true = box17503_7_gram32_right := by decide +kernel

private def box17503_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram32_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_7_gram33_run0 : Option (Grid 11) := box17503_7_gram33_run0Rows.map Grid.ofRows
private theorem box17503_7_gram33_run0_eq : (box17503_7_gram32_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_7_gram33_run0 := by decide +kernel

private theorem box17503_7_gram33_run : box17503_7_gram32_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_7_gram33_run0 :=
  box17503_7_gram33_run0_eq

private def box17503_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram33_run0 0 0 1 10 (20257553397646) false).map Grid.toRows)
private def box17503_7_gram33_left : Option (Grid 11) := box17503_7_gram33_leftRows.map Grid.ofRows
private theorem box17503_7_gram33_left_eq : splitChild? row17503Orientation.signs box17503_7_gram33_run0 0 0 1 10 (20257553397646) false = box17503_7_gram33_left := by decide +kernel

private def box17503_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram33_run0 0 0 1 10 (20257553397646) true).map Grid.toRows)
private def box17503_7_gram33_right : Option (Grid 11) := box17503_7_gram33_rightRows.map Grid.ofRows
private theorem box17503_7_gram33_right_eq : splitChild? row17503Orientation.signs box17503_7_gram33_run0 0 0 1 10 (20257553397646) true = box17503_7_gram33_right := by decide +kernel

private def box17503_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram33_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_7_gram34_run0 : Option (Grid 11) := box17503_7_gram34_run0Rows.map Grid.ofRows
private theorem box17503_7_gram34_run0_eq : (box17503_7_gram33_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_7_gram34_run0 := by decide +kernel

private theorem box17503_7_gram34_run : box17503_7_gram33_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_7_gram34_run0 :=
  box17503_7_gram34_run0_eq

private def box17503_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram34_run0 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram34_left : Option (Grid 11) := box17503_7_gram34_leftRows.map Grid.ofRows
private theorem box17503_7_gram34_left_eq : splitChild? row17503Orientation.signs box17503_7_gram34_run0 0 0 8 10 (-172313925735363) false = box17503_7_gram34_left := by decide +kernel

private def box17503_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram34_run0 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram34_right : Option (Grid 11) := box17503_7_gram34_rightRows.map Grid.ofRows
private theorem box17503_7_gram34_right_eq : splitChild? row17503Orientation.signs box17503_7_gram34_run0 0 0 8 10 (-172313925735363) true = box17503_7_gram34_right := by decide +kernel

private def box17503_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram34_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28572a182312130321021a9927672a12130321021a9927697a1a98484a1))).map Grid.toRows)
private def box17503_7_gram35_run0 : Option (Grid 11) := box17503_7_gram35_run0Rows.map Grid.ofRows
private theorem box17503_7_gram35_run0_eq : (box17503_7_gram34_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28572a182312130321021a9927672a12130321021a9927697a1a98484a1)) = box17503_7_gram35_run0 := by decide +kernel

private def box17503_7_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram35_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28572a182312130321021a99276))).map Grid.toRows)
private def box17503_7_gram35_run8 : Option (Grid 11) := box17503_7_gram35_run8Rows.map Grid.ofRows
private theorem box17503_7_gram35_run8_eq : (box17503_7_gram35_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28572a182312130321021a99276)) = box17503_7_gram35_run8 := by decide +kernel

private def box17503_7_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram35_run8.bind (run row17503Orientation.signs 7 0x8021218021308210321021a99276))).map Grid.toRows)
private def box17503_7_gram35_run16 : Option (Grid 11) := box17503_7_gram35_run16Rows.map Grid.ofRows
private theorem box17503_7_gram35_run16_eq : (box17503_7_gram35_run8.bind (run row17503Orientation.signs 7 0x8021218021308210321021a99276)) = box17503_7_gram35_run16 := by decide +kernel

private theorem box17503_7_gram35_run : box17503_7_gram34_left.bind (run row17503Orientation.signs 23 0x8021218021308210321021a9927682a5a28572a182312130321021a9927672a12130321021a9927697a1a98484a1) = box17503_7_gram35_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8021218021308210321021a9927682a5a28572a182312130321021a9927672a12130321021a9927697a1a98484a1 box17503_7_gram35_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8021218021308210321021a9927682a5a28572a182312130321021a99276 box17503_7_gram35_run8_eq (box17503_7_gram35_run16_eq))

def box17503_7_gram35 : Tree 11 := .close 23 0x8021218021308210321021a9927682a5a28572a182312130321021a9927672a12130321021a9927697a1a98484a1
private theorem box17503_7_gram35_checked : box17503_7_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram35_run (by decide +kernel)

private def box17503_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram34_right.bind (run row17503Orientation.signs 8 0x21a77296a285718397a192a182a197812130321021a8a285a98487a184a182a1))).map Grid.toRows)
private def box17503_7_gram36_run0 : Option (Grid 11) := box17503_7_gram36_run0Rows.map Grid.ofRows
private theorem box17503_7_gram36_run0_eq : (box17503_7_gram34_right.bind (run row17503Orientation.signs 8 0x21a77296a285718397a192a182a197812130321021a8a285a98487a184a182a1)) = box17503_7_gram36_run0 := by decide +kernel

private def box17503_7_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram36_run0.bind (run row17503Orientation.signs 8 0x21a77296a285718397a192a182a19781))).map Grid.toRows)
private def box17503_7_gram36_run8 : Option (Grid 11) := box17503_7_gram36_run8Rows.map Grid.ofRows
private theorem box17503_7_gram36_run8_eq : (box17503_7_gram36_run0.bind (run row17503Orientation.signs 8 0x21a77296a285718397a192a182a19781)) = box17503_7_gram36_run8 := by decide +kernel

private theorem box17503_7_gram36_run : box17503_7_gram34_right.bind (run row17503Orientation.signs 16 0x21a77296a285718397a192a182a197812130321021a8a285a98487a184a182a1) = box17503_7_gram36_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a285718397a192a182a197812130321021a8a285a98487a184a182a1 box17503_7_gram36_run0_eq (box17503_7_gram36_run8_eq)

def box17503_7_gram36 : Tree 11 := .close 16 0x21a77296a285718397a192a182a197812130321021a8a285a98487a184a182a1
private theorem box17503_7_gram36_checked : box17503_7_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram36_run (by decide +kernel)

def box17503_7_gram34 : Tree 11 := .split 1 0x72a1 8 10 (-172313925735363) box17503_7_gram35 box17503_7_gram36
private theorem box17503_7_gram34_checked : box17503_7_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram34_run box17503_7_gram34_left_eq box17503_7_gram34_right_eq box17503_7_gram35_checked box17503_7_gram36_checked

private def box17503_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram33_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041))).map Grid.toRows)
private def box17503_7_gram37_run0 : Option (Grid 11) := box17503_7_gram37_run0Rows.map Grid.ofRows
private theorem box17503_7_gram37_run0_eq : (box17503_7_gram33_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041)) = box17503_7_gram37_run0 := by decide +kernel

private theorem box17503_7_gram37_run : box17503_7_gram33_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041) = box17503_7_gram37_run0 :=
  box17503_7_gram37_run0_eq

private def box17503_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram37_run0 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram37_left : Option (Grid 11) := box17503_7_gram37_leftRows.map Grid.ofRows
private theorem box17503_7_gram37_left_eq : splitChild? row17503Orientation.signs box17503_7_gram37_run0 0 0 8 10 (-172313925735363) false = box17503_7_gram37_left := by decide +kernel

private def box17503_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram37_run0 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram37_right : Option (Grid 11) := box17503_7_gram37_rightRows.map Grid.ofRows
private theorem box17503_7_gram37_right_eq : splitChild? row17503Orientation.signs box17503_7_gram37_run0 0 0 8 10 (-172313925735363) true = box17503_7_gram37_right := by decide +kernel

private def box17503_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram37_left.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_7_gram38_run0 : Option (Grid 11) := box17503_7_gram38_run0Rows.map Grid.ofRows
private theorem box17503_7_gram38_run0_eq : (box17503_7_gram37_left.bind (run row17503Orientation.signs 1 0x9041)) = box17503_7_gram38_run0 := by decide +kernel

private theorem box17503_7_gram38_run : box17503_7_gram37_left.bind (run row17503Orientation.signs 1 0x9041) = box17503_7_gram38_run0 :=
  box17503_7_gram38_run0_eq

private def box17503_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram38_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram38_left : Option (Grid 11) := box17503_7_gram38_leftRows.map Grid.ofRows
private theorem box17503_7_gram38_left_eq : splitChild? row17503Orientation.signs box17503_7_gram38_run0 0 0 1 8 (123978338667382) false = box17503_7_gram38_left := by decide +kernel

private def box17503_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram38_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram38_right : Option (Grid 11) := box17503_7_gram38_rightRows.map Grid.ofRows
private theorem box17503_7_gram38_right_eq : splitChild? row17503Orientation.signs box17503_7_gram38_run0 0 0 1 8 (123978338667382) true = box17503_7_gram38_right := by decide +kernel

private def box17503_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram38_left.bind (run row17503Orientation.signs 8 0x2187729682a5a28592a182a182712180918497a187a1a9818031))).map Grid.toRows)
private def box17503_7_gram39_run0 : Option (Grid 11) := box17503_7_gram39_run0Rows.map Grid.ofRows
private theorem box17503_7_gram39_run0_eq : (box17503_7_gram38_left.bind (run row17503Orientation.signs 8 0x2187729682a5a28592a182a182712180918497a187a1a9818031)) = box17503_7_gram39_run0 := by decide +kernel

private def box17503_7_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram39_run0.bind (run row17503Orientation.signs 5 0x2187729682a5a28592a1))).map Grid.toRows)
private def box17503_7_gram39_run8 : Option (Grid 11) := box17503_7_gram39_run8Rows.map Grid.ofRows
private theorem box17503_7_gram39_run8_eq : (box17503_7_gram39_run0.bind (run row17503Orientation.signs 5 0x2187729682a5a28592a1)) = box17503_7_gram39_run8 := by decide +kernel

private theorem box17503_7_gram39_run : box17503_7_gram38_left.bind (run row17503Orientation.signs 13 0x2187729682a5a28592a182a182712180918497a187a1a9818031) = box17503_7_gram39_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x2187729682a5a28592a182a182712180918497a187a1a9818031 box17503_7_gram39_run0_eq (box17503_7_gram39_run8_eq)

def box17503_7_gram39 : Tree 11 := .close 13 0x2187729682a5a28592a182a182712180918497a187a1a9818031
private theorem box17503_7_gram39_checked : box17503_7_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram39_run (by decide +kernel)

private def box17503_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram38_right.bind (run row17503Orientation.signs 8 0xa98090a1a980a04140319184908484a14381a0818031))).map Grid.toRows)
private def box17503_7_gram40_run0 : Option (Grid 11) := box17503_7_gram40_run0Rows.map Grid.ofRows
private theorem box17503_7_gram40_run0_eq : (box17503_7_gram38_right.bind (run row17503Orientation.signs 8 0xa98090a1a980a04140319184908484a14381a0818031)) = box17503_7_gram40_run0 := by decide +kernel

private def box17503_7_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram40_run0.bind (run row17503Orientation.signs 3 0xa98090a1a980))).map Grid.toRows)
private def box17503_7_gram40_run8 : Option (Grid 11) := box17503_7_gram40_run8Rows.map Grid.ofRows
private theorem box17503_7_gram40_run8_eq : (box17503_7_gram40_run0.bind (run row17503Orientation.signs 3 0xa98090a1a980)) = box17503_7_gram40_run8 := by decide +kernel

private theorem box17503_7_gram40_run : box17503_7_gram38_right.bind (run row17503Orientation.signs 11 0xa98090a1a980a04140319184908484a14381a0818031) = box17503_7_gram40_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa98090a1a980a04140319184908484a14381a0818031 box17503_7_gram40_run0_eq (box17503_7_gram40_run8_eq)

private def box17503_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram40_run8 0 0 1 10 (32928917759122) false).map Grid.toRows)
private def box17503_7_gram40_left : Option (Grid 11) := box17503_7_gram40_leftRows.map Grid.ofRows
private theorem box17503_7_gram40_left_eq : splitChild? row17503Orientation.signs box17503_7_gram40_run8 0 0 1 10 (32928917759122) false = box17503_7_gram40_left := by decide +kernel

private def box17503_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram40_run8 0 0 1 10 (32928917759122) true).map Grid.toRows)
private def box17503_7_gram40_right : Option (Grid 11) := box17503_7_gram40_rightRows.map Grid.ofRows
private theorem box17503_7_gram40_right_eq : splitChild? row17503Orientation.signs box17503_7_gram40_run8 0 0 1 10 (32928917759122) true = box17503_7_gram40_right := by decide +kernel

private def box17503_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram40_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9802130321021a992769184908497a184a172a1))).map Grid.toRows)
private def box17503_7_gram41_run0 : Option (Grid 11) := box17503_7_gram41_run0Rows.map Grid.ofRows
private theorem box17503_7_gram41_run0_eq : (box17503_7_gram40_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9802130321021a992769184908497a184a172a1)) = box17503_7_gram41_run0 := by decide +kernel

private def box17503_7_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram41_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9802130))).map Grid.toRows)
private def box17503_7_gram41_run8 : Option (Grid 11) := box17503_7_gram41_run8Rows.map Grid.ofRows
private theorem box17503_7_gram41_run8_eq : (box17503_7_gram41_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a18231a9802130)) = box17503_7_gram41_run8 := by decide +kernel

private theorem box17503_7_gram41_run : box17503_7_gram40_left.bind (run row17503Orientation.signs 16 0x21a77296a28597a192a18231a9802130321021a992769184908497a184a172a1) = box17503_7_gram41_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a18231a9802130321021a992769184908497a184a172a1 box17503_7_gram41_run0_eq (box17503_7_gram41_run8_eq)

def box17503_7_gram41 : Tree 11 := .close 16 0x21a77296a28597a192a18231a9802130321021a992769184908497a184a172a1
private theorem box17503_7_gram41_checked : box17503_7_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram41_run (by decide +kernel)

private def box17503_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram40_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a1a98072a190a1a081))).map Grid.toRows)
private def box17503_7_gram42_run0 : Option (Grid 11) := box17503_7_gram42_run0Rows.map Grid.ofRows
private theorem box17503_7_gram42_run0_eq : (box17503_7_gram40_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a1a98072a190a1a081)) = box17503_7_gram42_run0 := by decide +kernel

private def box17503_7_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram42_run0.bind (run row17503Orientation.signs 6 0x21a77296a28592a182312130))).map Grid.toRows)
private def box17503_7_gram42_run8 : Option (Grid 11) := box17503_7_gram42_run8Rows.map Grid.ofRows
private theorem box17503_7_gram42_run8_eq : (box17503_7_gram42_run0.bind (run row17503Orientation.signs 6 0x21a77296a28592a182312130)) = box17503_7_gram42_run8 := by decide +kernel

private theorem box17503_7_gram42_run : box17503_7_gram40_right.bind (run row17503Orientation.signs 14 0x21a77296a28592a182312130321021a9927697a1a98072a190a1a081) = box17503_7_gram42_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a28592a182312130321021a9927697a1a98072a190a1a081 box17503_7_gram42_run0_eq (box17503_7_gram42_run8_eq)

def box17503_7_gram42 : Tree 11 := .close 14 0x21a77296a28592a182312130321021a9927697a1a98072a190a1a081
private theorem box17503_7_gram42_checked : box17503_7_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram42_run (by decide +kernel)

def box17503_7_gram40 : Tree 11 := .split 11 0xa98090a1a980a04140319184908484a14381a0818031 1 10 (32928917759122) box17503_7_gram41 box17503_7_gram42
private theorem box17503_7_gram40_checked : box17503_7_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram40_run box17503_7_gram40_left_eq box17503_7_gram40_right_eq box17503_7_gram41_checked box17503_7_gram42_checked

def box17503_7_gram38 : Tree 11 := .split 1 0x9041 1 8 (123978338667382) box17503_7_gram39 box17503_7_gram40
private theorem box17503_7_gram38_checked : box17503_7_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram38_run box17503_7_gram38_left_eq box17503_7_gram38_right_eq box17503_7_gram39_checked box17503_7_gram40_checked

private def box17503_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram37_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_7_gram43_run0 : Option (Grid 11) := box17503_7_gram43_run0Rows.map Grid.ofRows
private theorem box17503_7_gram43_run0_eq : (box17503_7_gram37_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_7_gram43_run0 := by decide +kernel

private theorem box17503_7_gram43_run : box17503_7_gram37_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_7_gram43_run0 :=
  box17503_7_gram43_run0_eq

private def box17503_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram43_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram43_left : Option (Grid 11) := box17503_7_gram43_leftRows.map Grid.ofRows
private theorem box17503_7_gram43_left_eq : splitChild? row17503Orientation.signs box17503_7_gram43_run0 0 0 1 8 (123978338667382) false = box17503_7_gram43_left := by decide +kernel

private def box17503_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram43_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram43_right : Option (Grid 11) := box17503_7_gram43_rightRows.map Grid.ofRows
private theorem box17503_7_gram43_right_eq : splitChild? row17503Orientation.signs box17503_7_gram43_run0 0 0 1 8 (123978338667382) true = box17503_7_gram43_right := by decide +kernel

private def box17503_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram43_left.bind (run row17503Orientation.signs 8 0xa280a08782a5a285708387a182a1a0818031))).map Grid.toRows)
private def box17503_7_gram44_run0 : Option (Grid 11) := box17503_7_gram44_run0Rows.map Grid.ofRows
private theorem box17503_7_gram44_run0_eq : (box17503_7_gram43_left.bind (run row17503Orientation.signs 8 0xa280a08782a5a285708387a182a1a0818031)) = box17503_7_gram44_run0 := by decide +kernel

private def box17503_7_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram44_run0.bind (run row17503Orientation.signs 1 0xa280))).map Grid.toRows)
private def box17503_7_gram44_run8 : Option (Grid 11) := box17503_7_gram44_run8Rows.map Grid.ofRows
private theorem box17503_7_gram44_run8_eq : (box17503_7_gram44_run0.bind (run row17503Orientation.signs 1 0xa280)) = box17503_7_gram44_run8 := by decide +kernel

private theorem box17503_7_gram44_run : box17503_7_gram43_left.bind (run row17503Orientation.signs 9 0xa280a08782a5a285708387a182a1a0818031) = box17503_7_gram44_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa280a08782a5a285708387a182a1a0818031 box17503_7_gram44_run0_eq (box17503_7_gram44_run8_eq)

def box17503_7_gram44 : Tree 11 := .close 9 0xa280a08782a5a285708387a182a1a0818031
private theorem box17503_7_gram44_checked : box17503_7_gram44.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram44_run (by decide +kernel)

private def box17503_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram43_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a021a951879276a285a07397a175a182a172a19781a2515187708387a175a175a851a8918487a3518384a1a981a381a081))).map Grid.toRows)
private def box17503_7_gram45_run0 : Option (Grid 11) := box17503_7_gram45_run0Rows.map Grid.ofRows
private theorem box17503_7_gram45_run0_eq : (box17503_7_gram43_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a021a951879276a285a07397a175a182a172a19781a2515187708387a175a175a851a8918487a3518384a1a981a381a081)) = box17503_7_gram45_run0 := by decide +kernel

private def box17503_7_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram45_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a021a951879276a285a07397a175a182a172a19781a2515187708387a175a175a8))).map Grid.toRows)
private def box17503_7_gram45_run8 : Option (Grid 11) := box17503_7_gram45_run8Rows.map Grid.ofRows
private theorem box17503_7_gram45_run8_eq : (box17503_7_gram45_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a021a951879276a285a07397a175a182a172a19781a2515187708387a175a175a8)) = box17503_7_gram45_run8 := by decide +kernel

private def box17503_7_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram45_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a021a951879276a285a07397a175a182a1))).map Grid.toRows)
private def box17503_7_gram45_run16 : Option (Grid 11) := box17503_7_gram45_run16Rows.map Grid.ofRows
private theorem box17503_7_gram45_run16_eq : (box17503_7_gram45_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a021a951879276a285a07397a175a182a1)) = box17503_7_gram45_run16 := by decide +kernel

private def box17503_7_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram45_run16.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a0))).map Grid.toRows)
private def box17503_7_gram45_run24 : Option (Grid 11) := box17503_7_gram45_run24Rows.map Grid.ofRows
private theorem box17503_7_gram45_run24_eq : (box17503_7_gram45_run16.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a92121a0)) = box17503_7_gram45_run24 := by decide +kernel

private theorem box17503_7_gram45_run : box17503_7_gram43_right.bind (run row17503Orientation.signs 32 0x9276976297a192a172a1a251a92121a021a951879276a285a07397a175a182a172a19781a2515187708387a175a175a851a8918487a3518384a1a981a381a081) = box17503_7_gram45_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9276976297a192a172a1a251a92121a021a951879276a285a07397a175a182a172a19781a2515187708387a175a175a851a8918487a3518384a1a981a381a081 box17503_7_gram45_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9276976297a192a172a1a251a92121a021a951879276a285a07397a175a182a172a19781a2515187708387a175a175a8 box17503_7_gram45_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9276976297a192a172a1a251a92121a021a951879276a285a07397a175a182a1 box17503_7_gram45_run16_eq (box17503_7_gram45_run24_eq)))

def box17503_7_gram45 : Tree 11 := .close 32 0x9276976297a192a172a1a251a92121a021a951879276a285a07397a175a182a172a19781a2515187708387a175a175a851a8918487a3518384a1a981a381a081
private theorem box17503_7_gram45_checked : box17503_7_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram45_run (by decide +kernel)

def box17503_7_gram43 : Tree 11 := .split 1 0x53a8 1 8 (123978338667382) box17503_7_gram44 box17503_7_gram45
private theorem box17503_7_gram43_checked : box17503_7_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram43_run box17503_7_gram43_left_eq box17503_7_gram43_right_eq box17503_7_gram44_checked box17503_7_gram45_checked

def box17503_7_gram37 : Tree 11 := .split 4 0xa341438184a1a041 8 10 (-172313925735363) box17503_7_gram38 box17503_7_gram43
private theorem box17503_7_gram37_checked : box17503_7_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram37_run box17503_7_gram37_left_eq box17503_7_gram37_right_eq box17503_7_gram38_checked box17503_7_gram43_checked

def box17503_7_gram33 : Tree 11 := .split 2 0x40818031 1 10 (20257553397646) box17503_7_gram34 box17503_7_gram37
private theorem box17503_7_gram33_checked : box17503_7_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram33_run box17503_7_gram33_left_eq box17503_7_gram33_right_eq box17503_7_gram34_checked box17503_7_gram37_checked

private def box17503_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram32_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_7_gram46_run0 : Option (Grid 11) := box17503_7_gram46_run0Rows.map Grid.ofRows
private theorem box17503_7_gram46_run0_eq : (box17503_7_gram32_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_7_gram46_run0 := by decide +kernel

private theorem box17503_7_gram46_run : box17503_7_gram32_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_7_gram46_run0 :=
  box17503_7_gram46_run0_eq

private def box17503_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram46_run0 0 0 1 10 (20257553397646) false).map Grid.toRows)
private def box17503_7_gram46_left : Option (Grid 11) := box17503_7_gram46_leftRows.map Grid.ofRows
private theorem box17503_7_gram46_left_eq : splitChild? row17503Orientation.signs box17503_7_gram46_run0 0 0 1 10 (20257553397646) false = box17503_7_gram46_left := by decide +kernel

private def box17503_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram46_run0 0 0 1 10 (20257553397646) true).map Grid.toRows)
private def box17503_7_gram46_right : Option (Grid 11) := box17503_7_gram46_rightRows.map Grid.ofRows
private theorem box17503_7_gram46_right_eq : splitChild? row17503Orientation.signs box17503_7_gram46_run0 0 0 1 10 (20257553397646) true = box17503_7_gram46_right := by decide +kernel

private def box17503_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram46_left.bind (run row17503Orientation.signs 2 0x72a1a371))).map Grid.toRows)
private def box17503_7_gram47_run0 : Option (Grid 11) := box17503_7_gram47_run0Rows.map Grid.ofRows
private theorem box17503_7_gram47_run0_eq : (box17503_7_gram46_left.bind (run row17503Orientation.signs 2 0x72a1a371)) = box17503_7_gram47_run0 := by decide +kernel

private theorem box17503_7_gram47_run : box17503_7_gram46_left.bind (run row17503Orientation.signs 2 0x72a1a371) = box17503_7_gram47_run0 :=
  box17503_7_gram47_run0_eq

private def box17503_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram47_run0 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram47_left : Option (Grid 11) := box17503_7_gram47_leftRows.map Grid.ofRows
private theorem box17503_7_gram47_left_eq : splitChild? row17503Orientation.signs box17503_7_gram47_run0 0 0 8 10 (-172313925735363) false = box17503_7_gram47_left := by decide +kernel

private def box17503_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram47_run0 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram47_right : Option (Grid 11) := box17503_7_gram47_rightRows.map Grid.ofRows
private theorem box17503_7_gram47_right_eq : splitChild? row17503Orientation.signs box17503_7_gram47_run0 0 0 8 10 (-172313925735363) true = box17503_7_gram47_right := by decide +kernel

private def box17503_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram47_left.bind (run row17503Orientation.signs 4 0x927697a1a98484a1))).map Grid.toRows)
private def box17503_7_gram48_run0 : Option (Grid 11) := box17503_7_gram48_run0Rows.map Grid.ofRows
private theorem box17503_7_gram48_run0_eq : (box17503_7_gram47_left.bind (run row17503Orientation.signs 4 0x927697a1a98484a1)) = box17503_7_gram48_run0 := by decide +kernel

private theorem box17503_7_gram48_run : box17503_7_gram47_left.bind (run row17503Orientation.signs 4 0x927697a1a98484a1) = box17503_7_gram48_run0 :=
  box17503_7_gram48_run0_eq

private def box17503_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram48_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram48_left : Option (Grid 11) := box17503_7_gram48_leftRows.map Grid.ofRows
private theorem box17503_7_gram48_left_eq : splitChild? row17503Orientation.signs box17503_7_gram48_run0 0 0 1 8 (173097215861337) false = box17503_7_gram48_left := by decide +kernel

private def box17503_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram48_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram48_right : Option (Grid 11) := box17503_7_gram48_rightRows.map Grid.ofRows
private theorem box17503_7_gram48_right_eq : splitChild? row17503Orientation.signs box17503_7_gram48_run0 0 0 1 8 (173097215861337) true = box17503_7_gram48_right := by decide +kernel

private def box17503_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram48_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a381a34182312130321021a9a98484a14381))).map Grid.toRows)
private def box17503_7_gram49_run0 : Option (Grid 11) := box17503_7_gram49_run0Rows.map Grid.ofRows
private theorem box17503_7_gram49_run0_eq : (box17503_7_gram48_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a381a34182312130321021a9a98484a14381)) = box17503_7_gram49_run0 := by decide +kernel

private def box17503_7_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram49_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a381))).map Grid.toRows)
private def box17503_7_gram49_run8 : Option (Grid 11) := box17503_7_gram49_run8Rows.map Grid.ofRows
private theorem box17503_7_gram49_run8_eq : (box17503_7_gram49_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a381)) = box17503_7_gram49_run8 := by decide +kernel

private theorem box17503_7_gram49_run : box17503_7_gram48_left.bind (run row17503Orientation.signs 16 0x312021a932a8927682a5a28572a1a381a34182312130321021a9a98484a14381) = box17503_7_gram49_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x312021a932a8927682a5a28572a1a381a34182312130321021a9a98484a14381 box17503_7_gram49_run0_eq (box17503_7_gram49_run8_eq)

def box17503_7_gram49 : Tree 11 := .close 16 0x312021a932a8927682a5a28572a1a381a34182312130321021a9a98484a14381
private theorem box17503_7_gram49_checked : box17503_7_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram49_run (by decide +kernel)

private def box17503_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram48_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_7_gram50_run0 : Option (Grid 11) := box17503_7_gram50_run0Rows.map Grid.ofRows
private theorem box17503_7_gram50_run0_eq : (box17503_7_gram48_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_7_gram50_run0 := by decide +kernel

private theorem box17503_7_gram50_run : box17503_7_gram48_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_7_gram50_run0 :=
  box17503_7_gram50_run0_eq

def box17503_7_gram50 : Tree 11 := .close 2 0xa0848431
private theorem box17503_7_gram50_checked : box17503_7_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram50_run (by decide +kernel)

def box17503_7_gram48 : Tree 11 := .split 4 0x927697a1a98484a1 1 8 (173097215861337) box17503_7_gram49 box17503_7_gram50
private theorem box17503_7_gram48_checked : box17503_7_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram48_run box17503_7_gram48_left_eq box17503_7_gram48_right_eq box17503_7_gram49_checked box17503_7_gram50_checked

private def box17503_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram47_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_7_gram51_run0 : Option (Grid 11) := box17503_7_gram51_run0Rows.map Grid.ofRows
private theorem box17503_7_gram51_run0_eq : (box17503_7_gram47_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_7_gram51_run0 := by decide +kernel

private theorem box17503_7_gram51_run : box17503_7_gram47_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_7_gram51_run0 :=
  box17503_7_gram51_run0_eq

private def box17503_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram51_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram51_left : Option (Grid 11) := box17503_7_gram51_leftRows.map Grid.ofRows
private theorem box17503_7_gram51_left_eq : splitChild? row17503Orientation.signs box17503_7_gram51_run0 0 0 1 8 (173097215861337) false = box17503_7_gram51_left := by decide +kernel

private def box17503_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram51_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram51_right : Option (Grid 11) := box17503_7_gram51_rightRows.map Grid.ofRows
private theorem box17503_7_gram51_right_eq : splitChild? row17503Orientation.signs box17503_7_gram51_run0 0 0 1 8 (173097215861337) true = box17503_7_gram51_right := by decide +kernel

private def box17503_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram51_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a07397a175a172a19781a251a04140315187708387a175a1a984918487a3518384a1a3814381))).map Grid.toRows)
private def box17503_7_gram52_run0 : Option (Grid 11) := box17503_7_gram52_run0Rows.map Grid.ofRows
private theorem box17503_7_gram52_run0_eq : (box17503_7_gram51_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a07397a175a172a19781a251a04140315187708387a175a1a984918487a3518384a1a3814381)) = box17503_7_gram52_run0 := by decide +kernel

private def box17503_7_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram52_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a07397a175a172a19781a251a04140315187708387a1))).map Grid.toRows)
private def box17503_7_gram52_run8 : Option (Grid 11) := box17503_7_gram52_run8Rows.map Grid.ofRows
private theorem box17503_7_gram52_run8_eq : (box17503_7_gram52_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a07397a175a172a19781a251a04140315187708387a1)) = box17503_7_gram52_run8 := by decide +kernel

private def box17503_7_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram52_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a07397a175a1))).map Grid.toRows)
private def box17503_7_gram52_run16 : Option (Grid 11) := box17503_7_gram52_run16Rows.map Grid.ofRows
private theorem box17503_7_gram52_run16_eq : (box17503_7_gram52_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a07397a175a1)) = box17503_7_gram52_run16 := by decide +kernel

private def box17503_7_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram52_run16.bind (run row17503Orientation.signs 3 0xa25121a05120))).map Grid.toRows)
private def box17503_7_gram52_run24 : Option (Grid 11) := box17503_7_gram52_run24Rows.map Grid.ofRows
private theorem box17503_7_gram52_run24_eq : (box17503_7_gram52_run16.bind (run row17503Orientation.signs 3 0xa25121a05120)) = box17503_7_gram52_run24 := by decide +kernel

private theorem box17503_7_gram52_run : box17503_7_gram51_left.bind (run row17503Orientation.signs 27 0xa25121a05120a21021a9518750879276a07397a175a172a19781a251a04140315187708387a175a1a984918487a3518384a1a3814381) = box17503_7_gram52_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa25121a05120a21021a9518750879276a07397a175a172a19781a251a04140315187708387a175a1a984918487a3518384a1a3814381 box17503_7_gram52_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a05120a21021a9518750879276a07397a175a172a19781a251a04140315187708387a1 box17503_7_gram52_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a05120a21021a9518750879276a07397a175a1 box17503_7_gram52_run16_eq (box17503_7_gram52_run24_eq)))

def box17503_7_gram52 : Tree 11 := .close 27 0xa25121a05120a21021a9518750879276a07397a175a172a19781a251a04140315187708387a175a1a984918487a3518384a1a3814381
private theorem box17503_7_gram52_checked : box17503_7_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram52_run (by decide +kernel)

private def box17503_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram51_right.bind (run row17503Orientation.signs 8 0xa041403150a8927697a14381a0414031a98484a14381a08184318031))).map Grid.toRows)
private def box17503_7_gram53_run0 : Option (Grid 11) := box17503_7_gram53_run0Rows.map Grid.ofRows
private theorem box17503_7_gram53_run0_eq : (box17503_7_gram51_right.bind (run row17503Orientation.signs 8 0xa041403150a8927697a14381a0414031a98484a14381a08184318031)) = box17503_7_gram53_run0 := by decide +kernel

private def box17503_7_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram53_run0.bind (run row17503Orientation.signs 6 0xa041403150a8927697a14381))).map Grid.toRows)
private def box17503_7_gram53_run8 : Option (Grid 11) := box17503_7_gram53_run8Rows.map Grid.ofRows
private theorem box17503_7_gram53_run8_eq : (box17503_7_gram53_run0.bind (run row17503Orientation.signs 6 0xa041403150a8927697a14381)) = box17503_7_gram53_run8 := by decide +kernel

private theorem box17503_7_gram53_run : box17503_7_gram51_right.bind (run row17503Orientation.signs 14 0xa041403150a8927697a14381a0414031a98484a14381a08184318031) = box17503_7_gram53_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa041403150a8927697a14381a0414031a98484a14381a08184318031 box17503_7_gram53_run0_eq (box17503_7_gram53_run8_eq)

private def box17503_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram53_run8 0 0 8 10 (-159642561373887) false).map Grid.toRows)
private def box17503_7_gram53_left : Option (Grid 11) := box17503_7_gram53_leftRows.map Grid.ofRows
private theorem box17503_7_gram53_left_eq : splitChild? row17503Orientation.signs box17503_7_gram53_run8 0 0 8 10 (-159642561373887) false = box17503_7_gram53_left := by decide +kernel

private def box17503_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram53_run8 0 0 8 10 (-159642561373887) true).map Grid.toRows)
private def box17503_7_gram53_right : Option (Grid 11) := box17503_7_gram53_rightRows.map Grid.ofRows
private theorem box17503_7_gram53_right_eq : splitChild? row17503Orientation.signs box17503_7_gram53_run8 0 0 8 10 (-159642561373887) true = box17503_7_gram53_right := by decide +kernel

private def box17503_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram53_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121305120321021a951a850a8a98484a1))).map Grid.toRows)
private def box17503_7_gram54_run0 : Option (Grid 11) := box17503_7_gram54_run0Rows.map Grid.ofRows
private theorem box17503_7_gram54_run0_eq : (box17503_7_gram53_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121305120321021a951a850a8a98484a1)) = box17503_7_gram54_run0 := by decide +kernel

private def box17503_7_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram54_run0.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251))).map Grid.toRows)
private def box17503_7_gram54_run8 : Option (Grid 11) := box17503_7_gram54_run8Rows.map Grid.ofRows
private theorem box17503_7_gram54_run8_eq : (box17503_7_gram54_run0.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251)) = box17503_7_gram54_run8 := by decide +kernel

private theorem box17503_7_gram54_run : box17503_7_gram53_left.bind (run row17503Orientation.signs 13 0x976297a192a172a1a25121305120321021a951a850a8a98484a1) = box17503_7_gram54_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x976297a192a172a1a25121305120321021a951a850a8a98484a1 box17503_7_gram54_run0_eq (box17503_7_gram54_run8_eq)

def box17503_7_gram54 : Tree 11 := .close 13 0x976297a192a172a1a25121305120321021a951a850a8a98484a1
private theorem box17503_7_gram54_checked : box17503_7_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram54_run (by decide +kernel)

private def box17503_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram53_right.bind (run row17503Orientation.signs 8 0x5031502121305120321021a950a89276a07350a272a170a1a25153a851a8a07370a1a3815120))).map Grid.toRows)
private def box17503_7_gram55_run0 : Option (Grid 11) := box17503_7_gram55_run0Rows.map Grid.ofRows
private theorem box17503_7_gram55_run0_eq : (box17503_7_gram53_right.bind (run row17503Orientation.signs 8 0x5031502121305120321021a950a89276a07350a272a170a1a25153a851a8a07370a1a3815120)) = box17503_7_gram55_run0 := by decide +kernel

private def box17503_7_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram55_run0.bind (run row17503Orientation.signs 8 0x5031502121305120321021a950a89276a07350a272a1))).map Grid.toRows)
private def box17503_7_gram55_run8 : Option (Grid 11) := box17503_7_gram55_run8Rows.map Grid.ofRows
private theorem box17503_7_gram55_run8_eq : (box17503_7_gram55_run0.bind (run row17503Orientation.signs 8 0x5031502121305120321021a950a89276a07350a272a1)) = box17503_7_gram55_run8 := by decide +kernel

private def box17503_7_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram55_run8.bind (run row17503Orientation.signs 3 0x503150212130))).map Grid.toRows)
private def box17503_7_gram55_run16 : Option (Grid 11) := box17503_7_gram55_run16Rows.map Grid.ofRows
private theorem box17503_7_gram55_run16_eq : (box17503_7_gram55_run8.bind (run row17503Orientation.signs 3 0x503150212130)) = box17503_7_gram55_run16 := by decide +kernel

private theorem box17503_7_gram55_run : box17503_7_gram53_right.bind (run row17503Orientation.signs 19 0x5031502121305120321021a950a89276a07350a272a170a1a25153a851a8a07370a1a3815120) = box17503_7_gram55_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x5031502121305120321021a950a89276a07350a272a170a1a25153a851a8a07370a1a3815120 box17503_7_gram55_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x5031502121305120321021a950a89276a07350a272a1 box17503_7_gram55_run8_eq (box17503_7_gram55_run16_eq))

def box17503_7_gram55 : Tree 11 := .close 19 0x5031502121305120321021a950a89276a07350a272a170a1a25153a851a8a07370a1a3815120
private theorem box17503_7_gram55_checked : box17503_7_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram55_run (by decide +kernel)

def box17503_7_gram53 : Tree 11 := .split 14 0xa041403150a8927697a14381a0414031a98484a14381a08184318031 8 10 (-159642561373887) box17503_7_gram54 box17503_7_gram55
private theorem box17503_7_gram53_checked : box17503_7_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram51_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram53_run box17503_7_gram53_left_eq box17503_7_gram53_right_eq box17503_7_gram54_checked box17503_7_gram55_checked

def box17503_7_gram51 : Tree 11 := .split 1 0x53a8 1 8 (173097215861337) box17503_7_gram52 box17503_7_gram53
private theorem box17503_7_gram51_checked : box17503_7_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram47_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram51_run box17503_7_gram51_left_eq box17503_7_gram51_right_eq box17503_7_gram52_checked box17503_7_gram53_checked

def box17503_7_gram47 : Tree 11 := .split 2 0x72a1a371 8 10 (-172313925735363) box17503_7_gram48 box17503_7_gram51
private theorem box17503_7_gram47_checked : box17503_7_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram47_run box17503_7_gram47_left_eq box17503_7_gram47_right_eq box17503_7_gram48_checked box17503_7_gram51_checked

private def box17503_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram46_right.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_7_gram56_run0 : Option (Grid 11) := box17503_7_gram56_run0Rows.map Grid.ofRows
private theorem box17503_7_gram56_run0_eq : (box17503_7_gram46_right.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_7_gram56_run0 := by decide +kernel

private theorem box17503_7_gram56_run : box17503_7_gram46_right.bind (run row17503Orientation.signs 1 0x72a1) = box17503_7_gram56_run0 :=
  box17503_7_gram56_run0_eq

private def box17503_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram56_run0 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram56_left : Option (Grid 11) := box17503_7_gram56_leftRows.map Grid.ofRows
private theorem box17503_7_gram56_left_eq : splitChild? row17503Orientation.signs box17503_7_gram56_run0 0 0 8 10 (-172313925735363) false = box17503_7_gram56_left := by decide +kernel

private def box17503_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram56_run0 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram56_right : Option (Grid 11) := box17503_7_gram56_rightRows.map Grid.ofRows
private theorem box17503_7_gram56_right_eq : splitChild? row17503Orientation.signs box17503_7_gram56_run0 0 0 8 10 (-172313925735363) true = box17503_7_gram56_right := by decide +kernel

private def box17503_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram56_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_7_gram57_run0 : Option (Grid 11) := box17503_7_gram57_run0Rows.map Grid.ofRows
private theorem box17503_7_gram57_run0_eq : (box17503_7_gram56_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_7_gram57_run0 := by decide +kernel

private theorem box17503_7_gram57_run : box17503_7_gram56_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_7_gram57_run0 :=
  box17503_7_gram57_run0_eq

private def box17503_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram57_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram57_left : Option (Grid 11) := box17503_7_gram57_leftRows.map Grid.ofRows
private theorem box17503_7_gram57_left_eq : splitChild? row17503Orientation.signs box17503_7_gram57_run0 0 0 1 8 (173097215861337) false = box17503_7_gram57_left := by decide +kernel

private def box17503_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram57_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram57_right : Option (Grid 11) := box17503_7_gram57_rightRows.map Grid.ofRows
private theorem box17503_7_gram57_right_eq : splitChild? row17503Orientation.signs box17503_7_gram57_run0 0 0 1 8 (173097215861337) true = box17503_7_gram57_right := by decide +kernel

private def box17503_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram57_left.bind (run row17503Orientation.signs 8 0xa285a852a271a251823121305120321021a972969276518397a192a172a1a9802130321021a953a850a8927697a190a1a341a0414031a98090a14381a04190414031a984918484a14381a0818031))).map Grid.toRows)
private def box17503_7_gram58_run0 : Option (Grid 11) := box17503_7_gram58_run0Rows.map Grid.ofRows
private theorem box17503_7_gram58_run0_eq : (box17503_7_gram57_left.bind (run row17503Orientation.signs 8 0xa285a852a271a251823121305120321021a972969276518397a192a172a1a9802130321021a953a850a8927697a190a1a341a0414031a98090a14381a04190414031a984918484a14381a0818031)) = box17503_7_gram58_run0 := by decide +kernel

private def box17503_7_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram58_run0.bind (run row17503Orientation.signs 8 0xa285a852a271a251823121305120321021a972969276518397a192a172a1a9802130321021a953a850a8927697a190a1a341a0414031a98090a14381a041))).map Grid.toRows)
private def box17503_7_gram58_run8 : Option (Grid 11) := box17503_7_gram58_run8Rows.map Grid.ofRows
private theorem box17503_7_gram58_run8_eq : (box17503_7_gram58_run0.bind (run row17503Orientation.signs 8 0xa285a852a271a251823121305120321021a972969276518397a192a172a1a9802130321021a953a850a8927697a190a1a341a0414031a98090a14381a041)) = box17503_7_gram58_run8 := by decide +kernel

private def box17503_7_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram58_run8.bind (run row17503Orientation.signs 8 0xa285a852a271a251823121305120321021a972969276518397a192a172a1a9802130321021a953a850a8927697a1))).map Grid.toRows)
private def box17503_7_gram58_run16 : Option (Grid 11) := box17503_7_gram58_run16Rows.map Grid.ofRows
private theorem box17503_7_gram58_run16_eq : (box17503_7_gram58_run8.bind (run row17503Orientation.signs 8 0xa285a852a271a251823121305120321021a972969276518397a192a172a1a9802130321021a953a850a8927697a1)) = box17503_7_gram58_run16 := by decide +kernel

private def box17503_7_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram58_run16.bind (run row17503Orientation.signs 8 0xa285a852a271a251823121305120321021a972969276518397a192a172a1))).map Grid.toRows)
private def box17503_7_gram58_run24 : Option (Grid 11) := box17503_7_gram58_run24Rows.map Grid.ofRows
private theorem box17503_7_gram58_run24_eq : (box17503_7_gram58_run16.bind (run row17503Orientation.signs 8 0xa285a852a271a251823121305120321021a972969276518397a192a172a1)) = box17503_7_gram58_run24 := by decide +kernel

private def box17503_7_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram58_run24.bind (run row17503Orientation.signs 7 0xa285a852a271a251823121305120))).map Grid.toRows)
private def box17503_7_gram58_run32 : Option (Grid 11) := box17503_7_gram58_run32Rows.map Grid.ofRows
private theorem box17503_7_gram58_run32_eq : (box17503_7_gram58_run24.bind (run row17503Orientation.signs 7 0xa285a852a271a251823121305120)) = box17503_7_gram58_run32 := by decide +kernel

private theorem box17503_7_gram58_run : box17503_7_gram57_left.bind (run row17503Orientation.signs 39 0xa285a852a271a251823121305120321021a972969276518397a192a172a1a9802130321021a953a850a8927697a190a1a341a0414031a98090a14381a04190414031a984918484a14381a0818031) = box17503_7_gram58_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa285a852a271a251823121305120321021a972969276518397a192a172a1a9802130321021a953a850a8927697a190a1a341a0414031a98090a14381a04190414031a984918484a14381a0818031 box17503_7_gram58_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa285a852a271a251823121305120321021a972969276518397a192a172a1a9802130321021a953a850a8927697a190a1a341a0414031a98090a14381a041 box17503_7_gram58_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa285a852a271a251823121305120321021a972969276518397a192a172a1a9802130321021a953a850a8927697a1 box17503_7_gram58_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa285a852a271a251823121305120321021a972969276518397a192a172a1 box17503_7_gram58_run24_eq (box17503_7_gram58_run32_eq))))

def box17503_7_gram58 : Tree 11 := .close 39 0xa285a852a271a251823121305120321021a972969276518397a192a172a1a9802130321021a953a850a8927697a190a1a341a0414031a98090a14381a04190414031a984918484a14381a0818031
private theorem box17503_7_gram58_checked : box17503_7_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram58_run (by decide +kernel)

private def box17503_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram57_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_7_gram59_run0 : Option (Grid 11) := box17503_7_gram59_run0Rows.map Grid.ofRows
private theorem box17503_7_gram59_run0_eq : (box17503_7_gram57_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_7_gram59_run0 := by decide +kernel

private theorem box17503_7_gram59_run : box17503_7_gram57_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_7_gram59_run0 :=
  box17503_7_gram59_run0_eq

def box17503_7_gram59 : Tree 11 := .close 2 0xa0848431
private theorem box17503_7_gram59_checked : box17503_7_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram59_run (by decide +kernel)

def box17503_7_gram57 : Tree 11 := .split 1 0x84a1 1 8 (173097215861337) box17503_7_gram58 box17503_7_gram59
private theorem box17503_7_gram57_checked : box17503_7_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram57_run box17503_7_gram57_left_eq box17503_7_gram57_right_eq box17503_7_gram58_checked box17503_7_gram59_checked

private def box17503_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram56_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_7_gram60_run0 : Option (Grid 11) := box17503_7_gram60_run0Rows.map Grid.ofRows
private theorem box17503_7_gram60_run0_eq : (box17503_7_gram56_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_7_gram60_run0 := by decide +kernel

private theorem box17503_7_gram60_run : box17503_7_gram56_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_7_gram60_run0 :=
  box17503_7_gram60_run0_eq

private def box17503_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram60_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram60_left : Option (Grid 11) := box17503_7_gram60_leftRows.map Grid.ofRows
private theorem box17503_7_gram60_left_eq : splitChild? row17503Orientation.signs box17503_7_gram60_run0 0 0 1 8 (173097215861337) false = box17503_7_gram60_left := by decide +kernel

private def box17503_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram60_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram60_right : Option (Grid 11) := box17503_7_gram60_rightRows.map Grid.ofRows
private theorem box17503_7_gram60_right_eq : splitChild? row17503Orientation.signs box17503_7_gram60_run0 0 0 1 8 (173097215861337) true = box17503_7_gram60_right := by decide +kernel

private def box17503_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram60_left.bind (run row17503Orientation.signs 7 0x40314381a34184a14381a0818031))).map Grid.toRows)
private def box17503_7_gram61_run0 : Option (Grid 11) := box17503_7_gram61_run0Rows.map Grid.ofRows
private theorem box17503_7_gram61_run0_eq : (box17503_7_gram60_left.bind (run row17503Orientation.signs 7 0x40314381a34184a14381a0818031)) = box17503_7_gram61_run0 := by decide +kernel

private theorem box17503_7_gram61_run : box17503_7_gram60_left.bind (run row17503Orientation.signs 7 0x40314381a34184a14381a0818031) = box17503_7_gram61_run0 :=
  box17503_7_gram61_run0_eq

private def box17503_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram61_run0 0 0 1 10 (32928917759122) false).map Grid.toRows)
private def box17503_7_gram61_left : Option (Grid 11) := box17503_7_gram61_leftRows.map Grid.ofRows
private theorem box17503_7_gram61_left_eq : splitChild? row17503Orientation.signs box17503_7_gram61_run0 0 0 1 10 (32928917759122) false = box17503_7_gram61_left := by decide +kernel

private def box17503_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram61_run0 0 0 1 10 (32928917759122) true).map Grid.toRows)
private def box17503_7_gram61_right : Option (Grid 11) := box17503_7_gram61_rightRows.map Grid.ofRows
private theorem box17503_7_gram61_right_eq : splitChild? row17503Orientation.signs box17503_7_gram61_run0 0 0 1 10 (32928917759122) true = box17503_7_gram61_right := by decide +kernel

private def box17503_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram61_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a9212130321021a95187927675a172a1a251518797a187a175a1512051a850a8918487a3a981a381a041))).map Grid.toRows)
private def box17503_7_gram62_run0 : Option (Grid 11) := box17503_7_gram62_run0Rows.map Grid.ofRows
private theorem box17503_7_gram62_run0_eq : (box17503_7_gram61_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a9212130321021a95187927675a172a1a251518797a187a175a1512051a850a8918487a3a981a381a041)) = box17503_7_gram62_run0 := by decide +kernel

private def box17503_7_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram62_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a9212130321021a95187927675a172a1a251518797a187a175a1))).map Grid.toRows)
private def box17503_7_gram62_run8 : Option (Grid 11) := box17503_7_gram62_run8Rows.map Grid.ofRows
private theorem box17503_7_gram62_run8_eq : (box17503_7_gram62_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a9212130321021a95187927675a172a1a251518797a187a175a1)) = box17503_7_gram62_run8 := by decide +kernel

private def box17503_7_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram62_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a9212130321021a95187))).map Grid.toRows)
private def box17503_7_gram62_run16 : Option (Grid 11) := box17503_7_gram62_run16Rows.map Grid.ofRows
private theorem box17503_7_gram62_run16_eq : (box17503_7_gram62_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a9212130321021a95187)) = box17503_7_gram62_run16 := by decide +kernel

private def box17503_7_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram62_run16.bind (run row17503Orientation.signs 3 0x9276976297a1))).map Grid.toRows)
private def box17503_7_gram62_run24 : Option (Grid 11) := box17503_7_gram62_run24Rows.map Grid.ofRows
private theorem box17503_7_gram62_run24_eq : (box17503_7_gram62_run16.bind (run row17503Orientation.signs 3 0x9276976297a1)) = box17503_7_gram62_run24 := by decide +kernel

private theorem box17503_7_gram62_run : box17503_7_gram61_left.bind (run row17503Orientation.signs 27 0x9276976297a192a172a1a251a9212130321021a95187927675a172a1a251518797a187a175a1512051a850a8918487a3a981a381a041) = box17503_7_gram62_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9276976297a192a172a1a251a9212130321021a95187927675a172a1a251518797a187a175a1512051a850a8918487a3a981a381a041 box17503_7_gram62_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9276976297a192a172a1a251a9212130321021a95187927675a172a1a251518797a187a175a1 box17503_7_gram62_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9276976297a192a172a1a251a9212130321021a95187 box17503_7_gram62_run16_eq (box17503_7_gram62_run24_eq)))

def box17503_7_gram62 : Tree 11 := .close 27 0x9276976297a192a172a1a251a9212130321021a95187927675a172a1a251518797a187a175a1512051a850a8918487a3a981a381a041
private theorem box17503_7_gram62_checked : box17503_7_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram61_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram62_run (by decide +kernel)

private def box17503_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram61_right.bind (run row17503Orientation.signs 4 0xa041908393819184))).map Grid.toRows)
private def box17503_7_gram63_run0 : Option (Grid 11) := box17503_7_gram63_run0Rows.map Grid.ofRows
private theorem box17503_7_gram63_run0_eq : (box17503_7_gram61_right.bind (run row17503Orientation.signs 4 0xa041908393819184)) = box17503_7_gram63_run0 := by decide +kernel

private theorem box17503_7_gram63_run : box17503_7_gram61_right.bind (run row17503Orientation.signs 4 0xa041908393819184) = box17503_7_gram63_run0 :=
  box17503_7_gram63_run0_eq

private def box17503_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram63_run0 0 0 8 10 (-159642561373887) false).map Grid.toRows)
private def box17503_7_gram63_left : Option (Grid 11) := box17503_7_gram63_leftRows.map Grid.ofRows
private theorem box17503_7_gram63_left_eq : splitChild? row17503Orientation.signs box17503_7_gram63_run0 0 0 8 10 (-159642561373887) false = box17503_7_gram63_left := by decide +kernel

private def box17503_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram63_run0 0 0 8 10 (-159642561373887) true).map Grid.toRows)
private def box17503_7_gram63_right : Option (Grid 11) := box17503_7_gram63_rightRows.map Grid.ofRows
private theorem box17503_7_gram63_right_eq : splitChild? row17503Orientation.signs box17503_7_gram63_run0 0 0 8 10 (-159642561373887) true = box17503_7_gram63_right := by decide +kernel

private def box17503_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram63_left.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a1a081))).map Grid.toRows)
private def box17503_7_gram64_run0 : Option (Grid 11) := box17503_7_gram64_run0Rows.map Grid.ofRows
private theorem box17503_7_gram64_run0_eq : (box17503_7_gram63_left.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a1a081)) = box17503_7_gram64_run0 := by decide +kernel

private def box17503_7_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram64_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a251a0414031a98051a8))).map Grid.toRows)
private def box17503_7_gram64_run8 : Option (Grid 11) := box17503_7_gram64_run8Rows.map Grid.ofRows
private theorem box17503_7_gram64_run8_eq : (box17503_7_gram64_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a251a0414031a98051a8)) = box17503_7_gram64_run8 := by decide +kernel

private def box17503_7_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram64_run8.bind (run row17503Orientation.signs 3 0x512021a950a8))).map Grid.toRows)
private def box17503_7_gram64_run16 : Option (Grid 11) := box17503_7_gram64_run16Rows.map Grid.ofRows
private theorem box17503_7_gram64_run16_eq : (box17503_7_gram64_run8.bind (run row17503Orientation.signs 3 0x512021a950a8)) = box17503_7_gram64_run16 := by decide +kernel

private theorem box17503_7_gram64_run : box17503_7_gram63_left.bind (run row17503Orientation.signs 19 0x512021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a1a081) = box17503_7_gram64_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x512021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a1a081 box17503_7_gram64_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x512021a950a8927697a172a1a251a0414031a98051a8 box17503_7_gram64_run8_eq (box17503_7_gram64_run16_eq))

def box17503_7_gram64 : Tree 11 := .close 19 0x512021a950a8927697a172a1a251a0414031a98051a890a14381a980512050a8918484a1a081
private theorem box17503_7_gram64_checked : box17503_7_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram63_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram64_run (by decide +kernel)

private def box17503_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram63_right.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823021305120a210321021a942985187927682a575a172a1a25151a897a187a1512050a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram65_run0 : Option (Grid 11) := box17503_7_gram65_run0Rows.map Grid.ofRows
private theorem box17503_7_gram65_run0_eq : (box17503_7_gram63_right.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823021305120a210321021a942985187927682a575a172a1a25151a897a187a1512050a8a984918487a384a1a381a081)) = box17503_7_gram65_run0 := by decide +kernel

private def box17503_7_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram65_run0.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823021305120a210321021a942985187927682a575a172a1a25151a897a187a1))).map Grid.toRows)
private def box17503_7_gram65_run8 : Option (Grid 11) := box17503_7_gram65_run8Rows.map Grid.ofRows
private theorem box17503_7_gram65_run8_eq : (box17503_7_gram65_run0.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823021305120a210321021a942985187927682a575a172a1a25151a897a187a1)) = box17503_7_gram65_run8 := by decide +kernel

private def box17503_7_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram65_run8.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823021305120a210321021a942985187))).map Grid.toRows)
private def box17503_7_gram65_run16 : Option (Grid 11) := box17503_7_gram65_run16Rows.map Grid.ofRows
private theorem box17503_7_gram65_run16_eq : (box17503_7_gram65_run8.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823021305120a210321021a942985187)) = box17503_7_gram65_run16 := by decide +kernel

private def box17503_7_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram65_run16.bind (run row17503Orientation.signs 6 0x843242a13271a25172514251))).map Grid.toRows)
private def box17503_7_gram65_run24 : Option (Grid 11) := box17503_7_gram65_run24Rows.map Grid.ofRows
private theorem box17503_7_gram65_run24_eq : (box17503_7_gram65_run16.bind (run row17503Orientation.signs 6 0x843242a13271a25172514251)) = box17503_7_gram65_run24 := by decide +kernel

private theorem box17503_7_gram65_run : box17503_7_gram63_right.bind (run row17503Orientation.signs 30 0x843242a13271a25172514251823021305120a210321021a942985187927682a575a172a1a25151a897a187a1512050a8a984918487a384a1a381a081) = box17503_7_gram65_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x843242a13271a25172514251823021305120a210321021a942985187927682a575a172a1a25151a897a187a1512050a8a984918487a384a1a381a081 box17503_7_gram65_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x843242a13271a25172514251823021305120a210321021a942985187927682a575a172a1a25151a897a187a1 box17503_7_gram65_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x843242a13271a25172514251823021305120a210321021a942985187 box17503_7_gram65_run16_eq (box17503_7_gram65_run24_eq)))

def box17503_7_gram65 : Tree 11 := .close 30 0x843242a13271a25172514251823021305120a210321021a942985187927682a575a172a1a25151a897a187a1512050a8a984918487a384a1a381a081
private theorem box17503_7_gram65_checked : box17503_7_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram65_run (by decide +kernel)

def box17503_7_gram63 : Tree 11 := .split 4 0xa041908393819184 8 10 (-159642561373887) box17503_7_gram64 box17503_7_gram65
private theorem box17503_7_gram63_checked : box17503_7_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram61_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram63_run box17503_7_gram63_left_eq box17503_7_gram63_right_eq box17503_7_gram64_checked box17503_7_gram65_checked

def box17503_7_gram61 : Tree 11 := .split 7 0x40314381a34184a14381a0818031 1 10 (32928917759122) box17503_7_gram62 box17503_7_gram63
private theorem box17503_7_gram61_checked : box17503_7_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram61_run box17503_7_gram61_left_eq box17503_7_gram61_right_eq box17503_7_gram62_checked box17503_7_gram63_checked

private def box17503_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram60_right.bind (run row17503Orientation.signs 8 0xa0414031438190414031a984918484a14381a08184318031))).map Grid.toRows)
private def box17503_7_gram66_run0 : Option (Grid 11) := box17503_7_gram66_run0Rows.map Grid.ofRows
private theorem box17503_7_gram66_run0_eq : (box17503_7_gram60_right.bind (run row17503Orientation.signs 8 0xa0414031438190414031a984918484a14381a08184318031)) = box17503_7_gram66_run0 := by decide +kernel

private def box17503_7_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram66_run0.bind (run row17503Orientation.signs 4 0xa041403143819041))).map Grid.toRows)
private def box17503_7_gram66_run8 : Option (Grid 11) := box17503_7_gram66_run8Rows.map Grid.ofRows
private theorem box17503_7_gram66_run8_eq : (box17503_7_gram66_run0.bind (run row17503Orientation.signs 4 0xa041403143819041)) = box17503_7_gram66_run8 := by decide +kernel

private theorem box17503_7_gram66_run : box17503_7_gram60_right.bind (run row17503Orientation.signs 12 0xa0414031438190414031a984918484a14381a08184318031) = box17503_7_gram66_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa0414031438190414031a984918484a14381a08184318031 box17503_7_gram66_run0_eq (box17503_7_gram66_run8_eq)

private def box17503_7_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram66_run8 0 0 1 10 (32928917759122) false).map Grid.toRows)
private def box17503_7_gram66_left : Option (Grid 11) := box17503_7_gram66_leftRows.map Grid.ofRows
private theorem box17503_7_gram66_left_eq : splitChild? row17503Orientation.signs box17503_7_gram66_run8 0 0 1 10 (32928917759122) false = box17503_7_gram66_left := by decide +kernel

private def box17503_7_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram66_run8 0 0 1 10 (32928917759122) true).map Grid.toRows)
private def box17503_7_gram66_right : Option (Grid 11) := box17503_7_gram66_rightRows.map Grid.ofRows
private theorem box17503_7_gram66_right_eq : splitChild? row17503Orientation.signs box17503_7_gram66_run8 0 0 1 10 (32928917759122) true = box17503_7_gram66_right := by decide +kernel

private def box17503_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram66_left.bind (run row17503Orientation.signs 8 0x72a121a050a89084a041403190a14381a984918497a184a1))).map Grid.toRows)
private def box17503_7_gram67_run0 : Option (Grid 11) := box17503_7_gram67_run0Rows.map Grid.ofRows
private theorem box17503_7_gram67_run0_eq : (box17503_7_gram66_left.bind (run row17503Orientation.signs 8 0x72a121a050a89084a041403190a14381a984918497a184a1)) = box17503_7_gram67_run0 := by decide +kernel

private def box17503_7_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram67_run0.bind (run row17503Orientation.signs 4 0x72a121a050a89084))).map Grid.toRows)
private def box17503_7_gram67_run8 : Option (Grid 11) := box17503_7_gram67_run8Rows.map Grid.ofRows
private theorem box17503_7_gram67_run8_eq : (box17503_7_gram67_run0.bind (run row17503Orientation.signs 4 0x72a121a050a89084)) = box17503_7_gram67_run8 := by decide +kernel

private theorem box17503_7_gram67_run : box17503_7_gram66_left.bind (run row17503Orientation.signs 12 0x72a121a050a89084a041403190a14381a984918497a184a1) = box17503_7_gram67_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x72a121a050a89084a041403190a14381a984918497a184a1 box17503_7_gram67_run0_eq (box17503_7_gram67_run8_eq)

private def box17503_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram67_run8 0 0 8 10 (-159642561373887) false).map Grid.toRows)
private def box17503_7_gram67_left : Option (Grid 11) := box17503_7_gram67_leftRows.map Grid.ofRows
private theorem box17503_7_gram67_left_eq : splitChild? row17503Orientation.signs box17503_7_gram67_run8 0 0 8 10 (-159642561373887) false = box17503_7_gram67_left := by decide +kernel

private def box17503_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram67_run8 0 0 8 10 (-159642561373887) true).map Grid.toRows)
private def box17503_7_gram67_right : Option (Grid 11) := box17503_7_gram67_rightRows.map Grid.ofRows
private theorem box17503_7_gram67_right_eq : splitChild? row17503Orientation.signs box17503_7_gram67_run8 0 0 8 10 (-159642561373887) true = box17503_7_gram67_right := by decide +kernel

private def box17503_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram67_left.bind (run row17503Orientation.signs 8 0x512021a951a850a89276a98497a184a1a081a980))).map Grid.toRows)
private def box17503_7_gram68_run0 : Option (Grid 11) := box17503_7_gram68_run0Rows.map Grid.ofRows
private theorem box17503_7_gram68_run0_eq : (box17503_7_gram67_left.bind (run row17503Orientation.signs 8 0x512021a951a850a89276a98497a184a1a081a980)) = box17503_7_gram68_run0 := by decide +kernel

private def box17503_7_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram68_run0.bind (run row17503Orientation.signs 2 0x512021a9))).map Grid.toRows)
private def box17503_7_gram68_run8 : Option (Grid 11) := box17503_7_gram68_run8Rows.map Grid.ofRows
private theorem box17503_7_gram68_run8_eq : (box17503_7_gram68_run0.bind (run row17503Orientation.signs 2 0x512021a9)) = box17503_7_gram68_run8 := by decide +kernel

private theorem box17503_7_gram68_run : box17503_7_gram67_left.bind (run row17503Orientation.signs 10 0x512021a951a850a89276a98497a184a1a081a980) = box17503_7_gram68_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x512021a951a850a89276a98497a184a1a081a980 box17503_7_gram68_run0_eq (box17503_7_gram68_run8_eq)

def box17503_7_gram68 : Tree 11 := .close 10 0x512021a951a850a89276a98497a184a1a081a980
private theorem box17503_7_gram68_checked : box17503_7_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram67_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram68_run (by decide +kernel)

private def box17503_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram67_right.bind (run row17503Orientation.signs 7 0xa21021a9927672a1a25151a85120))).map Grid.toRows)
private def box17503_7_gram69_run0 : Option (Grid 11) := box17503_7_gram69_run0Rows.map Grid.ofRows
private theorem box17503_7_gram69_run0_eq : (box17503_7_gram67_right.bind (run row17503Orientation.signs 7 0xa21021a9927672a1a25151a85120)) = box17503_7_gram69_run0 := by decide +kernel

private theorem box17503_7_gram69_run : box17503_7_gram67_right.bind (run row17503Orientation.signs 7 0xa21021a9927672a1a25151a85120) = box17503_7_gram69_run0 :=
  box17503_7_gram69_run0_eq

def box17503_7_gram69 : Tree 11 := .close 7 0xa21021a9927672a1a25151a85120
private theorem box17503_7_gram69_checked : box17503_7_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram67_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram69_run (by decide +kernel)

def box17503_7_gram67 : Tree 11 := .split 12 0x72a121a050a89084a041403190a14381a984918497a184a1 8 10 (-159642561373887) box17503_7_gram68 box17503_7_gram69
private theorem box17503_7_gram67_checked : box17503_7_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram66_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram67_run box17503_7_gram67_left_eq box17503_7_gram67_right_eq box17503_7_gram68_checked box17503_7_gram69_checked

private def box17503_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram66_right.bind (run row17503Orientation.signs 8 0xa092a0529052a271a251a0414031a98021305120321021a97296927697a192a172a190a1438121a0a98051a850a89184908484a190a140a1a081))).map Grid.toRows)
private def box17503_7_gram70_run0 : Option (Grid 11) := box17503_7_gram70_run0Rows.map Grid.ofRows
private theorem box17503_7_gram70_run0_eq : (box17503_7_gram66_right.bind (run row17503Orientation.signs 8 0xa092a0529052a271a251a0414031a98021305120321021a97296927697a192a172a190a1438121a0a98051a850a89184908484a190a140a1a081)) = box17503_7_gram70_run0 := by decide +kernel

private def box17503_7_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram70_run0.bind (run row17503Orientation.signs 8 0xa092a0529052a271a251a0414031a98021305120321021a97296927697a192a172a190a1438121a0a980))).map Grid.toRows)
private def box17503_7_gram70_run8 : Option (Grid 11) := box17503_7_gram70_run8Rows.map Grid.ofRows
private theorem box17503_7_gram70_run8_eq : (box17503_7_gram70_run0.bind (run row17503Orientation.signs 8 0xa092a0529052a271a251a0414031a98021305120321021a97296927697a192a172a190a1438121a0a980)) = box17503_7_gram70_run8 := by decide +kernel

private def box17503_7_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram70_run8.bind (run row17503Orientation.signs 8 0xa092a0529052a271a251a0414031a98021305120321021a97296))).map Grid.toRows)
private def box17503_7_gram70_run16 : Option (Grid 11) := box17503_7_gram70_run16Rows.map Grid.ofRows
private theorem box17503_7_gram70_run16_eq : (box17503_7_gram70_run8.bind (run row17503Orientation.signs 8 0xa092a0529052a271a251a0414031a98021305120321021a97296)) = box17503_7_gram70_run16 := by decide +kernel

private def box17503_7_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram70_run16.bind (run row17503Orientation.signs 5 0xa092a0529052a271a251))).map Grid.toRows)
private def box17503_7_gram70_run24 : Option (Grid 11) := box17503_7_gram70_run24Rows.map Grid.ofRows
private theorem box17503_7_gram70_run24_eq : (box17503_7_gram70_run16.bind (run row17503Orientation.signs 5 0xa092a0529052a271a251)) = box17503_7_gram70_run24 := by decide +kernel

private theorem box17503_7_gram70_run : box17503_7_gram66_right.bind (run row17503Orientation.signs 29 0xa092a0529052a271a251a0414031a98021305120321021a97296927697a192a172a190a1438121a0a98051a850a89184908484a190a140a1a081) = box17503_7_gram70_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa092a0529052a271a251a0414031a98021305120321021a97296927697a192a172a190a1438121a0a98051a850a89184908484a190a140a1a081 box17503_7_gram70_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa092a0529052a271a251a0414031a98021305120321021a97296927697a192a172a190a1438121a0a980 box17503_7_gram70_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa092a0529052a271a251a0414031a98021305120321021a97296 box17503_7_gram70_run16_eq (box17503_7_gram70_run24_eq)))

def box17503_7_gram70 : Tree 11 := .close 29 0xa092a0529052a271a251a0414031a98021305120321021a97296927697a192a172a190a1438121a0a98051a850a89184908484a190a140a1a081
private theorem box17503_7_gram70_checked : box17503_7_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram66_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram70_run (by decide +kernel)

def box17503_7_gram66 : Tree 11 := .split 12 0xa0414031438190414031a984918484a14381a08184318031 1 10 (32928917759122) box17503_7_gram67 box17503_7_gram70
private theorem box17503_7_gram66_checked : box17503_7_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram60_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram66_run box17503_7_gram66_left_eq box17503_7_gram66_right_eq box17503_7_gram67_checked box17503_7_gram70_checked

def box17503_7_gram60 : Tree 11 := .split 1 0xa285 1 8 (173097215861337) box17503_7_gram61 box17503_7_gram66
private theorem box17503_7_gram60_checked : box17503_7_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram56_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram60_run box17503_7_gram60_left_eq box17503_7_gram60_right_eq box17503_7_gram61_checked box17503_7_gram66_checked

def box17503_7_gram56 : Tree 11 := .split 1 0x72a1 8 10 (-172313925735363) box17503_7_gram57 box17503_7_gram60
private theorem box17503_7_gram56_checked : box17503_7_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram56_run box17503_7_gram56_left_eq box17503_7_gram56_right_eq box17503_7_gram57_checked box17503_7_gram60_checked

def box17503_7_gram46 : Tree 11 := .split 1 0x8431 1 10 (20257553397646) box17503_7_gram47 box17503_7_gram56
private theorem box17503_7_gram46_checked : box17503_7_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram46_run box17503_7_gram46_left_eq box17503_7_gram46_right_eq box17503_7_gram47_checked box17503_7_gram56_checked

def box17503_7_gram32 : Tree 11 := .split 10 0xa28582a5a28582a5a28582a5a28584a582a5a285 1 8 (148537777264360) box17503_7_gram33 box17503_7_gram46
theorem box17503_7_gram32_checked : box17503_7_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram32_run box17503_7_gram32_left_eq box17503_7_gram32_right_eq box17503_7_gram33_checked box17503_7_gram46_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
