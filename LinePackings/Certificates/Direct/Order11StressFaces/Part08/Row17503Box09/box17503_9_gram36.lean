module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram35_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5))).map Grid.toRows)
private def box17503_9_gram36_run0 : Option (Grid 11) := box17503_9_gram36_run0Rows.map Grid.ofRows
private theorem box17503_9_gram36_run0_eq : (box17503_9_gram35_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5)) = box17503_9_gram36_run0 := by decide +kernel

private def box17503_9_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram36_run0.bind (run row17503Orientation.signs 3 0xa28582a5a285))).map Grid.toRows)
private def box17503_9_gram36_run8 : Option (Grid 11) := box17503_9_gram36_run8Rows.map Grid.ofRows
private theorem box17503_9_gram36_run8_eq : (box17503_9_gram36_run0.bind (run row17503Orientation.signs 3 0xa28582a5a285)) = box17503_9_gram36_run8 := by decide +kernel

private theorem box17503_9_gram36_run : box17503_9_gram35_left.bind (run row17503Orientation.signs 11 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5) = box17503_9_gram36_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5 box17503_9_gram36_run0_eq (box17503_9_gram36_run8_eq)

private def box17503_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram36_run8 0 0 1 8 (149737229246834) false).map Grid.toRows)
private def box17503_9_gram36_left : Option (Grid 11) := box17503_9_gram36_leftRows.map Grid.ofRows
private theorem box17503_9_gram36_left_eq : splitChild? row17503Orientation.signs box17503_9_gram36_run8 0 0 1 8 (149737229246834) false = box17503_9_gram36_left := by decide +kernel

private def box17503_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram36_run8 0 0 1 8 (149737229246834) true).map Grid.toRows)
private def box17503_9_gram36_right : Option (Grid 11) := box17503_9_gram36_rightRows.map Grid.ofRows
private theorem box17503_9_gram36_right_eq : splitChild? row17503Orientation.signs box17503_9_gram36_run8 0 0 1 8 (149737229246834) true = box17503_9_gram36_right := by decide +kernel

private def box17503_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram36_left.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_9_gram37_run0 : Option (Grid 11) := box17503_9_gram37_run0Rows.map Grid.ofRows
private theorem box17503_9_gram37_run0_eq : (box17503_9_gram36_left.bind (run row17503Orientation.signs 1 0x4081)) = box17503_9_gram37_run0 := by decide +kernel

private theorem box17503_9_gram37_run : box17503_9_gram36_left.bind (run row17503Orientation.signs 1 0x4081) = box17503_9_gram37_run0 :=
  box17503_9_gram37_run0_eq

private def box17503_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram37_run0 0 0 1 10 (22478031068008) false).map Grid.toRows)
private def box17503_9_gram37_left : Option (Grid 11) := box17503_9_gram37_leftRows.map Grid.ofRows
private theorem box17503_9_gram37_left_eq : splitChild? row17503Orientation.signs box17503_9_gram37_run0 0 0 1 10 (22478031068008) false = box17503_9_gram37_left := by decide +kernel

private def box17503_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram37_run0 0 0 1 10 (22478031068008) true).map Grid.toRows)
private def box17503_9_gram37_right : Option (Grid 11) := box17503_9_gram37_rightRows.map Grid.ofRows
private theorem box17503_9_gram37_right_eq : splitChild? row17503Orientation.signs box17503_9_gram37_run0 0 0 1 10 (22478031068008) true = box17503_9_gram37_right := by decide +kernel

private def box17503_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram37_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_9_gram38_run0 : Option (Grid 11) := box17503_9_gram38_run0Rows.map Grid.ofRows
private theorem box17503_9_gram38_run0_eq : (box17503_9_gram37_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_9_gram38_run0 := by decide +kernel

private theorem box17503_9_gram38_run : box17503_9_gram37_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_9_gram38_run0 :=
  box17503_9_gram38_run0_eq

private def box17503_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram38_run0 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram38_left : Option (Grid 11) := box17503_9_gram38_leftRows.map Grid.ofRows
private theorem box17503_9_gram38_left_eq : splitChild? row17503Orientation.signs box17503_9_gram38_run0 0 0 8 10 (-173368048372835) false = box17503_9_gram38_left := by decide +kernel

private def box17503_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram38_run0 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram38_right : Option (Grid 11) := box17503_9_gram38_rightRows.map Grid.ofRows
private theorem box17503_9_gram38_right_eq : splitChild? row17503Orientation.signs box17503_9_gram38_run0 0 0 8 10 (-173368048372835) true = box17503_9_gram38_right := by decide +kernel

private def box17503_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram38_left.bind (run row17503Orientation.signs 8 0x75a887a575a853a887a5a34175a8927687a597a14381a98484a1))).map Grid.toRows)
private def box17503_9_gram39_run0 : Option (Grid 11) := box17503_9_gram39_run0Rows.map Grid.ofRows
private theorem box17503_9_gram39_run0_eq : (box17503_9_gram38_left.bind (run row17503Orientation.signs 8 0x75a887a575a853a887a5a34175a8927687a597a14381a98484a1)) = box17503_9_gram39_run0 := by decide +kernel

private def box17503_9_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram39_run0.bind (run row17503Orientation.signs 5 0x75a887a575a853a887a5))).map Grid.toRows)
private def box17503_9_gram39_run8 : Option (Grid 11) := box17503_9_gram39_run8Rows.map Grid.ofRows
private theorem box17503_9_gram39_run8_eq : (box17503_9_gram39_run0.bind (run row17503Orientation.signs 5 0x75a887a575a853a887a5)) = box17503_9_gram39_run8 := by decide +kernel

private theorem box17503_9_gram39_run : box17503_9_gram38_left.bind (run row17503Orientation.signs 13 0x75a887a575a853a887a5a34175a8927687a597a14381a98484a1) = box17503_9_gram39_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x75a887a575a853a887a5a34175a8927687a597a14381a98484a1 box17503_9_gram39_run0_eq (box17503_9_gram39_run8_eq)

private def box17503_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram39_run8 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram39_left : Option (Grid 11) := box17503_9_gram39_leftRows.map Grid.ofRows
private theorem box17503_9_gram39_left_eq : splitChild? row17503Orientation.signs box17503_9_gram39_run8 0 0 1 8 (125347651575098) false = box17503_9_gram39_left := by decide +kernel

private def box17503_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram39_run8 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram39_right : Option (Grid 11) := box17503_9_gram39_rightRows.map Grid.ofRows
private theorem box17503_9_gram39_right_eq : splitChild? row17503Orientation.signs box17503_9_gram39_run8 0 0 1 8 (125347651575098) true = box17503_9_gram39_right := by decide +kernel

private def box17503_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram39_left.bind (run row17503Orientation.signs 8 0x92a1a2818231218082702130321021a9a984708387a184a18031))).map Grid.toRows)
private def box17503_9_gram40_run0 : Option (Grid 11) := box17503_9_gram40_run0Rows.map Grid.ofRows
private theorem box17503_9_gram40_run0_eq : (box17503_9_gram39_left.bind (run row17503Orientation.signs 8 0x92a1a2818231218082702130321021a9a984708387a184a18031)) = box17503_9_gram40_run0 := by decide +kernel

private def box17503_9_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram40_run0.bind (run row17503Orientation.signs 5 0x92a1a281823121808270))).map Grid.toRows)
private def box17503_9_gram40_run8 : Option (Grid 11) := box17503_9_gram40_run8Rows.map Grid.ofRows
private theorem box17503_9_gram40_run8_eq : (box17503_9_gram40_run0.bind (run row17503Orientation.signs 5 0x92a1a281823121808270)) = box17503_9_gram40_run8 := by decide +kernel

private theorem box17503_9_gram40_run : box17503_9_gram39_left.bind (run row17503Orientation.signs 13 0x92a1a2818231218082702130321021a9a984708387a184a18031) = box17503_9_gram40_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x92a1a2818231218082702130321021a9a984708387a184a18031 box17503_9_gram40_run0_eq (box17503_9_gram40_run8_eq)

def box17503_9_gram40 : Tree 11 := .close 13 0x92a1a2818231218082702130321021a9a984708387a184a18031
private theorem box17503_9_gram40_checked : box17503_9_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram40_run (by decide +kernel)

private def box17503_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram39_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a572a1a251518787a175a175a887a587a35183a3818031))).map Grid.toRows)
private def box17503_9_gram41_run0 : Option (Grid 11) := box17503_9_gram41_run0Rows.map Grid.ofRows
private theorem box17503_9_gram41_run0_eq : (box17503_9_gram39_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a572a1a251518787a175a175a887a587a35183a3818031)) = box17503_9_gram41_run0 := by decide +kernel

private def box17503_9_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram41_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a572a1a2515187))).map Grid.toRows)
private def box17503_9_gram41_run8 : Option (Grid 11) := box17503_9_gram41_run8Rows.map Grid.ofRows
private theorem box17503_9_gram41_run8_eq : (box17503_9_gram41_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a572a1a2515187)) = box17503_9_gram41_run8 := by decide +kernel

private def box17503_9_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram41_run8.bind (run row17503Orientation.signs 2 0x21802130))).map Grid.toRows)
private def box17503_9_gram41_run16 : Option (Grid 11) := box17503_9_gram41_run16Rows.map Grid.ofRows
private theorem box17503_9_gram41_run16_eq : (box17503_9_gram41_run8.bind (run row17503Orientation.signs 2 0x21802130)) = box17503_9_gram41_run16 := by decide +kernel

private theorem box17503_9_gram41_run : box17503_9_gram39_right.bind (run row17503Orientation.signs 18 0x218021308210321021a9927682a572a1a251518787a175a175a887a587a35183a3818031) = box17503_9_gram41_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x218021308210321021a9927682a572a1a251518787a175a175a887a587a35183a3818031 box17503_9_gram41_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x218021308210321021a9927682a572a1a2515187 box17503_9_gram41_run8_eq (box17503_9_gram41_run16_eq))

def box17503_9_gram41 : Tree 11 := .close 18 0x218021308210321021a9927682a572a1a251518787a175a175a887a587a35183a3818031
private theorem box17503_9_gram41_checked : box17503_9_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram41_run (by decide +kernel)

def box17503_9_gram39 : Tree 11 := .split 13 0x75a887a575a853a887a5a34175a8927687a597a14381a98484a1 1 8 (125347651575098) box17503_9_gram40 box17503_9_gram41
private theorem box17503_9_gram39_checked : box17503_9_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram39_run box17503_9_gram39_left_eq box17503_9_gram39_right_eq box17503_9_gram40_checked box17503_9_gram41_checked

private def box17503_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram38_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07397a182a172a19781a387a285a984708387a184a182a1))).map Grid.toRows)
private def box17503_9_gram42_run0 : Option (Grid 11) := box17503_9_gram42_run0Rows.map Grid.ofRows
private theorem box17503_9_gram42_run0_eq : (box17503_9_gram38_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07397a182a172a19781a387a285a984708387a184a182a1)) = box17503_9_gram42_run0 := by decide +kernel

private def box17503_9_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram42_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07397a182a172a1))).map Grid.toRows)
private def box17503_9_gram42_run8 : Option (Grid 11) := box17503_9_gram42_run8Rows.map Grid.ofRows
private theorem box17503_9_gram42_run8_eq : (box17503_9_gram42_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a07397a182a172a1)) = box17503_9_gram42_run8 := by decide +kernel

private theorem box17503_9_gram42_run : box17503_9_gram38_right.bind (run row17503Orientation.signs 16 0xa21021a99276a285a07397a182a172a19781a387a285a984708387a184a182a1) = box17503_9_gram42_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a285a07397a182a172a19781a387a285a984708387a184a182a1 box17503_9_gram42_run0_eq (box17503_9_gram42_run8_eq)

def box17503_9_gram42 : Tree 11 := .close 16 0xa21021a99276a285a07397a182a172a19781a387a285a984708387a184a182a1
private theorem box17503_9_gram42_checked : box17503_9_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram42_run (by decide +kernel)

def box17503_9_gram38 : Tree 11 := .split 1 0x72a1 8 10 (-173368048372835) box17503_9_gram39 box17503_9_gram42
private theorem box17503_9_gram38_checked : box17503_9_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram38_run box17503_9_gram38_left_eq box17503_9_gram38_right_eq box17503_9_gram39_checked box17503_9_gram42_checked

private def box17503_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram37_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041))).map Grid.toRows)
private def box17503_9_gram43_run0 : Option (Grid 11) := box17503_9_gram43_run0Rows.map Grid.ofRows
private theorem box17503_9_gram43_run0_eq : (box17503_9_gram37_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041)) = box17503_9_gram43_run0 := by decide +kernel

private theorem box17503_9_gram43_run : box17503_9_gram37_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041) = box17503_9_gram43_run0 :=
  box17503_9_gram43_run0_eq

private def box17503_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram43_run0 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram43_left : Option (Grid 11) := box17503_9_gram43_leftRows.map Grid.ofRows
private theorem box17503_9_gram43_left_eq : splitChild? row17503Orientation.signs box17503_9_gram43_run0 0 0 8 10 (-173368048372835) false = box17503_9_gram43_left := by decide +kernel

private def box17503_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram43_run0 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram43_right : Option (Grid 11) := box17503_9_gram43_rightRows.map Grid.ofRows
private theorem box17503_9_gram43_right_eq : splitChild? row17503Orientation.signs box17503_9_gram43_run0 0 0 8 10 (-173368048372835) true = box17503_9_gram43_right := by decide +kernel

private def box17503_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram43_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_9_gram44_run0 : Option (Grid 11) := box17503_9_gram44_run0Rows.map Grid.ofRows
private theorem box17503_9_gram44_run0_eq : (box17503_9_gram43_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_9_gram44_run0 := by decide +kernel

private theorem box17503_9_gram44_run : box17503_9_gram43_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_9_gram44_run0 :=
  box17503_9_gram44_run0_eq

private def box17503_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram44_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram44_left : Option (Grid 11) := box17503_9_gram44_leftRows.map Grid.ofRows
private theorem box17503_9_gram44_left_eq : splitChild? row17503Orientation.signs box17503_9_gram44_run0 0 0 1 8 (125347651575098) false = box17503_9_gram44_left := by decide +kernel

private def box17503_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram44_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram44_right : Option (Grid 11) := box17503_9_gram44_rightRows.map Grid.ofRows
private theorem box17503_9_gram44_right_eq : splitChild? row17503Orientation.signs box17503_9_gram44_run0 0 0 1 8 (125347651575098) true = box17503_9_gram44_right := by decide +kernel

private def box17503_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram44_left.bind (run row17503Orientation.signs 8 0x9276728575a192a182a18271a251218021303210518787a521a597a175a1518775a1a980518787a591849084a073a3817081904184a075a8a3877183518387a1a081408187318031))).map Grid.toRows)
private def box17503_9_gram45_run0 : Option (Grid 11) := box17503_9_gram45_run0Rows.map Grid.ofRows
private theorem box17503_9_gram45_run0_eq : (box17503_9_gram44_left.bind (run row17503Orientation.signs 8 0x9276728575a192a182a18271a251218021303210518787a521a597a175a1518775a1a980518787a591849084a073a3817081904184a075a8a3877183518387a1a081408187318031)) = box17503_9_gram45_run0 := by decide +kernel

private def box17503_9_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram45_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a182a18271a251218021303210518787a521a597a175a1518775a1a980518787a591849084a073a3817081904184a075a8))).map Grid.toRows)
private def box17503_9_gram45_run8 : Option (Grid 11) := box17503_9_gram45_run8Rows.map Grid.ofRows
private theorem box17503_9_gram45_run8_eq : (box17503_9_gram45_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a182a18271a251218021303210518787a521a597a175a1518775a1a980518787a591849084a073a3817081904184a075a8)) = box17503_9_gram45_run8 := by decide +kernel

private def box17503_9_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram45_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a182a18271a251218021303210518787a521a597a175a1518775a1a980518787a5))).map Grid.toRows)
private def box17503_9_gram45_run16 : Option (Grid 11) := box17503_9_gram45_run16Rows.map Grid.ofRows
private theorem box17503_9_gram45_run16_eq : (box17503_9_gram45_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a182a18271a251218021303210518787a521a597a175a1518775a1a980518787a5)) = box17503_9_gram45_run16 := by decide +kernel

private def box17503_9_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram45_run16.bind (run row17503Orientation.signs 8 0x9276728575a192a182a18271a251218021303210518787a5))).map Grid.toRows)
private def box17503_9_gram45_run24 : Option (Grid 11) := box17503_9_gram45_run24Rows.map Grid.ofRows
private theorem box17503_9_gram45_run24_eq : (box17503_9_gram45_run16.bind (run row17503Orientation.signs 8 0x9276728575a192a182a18271a251218021303210518787a5)) = box17503_9_gram45_run24 := by decide +kernel

private def box17503_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram45_run24.bind (run row17503Orientation.signs 4 0x9276728575a192a1))).map Grid.toRows)
private def box17503_9_gram45_run32 : Option (Grid 11) := box17503_9_gram45_run32Rows.map Grid.ofRows
private theorem box17503_9_gram45_run32_eq : (box17503_9_gram45_run24.bind (run row17503Orientation.signs 4 0x9276728575a192a1)) = box17503_9_gram45_run32 := by decide +kernel

private theorem box17503_9_gram45_run : box17503_9_gram44_left.bind (run row17503Orientation.signs 36 0x9276728575a192a182a18271a251218021303210518787a521a597a175a1518775a1a980518787a591849084a073a3817081904184a075a8a3877183518387a1a081408187318031) = box17503_9_gram45_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9276728575a192a182a18271a251218021303210518787a521a597a175a1518775a1a980518787a591849084a073a3817081904184a075a8a3877183518387a1a081408187318031 box17503_9_gram45_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9276728575a192a182a18271a251218021303210518787a521a597a175a1518775a1a980518787a591849084a073a3817081904184a075a8 box17503_9_gram45_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9276728575a192a182a18271a251218021303210518787a521a597a175a1518775a1a980518787a5 box17503_9_gram45_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9276728575a192a182a18271a251218021303210518787a5 box17503_9_gram45_run24_eq (box17503_9_gram45_run32_eq))))

def box17503_9_gram45 : Tree 11 := .close 36 0x9276728575a192a182a18271a251218021303210518787a521a597a175a1518775a1a980518787a591849084a073a3817081904184a075a8a3877183518387a1a081408187318031
private theorem box17503_9_gram45_checked : box17503_9_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram45_run (by decide +kernel)

private def box17503_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram44_right.bind (run row17503Orientation.signs 8 0xa98090a19081a0414031a98090a14381a0414031a9849184908384a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram46_run0 : Option (Grid 11) := box17503_9_gram46_run0Rows.map Grid.ofRows
private theorem box17503_9_gram46_run0_eq : (box17503_9_gram44_right.bind (run row17503Orientation.signs 8 0xa98090a19081a0414031a98090a14381a0414031a9849184908384a193814381a0818031)) = box17503_9_gram46_run0 := by decide +kernel

private def box17503_9_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram46_run0.bind (run row17503Orientation.signs 8 0xa98090a19081a0414031a98090a14381a0414031))).map Grid.toRows)
private def box17503_9_gram46_run8 : Option (Grid 11) := box17503_9_gram46_run8Rows.map Grid.ofRows
private theorem box17503_9_gram46_run8_eq : (box17503_9_gram46_run0.bind (run row17503Orientation.signs 8 0xa98090a19081a0414031a98090a14381a0414031)) = box17503_9_gram46_run8 := by decide +kernel

private def box17503_9_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram46_run8.bind (run row17503Orientation.signs 2 0xa98090a1))).map Grid.toRows)
private def box17503_9_gram46_run16 : Option (Grid 11) := box17503_9_gram46_run16Rows.map Grid.ofRows
private theorem box17503_9_gram46_run16_eq : (box17503_9_gram46_run8.bind (run row17503Orientation.signs 2 0xa98090a1)) = box17503_9_gram46_run16 := by decide +kernel

private theorem box17503_9_gram46_run : box17503_9_gram44_right.bind (run row17503Orientation.signs 18 0xa98090a19081a0414031a98090a14381a0414031a9849184908384a193814381a0818031) = box17503_9_gram46_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa98090a19081a0414031a98090a14381a0414031a9849184908384a193814381a0818031 box17503_9_gram46_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa98090a19081a0414031a98090a14381a0414031 box17503_9_gram46_run8_eq (box17503_9_gram46_run16_eq))

private def box17503_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram46_run16 0 0 1 10 (35052199176743) false).map Grid.toRows)
private def box17503_9_gram46_left : Option (Grid 11) := box17503_9_gram46_leftRows.map Grid.ofRows
private theorem box17503_9_gram46_left_eq : splitChild? row17503Orientation.signs box17503_9_gram46_run16 0 0 1 10 (35052199176743) false = box17503_9_gram46_left := by decide +kernel

private def box17503_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram46_run16 0 0 1 10 (35052199176743) true).map Grid.toRows)
private def box17503_9_gram46_right : Option (Grid 11) := box17503_9_gram46_rightRows.map Grid.ofRows
private theorem box17503_9_gram46_right_eq : splitChild? row17503Orientation.signs box17503_9_gram46_run16 0 0 1 10 (35052199176743) true = box17503_9_gram46_right := by decide +kernel

private def box17503_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram46_left.bind (run row17503Orientation.signs 8 0x82a5a285a27182312130321021a97296927697a192a172a1a9802130321021a992769184908497a184a172a140a1))).map Grid.toRows)
private def box17503_9_gram47_run0 : Option (Grid 11) := box17503_9_gram47_run0Rows.map Grid.ofRows
private theorem box17503_9_gram47_run0_eq : (box17503_9_gram46_left.bind (run row17503Orientation.signs 8 0x82a5a285a27182312130321021a97296927697a192a172a1a9802130321021a992769184908497a184a172a140a1)) = box17503_9_gram47_run0 := by decide +kernel

private def box17503_9_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram47_run0.bind (run row17503Orientation.signs 8 0x82a5a285a27182312130321021a97296927697a192a172a1a98021303210))).map Grid.toRows)
private def box17503_9_gram47_run8 : Option (Grid 11) := box17503_9_gram47_run8Rows.map Grid.ofRows
private theorem box17503_9_gram47_run8_eq : (box17503_9_gram47_run0.bind (run row17503Orientation.signs 8 0x82a5a285a27182312130321021a97296927697a192a172a1a98021303210)) = box17503_9_gram47_run8 := by decide +kernel

private def box17503_9_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram47_run8.bind (run row17503Orientation.signs 7 0x82a5a285a27182312130321021a9))).map Grid.toRows)
private def box17503_9_gram47_run16 : Option (Grid 11) := box17503_9_gram47_run16Rows.map Grid.ofRows
private theorem box17503_9_gram47_run16_eq : (box17503_9_gram47_run8.bind (run row17503Orientation.signs 7 0x82a5a285a27182312130321021a9)) = box17503_9_gram47_run16 := by decide +kernel

private theorem box17503_9_gram47_run : box17503_9_gram46_left.bind (run row17503Orientation.signs 23 0x82a5a285a27182312130321021a97296927697a192a172a1a9802130321021a992769184908497a184a172a140a1) = box17503_9_gram47_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x82a5a285a27182312130321021a97296927697a192a172a1a9802130321021a992769184908497a184a172a140a1 box17503_9_gram47_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x82a5a285a27182312130321021a97296927697a192a172a1a98021303210 box17503_9_gram47_run8_eq (box17503_9_gram47_run16_eq))

def box17503_9_gram47 : Tree 11 := .close 23 0x82a5a285a27182312130321021a97296927697a192a172a1a9802130321021a992769184908497a184a172a140a1
private theorem box17503_9_gram47_checked : box17503_9_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram47_run (by decide +kernel)

private def box17503_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram46_right.bind (run row17503Orientation.signs 8 0x3210329821a7729682a5a28592a1a27182312130321021a97296927692a172a1a9802130321021a9927697a190a1a98090a19381a98093849184908484a172a140a1a081))).map Grid.toRows)
private def box17503_9_gram48_run0 : Option (Grid 11) := box17503_9_gram48_run0Rows.map Grid.ofRows
private theorem box17503_9_gram48_run0_eq : (box17503_9_gram46_right.bind (run row17503Orientation.signs 8 0x3210329821a7729682a5a28592a1a27182312130321021a97296927692a172a1a9802130321021a9927697a190a1a98090a19381a98093849184908484a172a140a1a081)) = box17503_9_gram48_run0 := by decide +kernel

private def box17503_9_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram48_run0.bind (run row17503Orientation.signs 8 0x3210329821a7729682a5a28592a1a27182312130321021a97296927692a172a1a9802130321021a9927697a190a1a98090a19381))).map Grid.toRows)
private def box17503_9_gram48_run8 : Option (Grid 11) := box17503_9_gram48_run8Rows.map Grid.ofRows
private theorem box17503_9_gram48_run8_eq : (box17503_9_gram48_run0.bind (run row17503Orientation.signs 8 0x3210329821a7729682a5a28592a1a27182312130321021a97296927692a172a1a9802130321021a9927697a190a1a98090a19381)) = box17503_9_gram48_run8 := by decide +kernel

private def box17503_9_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram48_run8.bind (run row17503Orientation.signs 8 0x3210329821a7729682a5a28592a1a27182312130321021a97296927692a172a1a9802130))).map Grid.toRows)
private def box17503_9_gram48_run16 : Option (Grid 11) := box17503_9_gram48_run16Rows.map Grid.ofRows
private theorem box17503_9_gram48_run16_eq : (box17503_9_gram48_run8.bind (run row17503Orientation.signs 8 0x3210329821a7729682a5a28592a1a27182312130321021a97296927692a172a1a9802130)) = box17503_9_gram48_run16 := by decide +kernel

private def box17503_9_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram48_run16.bind (run row17503Orientation.signs 8 0x3210329821a7729682a5a28592a1a27182312130))).map Grid.toRows)
private def box17503_9_gram48_run24 : Option (Grid 11) := box17503_9_gram48_run24Rows.map Grid.ofRows
private theorem box17503_9_gram48_run24_eq : (box17503_9_gram48_run16.bind (run row17503Orientation.signs 8 0x3210329821a7729682a5a28592a1a27182312130)) = box17503_9_gram48_run24 := by decide +kernel

private def box17503_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram48_run24.bind (run row17503Orientation.signs 2 0x32103298))).map Grid.toRows)
private def box17503_9_gram48_run32 : Option (Grid 11) := box17503_9_gram48_run32Rows.map Grid.ofRows
private theorem box17503_9_gram48_run32_eq : (box17503_9_gram48_run24.bind (run row17503Orientation.signs 2 0x32103298)) = box17503_9_gram48_run32 := by decide +kernel

private theorem box17503_9_gram48_run : box17503_9_gram46_right.bind (run row17503Orientation.signs 34 0x3210329821a7729682a5a28592a1a27182312130321021a97296927692a172a1a9802130321021a9927697a190a1a98090a19381a98093849184908484a172a140a1a081) = box17503_9_gram48_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x3210329821a7729682a5a28592a1a27182312130321021a97296927692a172a1a9802130321021a9927697a190a1a98090a19381a98093849184908484a172a140a1a081 box17503_9_gram48_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x3210329821a7729682a5a28592a1a27182312130321021a97296927692a172a1a9802130321021a9927697a190a1a98090a19381 box17503_9_gram48_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x3210329821a7729682a5a28592a1a27182312130321021a97296927692a172a1a9802130 box17503_9_gram48_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x3210329821a7729682a5a28592a1a27182312130 box17503_9_gram48_run24_eq (box17503_9_gram48_run32_eq))))

def box17503_9_gram48 : Tree 11 := .close 34 0x3210329821a7729682a5a28592a1a27182312130321021a97296927692a172a1a9802130321021a9927697a190a1a98090a19381a98093849184908484a172a140a1a081
private theorem box17503_9_gram48_checked : box17503_9_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram48_run (by decide +kernel)

def box17503_9_gram46 : Tree 11 := .split 18 0xa98090a19081a0414031a98090a14381a0414031a9849184908384a193814381a0818031 1 10 (35052199176743) box17503_9_gram47 box17503_9_gram48
private theorem box17503_9_gram46_checked : box17503_9_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram46_run box17503_9_gram46_left_eq box17503_9_gram46_right_eq box17503_9_gram47_checked box17503_9_gram48_checked

def box17503_9_gram44 : Tree 11 := .split 1 0x84a1 1 8 (125347651575098) box17503_9_gram45 box17503_9_gram46
private theorem box17503_9_gram44_checked : box17503_9_gram44.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram44_run box17503_9_gram44_left_eq box17503_9_gram44_right_eq box17503_9_gram45_checked box17503_9_gram46_checked

private def box17503_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram43_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_9_gram49_run0 : Option (Grid 11) := box17503_9_gram49_run0Rows.map Grid.ofRows
private theorem box17503_9_gram49_run0_eq : (box17503_9_gram43_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_9_gram49_run0 := by decide +kernel

private theorem box17503_9_gram49_run : box17503_9_gram43_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_9_gram49_run0 :=
  box17503_9_gram49_run0_eq

private def box17503_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram49_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram49_left : Option (Grid 11) := box17503_9_gram49_leftRows.map Grid.ofRows
private theorem box17503_9_gram49_left_eq : splitChild? row17503Orientation.signs box17503_9_gram49_run0 0 0 1 8 (125347651575098) false = box17503_9_gram49_left := by decide +kernel

private def box17503_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram49_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram49_right : Option (Grid 11) := box17503_9_gram49_rightRows.map Grid.ofRows
private theorem box17503_9_gram49_right_eq : splitChild? row17503Orientation.signs box17503_9_gram49_run0 0 0 1 8 (125347651575098) true = box17503_9_gram49_right := by decide +kernel

private def box17503_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram49_left.bind (run row17503Orientation.signs 8 0xa280a08782a5a285a085708350a287a182a1a08187318031))).map Grid.toRows)
private def box17503_9_gram50_run0 : Option (Grid 11) := box17503_9_gram50_run0Rows.map Grid.ofRows
private theorem box17503_9_gram50_run0_eq : (box17503_9_gram49_left.bind (run row17503Orientation.signs 8 0xa280a08782a5a285a085708350a287a182a1a08187318031)) = box17503_9_gram50_run0 := by decide +kernel

private def box17503_9_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram50_run0.bind (run row17503Orientation.signs 4 0xa280a08782a5a285))).map Grid.toRows)
private def box17503_9_gram50_run8 : Option (Grid 11) := box17503_9_gram50_run8Rows.map Grid.ofRows
private theorem box17503_9_gram50_run8_eq : (box17503_9_gram50_run0.bind (run row17503Orientation.signs 4 0xa280a08782a5a285)) = box17503_9_gram50_run8 := by decide +kernel

private theorem box17503_9_gram50_run : box17503_9_gram49_left.bind (run row17503Orientation.signs 12 0xa280a08782a5a285a085708350a287a182a1a08187318031) = box17503_9_gram50_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa280a08782a5a285a085708350a287a182a1a08187318031 box17503_9_gram50_run0_eq (box17503_9_gram50_run8_eq)

def box17503_9_gram50 : Tree 11 := .close 12 0xa280a08782a5a285a085708350a287a182a1a08187318031
private theorem box17503_9_gram50_checked : box17503_9_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram50_run (by decide +kernel)

private def box17503_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram49_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1a25121a0a9805187a07375a1a251518790837083904387a175a19381438175a851a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram51_run0 : Option (Grid 11) := box17503_9_gram51_run0Rows.map Grid.ofRows
private theorem box17503_9_gram51_run0_eq : (box17503_9_gram49_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1a25121a0a9805187a07375a1a251518790837083904387a175a19381438175a851a8918487a3518384a1a381a0818031)) = box17503_9_gram51_run0 := by decide +kernel

private def box17503_9_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram51_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1a25121a0a9805187a07375a1a251518790837083904387a175a19381438175a8))).map Grid.toRows)
private def box17503_9_gram51_run8 : Option (Grid 11) := box17503_9_gram51_run8Rows.map Grid.ofRows
private theorem box17503_9_gram51_run8_eq : (box17503_9_gram51_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1a25121a0a9805187a07375a1a251518790837083904387a175a19381438175a8)) = box17503_9_gram51_run8 := by decide +kernel

private def box17503_9_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram51_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1a25121a0a9805187a07375a1a2515187))).map Grid.toRows)
private def box17503_9_gram51_run16 : Option (Grid 11) := box17503_9_gram51_run16Rows.map Grid.ofRows
private theorem box17503_9_gram51_run16_eq : (box17503_9_gram51_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1a25121a0a9805187a07375a1a2515187)) = box17503_9_gram51_run16 := by decide +kernel

private def box17503_9_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram51_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1))).map Grid.toRows)
private def box17503_9_gram51_run24 : Option (Grid 11) := box17503_9_gram51_run24Rows.map Grid.ofRows
private theorem box17503_9_gram51_run24_eq : (box17503_9_gram51_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1)) = box17503_9_gram51_run24 := by decide +kernel

private def box17503_9_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram51_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121802130))).map Grid.toRows)
private def box17503_9_gram51_run32 : Option (Grid 11) := box17503_9_gram51_run32Rows.map Grid.ofRows
private theorem box17503_9_gram51_run32_eq : (box17503_9_gram51_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121802130)) = box17503_9_gram51_run32 := by decide +kernel

private theorem box17503_9_gram51_run : box17503_9_gram49_right.bind (run row17503Orientation.signs 40 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1a25121a0a9805187a07375a1a251518790837083904387a175a19381438175a851a8918487a3518384a1a381a0818031) = box17503_9_gram51_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1a25121a0a9805187a07375a1a251518790837083904387a175a19381438175a851a8918487a3518384a1a381a0818031 box17503_9_gram51_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1a25121a0a9805187a07375a1a251518790837083904387a175a19381438175a8 box17503_9_gram51_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1a25121a0a9805187a07375a1a2515187 box17503_9_gram51_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1 box17503_9_gram51_run24_eq (box17503_9_gram51_run32_eq))))

def box17503_9_gram51 : Tree 11 := .close 40 0x976297a192a172a1a251a92121802130321021a9927682a5a28597a182a172a1a25121a0a9805187a07375a1a251518790837083904387a175a19381438175a851a8918487a3518384a1a381a0818031
private theorem box17503_9_gram51_checked : box17503_9_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram51_run (by decide +kernel)

def box17503_9_gram49 : Tree 11 := .split 1 0x53a8 1 8 (125347651575098) box17503_9_gram50 box17503_9_gram51
private theorem box17503_9_gram49_checked : box17503_9_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram49_run box17503_9_gram49_left_eq box17503_9_gram49_right_eq box17503_9_gram50_checked box17503_9_gram51_checked

def box17503_9_gram43 : Tree 11 := .split 4 0xa341438184a1a041 8 10 (-173368048372835) box17503_9_gram44 box17503_9_gram49
private theorem box17503_9_gram43_checked : box17503_9_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram37_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram43_run box17503_9_gram43_left_eq box17503_9_gram43_right_eq box17503_9_gram44_checked box17503_9_gram49_checked

def box17503_9_gram37 : Tree 11 := .split 1 0x4081 1 10 (22478031068008) box17503_9_gram38 box17503_9_gram43
private theorem box17503_9_gram37_checked : box17503_9_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram37_run box17503_9_gram37_left_eq box17503_9_gram37_right_eq box17503_9_gram38_checked box17503_9_gram43_checked

private def box17503_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram36_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_9_gram52_run0 : Option (Grid 11) := box17503_9_gram52_run0Rows.map Grid.ofRows
private theorem box17503_9_gram52_run0_eq : (box17503_9_gram36_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram52_run0 := by decide +kernel

private theorem box17503_9_gram52_run : box17503_9_gram36_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram52_run0 :=
  box17503_9_gram52_run0_eq

private def box17503_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram52_run0 0 0 1 10 (22478031068008) false).map Grid.toRows)
private def box17503_9_gram52_left : Option (Grid 11) := box17503_9_gram52_leftRows.map Grid.ofRows
private theorem box17503_9_gram52_left_eq : splitChild? row17503Orientation.signs box17503_9_gram52_run0 0 0 1 10 (22478031068008) false = box17503_9_gram52_left := by decide +kernel

private def box17503_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram52_run0 0 0 1 10 (22478031068008) true).map Grid.toRows)
private def box17503_9_gram52_right : Option (Grid 11) := box17503_9_gram52_rightRows.map Grid.ofRows
private theorem box17503_9_gram52_right_eq : splitChild? row17503Orientation.signs box17503_9_gram52_run0 0 0 1 10 (22478031068008) true = box17503_9_gram52_right := by decide +kernel

private def box17503_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram52_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_9_gram53_run0 : Option (Grid 11) := box17503_9_gram53_run0Rows.map Grid.ofRows
private theorem box17503_9_gram53_run0_eq : (box17503_9_gram52_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_9_gram53_run0 := by decide +kernel

private theorem box17503_9_gram53_run : box17503_9_gram52_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_9_gram53_run0 :=
  box17503_9_gram53_run0_eq

private def box17503_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram53_run0 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram53_left : Option (Grid 11) := box17503_9_gram53_leftRows.map Grid.ofRows
private theorem box17503_9_gram53_left_eq : splitChild? row17503Orientation.signs box17503_9_gram53_run0 0 0 8 10 (-173368048372835) false = box17503_9_gram53_left := by decide +kernel

private def box17503_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram53_run0 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram53_right : Option (Grid 11) := box17503_9_gram53_rightRows.map Grid.ofRows
private theorem box17503_9_gram53_right_eq : splitChild? row17503Orientation.signs box17503_9_gram53_run0 0 0 8 10 (-173368048372835) true = box17503_9_gram53_right := by decide +kernel

private def box17503_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram53_left.bind (run row17503Orientation.signs 4 0x927697a1a98484a1))).map Grid.toRows)
private def box17503_9_gram54_run0 : Option (Grid 11) := box17503_9_gram54_run0Rows.map Grid.ofRows
private theorem box17503_9_gram54_run0_eq : (box17503_9_gram53_left.bind (run row17503Orientation.signs 4 0x927697a1a98484a1)) = box17503_9_gram54_run0 := by decide +kernel

private theorem box17503_9_gram54_run : box17503_9_gram53_left.bind (run row17503Orientation.signs 4 0x927697a1a98484a1) = box17503_9_gram54_run0 :=
  box17503_9_gram54_run0_eq

private def box17503_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram54_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram54_left : Option (Grid 11) := box17503_9_gram54_leftRows.map Grid.ofRows
private theorem box17503_9_gram54_left_eq : splitChild? row17503Orientation.signs box17503_9_gram54_run0 0 0 1 8 (174126806918569) false = box17503_9_gram54_left := by decide +kernel

private def box17503_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram54_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram54_right : Option (Grid 11) := box17503_9_gram54_rightRows.map Grid.ofRows
private theorem box17503_9_gram54_right_eq : splitChild? row17503Orientation.signs box17503_9_gram54_run0 0 0 1 8 (174126806918569) true = box17503_9_gram54_right := by decide +kernel

private def box17503_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram54_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28572a182312130321021a9927697a172a12130321021a9a98484a18031))).map Grid.toRows)
private def box17503_9_gram55_run0 : Option (Grid 11) := box17503_9_gram55_run0Rows.map Grid.ofRows
private theorem box17503_9_gram55_run0_eq : (box17503_9_gram54_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28572a182312130321021a9927697a172a12130321021a9a98484a18031)) = box17503_9_gram55_run0 := by decide +kernel

private def box17503_9_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram55_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28572a182312130321021a99276))).map Grid.toRows)
private def box17503_9_gram55_run8 : Option (Grid 11) := box17503_9_gram55_run8Rows.map Grid.ofRows
private theorem box17503_9_gram55_run8_eq : (box17503_9_gram55_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28572a182312130321021a99276)) = box17503_9_gram55_run8 := by decide +kernel

private def box17503_9_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram55_run8.bind (run row17503Orientation.signs 6 0x218021308210321021a99276))).map Grid.toRows)
private def box17503_9_gram55_run16 : Option (Grid 11) := box17503_9_gram55_run16Rows.map Grid.ofRows
private theorem box17503_9_gram55_run16_eq : (box17503_9_gram55_run8.bind (run row17503Orientation.signs 6 0x218021308210321021a99276)) = box17503_9_gram55_run16 := by decide +kernel

private theorem box17503_9_gram55_run : box17503_9_gram54_left.bind (run row17503Orientation.signs 22 0x218021308210321021a9927682a5a28572a182312130321021a9927697a172a12130321021a9a98484a18031) = box17503_9_gram55_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x218021308210321021a9927682a5a28572a182312130321021a9927697a172a12130321021a9a98484a18031 box17503_9_gram55_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x218021308210321021a9927682a5a28572a182312130321021a99276 box17503_9_gram55_run8_eq (box17503_9_gram55_run16_eq))

def box17503_9_gram55 : Tree 11 := .close 22 0x218021308210321021a9927682a5a28572a182312130321021a9927697a172a12130321021a9a98484a18031
private theorem box17503_9_gram55_checked : box17503_9_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram55_run (by decide +kernel)

private def box17503_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram54_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_9_gram56_run0 : Option (Grid 11) := box17503_9_gram56_run0Rows.map Grid.ofRows
private theorem box17503_9_gram56_run0_eq : (box17503_9_gram54_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_9_gram56_run0 := by decide +kernel

private theorem box17503_9_gram56_run : box17503_9_gram54_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_9_gram56_run0 :=
  box17503_9_gram56_run0_eq

def box17503_9_gram56 : Tree 11 := .close 2 0xa0848431
private theorem box17503_9_gram56_checked : box17503_9_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram56_run (by decide +kernel)

def box17503_9_gram54 : Tree 11 := .split 4 0x927697a1a98484a1 1 8 (174126806918569) box17503_9_gram55 box17503_9_gram56
private theorem box17503_9_gram54_checked : box17503_9_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram54_run box17503_9_gram54_left_eq box17503_9_gram54_right_eq box17503_9_gram55_checked box17503_9_gram56_checked

private def box17503_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram53_right.bind (run row17503Orientation.signs 4 0x53a8a341438184a1))).map Grid.toRows)
private def box17503_9_gram57_run0 : Option (Grid 11) := box17503_9_gram57_run0Rows.map Grid.ofRows
private theorem box17503_9_gram57_run0_eq : (box17503_9_gram53_right.bind (run row17503Orientation.signs 4 0x53a8a341438184a1)) = box17503_9_gram57_run0 := by decide +kernel

private theorem box17503_9_gram57_run : box17503_9_gram53_right.bind (run row17503Orientation.signs 4 0x53a8a341438184a1) = box17503_9_gram57_run0 :=
  box17503_9_gram57_run0_eq

private def box17503_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram57_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram57_left : Option (Grid 11) := box17503_9_gram57_leftRows.map Grid.ofRows
private theorem box17503_9_gram57_left_eq : splitChild? row17503Orientation.signs box17503_9_gram57_run0 0 0 1 8 (174126806918569) false = box17503_9_gram57_left := by decide +kernel

private def box17503_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram57_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram57_right : Option (Grid 11) := box17503_9_gram57_rightRows.map Grid.ofRows
private theorem box17503_9_gram57_right_eq : splitChild? row17503Orientation.signs box17503_9_gram57_run0 0 0 1 8 (174126806918569) true = box17503_9_gram57_right := by decide +kernel

private def box17503_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram57_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a051879276a07375a172a1a251a04140315187708397a187a175a1a98487a3518384a1a381))).map Grid.toRows)
private def box17503_9_gram58_run0 : Option (Grid 11) := box17503_9_gram58_run0Rows.map Grid.ofRows
private theorem box17503_9_gram58_run0_eq : (box17503_9_gram57_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a051879276a07375a172a1a251a04140315187708397a187a175a1a98487a3518384a1a381)) = box17503_9_gram58_run0 := by decide +kernel

private def box17503_9_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram58_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a051879276a07375a172a1a251a041403151877083))).map Grid.toRows)
private def box17503_9_gram58_run8 : Option (Grid 11) := box17503_9_gram58_run8Rows.map Grid.ofRows
private theorem box17503_9_gram58_run8_eq : (box17503_9_gram58_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a051879276a07375a172a1a251a041403151877083)) = box17503_9_gram58_run8 := by decide +kernel

private def box17503_9_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram58_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a051879276))).map Grid.toRows)
private def box17503_9_gram58_run16 : Option (Grid 11) := box17503_9_gram58_run16Rows.map Grid.ofRows
private theorem box17503_9_gram58_run16_eq : (box17503_9_gram58_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a051879276)) = box17503_9_gram58_run16 := by decide +kernel

private def box17503_9_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram58_run16.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_9_gram58_run24 : Option (Grid 11) := box17503_9_gram58_run24Rows.map Grid.ofRows
private theorem box17503_9_gram58_run24_eq : (box17503_9_gram58_run16.bind (run row17503Orientation.signs 1 0x9762)) = box17503_9_gram58_run24 := by decide +kernel

private theorem box17503_9_gram58_run : box17503_9_gram57_left.bind (run row17503Orientation.signs 25 0x976297a192a172a1a251a92121a051879276a07375a172a1a251a04140315187708397a187a175a1a98487a3518384a1a381) = box17503_9_gram58_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x976297a192a172a1a251a92121a051879276a07375a172a1a251a04140315187708397a187a175a1a98487a3518384a1a381 box17503_9_gram58_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x976297a192a172a1a251a92121a051879276a07375a172a1a251a041403151877083 box17503_9_gram58_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x976297a192a172a1a251a92121a051879276 box17503_9_gram58_run16_eq (box17503_9_gram58_run24_eq)))

def box17503_9_gram58 : Tree 11 := .close 25 0x976297a192a172a1a251a92121a051879276a07375a172a1a251a04140315187708397a187a175a1a98487a3518384a1a381
private theorem box17503_9_gram58_checked : box17503_9_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram58_run (by decide +kernel)

private def box17503_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram57_right.bind (run row17503Orientation.signs 8 0x512050a8a0414031927697a1438190414031a984918484a1a08184318031))).map Grid.toRows)
private def box17503_9_gram59_run0 : Option (Grid 11) := box17503_9_gram59_run0Rows.map Grid.ofRows
private theorem box17503_9_gram59_run0_eq : (box17503_9_gram57_right.bind (run row17503Orientation.signs 8 0x512050a8a0414031927697a1438190414031a984918484a1a08184318031)) = box17503_9_gram59_run0 := by decide +kernel

private def box17503_9_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram59_run0.bind (run row17503Orientation.signs 7 0x512050a8a0414031927697a14381))).map Grid.toRows)
private def box17503_9_gram59_run8 : Option (Grid 11) := box17503_9_gram59_run8Rows.map Grid.ofRows
private theorem box17503_9_gram59_run8_eq : (box17503_9_gram59_run0.bind (run row17503Orientation.signs 7 0x512050a8a0414031927697a14381)) = box17503_9_gram59_run8 := by decide +kernel

private theorem box17503_9_gram59_run : box17503_9_gram57_right.bind (run row17503Orientation.signs 15 0x512050a8a0414031927697a1438190414031a984918484a1a08184318031) = box17503_9_gram59_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x512050a8a0414031927697a1438190414031a984918484a1a08184318031 box17503_9_gram59_run0_eq (box17503_9_gram59_run8_eq)

private def box17503_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram59_run8 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram59_left : Option (Grid 11) := box17503_9_gram59_leftRows.map Grid.ofRows
private theorem box17503_9_gram59_left_eq : splitChild? row17503Orientation.signs box17503_9_gram59_run8 0 0 8 10 (-160793880264100) false = box17503_9_gram59_left := by decide +kernel

private def box17503_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram59_run8 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram59_right : Option (Grid 11) := box17503_9_gram59_rightRows.map Grid.ofRows
private theorem box17503_9_gram59_right_eq : splitChild? row17503Orientation.signs box17503_9_gram59_run8 0 0 8 10 (-160793880264100) true = box17503_9_gram59_right := by decide +kernel

private def box17503_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram59_left.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951a850a8a9849084408384a190a1a081))).map Grid.toRows)
private def box17503_9_gram60_run0 : Option (Grid 11) := box17503_9_gram60_run0Rows.map Grid.ofRows
private theorem box17503_9_gram60_run0_eq : (box17503_9_gram59_left.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a951a850a8a9849084408384a190a1a081)) = box17503_9_gram60_run0 := by decide +kernel

private def box17503_9_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram60_run0.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a9))).map Grid.toRows)
private def box17503_9_gram60_run8 : Option (Grid 11) := box17503_9_gram60_run8Rows.map Grid.ofRows
private theorem box17503_9_gram60_run8_eq : (box17503_9_gram60_run0.bind (run row17503Orientation.signs 8 0xa092a05292a1a251a29021305120321021a9)) = box17503_9_gram60_run8 := by decide +kernel

private def box17503_9_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram60_run8.bind (run row17503Orientation.signs 1 0xa092))).map Grid.toRows)
private def box17503_9_gram60_run16 : Option (Grid 11) := box17503_9_gram60_run16Rows.map Grid.ofRows
private theorem box17503_9_gram60_run16_eq : (box17503_9_gram60_run8.bind (run row17503Orientation.signs 1 0xa092)) = box17503_9_gram60_run16 := by decide +kernel

private theorem box17503_9_gram60_run : box17503_9_gram59_left.bind (run row17503Orientation.signs 17 0xa092a05292a1a251a29021305120321021a951a850a8a9849084408384a190a1a081) = box17503_9_gram60_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa092a05292a1a251a29021305120321021a951a850a8a9849084408384a190a1a081 box17503_9_gram60_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa092a05292a1a251a29021305120321021a9 box17503_9_gram60_run8_eq (box17503_9_gram60_run16_eq))

def box17503_9_gram60 : Tree 11 := .close 17 0xa092a05292a1a251a29021305120321021a951a850a8a9849084408384a190a1a081
private theorem box17503_9_gram60_checked : box17503_9_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram59_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram60_run (by decide +kernel)

private def box17503_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram59_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a921502121305120321021a950a89276908472a190a1a25151a8))).map Grid.toRows)
private def box17503_9_gram61_run0 : Option (Grid 11) := box17503_9_gram61_run0Rows.map Grid.ofRows
private theorem box17503_9_gram61_run0_eq : (box17503_9_gram59_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a921502121305120321021a950a89276908472a190a1a25151a8)) = box17503_9_gram61_run0 := by decide +kernel

private def box17503_9_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram61_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a9215021213051203210))).map Grid.toRows)
private def box17503_9_gram61_run8 : Option (Grid 11) := box17503_9_gram61_run8Rows.map Grid.ofRows
private theorem box17503_9_gram61_run8_eq : (box17503_9_gram61_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a9215021213051203210)) = box17503_9_gram61_run8 := by decide +kernel

private def box17503_9_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram61_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_9_gram61_run16 : Option (Grid 11) := box17503_9_gram61_run16Rows.map Grid.ofRows
private theorem box17503_9_gram61_run16_eq : (box17503_9_gram61_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_9_gram61_run16 := by decide +kernel

private theorem box17503_9_gram61_run : box17503_9_gram59_right.bind (run row17503Orientation.signs 17 0x905295a192a1a251a921502121305120321021a950a89276908472a190a1a25151a8) = box17503_9_gram61_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x905295a192a1a251a921502121305120321021a950a89276908472a190a1a25151a8 box17503_9_gram61_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x905295a192a1a251a9215021213051203210 box17503_9_gram61_run8_eq (box17503_9_gram61_run16_eq))

def box17503_9_gram61 : Tree 11 := .close 17 0x905295a192a1a251a921502121305120321021a950a89276908472a190a1a25151a8
private theorem box17503_9_gram61_checked : box17503_9_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram59_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram61_run (by decide +kernel)

def box17503_9_gram59 : Tree 11 := .split 15 0x512050a8a0414031927697a1438190414031a984918484a1a08184318031 8 10 (-160793880264100) box17503_9_gram60 box17503_9_gram61
private theorem box17503_9_gram59_checked : box17503_9_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram57_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram59_run box17503_9_gram59_left_eq box17503_9_gram59_right_eq box17503_9_gram60_checked box17503_9_gram61_checked

def box17503_9_gram57 : Tree 11 := .split 4 0x53a8a341438184a1 1 8 (174126806918569) box17503_9_gram58 box17503_9_gram59
private theorem box17503_9_gram57_checked : box17503_9_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram53_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram57_run box17503_9_gram57_left_eq box17503_9_gram57_right_eq box17503_9_gram58_checked box17503_9_gram59_checked

def box17503_9_gram53 : Tree 11 := .split 1 0x72a1 8 10 (-173368048372835) box17503_9_gram54 box17503_9_gram57
private theorem box17503_9_gram53_checked : box17503_9_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram53_run box17503_9_gram53_left_eq box17503_9_gram53_right_eq box17503_9_gram54_checked box17503_9_gram57_checked

private theorem box17503_9_gram62_run : box17503_9_gram52_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram52_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram52_right

private def box17503_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram52_right 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram62_left : Option (Grid 11) := box17503_9_gram62_leftRows.map Grid.ofRows
private theorem box17503_9_gram62_left_eq : splitChild? row17503Orientation.signs box17503_9_gram52_right 0 0 8 10 (-173368048372835) false = box17503_9_gram62_left := by decide +kernel

private def box17503_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram52_right 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram62_right : Option (Grid 11) := box17503_9_gram62_rightRows.map Grid.ofRows
private theorem box17503_9_gram62_right_eq : splitChild? row17503Orientation.signs box17503_9_gram52_right 0 0 8 10 (-173368048372835) true = box17503_9_gram62_right := by decide +kernel

private def box17503_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram62_left.bind (run row17503Orientation.signs 3 0x904140314381))).map Grid.toRows)
private def box17503_9_gram63_run0 : Option (Grid 11) := box17503_9_gram63_run0Rows.map Grid.ofRows
private theorem box17503_9_gram63_run0_eq : (box17503_9_gram62_left.bind (run row17503Orientation.signs 3 0x904140314381)) = box17503_9_gram63_run0 := by decide +kernel

private theorem box17503_9_gram63_run : box17503_9_gram62_left.bind (run row17503Orientation.signs 3 0x904140314381) = box17503_9_gram63_run0 :=
  box17503_9_gram63_run0_eq

private def box17503_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram63_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram63_left : Option (Grid 11) := box17503_9_gram63_leftRows.map Grid.ofRows
private theorem box17503_9_gram63_left_eq : splitChild? row17503Orientation.signs box17503_9_gram63_run0 0 0 1 8 (174126806918569) false = box17503_9_gram63_left := by decide +kernel

private def box17503_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram63_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram63_right : Option (Grid 11) := box17503_9_gram63_rightRows.map Grid.ofRows
private theorem box17503_9_gram63_right_eq : splitChild? row17503Orientation.signs box17503_9_gram63_run0 0 0 1 8 (174126806918569) true = box17503_9_gram63_right := by decide +kernel

private def box17503_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram63_left.bind (run row17503Orientation.signs 8 0xa98090a1a980518390a1a041403153a84381a341a984918484a14381a0818031))).map Grid.toRows)
private def box17503_9_gram64_run0 : Option (Grid 11) := box17503_9_gram64_run0Rows.map Grid.ofRows
private theorem box17503_9_gram64_run0_eq : (box17503_9_gram63_left.bind (run row17503Orientation.signs 8 0xa98090a1a980518390a1a041403153a84381a341a984918484a14381a0818031)) = box17503_9_gram64_run0 := by decide +kernel

private def box17503_9_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram64_run0.bind (run row17503Orientation.signs 8 0xa98090a1a980518390a1a041403153a8))).map Grid.toRows)
private def box17503_9_gram64_run8 : Option (Grid 11) := box17503_9_gram64_run8Rows.map Grid.ofRows
private theorem box17503_9_gram64_run8_eq : (box17503_9_gram64_run0.bind (run row17503Orientation.signs 8 0xa98090a1a980518390a1a041403153a8)) = box17503_9_gram64_run8 := by decide +kernel

private theorem box17503_9_gram64_run : box17503_9_gram63_left.bind (run row17503Orientation.signs 16 0xa98090a1a980518390a1a041403153a84381a341a984918484a14381a0818031) = box17503_9_gram64_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa98090a1a980518390a1a041403153a84381a341a984918484a14381a0818031 box17503_9_gram64_run0_eq (box17503_9_gram64_run8_eq)

private def box17503_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram64_run8 0 0 1 10 (35052199176743) false).map Grid.toRows)
private def box17503_9_gram64_left : Option (Grid 11) := box17503_9_gram64_leftRows.map Grid.ofRows
private theorem box17503_9_gram64_left_eq : splitChild? row17503Orientation.signs box17503_9_gram64_run8 0 0 1 10 (35052199176743) false = box17503_9_gram64_left := by decide +kernel

private def box17503_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram64_run8 0 0 1 10 (35052199176743) true).map Grid.toRows)
private def box17503_9_gram64_right : Option (Grid 11) := box17503_9_gram64_rightRows.map Grid.ofRows
private theorem box17503_9_gram64_right_eq : splitChild? row17503Orientation.signs box17503_9_gram64_run8 0 0 1 10 (35052199176743) true = box17503_9_gram64_right := by decide +kernel

private def box17503_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram64_left.bind (run row17503Orientation.signs 8 0xa852a251823121305120a210321021a950a8927697a172a1a04121a0))).map Grid.toRows)
private def box17503_9_gram65_run0 : Option (Grid 11) := box17503_9_gram65_run0Rows.map Grid.ofRows
private theorem box17503_9_gram65_run0_eq : (box17503_9_gram64_left.bind (run row17503Orientation.signs 8 0xa852a251823121305120a210321021a950a8927697a172a1a04121a0)) = box17503_9_gram65_run0 := by decide +kernel

private def box17503_9_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram65_run0.bind (run row17503Orientation.signs 6 0xa852a251823121305120a210))).map Grid.toRows)
private def box17503_9_gram65_run8 : Option (Grid 11) := box17503_9_gram65_run8Rows.map Grid.ofRows
private theorem box17503_9_gram65_run8_eq : (box17503_9_gram65_run0.bind (run row17503Orientation.signs 6 0xa852a251823121305120a210)) = box17503_9_gram65_run8 := by decide +kernel

private theorem box17503_9_gram65_run : box17503_9_gram64_left.bind (run row17503Orientation.signs 14 0xa852a251823121305120a210321021a950a8927697a172a1a04121a0) = box17503_9_gram65_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa852a251823121305120a210321021a950a8927697a172a1a04121a0 box17503_9_gram65_run0_eq (box17503_9_gram65_run8_eq)

def box17503_9_gram65 : Tree 11 := .close 14 0xa852a251823121305120a210321021a950a8927697a172a1a04121a0
private theorem box17503_9_gram65_checked : box17503_9_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram64_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram65_run (by decide +kernel)

private def box17503_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram64_right.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a99276a285824397a172a142a1438142a021a0a980321021a950a89276918497a184a172a190a1a081))).map Grid.toRows)
private def box17503_9_gram66_run0 : Option (Grid 11) := box17503_9_gram66_run0Rows.map Grid.ofRows
private theorem box17503_9_gram66_run0_eq : (box17503_9_gram64_right.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a99276a285824397a172a142a1438142a021a0a980321021a950a89276918497a184a172a190a1a081)) = box17503_9_gram66_run0 := by decide +kernel

private def box17503_9_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram66_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a99276a285824397a172a142a1438142a021a0a980321021a9))).map Grid.toRows)
private def box17503_9_gram66_run8 : Option (Grid 11) := box17503_9_gram66_run8Rows.map Grid.ofRows
private theorem box17503_9_gram66_run8_eq : (box17503_9_gram66_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a99276a285824397a172a142a1438142a021a0a980321021a9)) = box17503_9_gram66_run8 := by decide +kernel

private def box17503_9_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram66_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a99276a285824397a1))).map Grid.toRows)
private def box17503_9_gram66_run16 : Option (Grid 11) := box17503_9_gram66_run16Rows.map Grid.ofRows
private theorem box17503_9_gram66_run16_eq : (box17503_9_gram66_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a99276a285824397a1)) = box17503_9_gram66_run16 := by decide +kernel

private def box17503_9_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram66_run16.bind (run row17503Orientation.signs 2 0xa2512130))).map Grid.toRows)
private def box17503_9_gram66_run24 : Option (Grid 11) := box17503_9_gram66_run24Rows.map Grid.ofRows
private theorem box17503_9_gram66_run24_eq : (box17503_9_gram66_run16.bind (run row17503Orientation.signs 2 0xa2512130)) = box17503_9_gram66_run24 := by decide +kernel

private theorem box17503_9_gram66_run : box17503_9_gram64_right.bind (run row17503Orientation.signs 26 0xa25121305120a210321021a99276a285824397a172a142a1438142a021a0a980321021a950a89276918497a184a172a190a1a081) = box17503_9_gram66_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa25121305120a210321021a99276a285824397a172a142a1438142a021a0a980321021a950a89276918497a184a172a190a1a081 box17503_9_gram66_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa25121305120a210321021a99276a285824397a172a142a1438142a021a0a980321021a9 box17503_9_gram66_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121305120a210321021a99276a285824397a1 box17503_9_gram66_run16_eq (box17503_9_gram66_run24_eq)))

def box17503_9_gram66 : Tree 11 := .close 26 0xa25121305120a210321021a99276a285824397a172a142a1438142a021a0a980321021a950a89276918497a184a172a190a1a081
private theorem box17503_9_gram66_checked : box17503_9_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram64_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram66_run (by decide +kernel)

def box17503_9_gram64 : Tree 11 := .split 16 0xa98090a1a980518390a1a041403153a84381a341a984918484a14381a0818031 1 10 (35052199176743) box17503_9_gram65 box17503_9_gram66
private theorem box17503_9_gram64_checked : box17503_9_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram63_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram64_run box17503_9_gram64_left_eq box17503_9_gram64_right_eq box17503_9_gram65_checked box17503_9_gram66_checked

private def box17503_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram63_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_9_gram67_run0 : Option (Grid 11) := box17503_9_gram67_run0Rows.map Grid.ofRows
private theorem box17503_9_gram67_run0_eq : (box17503_9_gram63_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_9_gram67_run0 := by decide +kernel

private theorem box17503_9_gram67_run : box17503_9_gram63_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_9_gram67_run0 :=
  box17503_9_gram67_run0_eq

def box17503_9_gram67 : Tree 11 := .close 2 0xa0848431
private theorem box17503_9_gram67_checked : box17503_9_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram67_run (by decide +kernel)

def box17503_9_gram63 : Tree 11 := .split 3 0x904140314381 1 8 (174126806918569) box17503_9_gram64 box17503_9_gram67
private theorem box17503_9_gram63_checked : box17503_9_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram62_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram63_run box17503_9_gram63_left_eq box17503_9_gram63_right_eq box17503_9_gram64_checked box17503_9_gram67_checked

private def box17503_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram62_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_9_gram68_run0 : Option (Grid 11) := box17503_9_gram68_run0Rows.map Grid.ofRows
private theorem box17503_9_gram68_run0_eq : (box17503_9_gram62_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_9_gram68_run0 := by decide +kernel

private theorem box17503_9_gram68_run : box17503_9_gram62_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_9_gram68_run0 :=
  box17503_9_gram68_run0_eq

private def box17503_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram68_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram68_left : Option (Grid 11) := box17503_9_gram68_leftRows.map Grid.ofRows
private theorem box17503_9_gram68_left_eq : splitChild? row17503Orientation.signs box17503_9_gram68_run0 0 0 1 8 (174126806918569) false = box17503_9_gram68_left := by decide +kernel

private def box17503_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram68_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram68_right : Option (Grid 11) := box17503_9_gram68_rightRows.map Grid.ofRows
private theorem box17503_9_gram68_right_eq : splitChild? row17503Orientation.signs box17503_9_gram68_run0 0 0 1 8 (174126806918569) true = box17503_9_gram68_right := by decide +kernel

private def box17503_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram68_left.bind (run row17503Orientation.signs 4 0x40314381a0818031))).map Grid.toRows)
private def box17503_9_gram69_run0 : Option (Grid 11) := box17503_9_gram69_run0Rows.map Grid.ofRows
private theorem box17503_9_gram69_run0_eq : (box17503_9_gram68_left.bind (run row17503Orientation.signs 4 0x40314381a0818031)) = box17503_9_gram69_run0 := by decide +kernel

private theorem box17503_9_gram69_run : box17503_9_gram68_left.bind (run row17503Orientation.signs 4 0x40314381a0818031) = box17503_9_gram69_run0 :=
  box17503_9_gram69_run0_eq

private def box17503_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram69_run0 0 0 1 10 (35052199176743) false).map Grid.toRows)
private def box17503_9_gram69_left : Option (Grid 11) := box17503_9_gram69_leftRows.map Grid.ofRows
private theorem box17503_9_gram69_left_eq : splitChild? row17503Orientation.signs box17503_9_gram69_run0 0 0 1 10 (35052199176743) false = box17503_9_gram69_left := by decide +kernel

private def box17503_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram69_run0 0 0 1 10 (35052199176743) true).map Grid.toRows)
private def box17503_9_gram69_right : Option (Grid 11) := box17503_9_gram69_rightRows.map Grid.ofRows
private theorem box17503_9_gram69_right_eq : splitChild? row17503Orientation.signs box17503_9_gram69_run0 0 0 1 10 (35052199176743) true = box17503_9_gram69_right := by decide +kernel

private def box17503_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram69_left.bind (run row17503Orientation.signs 7 0x512050a8a04140314381904184a1))).map Grid.toRows)
private def box17503_9_gram70_run0 : Option (Grid 11) := box17503_9_gram70_run0Rows.map Grid.ofRows
private theorem box17503_9_gram70_run0_eq : (box17503_9_gram69_left.bind (run row17503Orientation.signs 7 0x512050a8a04140314381904184a1)) = box17503_9_gram70_run0 := by decide +kernel

private theorem box17503_9_gram70_run : box17503_9_gram69_left.bind (run row17503Orientation.signs 7 0x512050a8a04140314381904184a1) = box17503_9_gram70_run0 :=
  box17503_9_gram70_run0_eq

private def box17503_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram70_run0 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram70_left : Option (Grid 11) := box17503_9_gram70_leftRows.map Grid.ofRows
private theorem box17503_9_gram70_left_eq : splitChild? row17503Orientation.signs box17503_9_gram70_run0 0 0 8 10 (-160793880264100) false = box17503_9_gram70_left := by decide +kernel

private def box17503_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram70_run0 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram70_right : Option (Grid 11) := box17503_9_gram70_rightRows.map Grid.ofRows
private theorem box17503_9_gram70_right_eq : splitChild? row17503Orientation.signs box17503_9_gram70_run0 0 0 8 10 (-160793880264100) true = box17503_9_gram70_right := by decide +kernel

private def box17503_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram70_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a251a98051a890a1512050a89184a981a081))).map Grid.toRows)
private def box17503_9_gram71_run0 : Option (Grid 11) := box17503_9_gram71_run0Rows.map Grid.ofRows
private theorem box17503_9_gram71_run0_eq : (box17503_9_gram70_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a251a98051a890a1512050a89184a981a081)) = box17503_9_gram71_run0 := by decide +kernel

private def box17503_9_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram71_run0.bind (run row17503Orientation.signs 6 0x512021a9927697a172a1a251))).map Grid.toRows)
private def box17503_9_gram71_run8 : Option (Grid 11) := box17503_9_gram71_run8Rows.map Grid.ofRows
private theorem box17503_9_gram71_run8_eq : (box17503_9_gram71_run0.bind (run row17503Orientation.signs 6 0x512021a9927697a172a1a251)) = box17503_9_gram71_run8 := by decide +kernel

private theorem box17503_9_gram71_run : box17503_9_gram70_left.bind (run row17503Orientation.signs 14 0x512021a9927697a172a1a251a98051a890a1512050a89184a981a081) = box17503_9_gram71_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x512021a9927697a172a1a251a98051a890a1512050a89184a981a081 box17503_9_gram71_run0_eq (box17503_9_gram71_run8_eq)

def box17503_9_gram71 : Tree 11 := .close 14 0x512021a9927697a172a1a251a98051a890a1512050a89184a981a081
private theorem box17503_9_gram71_checked : box17503_9_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram70_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram71_run (by decide +kernel)

private def box17503_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram70_right.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a95187927697a187a175a172a1a25151a850a8a984918487a384a1a381))).map Grid.toRows)
private def box17503_9_gram72_run0 : Option (Grid 11) := box17503_9_gram72_run0Rows.map Grid.ofRows
private theorem box17503_9_gram72_run0_eq : (box17503_9_gram70_right.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a95187927697a187a175a172a1a25151a850a8a984918487a384a1a381)) = box17503_9_gram72_run0 := by decide +kernel

private def box17503_9_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram72_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a95187927697a187a175a172a1))).map Grid.toRows)
private def box17503_9_gram72_run8 : Option (Grid 11) := box17503_9_gram72_run8Rows.map Grid.ofRows
private theorem box17503_9_gram72_run8_eq : (box17503_9_gram72_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121305120321021a95187927697a187a175a172a1)) = box17503_9_gram72_run8 := by decide +kernel

private def box17503_9_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram72_run8.bind (run row17503Orientation.signs 5 0x92a1a251a92121305120))).map Grid.toRows)
private def box17503_9_gram72_run16 : Option (Grid 11) := box17503_9_gram72_run16Rows.map Grid.ofRows
private theorem box17503_9_gram72_run16_eq : (box17503_9_gram72_run8.bind (run row17503Orientation.signs 5 0x92a1a251a92121305120)) = box17503_9_gram72_run16 := by decide +kernel

private theorem box17503_9_gram72_run : box17503_9_gram70_right.bind (run row17503Orientation.signs 21 0x92a1a251a92121305120321021a95187927697a187a175a172a1a25151a850a8a984918487a384a1a381) = box17503_9_gram72_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x92a1a251a92121305120321021a95187927697a187a175a172a1a25151a850a8a984918487a384a1a381 box17503_9_gram72_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x92a1a251a92121305120321021a95187927697a187a175a172a1 box17503_9_gram72_run8_eq (box17503_9_gram72_run16_eq))

def box17503_9_gram72 : Tree 11 := .close 21 0x92a1a251a92121305120321021a95187927697a187a175a172a1a25151a850a8a984918487a384a1a381
private theorem box17503_9_gram72_checked : box17503_9_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram70_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram72_run (by decide +kernel)

def box17503_9_gram70 : Tree 11 := .split 7 0x512050a8a04140314381904184a1 8 10 (-160793880264100) box17503_9_gram71 box17503_9_gram72
private theorem box17503_9_gram70_checked : box17503_9_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram69_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram70_run box17503_9_gram70_left_eq box17503_9_gram70_right_eq box17503_9_gram71_checked box17503_9_gram72_checked

private def box17503_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram69_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081))).map Grid.toRows)
private def box17503_9_gram73_run0 : Option (Grid 11) := box17503_9_gram73_run0Rows.map Grid.ofRows
private theorem box17503_9_gram73_run0_eq : (box17503_9_gram69_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081)) = box17503_9_gram73_run0 := by decide +kernel

private theorem box17503_9_gram73_run : box17503_9_gram69_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081) = box17503_9_gram73_run0 :=
  box17503_9_gram73_run0_eq

private def box17503_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram73_run0 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram73_left : Option (Grid 11) := box17503_9_gram73_leftRows.map Grid.ofRows
private theorem box17503_9_gram73_left_eq : splitChild? row17503Orientation.signs box17503_9_gram73_run0 0 0 8 10 (-160793880264100) false = box17503_9_gram73_left := by decide +kernel

private def box17503_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram73_run0 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram73_right : Option (Grid 11) := box17503_9_gram73_rightRows.map Grid.ofRows
private theorem box17503_9_gram73_right_eq : splitChild? row17503Orientation.signs box17503_9_gram73_run0 0 0 8 10 (-160793880264100) true = box17503_9_gram73_right := by decide +kernel

private def box17503_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram73_left.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a9927697a172a1a251a98051a890a1a980512050a890a1a081a980))).map Grid.toRows)
private def box17503_9_gram74_run0 : Option (Grid 11) := box17503_9_gram74_run0Rows.map Grid.ofRows
private theorem box17503_9_gram74_run0_eq : (box17503_9_gram73_left.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a9927697a172a1a251a98051a890a1a980512050a890a1a081a980)) = box17503_9_gram74_run0 := by decide +kernel

private def box17503_9_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram74_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a9927697a172a1a251a980))).map Grid.toRows)
private def box17503_9_gram74_run8 : Option (Grid 11) := box17503_9_gram74_run8Rows.map Grid.ofRows
private theorem box17503_9_gram74_run8_eq : (box17503_9_gram74_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a9927697a172a1a251a980)) = box17503_9_gram74_run8 := by decide +kernel

private def box17503_9_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram74_run8.bind (run row17503Orientation.signs 3 0xa25121305120))).map Grid.toRows)
private def box17503_9_gram74_run16 : Option (Grid 11) := box17503_9_gram74_run16Rows.map Grid.ofRows
private theorem box17503_9_gram74_run16_eq : (box17503_9_gram74_run8.bind (run row17503Orientation.signs 3 0xa25121305120)) = box17503_9_gram74_run16 := by decide +kernel

private theorem box17503_9_gram74_run : box17503_9_gram73_left.bind (run row17503Orientation.signs 19 0xa25121305120a210321021a9927697a172a1a251a98051a890a1a980512050a890a1a081a980) = box17503_9_gram74_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa25121305120a210321021a9927697a172a1a251a98051a890a1a980512050a890a1a081a980 box17503_9_gram74_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121305120a210321021a9927697a172a1a251a980 box17503_9_gram74_run8_eq (box17503_9_gram74_run16_eq))

def box17503_9_gram74 : Tree 11 := .close 19 0xa25121305120a210321021a9927697a172a1a251a98051a890a1a980512050a890a1a081a980
private theorem box17503_9_gram74_checked : box17503_9_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram73_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram74_run (by decide +kernel)

private def box17503_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram73_right.bind (run row17503Orientation.signs 8 0xa092a0829052a94292a142a190a1a2514251a05182315021a98021305120a210321021a9927682a597a154a172a190a1a251a98051a890a1a980512050a8))).map Grid.toRows)
private def box17503_9_gram75_run0 : Option (Grid 11) := box17503_9_gram75_run0Rows.map Grid.ofRows
private theorem box17503_9_gram75_run0_eq : (box17503_9_gram73_right.bind (run row17503Orientation.signs 8 0xa092a0829052a94292a142a190a1a2514251a05182315021a98021305120a210321021a9927682a597a154a172a190a1a251a98051a890a1a980512050a8)) = box17503_9_gram75_run0 := by decide +kernel

private def box17503_9_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram75_run0.bind (run row17503Orientation.signs 8 0xa092a0829052a94292a142a190a1a2514251a05182315021a98021305120a210321021a9927682a597a154a172a1))).map Grid.toRows)
private def box17503_9_gram75_run8 : Option (Grid 11) := box17503_9_gram75_run8Rows.map Grid.ofRows
private theorem box17503_9_gram75_run8_eq : (box17503_9_gram75_run0.bind (run row17503Orientation.signs 8 0xa092a0829052a94292a142a190a1a2514251a05182315021a98021305120a210321021a9927682a597a154a172a1)) = box17503_9_gram75_run8 := by decide +kernel

private def box17503_9_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram75_run8.bind (run row17503Orientation.signs 8 0xa092a0829052a94292a142a190a1a2514251a05182315021a98021305120))).map Grid.toRows)
private def box17503_9_gram75_run16 : Option (Grid 11) := box17503_9_gram75_run16Rows.map Grid.ofRows
private theorem box17503_9_gram75_run16_eq : (box17503_9_gram75_run8.bind (run row17503Orientation.signs 8 0xa092a0829052a94292a142a190a1a2514251a05182315021a98021305120)) = box17503_9_gram75_run16 := by decide +kernel

private def box17503_9_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram75_run16.bind (run row17503Orientation.signs 7 0xa092a0829052a94292a142a190a1))).map Grid.toRows)
private def box17503_9_gram75_run24 : Option (Grid 11) := box17503_9_gram75_run24Rows.map Grid.ofRows
private theorem box17503_9_gram75_run24_eq : (box17503_9_gram75_run16.bind (run row17503Orientation.signs 7 0xa092a0829052a94292a142a190a1)) = box17503_9_gram75_run24 := by decide +kernel

private theorem box17503_9_gram75_run : box17503_9_gram73_right.bind (run row17503Orientation.signs 31 0xa092a0829052a94292a142a190a1a2514251a05182315021a98021305120a210321021a9927682a597a154a172a190a1a251a98051a890a1a980512050a8) = box17503_9_gram75_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa092a0829052a94292a142a190a1a2514251a05182315021a98021305120a210321021a9927682a597a154a172a190a1a251a98051a890a1a980512050a8 box17503_9_gram75_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa092a0829052a94292a142a190a1a2514251a05182315021a98021305120a210321021a9927682a597a154a172a1 box17503_9_gram75_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa092a0829052a94292a142a190a1a2514251a05182315021a98021305120 box17503_9_gram75_run16_eq (box17503_9_gram75_run24_eq)))

def box17503_9_gram75 : Tree 11 := .close 31 0xa092a0829052a94292a142a190a1a2514251a05182315021a98021305120a210321021a9927682a597a154a172a190a1a251a98051a890a1a980512050a8
private theorem box17503_9_gram75_checked : box17503_9_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram73_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram75_run (by decide +kernel)

def box17503_9_gram73 : Tree 11 := .split 8 0xa041403143819041918484a140a1a081 8 10 (-160793880264100) box17503_9_gram74 box17503_9_gram75
private theorem box17503_9_gram73_checked : box17503_9_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram69_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram73_run box17503_9_gram73_left_eq box17503_9_gram73_right_eq box17503_9_gram74_checked box17503_9_gram75_checked

def box17503_9_gram69 : Tree 11 := .split 4 0x40314381a0818031 1 10 (35052199176743) box17503_9_gram70 box17503_9_gram73
private theorem box17503_9_gram69_checked : box17503_9_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram68_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram69_run box17503_9_gram69_left_eq box17503_9_gram69_right_eq box17503_9_gram70_checked box17503_9_gram73_checked

private def box17503_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram68_right.bind (run row17503Orientation.signs 8 0xa980a041403143819041918484a140a1a08184318031))).map Grid.toRows)
private def box17503_9_gram76_run0 : Option (Grid 11) := box17503_9_gram76_run0Rows.map Grid.ofRows
private theorem box17503_9_gram76_run0_eq : (box17503_9_gram68_right.bind (run row17503Orientation.signs 8 0xa980a041403143819041918484a140a1a08184318031)) = box17503_9_gram76_run0 := by decide +kernel

private def box17503_9_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram76_run0.bind (run row17503Orientation.signs 3 0xa980a0414031))).map Grid.toRows)
private def box17503_9_gram76_run8 : Option (Grid 11) := box17503_9_gram76_run8Rows.map Grid.ofRows
private theorem box17503_9_gram76_run8_eq : (box17503_9_gram76_run0.bind (run row17503Orientation.signs 3 0xa980a0414031)) = box17503_9_gram76_run8 := by decide +kernel

private theorem box17503_9_gram76_run : box17503_9_gram68_right.bind (run row17503Orientation.signs 11 0xa980a041403143819041918484a140a1a08184318031) = box17503_9_gram76_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa980a041403143819041918484a140a1a08184318031 box17503_9_gram76_run0_eq (box17503_9_gram76_run8_eq)

private def box17503_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram76_run8 0 0 1 10 (35052199176743) false).map Grid.toRows)
private def box17503_9_gram76_left : Option (Grid 11) := box17503_9_gram76_leftRows.map Grid.ofRows
private theorem box17503_9_gram76_left_eq : splitChild? row17503Orientation.signs box17503_9_gram76_run8 0 0 1 10 (35052199176743) false = box17503_9_gram76_left := by decide +kernel

private def box17503_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram76_run8 0 0 1 10 (35052199176743) true).map Grid.toRows)
private def box17503_9_gram76_right : Option (Grid 11) := box17503_9_gram76_rightRows.map Grid.ofRows
private theorem box17503_9_gram76_right_eq : splitChild? row17503Orientation.signs box17503_9_gram76_run8 0 0 1 10 (35052199176743) true = box17503_9_gram76_right := by decide +kernel

private def box17503_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram76_left.bind (run row17503Orientation.signs 8 0x72a121a09084a041403190a14381a984918497a184a1))).map Grid.toRows)
private def box17503_9_gram77_run0 : Option (Grid 11) := box17503_9_gram77_run0Rows.map Grid.ofRows
private theorem box17503_9_gram77_run0_eq : (box17503_9_gram76_left.bind (run row17503Orientation.signs 8 0x72a121a09084a041403190a14381a984918497a184a1)) = box17503_9_gram77_run0 := by decide +kernel

private def box17503_9_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram77_run0.bind (run row17503Orientation.signs 3 0x72a121a09084))).map Grid.toRows)
private def box17503_9_gram77_run8 : Option (Grid 11) := box17503_9_gram77_run8Rows.map Grid.ofRows
private theorem box17503_9_gram77_run8_eq : (box17503_9_gram77_run0.bind (run row17503Orientation.signs 3 0x72a121a09084)) = box17503_9_gram77_run8 := by decide +kernel

private theorem box17503_9_gram77_run : box17503_9_gram76_left.bind (run row17503Orientation.signs 11 0x72a121a09084a041403190a14381a984918497a184a1) = box17503_9_gram77_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x72a121a09084a041403190a14381a984918497a184a1 box17503_9_gram77_run0_eq (box17503_9_gram77_run8_eq)

private def box17503_9_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram77_run8 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram77_left : Option (Grid 11) := box17503_9_gram77_leftRows.map Grid.ofRows
private theorem box17503_9_gram77_left_eq : splitChild? row17503Orientation.signs box17503_9_gram77_run8 0 0 8 10 (-160793880264100) false = box17503_9_gram77_left := by decide +kernel

private def box17503_9_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram77_run8 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram77_right : Option (Grid 11) := box17503_9_gram77_rightRows.map Grid.ofRows
private theorem box17503_9_gram77_right_eq : splitChild? row17503Orientation.signs box17503_9_gram77_run8 0 0 8 10 (-160793880264100) true = box17503_9_gram77_right := by decide +kernel

private def box17503_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram77_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980))).map Grid.toRows)
private def box17503_9_gram78_run0 : Option (Grid 11) := box17503_9_gram78_run0Rows.map Grid.ofRows
private theorem box17503_9_gram78_run0_eq : (box17503_9_gram77_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980)) = box17503_9_gram78_run0 := by decide +kernel

private def box17503_9_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram78_run0.bind (run row17503Orientation.signs 5 0xa52121a05120a21021a9))).map Grid.toRows)
private def box17503_9_gram78_run8 : Option (Grid 11) := box17503_9_gram78_run8Rows.map Grid.ofRows
private theorem box17503_9_gram78_run8_eq : (box17503_9_gram78_run0.bind (run row17503Orientation.signs 5 0xa52121a05120a21021a9)) = box17503_9_gram78_run8 := by decide +kernel

private theorem box17503_9_gram78_run : box17503_9_gram77_left.bind (run row17503Orientation.signs 13 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980) = box17503_9_gram78_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980 box17503_9_gram78_run0_eq (box17503_9_gram78_run8_eq)

def box17503_9_gram78 : Tree 11 := .close 13 0xa52121a05120a21021a951a850a89276a98497a184a1a081a980
private theorem box17503_9_gram78_checked : box17503_9_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram77_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram78_run (by decide +kernel)

private def box17503_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram77_right.bind (run row17503Orientation.signs 8 0x512021a9927672a1a25151a8512050a8))).map Grid.toRows)
private def box17503_9_gram79_run0 : Option (Grid 11) := box17503_9_gram79_run0Rows.map Grid.ofRows
private theorem box17503_9_gram79_run0_eq : (box17503_9_gram77_right.bind (run row17503Orientation.signs 8 0x512021a9927672a1a25151a8512050a8)) = box17503_9_gram79_run0 := by decide +kernel

private theorem box17503_9_gram79_run : box17503_9_gram77_right.bind (run row17503Orientation.signs 8 0x512021a9927672a1a25151a8512050a8) = box17503_9_gram79_run0 :=
  box17503_9_gram79_run0_eq

def box17503_9_gram79 : Tree 11 := .close 8 0x512021a9927672a1a25151a8512050a8
private theorem box17503_9_gram79_checked : box17503_9_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram77_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram79_run (by decide +kernel)

def box17503_9_gram77 : Tree 11 := .split 11 0x72a121a09084a041403190a14381a984918497a184a1 8 10 (-160793880264100) box17503_9_gram78 box17503_9_gram79
private theorem box17503_9_gram77_checked : box17503_9_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram76_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram77_run box17503_9_gram77_left_eq box17503_9_gram77_right_eq box17503_9_gram78_checked box17503_9_gram79_checked

private def box17503_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram76_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a25182315120321021a97296927697a192a172a121a0a98051a850a89184908484a190a140a1a081))).map Grid.toRows)
private def box17503_9_gram80_run0 : Option (Grid 11) := box17503_9_gram80_run0Rows.map Grid.ofRows
private theorem box17503_9_gram80_run0_eq : (box17503_9_gram76_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a25182315120321021a97296927697a192a172a121a0a98051a850a89184908484a190a140a1a081)) = box17503_9_gram80_run0 := by decide +kernel

private def box17503_9_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram80_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a25182315120321021a97296927697a192a172a121a0a980))).map Grid.toRows)
private def box17503_9_gram80_run8 : Option (Grid 11) := box17503_9_gram80_run8Rows.map Grid.ofRows
private theorem box17503_9_gram80_run8_eq : (box17503_9_gram80_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a25182315120321021a97296927697a192a172a121a0a980)) = box17503_9_gram80_run8 := by decide +kernel

private def box17503_9_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram80_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823151203210))).map Grid.toRows)
private def box17503_9_gram80_run16 : Option (Grid 11) := box17503_9_gram80_run16Rows.map Grid.ofRows
private theorem box17503_9_gram80_run16_eq : (box17503_9_gram80_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271a251823151203210)) = box17503_9_gram80_run16 := by decide +kernel

private def box17503_9_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram80_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_9_gram80_run24 : Option (Grid 11) := box17503_9_gram80_run24Rows.map Grid.ofRows
private theorem box17503_9_gram80_run24_eq : (box17503_9_gram80_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_9_gram80_run24 := by decide +kernel

private theorem box17503_9_gram80_run : box17503_9_gram76_right.bind (run row17503Orientation.signs 25 0x21a77296a28592a1a271a25182315120321021a97296927697a192a172a121a0a98051a850a89184908484a190a140a1a081) = box17503_9_gram80_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a77296a28592a1a271a25182315120321021a97296927697a192a172a121a0a98051a850a89184908484a190a140a1a081 box17503_9_gram80_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592a1a271a25182315120321021a97296927697a192a172a121a0a980 box17503_9_gram80_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a1a271a251823151203210 box17503_9_gram80_run16_eq (box17503_9_gram80_run24_eq)))

def box17503_9_gram80 : Tree 11 := .close 25 0x21a77296a28592a1a271a25182315120321021a97296927697a192a172a121a0a98051a850a89184908484a190a140a1a081
private theorem box17503_9_gram80_checked : box17503_9_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram76_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram80_run (by decide +kernel)

def box17503_9_gram76 : Tree 11 := .split 11 0xa980a041403143819041918484a140a1a08184318031 1 10 (35052199176743) box17503_9_gram77 box17503_9_gram80
private theorem box17503_9_gram76_checked : box17503_9_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram68_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram76_run box17503_9_gram76_left_eq box17503_9_gram76_right_eq box17503_9_gram77_checked box17503_9_gram80_checked

def box17503_9_gram68 : Tree 11 := .split 1 0xa285 1 8 (174126806918569) box17503_9_gram69 box17503_9_gram76
private theorem box17503_9_gram68_checked : box17503_9_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram62_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram68_run box17503_9_gram68_left_eq box17503_9_gram68_right_eq box17503_9_gram69_checked box17503_9_gram76_checked

def box17503_9_gram62 : Tree 11 := .split 0 0x0 8 10 (-173368048372835) box17503_9_gram63 box17503_9_gram68
private theorem box17503_9_gram62_checked : box17503_9_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram62_run box17503_9_gram62_left_eq box17503_9_gram62_right_eq box17503_9_gram63_checked box17503_9_gram68_checked

def box17503_9_gram52 : Tree 11 := .split 1 0x8431 1 10 (22478031068008) box17503_9_gram53 box17503_9_gram62
private theorem box17503_9_gram52_checked : box17503_9_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram52_run box17503_9_gram52_left_eq box17503_9_gram52_right_eq box17503_9_gram53_checked box17503_9_gram62_checked

def box17503_9_gram36 : Tree 11 := .split 11 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5 1 8 (149737229246834) box17503_9_gram37 box17503_9_gram52
theorem box17503_9_gram36_checked : box17503_9_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram36_run box17503_9_gram36_left_eq box17503_9_gram36_right_eq box17503_9_gram37_checked box17503_9_gram52_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
