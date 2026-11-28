module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram46_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_13_gram47_run0 : Option (Grid 11) := box17503_13_gram47_run0Rows.map Grid.ofRows
private theorem box17503_13_gram47_run0_eq : (box17503_13_gram46_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_13_gram47_run0 := by decide +kernel

private theorem box17503_13_gram47_run : box17503_13_gram46_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_13_gram47_run0 :=
  box17503_13_gram47_run0_eq

private def box17503_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram47_run0 0 0 1 10 (26946558760064) false).map Grid.toRows)
private def box17503_13_gram47_left : Option (Grid 11) := box17503_13_gram47_leftRows.map Grid.ofRows
private theorem box17503_13_gram47_left_eq : splitChild? row17503Orientation.signs box17503_13_gram47_run0 0 0 1 10 (26946558760064) false = box17503_13_gram47_left := by decide +kernel

private def box17503_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram47_run0 0 0 1 10 (26946558760064) true).map Grid.toRows)
private def box17503_13_gram47_right : Option (Grid 11) := box17503_13_gram47_rightRows.map Grid.ofRows
private theorem box17503_13_gram47_right_eq : splitChild? row17503Orientation.signs box17503_13_gram47_run0 0 0 1 10 (26946558760064) true = box17503_13_gram47_right := by decide +kernel

private def box17503_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram47_left.bind (run row17503Orientation.signs 4 0x97a1a98484a142a1))).map Grid.toRows)
private def box17503_13_gram48_run0 : Option (Grid 11) := box17503_13_gram48_run0Rows.map Grid.ofRows
private theorem box17503_13_gram48_run0_eq : (box17503_13_gram47_left.bind (run row17503Orientation.signs 4 0x97a1a98484a142a1)) = box17503_13_gram48_run0 := by decide +kernel

private theorem box17503_13_gram48_run : box17503_13_gram47_left.bind (run row17503Orientation.signs 4 0x97a1a98484a142a1) = box17503_13_gram48_run0 :=
  box17503_13_gram48_run0_eq

private def box17503_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram48_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram48_left : Option (Grid 11) := box17503_13_gram48_leftRows.map Grid.ofRows
private theorem box17503_13_gram48_left_eq : splitChild? row17503Orientation.signs box17503_13_gram48_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram48_left := by decide +kernel

private def box17503_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram48_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram48_right : Option (Grid 11) := box17503_13_gram48_rightRows.map Grid.ofRows
private theorem box17503_13_gram48_right_eq : splitChild? row17503Orientation.signs box17503_13_gram48_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram48_right := by decide +kernel

private def box17503_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram48_left.bind (run row17503Orientation.signs 3 0xa341438184a1))).map Grid.toRows)
private def box17503_13_gram49_run0 : Option (Grid 11) := box17503_13_gram49_run0Rows.map Grid.ofRows
private theorem box17503_13_gram49_run0_eq : (box17503_13_gram48_left.bind (run row17503Orientation.signs 3 0xa341438184a1)) = box17503_13_gram49_run0 := by decide +kernel

private theorem box17503_13_gram49_run : box17503_13_gram48_left.bind (run row17503Orientation.signs 3 0xa341438184a1) = box17503_13_gram49_run0 :=
  box17503_13_gram49_run0_eq

private def box17503_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram49_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram49_left : Option (Grid 11) := box17503_13_gram49_leftRows.map Grid.ofRows
private theorem box17503_13_gram49_left_eq : splitChild? row17503Orientation.signs box17503_13_gram49_run0 0 0 1 8 (128102879811978) false = box17503_13_gram49_left := by decide +kernel

private def box17503_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram49_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram49_right : Option (Grid 11) := box17503_13_gram49_rightRows.map Grid.ofRows
private theorem box17503_13_gram49_right_eq : splitChild? row17503Orientation.signs box17503_13_gram49_run0 0 0 1 8 (128102879811978) true = box17503_13_gram49_right := by decide +kernel

private def box17503_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram49_left.bind (run row17503Orientation.signs 8 0x62a1a281a671218061a9a69782a5a285619497a18240421064a991a4a98484a140818031))).map Grid.toRows)
private def box17503_13_gram50_run0 : Option (Grid 11) := box17503_13_gram50_run0Rows.map Grid.ofRows
private theorem box17503_13_gram50_run0_eq : (box17503_13_gram49_left.bind (run row17503Orientation.signs 8 0x62a1a281a671218061a9a69782a5a285619497a18240421064a991a4a98484a140818031)) = box17503_13_gram50_run0 := by decide +kernel

private def box17503_13_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram50_run0.bind (run row17503Orientation.signs 8 0x62a1a281a671218061a9a69782a5a285619497a1))).map Grid.toRows)
private def box17503_13_gram50_run8 : Option (Grid 11) := box17503_13_gram50_run8Rows.map Grid.ofRows
private theorem box17503_13_gram50_run8_eq : (box17503_13_gram50_run0.bind (run row17503Orientation.signs 8 0x62a1a281a671218061a9a69782a5a285619497a1)) = box17503_13_gram50_run8 := by decide +kernel

private def box17503_13_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram50_run8.bind (run row17503Orientation.signs 2 0x62a1a281))).map Grid.toRows)
private def box17503_13_gram50_run16 : Option (Grid 11) := box17503_13_gram50_run16Rows.map Grid.ofRows
private theorem box17503_13_gram50_run16_eq : (box17503_13_gram50_run8.bind (run row17503Orientation.signs 2 0x62a1a281)) = box17503_13_gram50_run16 := by decide +kernel

private theorem box17503_13_gram50_run : box17503_13_gram49_left.bind (run row17503Orientation.signs 18 0x62a1a281a671218061a9a69782a5a285619497a18240421064a991a4a98484a140818031) = box17503_13_gram50_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x62a1a281a671218061a9a69782a5a285619497a18240421064a991a4a98484a140818031 box17503_13_gram50_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x62a1a281a671218061a9a69782a5a285619497a1 box17503_13_gram50_run8_eq (box17503_13_gram50_run16_eq))

def box17503_13_gram50 : Tree 11 := .close 18 0x62a1a281a671218061a9a69782a5a285619497a18240421064a991a4a98484a140818031
private theorem box17503_13_gram50_checked : box17503_13_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram50_run (by decide +kernel)

private def box17503_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram49_right.bind (run row17503Orientation.signs 8 0x5183a041403153a8a98491844381a0818031))).map Grid.toRows)
private def box17503_13_gram51_run0 : Option (Grid 11) := box17503_13_gram51_run0Rows.map Grid.ofRows
private theorem box17503_13_gram51_run0_eq : (box17503_13_gram49_right.bind (run row17503Orientation.signs 8 0x5183a041403153a8a98491844381a0818031)) = box17503_13_gram51_run0 := by decide +kernel

private def box17503_13_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram51_run0.bind (run row17503Orientation.signs 1 0x5183))).map Grid.toRows)
private def box17503_13_gram51_run8 : Option (Grid 11) := box17503_13_gram51_run8Rows.map Grid.ofRows
private theorem box17503_13_gram51_run8_eq : (box17503_13_gram51_run0.bind (run row17503Orientation.signs 1 0x5183)) = box17503_13_gram51_run8 := by decide +kernel

private theorem box17503_13_gram51_run : box17503_13_gram49_right.bind (run row17503Orientation.signs 9 0x5183a041403153a8a98491844381a0818031) = box17503_13_gram51_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x5183a041403153a8a98491844381a0818031 box17503_13_gram51_run0_eq (box17503_13_gram51_run8_eq)

private def box17503_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram51_run8 0 0 1 10 (14568752610477) false).map Grid.toRows)
private def box17503_13_gram51_left : Option (Grid 11) := box17503_13_gram51_leftRows.map Grid.ofRows
private theorem box17503_13_gram51_left_eq : splitChild? row17503Orientation.signs box17503_13_gram51_run8 0 0 1 10 (14568752610477) false = box17503_13_gram51_left := by decide +kernel

private def box17503_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram51_run8 0 0 1 10 (14568752610477) true).map Grid.toRows)
private def box17503_13_gram51_right : Option (Grid 11) := box17503_13_gram51_rightRows.map Grid.ofRows
private theorem box17503_13_gram51_right_eq : splitChild? row17503Orientation.signs box17503_13_gram51_run8 0 0 1 10 (14568752610477) true = box17503_13_gram51_right := by decide +kernel

private def box17503_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram51_left.bind (run row17503Orientation.signs 8 0x62a1a671a25121305120321061a921a950a8a6975187927687a597a491a4a9847583a07397a187a184a174a172a170a1a381a941a041))).map Grid.toRows)
private def box17503_13_gram52_run0 : Option (Grid 11) := box17503_13_gram52_run0Rows.map Grid.ofRows
private theorem box17503_13_gram52_run0_eq : (box17503_13_gram51_left.bind (run row17503Orientation.signs 8 0x62a1a671a25121305120321061a921a950a8a6975187927687a597a491a4a9847583a07397a187a184a174a172a170a1a381a941a041)) = box17503_13_gram52_run0 := by decide +kernel

private def box17503_13_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram52_run0.bind (run row17503Orientation.signs 8 0x62a1a671a25121305120321061a921a950a8a6975187927687a597a491a4a9847583a07397a1))).map Grid.toRows)
private def box17503_13_gram52_run8 : Option (Grid 11) := box17503_13_gram52_run8Rows.map Grid.ofRows
private theorem box17503_13_gram52_run8_eq : (box17503_13_gram52_run0.bind (run row17503Orientation.signs 8 0x62a1a671a25121305120321061a921a950a8a6975187927687a597a491a4a9847583a07397a1)) = box17503_13_gram52_run8 := by decide +kernel

private def box17503_13_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram52_run8.bind (run row17503Orientation.signs 8 0x62a1a671a25121305120321061a921a950a8a6975187))).map Grid.toRows)
private def box17503_13_gram52_run16 : Option (Grid 11) := box17503_13_gram52_run16Rows.map Grid.ofRows
private theorem box17503_13_gram52_run16_eq : (box17503_13_gram52_run8.bind (run row17503Orientation.signs 8 0x62a1a671a25121305120321061a921a950a8a6975187)) = box17503_13_gram52_run16 := by decide +kernel

private def box17503_13_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram52_run16.bind (run row17503Orientation.signs 3 0x62a1a671a251))).map Grid.toRows)
private def box17503_13_gram52_run24 : Option (Grid 11) := box17503_13_gram52_run24Rows.map Grid.ofRows
private theorem box17503_13_gram52_run24_eq : (box17503_13_gram52_run16.bind (run row17503Orientation.signs 3 0x62a1a671a251)) = box17503_13_gram52_run24 := by decide +kernel

private theorem box17503_13_gram52_run : box17503_13_gram51_left.bind (run row17503Orientation.signs 27 0x62a1a671a25121305120321061a921a950a8a6975187927687a597a491a4a9847583a07397a187a184a174a172a170a1a381a941a041) = box17503_13_gram52_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x62a1a671a25121305120321061a921a950a8a6975187927687a597a491a4a9847583a07397a187a184a174a172a170a1a381a941a041 box17503_13_gram52_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x62a1a671a25121305120321061a921a950a8a6975187927687a597a491a4a9847583a07397a1 box17503_13_gram52_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x62a1a671a25121305120321061a921a950a8a6975187 box17503_13_gram52_run16_eq (box17503_13_gram52_run24_eq)))

def box17503_13_gram52 : Tree 11 := .close 27 0x62a1a671a25121305120321061a921a950a8a6975187927687a597a491a4a9847583a07397a187a184a174a172a170a1a381a941a041
private theorem box17503_13_gram52_checked : box17503_13_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram52_run (by decide +kernel)

private def box17503_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram51_right.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a9a69791a4619497a1a98064a990a1a98090a1a0414031a98090a14381903151a850a8a984918484a1a081))).map Grid.toRows)
private def box17503_13_gram53_run0 : Option (Grid 11) := box17503_13_gram53_run0Rows.map Grid.ofRows
private theorem box17503_13_gram53_run0_eq : (box17503_13_gram51_right.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a9a69791a4619497a1a98064a990a1a98090a1a0414031a98090a14381903151a850a8a984918484a1a081)) = box17503_13_gram53_run0 := by decide +kernel

private def box17503_13_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram53_run0.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a9a69791a4619497a1a98064a990a1a98090a1a0414031a98090a1))).map Grid.toRows)
private def box17503_13_gram53_run8 : Option (Grid 11) := box17503_13_gram53_run8Rows.map Grid.ofRows
private theorem box17503_13_gram53_run8_eq : (box17503_13_gram53_run0.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a9a69791a4619497a1a98064a990a1a98090a1a0414031a98090a1)) = box17503_13_gram53_run8 := by decide +kernel

private def box17503_13_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram53_run8.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a9a69791a4619497a1a980))).map Grid.toRows)
private def box17503_13_gram53_run16 : Option (Grid 11) := box17503_13_gram53_run16Rows.map Grid.ofRows
private theorem box17503_13_gram53_run16_eq : (box17503_13_gram53_run8.bind (run row17503Orientation.signs 8 0xa0855062605265a160a1a67161a9a69791a4619497a1a980)) = box17503_13_gram53_run16 := by decide +kernel

private def box17503_13_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram53_run16.bind (run row17503Orientation.signs 4 0xa0855062605265a1))).map Grid.toRows)
private def box17503_13_gram53_run24 : Option (Grid 11) := box17503_13_gram53_run24Rows.map Grid.ofRows
private theorem box17503_13_gram53_run24_eq : (box17503_13_gram53_run16.bind (run row17503Orientation.signs 4 0xa0855062605265a1)) = box17503_13_gram53_run24 := by decide +kernel

private theorem box17503_13_gram53_run : box17503_13_gram51_right.bind (run row17503Orientation.signs 28 0xa0855062605265a160a1a67161a9a69791a4619497a1a98064a990a1a98090a1a0414031a98090a14381903151a850a8a984918484a1a081) = box17503_13_gram53_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa0855062605265a160a1a67161a9a69791a4619497a1a98064a990a1a98090a1a0414031a98090a14381903151a850a8a984918484a1a081 box17503_13_gram53_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa0855062605265a160a1a67161a9a69791a4619497a1a98064a990a1a98090a1a0414031a98090a1 box17503_13_gram53_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa0855062605265a160a1a67161a9a69791a4619497a1a980 box17503_13_gram53_run16_eq (box17503_13_gram53_run24_eq)))

def box17503_13_gram53 : Tree 11 := .close 28 0xa0855062605265a160a1a67161a9a69791a4619497a1a98064a990a1a98090a1a0414031a98090a14381903151a850a8a984918484a1a081
private theorem box17503_13_gram53_checked : box17503_13_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram53_run (by decide +kernel)

def box17503_13_gram51 : Tree 11 := .split 9 0x5183a041403153a8a98491844381a0818031 1 10 (14568752610477) box17503_13_gram52 box17503_13_gram53
private theorem box17503_13_gram51_checked : box17503_13_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram51_run box17503_13_gram51_left_eq box17503_13_gram51_right_eq box17503_13_gram52_checked box17503_13_gram53_checked

def box17503_13_gram49 : Tree 11 := .split 3 0xa341438184a1 1 8 (128102879811978) box17503_13_gram50 box17503_13_gram51
private theorem box17503_13_gram49_checked : box17503_13_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram49_run box17503_13_gram49_left_eq box17503_13_gram49_right_eq box17503_13_gram50_checked box17503_13_gram51_checked

private def box17503_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram48_right.bind (run row17503Orientation.signs 8 0xa921218021308210321021a9927682a5a285976292a182a172a12130321021a99276a28582a172a1a28582a1))).map Grid.toRows)
private def box17503_13_gram54_run0 : Option (Grid 11) := box17503_13_gram54_run0Rows.map Grid.ofRows
private theorem box17503_13_gram54_run0_eq : (box17503_13_gram48_right.bind (run row17503Orientation.signs 8 0xa921218021308210321021a9927682a5a285976292a182a172a12130321021a99276a28582a172a1a28582a1)) = box17503_13_gram54_run0 := by decide +kernel

private def box17503_13_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram54_run0.bind (run row17503Orientation.signs 8 0xa921218021308210321021a9927682a5a285976292a182a172a12130))).map Grid.toRows)
private def box17503_13_gram54_run8 : Option (Grid 11) := box17503_13_gram54_run8Rows.map Grid.ofRows
private theorem box17503_13_gram54_run8_eq : (box17503_13_gram54_run0.bind (run row17503Orientation.signs 8 0xa921218021308210321021a9927682a5a285976292a182a172a12130)) = box17503_13_gram54_run8 := by decide +kernel

private def box17503_13_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram54_run8.bind (run row17503Orientation.signs 6 0xa921218021308210321021a9))).map Grid.toRows)
private def box17503_13_gram54_run16 : Option (Grid 11) := box17503_13_gram54_run16Rows.map Grid.ofRows
private theorem box17503_13_gram54_run16_eq : (box17503_13_gram54_run8.bind (run row17503Orientation.signs 6 0xa921218021308210321021a9)) = box17503_13_gram54_run16 := by decide +kernel

private theorem box17503_13_gram54_run : box17503_13_gram48_right.bind (run row17503Orientation.signs 22 0xa921218021308210321021a9927682a5a285976292a182a172a12130321021a99276a28582a172a1a28582a1) = box17503_13_gram54_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa921218021308210321021a9927682a5a285976292a182a172a12130321021a99276a28582a172a1a28582a1 box17503_13_gram54_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa921218021308210321021a9927682a5a285976292a182a172a12130 box17503_13_gram54_run8_eq (box17503_13_gram54_run16_eq))

def box17503_13_gram54 : Tree 11 := .close 22 0xa921218021308210321021a9927682a5a285976292a182a172a12130321021a99276a28582a172a1a28582a1
private theorem box17503_13_gram54_checked : box17503_13_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram54_run (by decide +kernel)

def box17503_13_gram48 : Tree 11 := .split 4 0x97a1a98484a142a1 8 10 (-175480232555113) box17503_13_gram49 box17503_13_gram54
private theorem box17503_13_gram48_checked : box17503_13_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram48_run box17503_13_gram48_left_eq box17503_13_gram48_right_eq box17503_13_gram49_checked box17503_13_gram54_checked

private def box17503_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram47_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041))).map Grid.toRows)
private def box17503_13_gram55_run0 : Option (Grid 11) := box17503_13_gram55_run0Rows.map Grid.ofRows
private theorem box17503_13_gram55_run0_eq : (box17503_13_gram47_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041)) = box17503_13_gram55_run0 := by decide +kernel

private theorem box17503_13_gram55_run : box17503_13_gram47_right.bind (run row17503Orientation.signs 4 0xa341438184a1a041) = box17503_13_gram55_run0 :=
  box17503_13_gram55_run0_eq

private def box17503_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram55_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram55_left : Option (Grid 11) := box17503_13_gram55_leftRows.map Grid.ofRows
private theorem box17503_13_gram55_left_eq : splitChild? row17503Orientation.signs box17503_13_gram55_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram55_left := by decide +kernel

private def box17503_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram55_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram55_right : Option (Grid 11) := box17503_13_gram55_rightRows.map Grid.ofRows
private theorem box17503_13_gram55_right_eq : splitChild? row17503Orientation.signs box17503_13_gram55_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram55_right := by decide +kernel

private theorem box17503_13_gram56_run : box17503_13_gram55_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram55_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram55_left

private def box17503_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram55_left 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram56_left : Option (Grid 11) := box17503_13_gram56_leftRows.map Grid.ofRows
private theorem box17503_13_gram56_left_eq : splitChild? row17503Orientation.signs box17503_13_gram55_left 0 0 1 8 (128102879811978) false = box17503_13_gram56_left := by decide +kernel

private def box17503_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram55_left 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram56_right : Option (Grid 11) := box17503_13_gram56_rightRows.map Grid.ofRows
private theorem box17503_13_gram56_right_eq : splitChild? row17503Orientation.signs box17503_13_gram55_left 0 0 1 8 (128102879811978) true = box17503_13_gram56_right := by decide +kernel

private def box17503_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram56_left.bind (run row17503Orientation.signs 8 0x5183908190a190314210a9849384918484a19381a081408187318031))).map Grid.toRows)
private def box17503_13_gram57_run0 : Option (Grid 11) := box17503_13_gram57_run0Rows.map Grid.ofRows
private theorem box17503_13_gram57_run0_eq : (box17503_13_gram56_left.bind (run row17503Orientation.signs 8 0x5183908190a190314210a9849384918484a19381a081408187318031)) = box17503_13_gram57_run0 := by decide +kernel

private def box17503_13_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram57_run0.bind (run row17503Orientation.signs 6 0x5183908190a190314210a984))).map Grid.toRows)
private def box17503_13_gram57_run8 : Option (Grid 11) := box17503_13_gram57_run8Rows.map Grid.ofRows
private theorem box17503_13_gram57_run8_eq : (box17503_13_gram57_run0.bind (run row17503Orientation.signs 6 0x5183908190a190314210a984)) = box17503_13_gram57_run8 := by decide +kernel

private theorem box17503_13_gram57_run : box17503_13_gram56_left.bind (run row17503Orientation.signs 14 0x5183908190a190314210a9849384918484a19381a081408187318031) = box17503_13_gram57_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x5183908190a190314210a9849384918484a19381a081408187318031 box17503_13_gram57_run0_eq (box17503_13_gram57_run8_eq)

private def box17503_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram57_run8 0 0 1 10 (39324364909651) false).map Grid.toRows)
private def box17503_13_gram57_left : Option (Grid 11) := box17503_13_gram57_leftRows.map Grid.ofRows
private theorem box17503_13_gram57_left_eq : splitChild? row17503Orientation.signs box17503_13_gram57_run8 0 0 1 10 (39324364909651) false = box17503_13_gram57_left := by decide +kernel

private def box17503_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram57_run8 0 0 1 10 (39324364909651) true).map Grid.toRows)
private def box17503_13_gram57_right : Option (Grid 11) := box17503_13_gram57_rightRows.map Grid.ofRows
private theorem box17503_13_gram57_right_eq : splitChild? row17503Orientation.signs box17503_13_gram57_run8 0 0 1 10 (39324364909651) true = box17503_13_gram57_right := by decide +kernel

private def box17503_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram57_left.bind (run row17503Orientation.signs 8 0x2180821021a9927682a5a28597a172a18240a2854081824084a142a1))).map Grid.toRows)
private def box17503_13_gram58_run0 : Option (Grid 11) := box17503_13_gram58_run0Rows.map Grid.ofRows
private theorem box17503_13_gram58_run0_eq : (box17503_13_gram57_left.bind (run row17503Orientation.signs 8 0x2180821021a9927682a5a28597a172a18240a2854081824084a142a1)) = box17503_13_gram58_run0 := by decide +kernel

private def box17503_13_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram58_run0.bind (run row17503Orientation.signs 6 0x2180821021a9927682a5a285))).map Grid.toRows)
private def box17503_13_gram58_run8 : Option (Grid 11) := box17503_13_gram58_run8Rows.map Grid.ofRows
private theorem box17503_13_gram58_run8_eq : (box17503_13_gram58_run0.bind (run row17503Orientation.signs 6 0x2180821021a9927682a5a285)) = box17503_13_gram58_run8 := by decide +kernel

private theorem box17503_13_gram58_run : box17503_13_gram57_left.bind (run row17503Orientation.signs 14 0x2180821021a9927682a5a28597a172a18240a2854081824084a142a1) = box17503_13_gram58_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x2180821021a9927682a5a28597a172a18240a2854081824084a142a1 box17503_13_gram58_run0_eq (box17503_13_gram58_run8_eq)

def box17503_13_gram58 : Tree 11 := .close 14 0x2180821021a9927682a5a28597a172a18240a2854081824084a142a1
private theorem box17503_13_gram58_checked : box17503_13_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram58_run (by decide +kernel)

private def box17503_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram57_right.bind (run row17503Orientation.signs 8 0x619464a997a1a98075a8908487a184a1a081))).map Grid.toRows)
private def box17503_13_gram59_run0 : Option (Grid 11) := box17503_13_gram59_run0Rows.map Grid.ofRows
private theorem box17503_13_gram59_run0_eq : (box17503_13_gram57_right.bind (run row17503Orientation.signs 8 0x619464a997a1a98075a8908487a184a1a081)) = box17503_13_gram59_run0 := by decide +kernel

private def box17503_13_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram59_run0.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_13_gram59_run8 : Option (Grid 11) := box17503_13_gram59_run8Rows.map Grid.ofRows
private theorem box17503_13_gram59_run8_eq : (box17503_13_gram59_run0.bind (run row17503Orientation.signs 1 0x6194)) = box17503_13_gram59_run8 := by decide +kernel

private theorem box17503_13_gram59_run : box17503_13_gram57_right.bind (run row17503Orientation.signs 9 0x619464a997a1a98075a8908487a184a1a081) = box17503_13_gram59_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x619464a997a1a98075a8908487a184a1a081 box17503_13_gram59_run0_eq (box17503_13_gram59_run8_eq)

private def box17503_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram59_run8 0 0 8 10 (-187858038704700) false).map Grid.toRows)
private def box17503_13_gram59_left : Option (Grid 11) := box17503_13_gram59_leftRows.map Grid.ofRows
private theorem box17503_13_gram59_left_eq : splitChild? row17503Orientation.signs box17503_13_gram59_run8 0 0 8 10 (-187858038704700) false = box17503_13_gram59_left := by decide +kernel

private def box17503_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram59_run8 0 0 8 10 (-187858038704700) true).map Grid.toRows)
private def box17503_13_gram59_right : Option (Grid 11) := box17503_13_gram59_rightRows.map Grid.ofRows
private theorem box17503_13_gram59_right_eq : splitChild? row17503Orientation.signs box17503_13_gram59_run8 0 0 8 10 (-187858038704700) true = box17503_13_gram59_right := by decide +kernel

private def box17503_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram59_left.bind (run row17503Orientation.signs 8 0xa096a0855062605265a160a1a67161a951a850a8a6975187a984918497a184a1a980))).map Grid.toRows)
private def box17503_13_gram60_run0 : Option (Grid 11) := box17503_13_gram60_run0Rows.map Grid.ofRows
private theorem box17503_13_gram60_run0_eq : (box17503_13_gram59_left.bind (run row17503Orientation.signs 8 0xa096a0855062605265a160a1a67161a951a850a8a6975187a984918497a184a1a980)) = box17503_13_gram60_run0 := by decide +kernel

private def box17503_13_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram60_run0.bind (run row17503Orientation.signs 8 0xa096a0855062605265a160a1a67161a951a8))).map Grid.toRows)
private def box17503_13_gram60_run8 : Option (Grid 11) := box17503_13_gram60_run8Rows.map Grid.ofRows
private theorem box17503_13_gram60_run8_eq : (box17503_13_gram60_run0.bind (run row17503Orientation.signs 8 0xa096a0855062605265a160a1a67161a951a8)) = box17503_13_gram60_run8 := by decide +kernel

private def box17503_13_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram60_run8.bind (run row17503Orientation.signs 1 0xa096))).map Grid.toRows)
private def box17503_13_gram60_run16 : Option (Grid 11) := box17503_13_gram60_run16Rows.map Grid.ofRows
private theorem box17503_13_gram60_run16_eq : (box17503_13_gram60_run8.bind (run row17503Orientation.signs 1 0xa096)) = box17503_13_gram60_run16 := by decide +kernel

private theorem box17503_13_gram60_run : box17503_13_gram59_left.bind (run row17503Orientation.signs 17 0xa096a0855062605265a160a1a67161a951a850a8a6975187a984918497a184a1a980) = box17503_13_gram60_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa096a0855062605265a160a1a67161a951a850a8a6975187a984918497a184a1a980 box17503_13_gram60_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa096a0855062605265a160a1a67161a951a8 box17503_13_gram60_run8_eq (box17503_13_gram60_run16_eq))

def box17503_13_gram60 : Tree 11 := .close 17 0xa096a0855062605265a160a1a67161a951a850a8a6975187a984918497a184a1a980
private theorem box17503_13_gram60_checked : box17503_13_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram60_run (by decide +kernel)

private def box17503_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram59_right.bind (run row17503Orientation.signs 8 0x80212180821021a9927682a5a28582a172a1a251215051a850a8518750a2a081))).map Grid.toRows)
private def box17503_13_gram61_run0 : Option (Grid 11) := box17503_13_gram61_run0Rows.map Grid.ofRows
private theorem box17503_13_gram61_run0_eq : (box17503_13_gram59_right.bind (run row17503Orientation.signs 8 0x80212180821021a9927682a5a28582a172a1a251215051a850a8518750a2a081)) = box17503_13_gram61_run0 := by decide +kernel

private def box17503_13_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram61_run0.bind (run row17503Orientation.signs 8 0x80212180821021a9927682a5a28582a1))).map Grid.toRows)
private def box17503_13_gram61_run8 : Option (Grid 11) := box17503_13_gram61_run8Rows.map Grid.ofRows
private theorem box17503_13_gram61_run8_eq : (box17503_13_gram61_run0.bind (run row17503Orientation.signs 8 0x80212180821021a9927682a5a28582a1)) = box17503_13_gram61_run8 := by decide +kernel

private theorem box17503_13_gram61_run : box17503_13_gram59_right.bind (run row17503Orientation.signs 16 0x80212180821021a9927682a5a28582a172a1a251215051a850a8518750a2a081) = box17503_13_gram61_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x80212180821021a9927682a5a28582a172a1a251215051a850a8518750a2a081 box17503_13_gram61_run0_eq (box17503_13_gram61_run8_eq)

def box17503_13_gram61 : Tree 11 := .close 16 0x80212180821021a9927682a5a28582a172a1a251215051a850a8518750a2a081
private theorem box17503_13_gram61_checked : box17503_13_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram61_run (by decide +kernel)

def box17503_13_gram59 : Tree 11 := .split 9 0x619464a997a1a98075a8908487a184a1a081 8 10 (-187858038704700) box17503_13_gram60 box17503_13_gram61
private theorem box17503_13_gram59_checked : box17503_13_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram59_run box17503_13_gram59_left_eq box17503_13_gram59_right_eq box17503_13_gram60_checked box17503_13_gram61_checked

def box17503_13_gram57 : Tree 11 := .split 14 0x5183908190a190314210a9849384918484a19381a081408187318031 1 10 (39324364909651) box17503_13_gram58 box17503_13_gram59
private theorem box17503_13_gram57_checked : box17503_13_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram57_run box17503_13_gram57_left_eq box17503_13_gram57_right_eq box17503_13_gram58_checked box17503_13_gram59_checked

private def box17503_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram56_right.bind (run row17503Orientation.signs 8 0xa98090a14031a98043819184908384a19381a0818031))).map Grid.toRows)
private def box17503_13_gram62_run0 : Option (Grid 11) := box17503_13_gram62_run0Rows.map Grid.ofRows
private theorem box17503_13_gram62_run0_eq : (box17503_13_gram56_right.bind (run row17503Orientation.signs 8 0xa98090a14031a98043819184908384a19381a0818031)) = box17503_13_gram62_run0 := by decide +kernel

private def box17503_13_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram62_run0.bind (run row17503Orientation.signs 3 0xa98090a14031))).map Grid.toRows)
private def box17503_13_gram62_run8 : Option (Grid 11) := box17503_13_gram62_run8Rows.map Grid.ofRows
private theorem box17503_13_gram62_run8_eq : (box17503_13_gram62_run0.bind (run row17503Orientation.signs 3 0xa98090a14031)) = box17503_13_gram62_run8 := by decide +kernel

private theorem box17503_13_gram62_run : box17503_13_gram56_right.bind (run row17503Orientation.signs 11 0xa98090a14031a98043819184908384a19381a0818031) = box17503_13_gram62_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa98090a14031a98043819184908384a19381a0818031 box17503_13_gram62_run0_eq (box17503_13_gram62_run8_eq)

private def box17503_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram62_run8 0 0 1 10 (39324364909651) false).map Grid.toRows)
private def box17503_13_gram62_left : Option (Grid 11) := box17503_13_gram62_leftRows.map Grid.ofRows
private theorem box17503_13_gram62_left_eq : splitChild? row17503Orientation.signs box17503_13_gram62_run8 0 0 1 10 (39324364909651) false = box17503_13_gram62_left := by decide +kernel

private def box17503_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram62_run8 0 0 1 10 (39324364909651) true).map Grid.toRows)
private def box17503_13_gram62_right : Option (Grid 11) := box17503_13_gram62_rightRows.map Grid.ofRows
private theorem box17503_13_gram62_right_eq : splitChild? row17503Orientation.signs box17503_13_gram62_run8 0 0 1 10 (39324364909651) true = box17503_13_gram62_right := by decide +kernel

private def box17503_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram62_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a9a67161a950a8a697619497a1a98064a9518390a1a98053a89184908484a190a140a1a341a041))).map Grid.toRows)
private def box17503_13_gram63_run0 : Option (Grid 11) := box17503_13_gram63_run0Rows.map Grid.ofRows
private theorem box17503_13_gram63_run0_eq : (box17503_13_gram62_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a9a67161a950a8a697619497a1a98064a9518390a1a98053a89184908484a190a140a1a341a041)) = box17503_13_gram63_run0 := by decide +kernel

private def box17503_13_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram63_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a9a67161a950a8a697619497a1a98064a9518390a1a980))).map Grid.toRows)
private def box17503_13_gram63_run8 : Option (Grid 11) := box17503_13_gram63_run8Rows.map Grid.ofRows
private theorem box17503_13_gram63_run8_eq : (box17503_13_gram63_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a9a67161a950a8a697619497a1a98064a9518390a1a980)) = box17503_13_gram63_run8 := by decide +kernel

private def box17503_13_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram63_run8.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a9a67161a950a8))).map Grid.toRows)
private def box17503_13_gram63_run16 : Option (Grid 11) := box17503_13_gram63_run16Rows.map Grid.ofRows
private theorem box17503_13_gram63_run16_eq : (box17503_13_gram63_run8.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a9a67161a950a8)) = box17503_13_gram63_run16 := by decide +kernel

private theorem box17503_13_gram63_run : box17503_13_gram62_left.bind (run row17503Orientation.signs 24 0x605265a160a1a67161a9a67161a950a8a697619497a1a98064a9518390a1a98053a89184908484a190a140a1a341a041) = box17503_13_gram63_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x605265a160a1a67161a9a67161a950a8a697619497a1a98064a9518390a1a98053a89184908484a190a140a1a341a041 box17503_13_gram63_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x605265a160a1a67161a9a67161a950a8a697619497a1a98064a9518390a1a980 box17503_13_gram63_run8_eq (box17503_13_gram63_run16_eq))

def box17503_13_gram63 : Tree 11 := .close 24 0x605265a160a1a67161a9a67161a950a8a697619497a1a98064a9518390a1a98053a89184908484a190a140a1a341a041
private theorem box17503_13_gram63_checked : box17503_13_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram63_run (by decide +kernel)

private def box17503_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram62_right.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a850a8a69791a46194a341a04164a9a98097a190a1a081))).map Grid.toRows)
private def box17503_13_gram64_run0 : Option (Grid 11) := box17503_13_gram64_run0Rows.map Grid.ofRows
private theorem box17503_13_gram64_run0_eq : (box17503_13_gram62_right.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a850a8a69791a46194a341a04164a9a98097a190a1a081)) = box17503_13_gram64_run0 := by decide +kernel

private def box17503_13_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram64_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a850a8a69791a4))).map Grid.toRows)
private def box17503_13_gram64_run8 : Option (Grid 11) := box17503_13_gram64_run8Rows.map Grid.ofRows
private theorem box17503_13_gram64_run8_eq : (box17503_13_gram64_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a850a8a69791a4)) = box17503_13_gram64_run8 := by decide +kernel

private def box17503_13_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram64_run8.bind (run row17503Orientation.signs 5 0xa085506265a160a1a671))).map Grid.toRows)
private def box17503_13_gram64_run16 : Option (Grid 11) := box17503_13_gram64_run16Rows.map Grid.ofRows
private theorem box17503_13_gram64_run16_eq : (box17503_13_gram64_run8.bind (run row17503Orientation.signs 5 0xa085506265a160a1a671)) = box17503_13_gram64_run16 := by decide +kernel

private theorem box17503_13_gram64_run : box17503_13_gram62_right.bind (run row17503Orientation.signs 21 0xa085506265a160a1a67161a95183a67161a953a850a8a69791a46194a341a04164a9a98097a190a1a081) = box17503_13_gram64_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa085506265a160a1a67161a95183a67161a953a850a8a69791a46194a341a04164a9a98097a190a1a081 box17503_13_gram64_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa085506265a160a1a67161a95183a67161a953a850a8a69791a4 box17503_13_gram64_run8_eq (box17503_13_gram64_run16_eq))

def box17503_13_gram64 : Tree 11 := .close 21 0xa085506265a160a1a67161a95183a67161a953a850a8a69791a46194a341a04164a9a98097a190a1a081
private theorem box17503_13_gram64_checked : box17503_13_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram64_run (by decide +kernel)

def box17503_13_gram62 : Tree 11 := .split 11 0xa98090a14031a98043819184908384a19381a0818031 1 10 (39324364909651) box17503_13_gram63 box17503_13_gram64
private theorem box17503_13_gram62_checked : box17503_13_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram62_run box17503_13_gram62_left_eq box17503_13_gram62_right_eq box17503_13_gram63_checked box17503_13_gram64_checked

def box17503_13_gram56 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram57 box17503_13_gram62
private theorem box17503_13_gram56_checked : box17503_13_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram56_run box17503_13_gram56_left_eq box17503_13_gram56_right_eq box17503_13_gram57_checked box17503_13_gram62_checked

private def box17503_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram55_right.bind (run row17503Orientation.signs 2 0x75a853a8))).map Grid.toRows)
private def box17503_13_gram65_run0 : Option (Grid 11) := box17503_13_gram65_run0Rows.map Grid.ofRows
private theorem box17503_13_gram65_run0_eq : (box17503_13_gram55_right.bind (run row17503Orientation.signs 2 0x75a853a8)) = box17503_13_gram65_run0 := by decide +kernel

private theorem box17503_13_gram65_run : box17503_13_gram55_right.bind (run row17503Orientation.signs 2 0x75a853a8) = box17503_13_gram65_run0 :=
  box17503_13_gram65_run0_eq

private def box17503_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram65_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram65_left : Option (Grid 11) := box17503_13_gram65_leftRows.map Grid.ofRows
private theorem box17503_13_gram65_left_eq : splitChild? row17503Orientation.signs box17503_13_gram65_run0 0 0 1 8 (128102879811978) false = box17503_13_gram65_left := by decide +kernel

private def box17503_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram65_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram65_right : Option (Grid 11) := box17503_13_gram65_rightRows.map Grid.ofRows
private theorem box17503_13_gram65_right_eq : splitChild? row17503Orientation.signs box17503_13_gram65_run0 0 0 1 8 (128102879811978) true = box17503_13_gram65_right := by decide +kernel

private def box17503_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram65_left.bind (run row17503Orientation.signs 8 0x7296728597a175a192a182a1a2818731a98021802130321051a821a85187a08782a5a28591849084758371835183708387a184a182a1a081408187318031))).map Grid.toRows)
private def box17503_13_gram66_run0 : Option (Grid 11) := box17503_13_gram66_run0Rows.map Grid.ofRows
private theorem box17503_13_gram66_run0_eq : (box17503_13_gram65_left.bind (run row17503Orientation.signs 8 0x7296728597a175a192a182a1a2818731a98021802130321051a821a85187a08782a5a28591849084758371835183708387a184a182a1a081408187318031)) = box17503_13_gram66_run0 := by decide +kernel

private def box17503_13_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram66_run0.bind (run row17503Orientation.signs 8 0x7296728597a175a192a182a1a2818731a98021802130321051a821a85187a08782a5a28591849084758371835183))).map Grid.toRows)
private def box17503_13_gram66_run8 : Option (Grid 11) := box17503_13_gram66_run8Rows.map Grid.ofRows
private theorem box17503_13_gram66_run8_eq : (box17503_13_gram66_run0.bind (run row17503Orientation.signs 8 0x7296728597a175a192a182a1a2818731a98021802130321051a821a85187a08782a5a28591849084758371835183)) = box17503_13_gram66_run8 := by decide +kernel

private def box17503_13_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram66_run8.bind (run row17503Orientation.signs 8 0x7296728597a175a192a182a1a2818731a98021802130321051a821a85187))).map Grid.toRows)
private def box17503_13_gram66_run16 : Option (Grid 11) := box17503_13_gram66_run16Rows.map Grid.ofRows
private theorem box17503_13_gram66_run16_eq : (box17503_13_gram66_run8.bind (run row17503Orientation.signs 8 0x7296728597a175a192a182a1a2818731a98021802130321051a821a85187)) = box17503_13_gram66_run16 := by decide +kernel

private def box17503_13_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram66_run16.bind (run row17503Orientation.signs 7 0x7296728597a175a192a182a1a281))).map Grid.toRows)
private def box17503_13_gram66_run24 : Option (Grid 11) := box17503_13_gram66_run24Rows.map Grid.ofRows
private theorem box17503_13_gram66_run24_eq : (box17503_13_gram66_run16.bind (run row17503Orientation.signs 7 0x7296728597a175a192a182a1a281)) = box17503_13_gram66_run24 := by decide +kernel

private theorem box17503_13_gram66_run : box17503_13_gram65_left.bind (run row17503Orientation.signs 31 0x7296728597a175a192a182a1a2818731a98021802130321051a821a85187a08782a5a28591849084758371835183708387a184a182a1a081408187318031) = box17503_13_gram66_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x7296728597a175a192a182a1a2818731a98021802130321051a821a85187a08782a5a28591849084758371835183708387a184a182a1a081408187318031 box17503_13_gram66_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x7296728597a175a192a182a1a2818731a98021802130321051a821a85187a08782a5a28591849084758371835183 box17503_13_gram66_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x7296728597a175a192a182a1a2818731a98021802130321051a821a85187 box17503_13_gram66_run16_eq (box17503_13_gram66_run24_eq)))

def box17503_13_gram66 : Tree 11 := .close 31 0x7296728597a175a192a182a1a2818731a98021802130321051a821a85187a08782a5a28591849084758371835183708387a184a182a1a081408187318031
private theorem box17503_13_gram66_checked : box17503_13_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram66_run (by decide +kernel)

private def box17503_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram65_right.bind (run row17503Orientation.signs 2 0x51838031))).map Grid.toRows)
private def box17503_13_gram67_run0 : Option (Grid 11) := box17503_13_gram67_run0Rows.map Grid.ofRows
private theorem box17503_13_gram67_run0_eq : (box17503_13_gram65_right.bind (run row17503Orientation.signs 2 0x51838031)) = box17503_13_gram67_run0 := by decide +kernel

private theorem box17503_13_gram67_run : box17503_13_gram65_right.bind (run row17503Orientation.signs 2 0x51838031) = box17503_13_gram67_run0 :=
  box17503_13_gram67_run0_eq

private def box17503_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram67_run0 0 0 1 10 (39324364909651) false).map Grid.toRows)
private def box17503_13_gram67_left : Option (Grid 11) := box17503_13_gram67_leftRows.map Grid.ofRows
private theorem box17503_13_gram67_left_eq : splitChild? row17503Orientation.signs box17503_13_gram67_run0 0 0 1 10 (39324364909651) false = box17503_13_gram67_left := by decide +kernel

private def box17503_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram67_run0 0 0 1 10 (39324364909651) true).map Grid.toRows)
private def box17503_13_gram67_right : Option (Grid 11) := box17503_13_gram67_rightRows.map Grid.ofRows
private theorem box17503_13_gram67_right_eq : splitChild? row17503Orientation.signs box17503_13_gram67_run0 0 0 1 10 (39324364909651) true = box17503_13_gram67_right := by decide +kernel

private def box17503_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram67_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28582a172a1a25121a0a98051879084a07397a175a190a1a251518790837083a07387a175a170a1938151a870a8918487a384a1a981a381a081))).map Grid.toRows)
private def box17503_13_gram68_run0 : Option (Grid 11) := box17503_13_gram68_run0Rows.map Grid.ofRows
private theorem box17503_13_gram68_run0_eq : (box17503_13_gram67_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28582a172a1a25121a0a98051879084a07397a175a190a1a251518790837083a07387a175a170a1938151a870a8918487a384a1a981a381a081)) = box17503_13_gram68_run0 := by decide +kernel

private def box17503_13_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram68_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28582a172a1a25121a0a98051879084a07397a175a190a1a251518790837083a07387a175a170a19381))).map Grid.toRows)
private def box17503_13_gram68_run8 : Option (Grid 11) := box17503_13_gram68_run8Rows.map Grid.ofRows
private theorem box17503_13_gram68_run8_eq : (box17503_13_gram68_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28582a172a1a25121a0a98051879084a07397a175a190a1a251518790837083a07387a175a170a19381)) = box17503_13_gram68_run8 := by decide +kernel

private def box17503_13_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram68_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28582a172a1a25121a0a98051879084a07397a175a190a1a251))).map Grid.toRows)
private def box17503_13_gram68_run16 : Option (Grid 11) := box17503_13_gram68_run16Rows.map Grid.ofRows
private theorem box17503_13_gram68_run16_eq : (box17503_13_gram68_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28582a172a1a25121a0a98051879084a07397a175a190a1a251)) = box17503_13_gram68_run16 := by decide +kernel

private def box17503_13_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram68_run16.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28582a172a1a25121a0))).map Grid.toRows)
private def box17503_13_gram68_run24 : Option (Grid 11) := box17503_13_gram68_run24Rows.map Grid.ofRows
private theorem box17503_13_gram68_run24_eq : (box17503_13_gram68_run16.bind (run row17503Orientation.signs 8 0x8021218021308210321021a9927682a5a28582a172a1a25121a0)) = box17503_13_gram68_run24 := by decide +kernel

private def box17503_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram68_run24.bind (run row17503Orientation.signs 5 0x80212180213082103210))).map Grid.toRows)
private def box17503_13_gram68_run32 : Option (Grid 11) := box17503_13_gram68_run32Rows.map Grid.ofRows
private theorem box17503_13_gram68_run32_eq : (box17503_13_gram68_run24.bind (run row17503Orientation.signs 5 0x80212180213082103210)) = box17503_13_gram68_run32 := by decide +kernel

private theorem box17503_13_gram68_run : box17503_13_gram67_left.bind (run row17503Orientation.signs 37 0x8021218021308210321021a9927682a5a28582a172a1a25121a0a98051879084a07397a175a190a1a251518790837083a07387a175a170a1938151a870a8918487a384a1a981a381a081) = box17503_13_gram68_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8021218021308210321021a9927682a5a28582a172a1a25121a0a98051879084a07397a175a190a1a251518790837083a07387a175a170a1938151a870a8918487a384a1a981a381a081 box17503_13_gram68_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8021218021308210321021a9927682a5a28582a172a1a25121a0a98051879084a07397a175a190a1a251518790837083a07387a175a170a19381 box17503_13_gram68_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8021218021308210321021a9927682a5a28582a172a1a25121a0a98051879084a07397a175a190a1a251 box17503_13_gram68_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8021218021308210321021a9927682a5a28582a172a1a25121a0 box17503_13_gram68_run24_eq (box17503_13_gram68_run32_eq))))

def box17503_13_gram68 : Tree 11 := .close 37 0x8021218021308210321021a9927682a5a28582a172a1a25121a0a98051879084a07397a175a190a1a251518790837083a07387a175a170a1938151a870a8918487a384a1a981a381a081
private theorem box17503_13_gram68_checked : box17503_13_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram68_run (by decide +kernel)

private def box17503_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram67_right.bind (run row17503Orientation.signs 3 0x908393819184))).map Grid.toRows)
private def box17503_13_gram69_run0 : Option (Grid 11) := box17503_13_gram69_run0Rows.map Grid.ofRows
private theorem box17503_13_gram69_run0_eq : (box17503_13_gram67_right.bind (run row17503Orientation.signs 3 0x908393819184)) = box17503_13_gram69_run0 := by decide +kernel

private theorem box17503_13_gram69_run : box17503_13_gram67_right.bind (run row17503Orientation.signs 3 0x908393819184) = box17503_13_gram69_run0 :=
  box17503_13_gram69_run0_eq

private def box17503_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram69_run0 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram69_left : Option (Grid 11) := box17503_13_gram69_leftRows.map Grid.ofRows
private theorem box17503_13_gram69_left_eq : splitChild? row17503Orientation.signs box17503_13_gram69_run0 0 0 8 10 (-163102426405526) false = box17503_13_gram69_left := by decide +kernel

private def box17503_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram69_run0 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram69_right : Option (Grid 11) := box17503_13_gram69_rightRows.map Grid.ofRows
private theorem box17503_13_gram69_right_eq : splitChild? row17503Orientation.signs box17503_13_gram69_run0 0 0 8 10 (-163102426405526) true = box17503_13_gram69_right := by decide +kernel

private def box17503_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram69_left.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a2514251a9802130321021a9927697a154a172a190a14381a251a98051a89184908484a1a081))).map Grid.toRows)
private def box17503_13_gram70_run0 : Option (Grid 11) := box17503_13_gram70_run0Rows.map Grid.ofRows
private theorem box17503_13_gram70_run0_eq : (box17503_13_gram69_left.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a2514251a9802130321021a9927697a154a172a190a14381a251a98051a89184908484a1a081)) = box17503_13_gram70_run0 := by decide +kernel

private def box17503_13_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram70_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a2514251a9802130321021a9927697a154a172a190a1))).map Grid.toRows)
private def box17503_13_gram70_run8 : Option (Grid 11) := box17503_13_gram70_run8Rows.map Grid.ofRows
private theorem box17503_13_gram70_run8_eq : (box17503_13_gram70_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a2514251a9802130321021a9927697a154a172a190a1)) = box17503_13_gram70_run8 := by decide +kernel

private def box17503_13_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram70_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a2514251a980))).map Grid.toRows)
private def box17503_13_gram70_run16 : Option (Grid 11) := box17503_13_gram70_run16Rows.map Grid.ofRows
private theorem box17503_13_gram70_run16_eq : (box17503_13_gram70_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a1a2514251a980)) = box17503_13_gram70_run16 := by decide +kernel

private def box17503_13_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram70_run16.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_13_gram70_run24 : Option (Grid 11) := box17503_13_gram70_run24Rows.map Grid.ofRows
private theorem box17503_13_gram70_run24_eq : (box17503_13_gram70_run16.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_13_gram70_run24 := by decide +kernel

private theorem box17503_13_gram70_run : box17503_13_gram69_left.bind (run row17503Orientation.signs 26 0x21a77296a285824397a192a142a1a2514251a9802130321021a9927697a154a172a190a14381a251a98051a89184908484a1a081) = box17503_13_gram70_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a77296a285824397a192a142a1a2514251a9802130321021a9927697a154a172a190a14381a251a98051a89184908484a1a081 box17503_13_gram70_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a285824397a192a142a1a2514251a9802130321021a9927697a154a172a190a1 box17503_13_gram70_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a285824397a192a142a1a2514251a980 box17503_13_gram70_run16_eq (box17503_13_gram70_run24_eq)))

def box17503_13_gram70 : Tree 11 := .close 26 0x21a77296a285824397a192a142a1a2514251a9802130321021a9927697a154a172a190a14381a251a98051a89184908484a1a081
private theorem box17503_13_gram70_checked : box17503_13_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram70_run (by decide +kernel)

private def box17503_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram69_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a175a182a0a980a25151a8a381a081))).map Grid.toRows)
private def box17503_13_gram71_run0 : Option (Grid 11) := box17503_13_gram71_run0Rows.map Grid.ofRows
private theorem box17503_13_gram71_run0_eq : (box17503_13_gram69_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a175a182a0a980a25151a8a381a081)) = box17503_13_gram71_run0 := by decide +kernel

private def box17503_13_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram71_run0.bind (run row17503Orientation.signs 7 0x312021a932a8927682a572a5a285))).map Grid.toRows)
private def box17503_13_gram71_run8 : Option (Grid 11) := box17503_13_gram71_run8Rows.map Grid.ofRows
private theorem box17503_13_gram71_run8_eq : (box17503_13_gram71_run0.bind (run row17503Orientation.signs 7 0x312021a932a8927682a572a5a285)) = box17503_13_gram71_run8 := by decide +kernel

private theorem box17503_13_gram71_run : box17503_13_gram69_right.bind (run row17503Orientation.signs 15 0x312021a932a8927682a572a5a28597a175a182a0a980a25151a8a381a081) = box17503_13_gram71_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312021a932a8927682a572a5a28597a175a182a0a980a25151a8a381a081 box17503_13_gram71_run0_eq (box17503_13_gram71_run8_eq)

def box17503_13_gram71 : Tree 11 := .close 15 0x312021a932a8927682a572a5a28597a175a182a0a980a25151a8a381a081
private theorem box17503_13_gram71_checked : box17503_13_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram71_run (by decide +kernel)

def box17503_13_gram69 : Tree 11 := .split 3 0x908393819184 8 10 (-163102426405526) box17503_13_gram70 box17503_13_gram71
private theorem box17503_13_gram69_checked : box17503_13_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram69_run box17503_13_gram69_left_eq box17503_13_gram69_right_eq box17503_13_gram70_checked box17503_13_gram71_checked

def box17503_13_gram67 : Tree 11 := .split 2 0x51838031 1 10 (39324364909651) box17503_13_gram68 box17503_13_gram69
private theorem box17503_13_gram67_checked : box17503_13_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram65_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram67_run box17503_13_gram67_left_eq box17503_13_gram67_right_eq box17503_13_gram68_checked box17503_13_gram69_checked

def box17503_13_gram65 : Tree 11 := .split 2 0x75a853a8 1 8 (128102879811978) box17503_13_gram66 box17503_13_gram67
private theorem box17503_13_gram65_checked : box17503_13_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram65_run box17503_13_gram65_left_eq box17503_13_gram65_right_eq box17503_13_gram66_checked box17503_13_gram67_checked

def box17503_13_gram55 : Tree 11 := .split 4 0xa341438184a1a041 8 10 (-175480232555113) box17503_13_gram56 box17503_13_gram65
private theorem box17503_13_gram55_checked : box17503_13_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram55_run box17503_13_gram55_left_eq box17503_13_gram55_right_eq box17503_13_gram56_checked box17503_13_gram65_checked

def box17503_13_gram47 : Tree 11 := .split 2 0x40818031 1 10 (26946558760064) box17503_13_gram48 box17503_13_gram55
theorem box17503_13_gram47_checked : box17503_13_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram47_run box17503_13_gram47_left_eq box17503_13_gram47_right_eq box17503_13_gram48_checked box17503_13_gram55_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
