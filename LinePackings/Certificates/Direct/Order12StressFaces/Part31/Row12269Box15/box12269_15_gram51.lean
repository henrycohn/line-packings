module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box15.Bounds

/-! # Gram checks for row 12269 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12269_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram1_right.bind (run row12269Orientation.signs 17 0xa6717261213042103210613221303210213032102130321061302130321060322130))).map Grid.toRows)
private def box12269_15_gram51_run0 : Option (Grid 12) := box12269_15_gram51_run0Rows.map Grid.ofRows
private theorem box12269_15_gram51_run0_eq : (box12269_15_gram1_right.bind (run row12269Orientation.signs 17 0xa6717261213042103210613221303210213032102130321061302130321060322130)) = box12269_15_gram51_run0 := by decide +kernel

private theorem box12269_15_gram51_run : box12269_15_gram1_right.bind (run row12269Orientation.signs 17 0xa6717261213042103210613221303210213032102130321061302130321060322130) = box12269_15_gram51_run0 :=
  box12269_15_gram51_run0_eq

private def box12269_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram51_run0 0 0 2 8 (-86437704260538) false).map Grid.toRows)
private def box12269_15_gram51_left : Option (Grid 12) := box12269_15_gram51_leftRows.map Grid.ofRows
private theorem box12269_15_gram51_left_eq : splitChild? row12269Orientation.signs box12269_15_gram51_run0 0 0 2 8 (-86437704260538) false = box12269_15_gram51_left := by decide +kernel

private def box12269_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram51_run0 0 0 2 8 (-86437704260538) true).map Grid.toRows)
private def box12269_15_gram51_right : Option (Grid 12) := box12269_15_gram51_rightRows.map Grid.ofRows
private theorem box12269_15_gram51_right_eq : splitChild? row12269Orientation.signs box12269_15_gram51_run0 0 0 2 8 (-86437704260538) true = box12269_15_gram51_right := by decide +kernel

private def box12269_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram51_left.bind (run row12269Orientation.signs 21 0xb285b182b65292b182b5b2856582b18282b5b285813282b5b28582b5b285b183b3828632813282b5b285))).map Grid.toRows)
private def box12269_15_gram52_run0 : Option (Grid 12) := box12269_15_gram52_run0Rows.map Grid.ofRows
private theorem box12269_15_gram52_run0_eq : (box12269_15_gram51_left.bind (run row12269Orientation.signs 21 0xb285b182b65292b182b5b2856582b18282b5b285813282b5b28582b5b285b183b3828632813282b5b285)) = box12269_15_gram52_run0 := by decide +kernel

private theorem box12269_15_gram52_run : box12269_15_gram51_left.bind (run row12269Orientation.signs 21 0xb285b182b65292b182b5b2856582b18282b5b285813282b5b28582b5b285b183b3828632813282b5b285) = box12269_15_gram52_run0 :=
  box12269_15_gram52_run0_eq

private def box12269_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram52_run0 0 0 3 6 (74831993377561) false).map Grid.toRows)
private def box12269_15_gram52_left : Option (Grid 12) := box12269_15_gram52_leftRows.map Grid.ofRows
private theorem box12269_15_gram52_left_eq : splitChild? row12269Orientation.signs box12269_15_gram52_run0 0 0 3 6 (74831993377561) false = box12269_15_gram52_left := by decide +kernel

private def box12269_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram52_run0 0 0 3 6 (74831993377561) true).map Grid.toRows)
private def box12269_15_gram52_right : Option (Grid 12) := box12269_15_gram52_rightRows.map Grid.ofRows
private theorem box12269_15_gram52_right_eq : splitChild? row12269Orientation.signs box12269_15_gram52_run0 0 0 3 6 (74831993377561) true = box12269_15_gram52_right := by decide +kernel

private theorem box12269_15_gram53_run : box12269_15_gram52_left.bind (run row12269Orientation.signs 0 0x0) = box12269_15_gram52_left :=
  run_from_zero row12269Orientation.signs 0 box12269_15_gram52_left

private def box12269_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram52_left 0 0 3 6 (52354182665581) false).map Grid.toRows)
private def box12269_15_gram53_left : Option (Grid 12) := box12269_15_gram53_leftRows.map Grid.ofRows
private theorem box12269_15_gram53_left_eq : splitChild? row12269Orientation.signs box12269_15_gram52_left 0 0 3 6 (52354182665581) false = box12269_15_gram53_left := by decide +kernel

private def box12269_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram52_left 0 0 3 6 (52354182665581) true).map Grid.toRows)
private def box12269_15_gram53_right : Option (Grid 12) := box12269_15_gram53_rightRows.map Grid.ofRows
private theorem box12269_15_gram53_right_eq : splitChild? row12269Orientation.signs box12269_15_gram52_left 0 0 3 6 (52354182665581) true = box12269_15_gram53_right := by decide +kernel

private def box12269_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram53_left.bind (run row12269Orientation.signs 4 0xa19491b292767263))).map Grid.toRows)
private def box12269_15_gram54_run0 : Option (Grid 12) := box12269_15_gram54_run0Rows.map Grid.ofRows
private theorem box12269_15_gram54_run0_eq : (box12269_15_gram53_left.bind (run row12269Orientation.signs 4 0xa19491b292767263)) = box12269_15_gram54_run0 := by decide +kernel

private theorem box12269_15_gram54_run : box12269_15_gram53_left.bind (run row12269Orientation.signs 4 0xa19491b292767263) = box12269_15_gram54_run0 :=
  box12269_15_gram54_run0_eq

private def box12269_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram54_run0 0 0 3 6 (41115277309591) false).map Grid.toRows)
private def box12269_15_gram54_left : Option (Grid 12) := box12269_15_gram54_leftRows.map Grid.ofRows
private theorem box12269_15_gram54_left_eq : splitChild? row12269Orientation.signs box12269_15_gram54_run0 0 0 3 6 (41115277309591) false = box12269_15_gram54_left := by decide +kernel

private def box12269_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram54_run0 0 0 3 6 (41115277309591) true).map Grid.toRows)
private def box12269_15_gram54_right : Option (Grid 12) := box12269_15_gram54_rightRows.map Grid.ofRows
private theorem box12269_15_gram54_right_eq : splitChild? row12269Orientation.signs box12269_15_gram54_run0 0 0 3 6 (41115277309591) true = box12269_15_gram54_right := by decide +kernel

private def box12269_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram54_left.bind (run row12269Orientation.signs 22 0x61946430403143214296643042104391403191b2936243919276976391b29362927697637263936261326032))).map Grid.toRows)
private def box12269_15_gram55_run0 : Option (Grid 12) := box12269_15_gram55_run0Rows.map Grid.ofRows
private theorem box12269_15_gram55_run0_eq : (box12269_15_gram54_left.bind (run row12269Orientation.signs 22 0x61946430403143214296643042104391403191b2936243919276976391b29362927697637263936261326032)) = box12269_15_gram55_run0 := by decide +kernel

private theorem box12269_15_gram55_run : box12269_15_gram54_left.bind (run row12269Orientation.signs 22 0x61946430403143214296643042104391403191b2936243919276976391b29362927697637263936261326032) = box12269_15_gram55_run0 :=
  box12269_15_gram55_run0_eq

def box12269_15_gram55 : Tree 12 := .close 22 0x61946430403143214296643042104391403191b2936243919276976391b29362927697637263936261326032
private theorem box12269_15_gram55_checked : box12269_15_gram55.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram55_run (by decide +kernel)

private def box12269_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram54_right.bind (run row12269Orientation.signs 22 0xa27691b2b1a2936292b1a671a1b2a276b1a2a671a1b2a276a671a1b2a276a671713092767263706361326032))).map Grid.toRows)
private def box12269_15_gram56_run0 : Option (Grid 12) := box12269_15_gram56_run0Rows.map Grid.ofRows
private theorem box12269_15_gram56_run0_eq : (box12269_15_gram54_right.bind (run row12269Orientation.signs 22 0xa27691b2b1a2936292b1a671a1b2a276b1a2a671a1b2a276a671a1b2a276a671713092767263706361326032)) = box12269_15_gram56_run0 := by decide +kernel

private theorem box12269_15_gram56_run : box12269_15_gram54_right.bind (run row12269Orientation.signs 22 0xa27691b2b1a2936292b1a671a1b2a276b1a2a671a1b2a276a671a1b2a276a671713092767263706361326032) = box12269_15_gram56_run0 :=
  box12269_15_gram56_run0_eq

private def box12269_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram56_run0 0 0 2 8 (-97538667962114) false).map Grid.toRows)
private def box12269_15_gram56_left : Option (Grid 12) := box12269_15_gram56_leftRows.map Grid.ofRows
private theorem box12269_15_gram56_left_eq : splitChild? row12269Orientation.signs box12269_15_gram56_run0 0 0 2 8 (-97538667962114) false = box12269_15_gram56_left := by decide +kernel

private def box12269_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram56_run0 0 0 2 8 (-97538667962114) true).map Grid.toRows)
private def box12269_15_gram56_right : Option (Grid 12) := box12269_15_gram56_rightRows.map Grid.ofRows
private theorem box12269_15_gram56_right_eq : splitChild? row12269Orientation.signs box12269_15_gram56_run0 0 0 2 8 (-97538667962114) true = box12269_15_gram56_right := by decide +kernel

private def box12269_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram56_left.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b982a142b13292b1421092b64296a27682b5b285a285b982b13292b1a67140316430a5b8b6a7a8b2a1b2b982b382b13292b14391a6714031b721a8b582b5b285b183a5b2a1b291b2b982b382b1829362813292b1439182b5b28591b2b1828132))).map Grid.toRows)
private def box12269_15_gram57_run0 : Option (Grid 12) := box12269_15_gram57_run0Rows.map Grid.ofRows
private theorem box12269_15_gram57_run0_eq : (box12269_15_gram56_left.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b982a142b13292b1421092b64296a27682b5b285a285b982b13292b1a67140316430a5b8b6a7a8b2a1b2b982b382b13292b14391a6714031b721a8b582b5b285b183a5b2a1b291b2b982b382b1829362813292b1439182b5b28591b2b1828132)) = box12269_15_gram57_run0 := by decide +kernel

private def box12269_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram57_run0.bind (run row12269Orientation.signs 21 0x91a4a9b2a1b291b2b1a2b982a142b13292b1421092b64296a27682b5b285a285b982b13292b1a6714031))).map Grid.toRows)
private def box12269_15_gram57_run32 : Option (Grid 12) := box12269_15_gram57_run32Rows.map Grid.ofRows
private theorem box12269_15_gram57_run32_eq : (box12269_15_gram57_run0.bind (run row12269Orientation.signs 21 0x91a4a9b2a1b291b2b1a2b982a142b13292b1421092b64296a27682b5b285a285b982b13292b1a6714031)) = box12269_15_gram57_run32 := by decide +kernel

private theorem box12269_15_gram57_run : box12269_15_gram56_left.bind (run row12269Orientation.signs 53 0x91a4a9b2a1b291b2b1a2b982a142b13292b1421092b64296a27682b5b285a285b982b13292b1a67140316430a5b8b6a7a8b2a1b2b982b382b13292b14391a6714031b721a8b582b5b285b183a5b2a1b291b2b982b382b1829362813292b1439182b5b28591b2b1828132) = box12269_15_gram57_run32 :=
  run_from_eq row12269Orientation.signs 32 21 0x91a4a9b2a1b291b2b1a2b982a142b13292b1421092b64296a27682b5b285a285b982b13292b1a67140316430a5b8b6a7a8b2a1b2b982b382b13292b14391a6714031b721a8b582b5b285b183a5b2a1b291b2b982b382b1829362813292b1439182b5b28591b2b1828132 box12269_15_gram57_run0_eq (box12269_15_gram57_run32_eq)

def box12269_15_gram57 : Tree 12 := .close 53 0x91a4a9b2a1b291b2b1a2b982a142b13292b1421092b64296a27682b5b285a285b982b13292b1a67140316430a5b8b6a7a8b2a1b2b982b382b13292b14391a6714031b721a8b582b5b285b183a5b2a1b291b2b982b382b1829362813292b1439182b5b28591b2b1828132
private theorem box12269_15_gram57_checked : box12269_15_gram57.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram56_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram57_run (by decide +kernel)

private def box12269_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram56_right.bind (run row12269Orientation.signs 32 0x61946491643091b2b1a2b98240314321421092b64296a276a194b98292b14391a671a94140316430b6a7a194a1b291b2b1a292b14391a671a9414031b721b285a1b291b2b1a2b182936292b14391))).map Grid.toRows)
private def box12269_15_gram58_run0 : Option (Grid 12) := box12269_15_gram58_run0Rows.map Grid.ofRows
private theorem box12269_15_gram58_run0_eq : (box12269_15_gram56_right.bind (run row12269Orientation.signs 32 0x61946491643091b2b1a2b98240314321421092b64296a276a194b98292b14391a671a94140316430b6a7a194a1b291b2b1a292b14391a671a9414031b721b285a1b291b2b1a2b182936292b14391)) = box12269_15_gram58_run0 := by decide +kernel

private def box12269_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram58_run0.bind (run row12269Orientation.signs 7 0x61946491643091b2b1a2b9824031))).map Grid.toRows)
private def box12269_15_gram58_run32 : Option (Grid 12) := box12269_15_gram58_run32Rows.map Grid.ofRows
private theorem box12269_15_gram58_run32_eq : (box12269_15_gram58_run0.bind (run row12269Orientation.signs 7 0x61946491643091b2b1a2b9824031)) = box12269_15_gram58_run32 := by decide +kernel

private theorem box12269_15_gram58_run : box12269_15_gram56_right.bind (run row12269Orientation.signs 39 0x61946491643091b2b1a2b98240314321421092b64296a276a194b98292b14391a671a94140316430b6a7a194a1b291b2b1a292b14391a671a9414031b721b285a1b291b2b1a2b182936292b14391) = box12269_15_gram58_run32 :=
  run_from_eq row12269Orientation.signs 32 7 0x61946491643091b2b1a2b98240314321421092b64296a276a194b98292b14391a671a94140316430b6a7a194a1b291b2b1a292b14391a671a9414031b721b285a1b291b2b1a2b182936292b14391 box12269_15_gram58_run0_eq (box12269_15_gram58_run32_eq)

def box12269_15_gram58 : Tree 12 := .close 39 0x61946491643091b2b1a2b98240314321421092b64296a276a194b98292b14391a671a94140316430b6a7a194a1b291b2b1a292b14391a671a9414031b721b285a1b291b2b1a2b182936292b14391
private theorem box12269_15_gram58_checked : box12269_15_gram58.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram58_run (by decide +kernel)

def box12269_15_gram56 : Tree 12 := .split 22 0xa27691b2b1a2936292b1a671a1b2a276b1a2a671a1b2a276a671a1b2a276a671713092767263706361326032 2 8 (-97538667962114) box12269_15_gram57 box12269_15_gram58
private theorem box12269_15_gram56_checked : box12269_15_gram56.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram56_run box12269_15_gram56_left_eq box12269_15_gram56_right_eq box12269_15_gram57_checked box12269_15_gram58_checked

def box12269_15_gram54 : Tree 12 := .split 4 0xa19491b292767263 3 6 (41115277309591) box12269_15_gram55 box12269_15_gram56
private theorem box12269_15_gram54_checked : box12269_15_gram54.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram54_run box12269_15_gram54_left_eq box12269_15_gram54_right_eq box12269_15_gram55_checked box12269_15_gram56_checked

private def box12269_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram53_right.bind (run row12269Orientation.signs 32 0xb6a7b721a276b132a671a1b2b362b6a7a276a671b721a1b2b132a276b362a671a1b2b6a7a276a671a1b2b721a2767132a671512072635063b632653261326032))).map Grid.toRows)
private def box12269_15_gram59_run0 : Option (Grid 12) := box12269_15_gram59_run0Rows.map Grid.ofRows
private theorem box12269_15_gram59_run0_eq : (box12269_15_gram53_right.bind (run row12269Orientation.signs 32 0xb6a7b721a276b132a671a1b2b362b6a7a276a671b721a1b2b132a276b362a671a1b2b6a7a276a671a1b2b721a2767132a671512072635063b632653261326032)) = box12269_15_gram59_run0 := by decide +kernel

private theorem box12269_15_gram59_run : box12269_15_gram53_right.bind (run row12269Orientation.signs 32 0xb6a7b721a276b132a671a1b2b362b6a7a276a671b721a1b2b132a276b362a671a1b2b6a7a276a671a1b2b721a2767132a671512072635063b632653261326032) = box12269_15_gram59_run0 :=
  box12269_15_gram59_run0_eq

private def box12269_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram59_run0 0 0 3 6 (63593088021571) false).map Grid.toRows)
private def box12269_15_gram59_left : Option (Grid 12) := box12269_15_gram59_leftRows.map Grid.ofRows
private theorem box12269_15_gram59_left_eq : splitChild? row12269Orientation.signs box12269_15_gram59_run0 0 0 3 6 (63593088021571) false = box12269_15_gram59_left := by decide +kernel

private def box12269_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram59_run0 0 0 3 6 (63593088021571) true).map Grid.toRows)
private def box12269_15_gram59_right : Option (Grid 12) := box12269_15_gram59_rightRows.map Grid.ofRows
private theorem box12269_15_gram59_right_eq : splitChild? row12269Orientation.signs box12269_15_gram59_run0 0 0 3 6 (63593088021571) true = box12269_15_gram59_right := by decide +kernel

private def box12269_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram59_left.bind (run row12269Orientation.signs 32 0x946164306194406391b2b1a24031432164304230421092b6a194a9b2a9414031432142bab6a792b6a276a28592b14391a671b7214210a5b8b6a7a8b2a1b291b2b1a2936292b14031b72192b6a276a8b5a5b2b1a2a6714371b6a7a276a194a1b291b292b1a671b7217130a27692767263706361326032))).map Grid.toRows)
private def box12269_15_gram60_run0 : Option (Grid 12) := box12269_15_gram60_run0Rows.map Grid.ofRows
private theorem box12269_15_gram60_run0_eq : (box12269_15_gram59_left.bind (run row12269Orientation.signs 32 0x946164306194406391b2b1a24031432164304230421092b6a194a9b2a9414031432142bab6a792b6a276a28592b14391a671b7214210a5b8b6a7a8b2a1b291b2b1a2936292b14031b72192b6a276a8b5a5b2b1a2a6714371b6a7a276a194a1b291b292b1a671b7217130a27692767263706361326032)) = box12269_15_gram60_run0 := by decide +kernel

private def box12269_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram60_run0.bind (run row12269Orientation.signs 27 0x946164306194406391b2b1a24031432164304230421092b6a194a9b2a9414031432142bab6a792b6a276a28592b14391a671b7214210))).map Grid.toRows)
private def box12269_15_gram60_run32 : Option (Grid 12) := box12269_15_gram60_run32Rows.map Grid.ofRows
private theorem box12269_15_gram60_run32_eq : (box12269_15_gram60_run0.bind (run row12269Orientation.signs 27 0x946164306194406391b2b1a24031432164304230421092b6a194a9b2a9414031432142bab6a792b6a276a28592b14391a671b7214210)) = box12269_15_gram60_run32 := by decide +kernel

private theorem box12269_15_gram60_run : box12269_15_gram59_left.bind (run row12269Orientation.signs 59 0x946164306194406391b2b1a24031432164304230421092b6a194a9b2a9414031432142bab6a792b6a276a28592b14391a671b7214210a5b8b6a7a8b2a1b291b2b1a2936292b14031b72192b6a276a8b5a5b2b1a2a6714371b6a7a276a194a1b291b292b1a671b7217130a27692767263706361326032) = box12269_15_gram60_run32 :=
  run_from_eq row12269Orientation.signs 32 27 0x946164306194406391b2b1a24031432164304230421092b6a194a9b2a9414031432142bab6a792b6a276a28592b14391a671b7214210a5b8b6a7a8b2a1b291b2b1a2936292b14031b72192b6a276a8b5a5b2b1a2a6714371b6a7a276a194a1b291b292b1a671b7217130a27692767263706361326032 box12269_15_gram60_run0_eq (box12269_15_gram60_run32_eq)

def box12269_15_gram60 : Tree 12 := .close 59 0x946164306194406391b2b1a24031432164304230421092b6a194a9b2a9414031432142bab6a792b6a276a28592b14391a671b7214210a5b8b6a7a8b2a1b291b2b1a2936292b14031b72192b6a276a8b5a5b2b1a2a6714371b6a7a276a194a1b291b292b1a671b7217130a27692767263706361326032
private theorem box12269_15_gram60_checked : box12269_15_gram60.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram60_run (by decide +kernel)

private def box12269_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram59_right.bind (run row12269Orientation.signs 32 0x9183816381b2b1a286929362a2719261a25161b9a5b8b6a7b1a792b691a4a194b183a9b2a8b2a1b291b271b2b1a2b36292b1a671a941b721b6a792b6a276a285a1b4b183a5b2a1b291b2b362b132513292b1a671b721a5b8b6a792b6a276a2b5b1838163a8b286b2a1b2b362a671a271b721a5b8b6a7a276a194b1838163a8b286b2a1b291b2b362b16292b1a671a271b721b6a7a276a8b5a5b2a1b2b1327132a671a271b7217130a2769276a19472637063a1b291b2b362b1626132603292b1))).map Grid.toRows)
private def box12269_15_gram61_run0 : Option (Grid 12) := box12269_15_gram61_run0Rows.map Grid.ofRows
private theorem box12269_15_gram61_run0_eq : (box12269_15_gram59_right.bind (run row12269Orientation.signs 32 0x9183816381b2b1a286929362a2719261a25161b9a5b8b6a7b1a792b691a4a194b183a9b2a8b2a1b291b271b2b1a2b36292b1a671a941b721b6a792b6a276a285a1b4b183a5b2a1b291b2b362b132513292b1a671b721a5b8b6a792b6a276a2b5b1838163a8b286b2a1b2b362a671a271b721a5b8b6a7a276a194b1838163a8b286b2a1b291b2b362b16292b1a671a271b721b6a7a276a8b5a5b2a1b2b1327132a671a271b7217130a2769276a19472637063a1b291b2b362b1626132603292b1)) = box12269_15_gram61_run0 := by decide +kernel

private def box12269_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram61_run0.bind (run row12269Orientation.signs 32 0x9183816381b2b1a286929362a2719261a25161b9a5b8b6a7b1a792b691a4a194b183a9b2a8b2a1b291b271b2b1a2b36292b1a671a941b721b6a792b6a276a285a1b4b183a5b2a1b291b2b362b132513292b1a671b721a5b8b6a792b6a276a2b5b1838163a8b286b2a1b2b362a671a271b721a5b8b6a7a276a194b1838163a8b2))).map Grid.toRows)
private def box12269_15_gram61_run32 : Option (Grid 12) := box12269_15_gram61_run32Rows.map Grid.ofRows
private theorem box12269_15_gram61_run32_eq : (box12269_15_gram61_run0.bind (run row12269Orientation.signs 32 0x9183816381b2b1a286929362a2719261a25161b9a5b8b6a7b1a792b691a4a194b183a9b2a8b2a1b291b271b2b1a2b36292b1a671a941b721b6a792b6a276a285a1b4b183a5b2a1b291b2b362b132513292b1a671b721a5b8b6a792b6a276a2b5b1838163a8b286b2a1b2b362a671a271b721a5b8b6a7a276a194b1838163a8b2)) = box12269_15_gram61_run32 := by decide +kernel

private def box12269_15_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram61_run32.bind (run row12269Orientation.signs 32 0x9183816381b2b1a286929362a2719261a25161b9a5b8b6a7b1a792b691a4a194b183a9b2a8b2a1b291b271b2b1a2b36292b1a671a941b721b6a792b6a276a285))).map Grid.toRows)
private def box12269_15_gram61_run64 : Option (Grid 12) := box12269_15_gram61_run64Rows.map Grid.ofRows
private theorem box12269_15_gram61_run64_eq : (box12269_15_gram61_run32.bind (run row12269Orientation.signs 32 0x9183816381b2b1a286929362a2719261a25161b9a5b8b6a7b1a792b691a4a194b183a9b2a8b2a1b291b271b2b1a2b36292b1a671a941b721b6a792b6a276a285)) = box12269_15_gram61_run64 := by decide +kernel

private theorem box12269_15_gram61_run : box12269_15_gram59_right.bind (run row12269Orientation.signs 96 0x9183816381b2b1a286929362a2719261a25161b9a5b8b6a7b1a792b691a4a194b183a9b2a8b2a1b291b271b2b1a2b36292b1a671a941b721b6a792b6a276a285a1b4b183a5b2a1b291b2b362b132513292b1a671b721a5b8b6a792b6a276a2b5b1838163a8b286b2a1b2b362a671a271b721a5b8b6a7a276a194b1838163a8b286b2a1b291b2b362b16292b1a671a271b721b6a7a276a8b5a5b2a1b2b1327132a671a271b7217130a2769276a19472637063a1b291b2b362b1626132603292b1) = box12269_15_gram61_run64 :=
  run_from_eq row12269Orientation.signs 32 64 0x9183816381b2b1a286929362a2719261a25161b9a5b8b6a7b1a792b691a4a194b183a9b2a8b2a1b291b271b2b1a2b36292b1a671a941b721b6a792b6a276a285a1b4b183a5b2a1b291b2b362b132513292b1a671b721a5b8b6a792b6a276a2b5b1838163a8b286b2a1b2b362a671a271b721a5b8b6a7a276a194b1838163a8b286b2a1b291b2b362b16292b1a671a271b721b6a7a276a8b5a5b2a1b2b1327132a671a271b7217130a2769276a19472637063a1b291b2b362b1626132603292b1 box12269_15_gram61_run0_eq (run_from_eq row12269Orientation.signs 32 32 0x9183816381b2b1a286929362a2719261a25161b9a5b8b6a7b1a792b691a4a194b183a9b2a8b2a1b291b271b2b1a2b36292b1a671a941b721b6a792b6a276a285a1b4b183a5b2a1b291b2b362b132513292b1a671b721a5b8b6a792b6a276a2b5b1838163a8b286b2a1b2b362a671a271b721a5b8b6a7a276a194b1838163a8b2 box12269_15_gram61_run32_eq (box12269_15_gram61_run64_eq))

def box12269_15_gram61 : Tree 12 := .close 96 0x9183816381b2b1a286929362a2719261a25161b9a5b8b6a7b1a792b691a4a194b183a9b2a8b2a1b291b271b2b1a2b36292b1a671a941b721b6a792b6a276a285a1b4b183a5b2a1b291b2b362b132513292b1a671b721a5b8b6a792b6a276a2b5b1838163a8b286b2a1b2b362a671a271b721a5b8b6a7a276a194b1838163a8b286b2a1b291b2b362b16292b1a671a271b721b6a7a276a8b5a5b2a1b2b1327132a671a271b7217130a2769276a19472637063a1b291b2b362b1626132603292b1
private theorem box12269_15_gram61_checked : box12269_15_gram61.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram61_run (by decide +kernel)

def box12269_15_gram59 : Tree 12 := .split 32 0xb6a7b721a276b132a671a1b2b362b6a7a276a671b721a1b2b132a276b362a671a1b2b6a7a276a671a1b2b721a2767132a671512072635063b632653261326032 3 6 (63593088021571) box12269_15_gram60 box12269_15_gram61
private theorem box12269_15_gram59_checked : box12269_15_gram59.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram59_run box12269_15_gram59_left_eq box12269_15_gram59_right_eq box12269_15_gram60_checked box12269_15_gram61_checked

def box12269_15_gram53 : Tree 12 := .split 0 0x0 3 6 (52354182665581) box12269_15_gram54 box12269_15_gram59
private theorem box12269_15_gram53_checked : box12269_15_gram53.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram53_run box12269_15_gram53_left_eq box12269_15_gram53_right_eq box12269_15_gram54_checked box12269_15_gram59_checked

private def box12269_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram52_right.bind (run row12269Orientation.signs 9 0xb6a7b7217132b621b6857263658286326132))).map Grid.toRows)
private def box12269_15_gram62_run0 : Option (Grid 12) := box12269_15_gram62_run0Rows.map Grid.ofRows
private theorem box12269_15_gram62_run0_eq : (box12269_15_gram52_right.bind (run row12269Orientation.signs 9 0xb6a7b7217132b621b6857263658286326132)) = box12269_15_gram62_run0 := by decide +kernel

private theorem box12269_15_gram62_run : box12269_15_gram52_right.bind (run row12269Orientation.signs 9 0xb6a7b7217132b621b6857263658286326132) = box12269_15_gram62_run0 :=
  box12269_15_gram62_run0_eq

private def box12269_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram62_run0 0 0 3 6 (97309804089540) false).map Grid.toRows)
private def box12269_15_gram62_left : Option (Grid 12) := box12269_15_gram62_leftRows.map Grid.ofRows
private theorem box12269_15_gram62_left_eq : splitChild? row12269Orientation.signs box12269_15_gram62_run0 0 0 3 6 (97309804089540) false = box12269_15_gram62_left := by decide +kernel

private def box12269_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram62_run0 0 0 3 6 (97309804089540) true).map Grid.toRows)
private def box12269_15_gram62_right : Option (Grid 12) := box12269_15_gram62_rightRows.map Grid.ofRows
private theorem box12269_15_gram62_right_eq : splitChild? row12269Orientation.signs box12269_15_gram62_run0 0 0 3 6 (97309804089540) true = box12269_15_gram62_right := by decide +kernel

private def box12269_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram62_left.bind (run row12269Orientation.signs 20 0xb152b27151b881b271b2b172b1327132b372b36272b1b721b162b6a77132a671b721512072636132))).map Grid.toRows)
private def box12269_15_gram63_run0 : Option (Grid 12) := box12269_15_gram63_run0Rows.map Grid.ofRows
private theorem box12269_15_gram63_run0_eq : (box12269_15_gram62_left.bind (run row12269Orientation.signs 20 0xb152b27151b881b271b2b172b1327132b372b36272b1b721b162b6a77132a671b721512072636132)) = box12269_15_gram63_run0 := by decide +kernel

private theorem box12269_15_gram63_run : box12269_15_gram62_left.bind (run row12269Orientation.signs 20 0xb152b27151b881b271b2b172b1327132b372b36272b1b721b162b6a77132a671b721512072636132) = box12269_15_gram63_run0 :=
  box12269_15_gram63_run0_eq

def box12269_15_gram63 : Tree 12 := .close 20 0xb152b27151b881b271b2b172b1327132b372b36272b1b721b162b6a77132a671b721512072636132
private theorem box12269_15_gram63_checked : box12269_15_gram63.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram63_run (by decide +kernel)

private def box12269_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram62_right.bind (run row12269Orientation.signs 5 0x321021b77263b1626132))).map Grid.toRows)
private def box12269_15_gram64_run0 : Option (Grid 12) := box12269_15_gram64_run0Rows.map Grid.ofRows
private theorem box12269_15_gram64_run0_eq : (box12269_15_gram62_right.bind (run row12269Orientation.signs 5 0x321021b77263b1626132)) = box12269_15_gram64_run0 := by decide +kernel

private theorem box12269_15_gram64_run : box12269_15_gram62_right.bind (run row12269Orientation.signs 5 0x321021b77263b1626132) = box12269_15_gram64_run0 :=
  box12269_15_gram64_run0_eq

def box12269_15_gram64 : Tree 12 := .close 5 0x321021b77263b1626132
private theorem box12269_15_gram64_checked : box12269_15_gram64.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram64_run (by decide +kernel)

def box12269_15_gram62 : Tree 12 := .split 9 0xb6a7b7217132b621b6857263658286326132 3 6 (97309804089540) box12269_15_gram63 box12269_15_gram64
private theorem box12269_15_gram62_checked : box12269_15_gram62.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram62_run box12269_15_gram62_left_eq box12269_15_gram62_right_eq box12269_15_gram63_checked box12269_15_gram64_checked

def box12269_15_gram52 : Tree 12 := .split 21 0xb285b182b65292b182b5b2856582b18282b5b285813282b5b28582b5b285b183b3828632813282b5b285 3 6 (74831993377561) box12269_15_gram53 box12269_15_gram62
private theorem box12269_15_gram52_checked : box12269_15_gram52.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram52_run box12269_15_gram52_left_eq box12269_15_gram52_right_eq box12269_15_gram53_checked box12269_15_gram62_checked

private theorem box12269_15_gram65_run : box12269_15_gram51_right.bind (run row12269Orientation.signs 0 0x0) = box12269_15_gram51_right :=
  run_from_zero row12269Orientation.signs 0 box12269_15_gram51_right

private def box12269_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram51_right 0 0 3 6 (74831993377561) false).map Grid.toRows)
private def box12269_15_gram65_left : Option (Grid 12) := box12269_15_gram65_leftRows.map Grid.ofRows
private theorem box12269_15_gram65_left_eq : splitChild? row12269Orientation.signs box12269_15_gram51_right 0 0 3 6 (74831993377561) false = box12269_15_gram65_left := by decide +kernel

private def box12269_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram51_right 0 0 3 6 (74831993377561) true).map Grid.toRows)
private def box12269_15_gram65_right : Option (Grid 12) := box12269_15_gram65_rightRows.map Grid.ofRows
private theorem box12269_15_gram65_right_eq : splitChild? row12269Orientation.signs box12269_15_gram51_right 0 0 3 6 (74831993377561) true = box12269_15_gram65_right := by decide +kernel

private def box12269_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram65_left.bind (run row12269Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12269_15_gram66_run0 : Option (Grid 12) := box12269_15_gram66_run0Rows.map Grid.ofRows
private theorem box12269_15_gram66_run0_eq : (box12269_15_gram65_left.bind (run row12269Orientation.signs 2 0x61326032)) = box12269_15_gram66_run0 := by decide +kernel

private theorem box12269_15_gram66_run : box12269_15_gram65_left.bind (run row12269Orientation.signs 2 0x61326032) = box12269_15_gram66_run0 :=
  box12269_15_gram66_run0_eq

private def box12269_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram66_run0 0 0 2 8 (-58157038107070) false).map Grid.toRows)
private def box12269_15_gram66_left : Option (Grid 12) := box12269_15_gram66_leftRows.map Grid.ofRows
private theorem box12269_15_gram66_left_eq : splitChild? row12269Orientation.signs box12269_15_gram66_run0 0 0 2 8 (-58157038107070) false = box12269_15_gram66_left := by decide +kernel

private def box12269_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram66_run0 0 0 2 8 (-58157038107070) true).map Grid.toRows)
private def box12269_15_gram66_right : Option (Grid 12) := box12269_15_gram66_rightRows.map Grid.ofRows
private theorem box12269_15_gram66_right_eq : splitChild? row12269Orientation.signs box12269_15_gram66_run0 0 0 2 8 (-58157038107070) true = box12269_15_gram66_right := by decide +kernel

private def box12269_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram66_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_15_gram67_run0 : Option (Grid 12) := box12269_15_gram67_run0Rows.map Grid.ofRows
private theorem box12269_15_gram67_run0_eq : (box12269_15_gram66_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_15_gram67_run0 := by decide +kernel

private theorem box12269_15_gram67_run : box12269_15_gram66_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_15_gram67_run0 :=
  box12269_15_gram67_run0_eq

private def box12269_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram67_run0 0 0 3 6 (52354182665581) false).map Grid.toRows)
private def box12269_15_gram67_left : Option (Grid 12) := box12269_15_gram67_leftRows.map Grid.ofRows
private theorem box12269_15_gram67_left_eq : splitChild? row12269Orientation.signs box12269_15_gram67_run0 0 0 3 6 (52354182665581) false = box12269_15_gram67_left := by decide +kernel

private def box12269_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram67_run0 0 0 3 6 (52354182665581) true).map Grid.toRows)
private def box12269_15_gram67_right : Option (Grid 12) := box12269_15_gram67_rightRows.map Grid.ofRows
private theorem box12269_15_gram67_right_eq : splitChild? row12269Orientation.signs box12269_15_gram67_run0 0 0 3 6 (52354182665581) true = box12269_15_gram67_right := by decide +kernel

private def box12269_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram67_left.bind (run row12269Orientation.signs 12 0xa276b0525132a67151209276976372635063b65265326132))).map Grid.toRows)
private def box12269_15_gram68_run0 : Option (Grid 12) := box12269_15_gram68_run0Rows.map Grid.ofRows
private theorem box12269_15_gram68_run0_eq : (box12269_15_gram67_left.bind (run row12269Orientation.signs 12 0xa276b0525132a67151209276976372635063b65265326132)) = box12269_15_gram68_run0 := by decide +kernel

private theorem box12269_15_gram68_run : box12269_15_gram67_left.bind (run row12269Orientation.signs 12 0xa276b0525132a67151209276976372635063b65265326132) = box12269_15_gram68_run0 :=
  box12269_15_gram68_run0_eq

private def box12269_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram68_run0 0 0 2 8 (-72297371183804) false).map Grid.toRows)
private def box12269_15_gram68_left : Option (Grid 12) := box12269_15_gram68_leftRows.map Grid.ofRows
private theorem box12269_15_gram68_left_eq : splitChild? row12269Orientation.signs box12269_15_gram68_run0 0 0 2 8 (-72297371183804) false = box12269_15_gram68_left := by decide +kernel

private def box12269_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram68_run0 0 0 2 8 (-72297371183804) true).map Grid.toRows)
private def box12269_15_gram68_right : Option (Grid 12) := box12269_15_gram68_rightRows.map Grid.ofRows
private theorem box12269_15_gram68_right_eq : splitChild? row12269Orientation.signs box12269_15_gram68_run0 0 0 2 8 (-72297371183804) true = box12269_15_gram68_right := by decide +kernel

private def box12269_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram68_left.bind (run row12269Orientation.signs 32 0x21b6b1a461a4a6b3b6a3a3b2a1b2b1a2a2b1b421a3214296a276a194a6b3a1b291b2b1828132a941a32164b9b6a792b6a276a6b3a1b281b2b732b632b132a321b6a7a194a1b291b2b382b182b721b320b120b285b182b08281328032))).map Grid.toRows)
private def box12269_15_gram69_run0 : Option (Grid 12) := box12269_15_gram69_run0Rows.map Grid.ofRows
private theorem box12269_15_gram69_run0_eq : (box12269_15_gram68_left.bind (run row12269Orientation.signs 32 0x21b6b1a461a4a6b3b6a3a3b2a1b2b1a2a2b1b421a3214296a276a194a6b3a1b291b2b1828132a941a32164b9b6a792b6a276a6b3a1b281b2b732b632b132a321b6a7a194a1b291b2b382b182b721b320b120b285b182b08281328032)) = box12269_15_gram69_run0 := by decide +kernel

private def box12269_15_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram69_run0.bind (run row12269Orientation.signs 14 0x21b6b1a461a4a6b3b6a3a3b2a1b2b1a2a2b1b421a3214296a276a194))).map Grid.toRows)
private def box12269_15_gram69_run32 : Option (Grid 12) := box12269_15_gram69_run32Rows.map Grid.ofRows
private theorem box12269_15_gram69_run32_eq : (box12269_15_gram69_run0.bind (run row12269Orientation.signs 14 0x21b6b1a461a4a6b3b6a3a3b2a1b2b1a2a2b1b421a3214296a276a194)) = box12269_15_gram69_run32 := by decide +kernel

private theorem box12269_15_gram69_run : box12269_15_gram68_left.bind (run row12269Orientation.signs 46 0x21b6b1a461a4a6b3b6a3a3b2a1b2b1a2a2b1b421a3214296a276a194a6b3a1b291b2b1828132a941a32164b9b6a792b6a276a6b3a1b281b2b732b632b132a321b6a7a194a1b291b2b382b182b721b320b120b285b182b08281328032) = box12269_15_gram69_run32 :=
  run_from_eq row12269Orientation.signs 32 14 0x21b6b1a461a4a6b3b6a3a3b2a1b2b1a2a2b1b421a3214296a276a194a6b3a1b291b2b1828132a941a32164b9b6a792b6a276a6b3a1b281b2b732b632b132a321b6a7a194a1b291b2b382b182b721b320b120b285b182b08281328032 box12269_15_gram69_run0_eq (box12269_15_gram69_run32_eq)

def box12269_15_gram69 : Tree 12 := .close 46 0x21b6b1a461a4a6b3b6a3a3b2a1b2b1a2a2b1b421a3214296a276a194a6b3a1b291b2b1828132a941a32164b9b6a792b6a276a6b3a1b281b2b732b632b132a321b6a7a194a1b291b2b382b182b721b320b120b285b182b08281328032
private theorem box12269_15_gram69_checked : box12269_15_gram69.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram69_run (by decide +kernel)

private def box12269_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram68_right.bind (run row12269Orientation.signs 25 0x8492849142818461425154215496429695869286927697637263816365826382918261828632862164b9b682518286528132))).map Grid.toRows)
private def box12269_15_gram70_run0 : Option (Grid 12) := box12269_15_gram70_run0Rows.map Grid.ofRows
private theorem box12269_15_gram70_run0_eq : (box12269_15_gram68_right.bind (run row12269Orientation.signs 25 0x8492849142818461425154215496429695869286927697637263816365826382918261828632862164b9b682518286528132)) = box12269_15_gram70_run0 := by decide +kernel

private theorem box12269_15_gram70_run : box12269_15_gram68_right.bind (run row12269Orientation.signs 25 0x8492849142818461425154215496429695869286927697637263816365826382918261828632862164b9b682518286528132) = box12269_15_gram70_run0 :=
  box12269_15_gram70_run0_eq

def box12269_15_gram70 : Tree 12 := .close 25 0x8492849142818461425154215496429695869286927697637263816365826382918261828632862164b9b682518286528132
private theorem box12269_15_gram70_checked : box12269_15_gram70.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram70_run (by decide +kernel)

def box12269_15_gram68 : Tree 12 := .split 12 0xa276b0525132a67151209276976372635063b65265326132 2 8 (-72297371183804) box12269_15_gram69 box12269_15_gram70
private theorem box12269_15_gram68_checked : box12269_15_gram68.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram68_run box12269_15_gram68_left_eq box12269_15_gram68_right_eq box12269_15_gram69_checked box12269_15_gram70_checked

private def box12269_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram67_right.bind (run row12269Orientation.signs 16 0xa276a671b152b052513251205063b18265327132726381636582613260328630))).map Grid.toRows)
private def box12269_15_gram71_run0 : Option (Grid 12) := box12269_15_gram71_run0Rows.map Grid.ofRows
private theorem box12269_15_gram71_run0_eq : (box12269_15_gram67_right.bind (run row12269Orientation.signs 16 0xa276a671b152b052513251205063b18265327132726381636582613260328630)) = box12269_15_gram71_run0 := by decide +kernel

private theorem box12269_15_gram71_run : box12269_15_gram67_right.bind (run row12269Orientation.signs 16 0xa276a671b152b052513251205063b18265327132726381636582613260328630) = box12269_15_gram71_run0 :=
  box12269_15_gram71_run0_eq

private def box12269_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram71_run0 0 0 2 8 (-72297371183804) false).map Grid.toRows)
private def box12269_15_gram71_left : Option (Grid 12) := box12269_15_gram71_leftRows.map Grid.ofRows
private theorem box12269_15_gram71_left_eq : splitChild? row12269Orientation.signs box12269_15_gram71_run0 0 0 2 8 (-72297371183804) false = box12269_15_gram71_left := by decide +kernel

private def box12269_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram71_run0 0 0 2 8 (-72297371183804) true).map Grid.toRows)
private def box12269_15_gram71_right : Option (Grid 12) := box12269_15_gram71_rightRows.map Grid.ofRows
private theorem box12269_15_gram71_right_eq : splitChild? row12269Orientation.signs box12269_15_gram71_run0 0 0 2 8 (-72297371183804) true = box12269_15_gram71_right := by decide +kernel

private def box12269_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram71_left.bind (run row12269Orientation.signs 24 0xb2a3a273a2637263a3b263b2b362a3b7b6a7a276a6b3b382b362b632b721a321b320b6a7b285a1b2b182b0828032b721))).map Grid.toRows)
private def box12269_15_gram72_run0 : Option (Grid 12) := box12269_15_gram72_run0Rows.map Grid.ofRows
private theorem box12269_15_gram72_run0_eq : (box12269_15_gram71_left.bind (run row12269Orientation.signs 24 0xb2a3a273a2637263a3b263b2b362a3b7b6a7a276a6b3b382b362b632b721a321b320b6a7b285a1b2b182b0828032b721)) = box12269_15_gram72_run0 := by decide +kernel

private theorem box12269_15_gram72_run : box12269_15_gram71_left.bind (run row12269Orientation.signs 24 0xb2a3a273a2637263a3b263b2b362a3b7b6a7a276a6b3b382b362b632b721a321b320b6a7b285a1b2b182b0828032b721) = box12269_15_gram72_run0 :=
  box12269_15_gram72_run0_eq

def box12269_15_gram72 : Tree 12 := .close 24 0xb2a3a273a2637263a3b263b2b362a3b7b6a7a276a6b3b382b362b632b721a321b320b6a7b285a1b2b182b0828032b721
private theorem box12269_15_gram72_checked : box12269_15_gram72.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram72_run (by decide +kernel)

private def box12269_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram71_right.bind (run row12269Orientation.signs 4 0x8062865286328032))).map Grid.toRows)
private def box12269_15_gram73_run0 : Option (Grid 12) := box12269_15_gram73_run0Rows.map Grid.ofRows
private theorem box12269_15_gram73_run0_eq : (box12269_15_gram71_right.bind (run row12269Orientation.signs 4 0x8062865286328032)) = box12269_15_gram73_run0 := by decide +kernel

private theorem box12269_15_gram73_run : box12269_15_gram71_right.bind (run row12269Orientation.signs 4 0x8062865286328032) = box12269_15_gram73_run0 :=
  box12269_15_gram73_run0_eq

def box12269_15_gram73 : Tree 12 := .close 4 0x8062865286328032
private theorem box12269_15_gram73_checked : box12269_15_gram73.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram73_run (by decide +kernel)

def box12269_15_gram71 : Tree 12 := .split 16 0xa276a671b152b052513251205063b18265327132726381636582613260328630 2 8 (-72297371183804) box12269_15_gram72 box12269_15_gram73
private theorem box12269_15_gram71_checked : box12269_15_gram71.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram71_run box12269_15_gram71_left_eq box12269_15_gram71_right_eq box12269_15_gram72_checked box12269_15_gram73_checked

def box12269_15_gram67 : Tree 12 := .split 1 0xb285 3 6 (52354182665581) box12269_15_gram68 box12269_15_gram71
private theorem box12269_15_gram67_checked : box12269_15_gram67.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram67_run box12269_15_gram67_left_eq box12269_15_gram67_right_eq box12269_15_gram68_checked box12269_15_gram71_checked

private def box12269_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram66_right.bind (run row12269Orientation.signs 8 0x63216380861061838163863281328032))).map Grid.toRows)
private def box12269_15_gram74_run0 : Option (Grid 12) := box12269_15_gram74_run0Rows.map Grid.ofRows
private theorem box12269_15_gram74_run0_eq : (box12269_15_gram66_right.bind (run row12269Orientation.signs 8 0x63216380861061838163863281328032)) = box12269_15_gram74_run0 := by decide +kernel

private theorem box12269_15_gram74_run : box12269_15_gram66_right.bind (run row12269Orientation.signs 8 0x63216380861061838163863281328032) = box12269_15_gram74_run0 :=
  box12269_15_gram74_run0_eq

def box12269_15_gram74 : Tree 12 := .close 8 0x63216380861061838163863281328032
private theorem box12269_15_gram74_checked : box12269_15_gram74.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram74_run (by decide +kernel)

def box12269_15_gram66 : Tree 12 := .split 2 0x61326032 2 8 (-58157038107070) box12269_15_gram67 box12269_15_gram74
private theorem box12269_15_gram66_checked : box12269_15_gram66.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram66_run box12269_15_gram66_left_eq box12269_15_gram66_right_eq box12269_15_gram67_checked box12269_15_gram74_checked

private def box12269_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram65_right.bind (run row12269Orientation.signs 3 0x816361326032))).map Grid.toRows)
private def box12269_15_gram75_run0 : Option (Grid 12) := box12269_15_gram75_run0Rows.map Grid.ofRows
private theorem box12269_15_gram75_run0_eq : (box12269_15_gram65_right.bind (run row12269Orientation.signs 3 0x816361326032)) = box12269_15_gram75_run0 := by decide +kernel

private theorem box12269_15_gram75_run : box12269_15_gram65_right.bind (run row12269Orientation.signs 3 0x816361326032) = box12269_15_gram75_run0 :=
  box12269_15_gram75_run0_eq

private def box12269_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram75_run0 0 0 2 8 (-58157038107070) false).map Grid.toRows)
private def box12269_15_gram75_left : Option (Grid 12) := box12269_15_gram75_leftRows.map Grid.ofRows
private theorem box12269_15_gram75_left_eq : splitChild? row12269Orientation.signs box12269_15_gram75_run0 0 0 2 8 (-58157038107070) false = box12269_15_gram75_left := by decide +kernel

private def box12269_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram75_run0 0 0 2 8 (-58157038107070) true).map Grid.toRows)
private def box12269_15_gram75_right : Option (Grid 12) := box12269_15_gram75_rightRows.map Grid.ofRows
private theorem box12269_15_gram75_right_eq : splitChild? row12269Orientation.signs box12269_15_gram75_run0 0 0 2 8 (-58157038107070) true = box12269_15_gram75_right := by decide +kernel

private def box12269_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram75_left.bind (run row12269Orientation.signs 3 0xb183b382b285))).map Grid.toRows)
private def box12269_15_gram76_run0 : Option (Grid 12) := box12269_15_gram76_run0Rows.map Grid.ofRows
private theorem box12269_15_gram76_run0_eq : (box12269_15_gram75_left.bind (run row12269Orientation.signs 3 0xb183b382b285)) = box12269_15_gram76_run0 := by decide +kernel

private theorem box12269_15_gram76_run : box12269_15_gram75_left.bind (run row12269Orientation.signs 3 0xb183b382b285) = box12269_15_gram76_run0 :=
  box12269_15_gram76_run0_eq

private def box12269_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram76_run0 0 0 3 6 (97309804089540) false).map Grid.toRows)
private def box12269_15_gram76_left : Option (Grid 12) := box12269_15_gram76_leftRows.map Grid.ofRows
private theorem box12269_15_gram76_left_eq : splitChild? row12269Orientation.signs box12269_15_gram76_run0 0 0 3 6 (97309804089540) false = box12269_15_gram76_left := by decide +kernel

private def box12269_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram76_run0 0 0 3 6 (97309804089540) true).map Grid.toRows)
private def box12269_15_gram76_right : Option (Grid 12) := box12269_15_gram76_rightRows.map Grid.ofRows
private theorem box12269_15_gram76_right_eq : splitChild? row12269Orientation.signs box12269_15_gram76_run0 0 0 3 6 (97309804089540) true = box12269_15_gram76_right := by decide +kernel

private def box12269_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram76_left.bind (run row12269Orientation.signs 32 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b162b721b6a7a671a271a1b2b162a271b6a7a276b685a194a1b291b2653292b1a671a271b7219286a276a1b26582b18281627132a671a27186218630a2767263816361326032))).map Grid.toRows)
private def box12269_15_gram77_run0 : Option (Grid 12) := box12269_15_gram77_run0Rows.map Grid.ofRows
private theorem box12269_15_gram77_run0_eq : (box12269_15_gram76_left.bind (run row12269Orientation.signs 32 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b162b721b6a7a671a271a1b2b162a271b6a7a276b685a194a1b291b2653292b1a671a271b7219286a276a1b26582b18281627132a671a27186218630a2767263816361326032)) = box12269_15_gram77_run0 := by decide +kernel

private def box12269_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram77_run0.bind (run row12269Orientation.signs 32 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b162b721b6a7))).map Grid.toRows)
private def box12269_15_gram77_run32 : Option (Grid 12) := box12269_15_gram77_run32Rows.map Grid.ofRows
private theorem box12269_15_gram77_run32_eq : (box12269_15_gram77_run0.bind (run row12269Orientation.signs 32 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b162b721b6a7)) = box12269_15_gram77_run32 := by decide +kernel

private def box12269_15_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram77_run32.bind (run row12269Orientation.signs 8 0xb6a7b162713272b1a671b721b6a7a1b2))).map Grid.toRows)
private def box12269_15_gram77_run64 : Option (Grid 12) := box12269_15_gram77_run64Rows.map Grid.ofRows
private theorem box12269_15_gram77_run64_eq : (box12269_15_gram77_run32.bind (run row12269Orientation.signs 8 0xb6a7b162713272b1a671b721b6a7a1b2)) = box12269_15_gram77_run64 := by decide +kernel

private theorem box12269_15_gram77_run : box12269_15_gram76_left.bind (run row12269Orientation.signs 72 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b162b721b6a7a671a271a1b2b162a271b6a7a276b685a194a1b291b2653292b1a671a271b7219286a276a1b26582b18281627132a671a27186218630a2767263816361326032) = box12269_15_gram77_run64 :=
  run_from_eq row12269Orientation.signs 32 40 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b162b721b6a7a671a271a1b2b162a271b6a7a276b685a194a1b291b2653292b1a671a271b7219286a276a1b26582b18281627132a671a27186218630a2767263816361326032 box12269_15_gram77_run0_eq (run_from_eq row12269Orientation.signs 32 8 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b162b721b6a7 box12269_15_gram77_run32_eq (box12269_15_gram77_run64_eq))

private def box12269_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram77_run64 0 0 2 8 (-72297371183804) false).map Grid.toRows)
private def box12269_15_gram77_left : Option (Grid 12) := box12269_15_gram77_leftRows.map Grid.ofRows
private theorem box12269_15_gram77_left_eq : splitChild? row12269Orientation.signs box12269_15_gram77_run64 0 0 2 8 (-72297371183804) false = box12269_15_gram77_left := by decide +kernel

private def box12269_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram77_run64 0 0 2 8 (-72297371183804) true).map Grid.toRows)
private def box12269_15_gram77_right : Option (Grid 12) := box12269_15_gram77_rightRows.map Grid.ofRows
private theorem box12269_15_gram77_right_eq : splitChild? row12269Orientation.signs box12269_15_gram77_run64 0 0 2 8 (-72297371183804) true = box12269_15_gram77_right := by decide +kernel

private def box12269_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram77_left.bind (run row12269Orientation.signs 6 0x21b7b285b182b162713272b1))).map Grid.toRows)
private def box12269_15_gram78_run0 : Option (Grid 12) := box12269_15_gram78_run0Rows.map Grid.ofRows
private theorem box12269_15_gram78_run0_eq : (box12269_15_gram77_left.bind (run row12269Orientation.signs 6 0x21b7b285b182b162713272b1)) = box12269_15_gram78_run0 := by decide +kernel

private theorem box12269_15_gram78_run : box12269_15_gram77_left.bind (run row12269Orientation.signs 6 0x21b7b285b182b162713272b1) = box12269_15_gram78_run0 :=
  box12269_15_gram78_run0_eq

def box12269_15_gram78 : Tree 12 := .close 6 0x21b7b285b182b162713272b1
private theorem box12269_15_gram78_checked : box12269_15_gram78.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram78_run (by decide +kernel)

private def box12269_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram77_right.bind (run row12269Orientation.signs 3 0x806286328032))).map Grid.toRows)
private def box12269_15_gram79_run0 : Option (Grid 12) := box12269_15_gram79_run0Rows.map Grid.ofRows
private theorem box12269_15_gram79_run0_eq : (box12269_15_gram77_right.bind (run row12269Orientation.signs 3 0x806286328032)) = box12269_15_gram79_run0 := by decide +kernel

private theorem box12269_15_gram79_run : box12269_15_gram77_right.bind (run row12269Orientation.signs 3 0x806286328032) = box12269_15_gram79_run0 :=
  box12269_15_gram79_run0_eq

def box12269_15_gram79 : Tree 12 := .close 3 0x806286328032
private theorem box12269_15_gram79_checked : box12269_15_gram79.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram79_run (by decide +kernel)

def box12269_15_gram77 : Tree 12 := .split 72 0xb6a7b162713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b162b721b6a7a671a271a1b2b162a271b6a7a276b685a194a1b291b2653292b1a671a271b7219286a276a1b26582b18281627132a671a27186218630a2767263816361326032 2 8 (-72297371183804) box12269_15_gram78 box12269_15_gram79
private theorem box12269_15_gram77_checked : box12269_15_gram77.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram77_run box12269_15_gram77_left_eq box12269_15_gram77_right_eq box12269_15_gram78_checked box12269_15_gram79_checked

private def box12269_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram76_right.bind (run row12269Orientation.signs 11 0xb182b1728162713286207263b1828162613260328630))).map Grid.toRows)
private def box12269_15_gram80_run0 : Option (Grid 12) := box12269_15_gram80_run0Rows.map Grid.ofRows
private theorem box12269_15_gram80_run0_eq : (box12269_15_gram76_right.bind (run row12269Orientation.signs 11 0xb182b1728162713286207263b1828162613260328630)) = box12269_15_gram80_run0 := by decide +kernel

private theorem box12269_15_gram80_run : box12269_15_gram76_right.bind (run row12269Orientation.signs 11 0xb182b1728162713286207263b1828162613260328630) = box12269_15_gram80_run0 :=
  box12269_15_gram80_run0_eq

def box12269_15_gram80 : Tree 12 := .close 11 0xb182b1728162713286207263b1828162613260328630
private theorem box12269_15_gram80_checked : box12269_15_gram80.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram80_run (by decide +kernel)

def box12269_15_gram76 : Tree 12 := .split 3 0xb183b382b285 3 6 (97309804089540) box12269_15_gram77 box12269_15_gram80
private theorem box12269_15_gram76_checked : box12269_15_gram76.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram75_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram76_run box12269_15_gram76_left_eq box12269_15_gram76_right_eq box12269_15_gram77_checked box12269_15_gram80_checked

private def box12269_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram75_right.bind (run row12269Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12269_15_gram81_run0 : Option (Grid 12) := box12269_15_gram81_run0Rows.map Grid.ofRows
private theorem box12269_15_gram81_run0_eq : (box12269_15_gram75_right.bind (run row12269Orientation.signs 3 0x816286328132)) = box12269_15_gram81_run0 := by decide +kernel

private theorem box12269_15_gram81_run : box12269_15_gram75_right.bind (run row12269Orientation.signs 3 0x816286328132) = box12269_15_gram81_run0 :=
  box12269_15_gram81_run0_eq

def box12269_15_gram81 : Tree 12 := .close 3 0x816286328132
private theorem box12269_15_gram81_checked : box12269_15_gram81.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram75_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram81_run (by decide +kernel)

def box12269_15_gram75 : Tree 12 := .split 3 0x816361326032 2 8 (-58157038107070) box12269_15_gram76 box12269_15_gram81
private theorem box12269_15_gram75_checked : box12269_15_gram75.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram75_run box12269_15_gram75_left_eq box12269_15_gram75_right_eq box12269_15_gram76_checked box12269_15_gram81_checked

def box12269_15_gram65 : Tree 12 := .split 0 0x0 3 6 (74831993377561) box12269_15_gram66 box12269_15_gram75
private theorem box12269_15_gram65_checked : box12269_15_gram65.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram65_run box12269_15_gram65_left_eq box12269_15_gram65_right_eq box12269_15_gram66_checked box12269_15_gram75_checked

def box12269_15_gram51 : Tree 12 := .split 17 0xa6717261213042103210613221303210213032102130321061302130321060322130 2 8 (-86437704260538) box12269_15_gram52 box12269_15_gram65
theorem box12269_15_gram51_checked : box12269_15_gram51.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram51_run box12269_15_gram51_left_eq box12269_15_gram51_right_eq box12269_15_gram52_checked box12269_15_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
