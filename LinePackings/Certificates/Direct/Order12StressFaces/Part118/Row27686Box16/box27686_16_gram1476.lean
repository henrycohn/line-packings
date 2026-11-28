module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1440_right.bind (run row27686Orientation.signs 20 0x602121303210827321303210213032102130321021303210213082a77093a2739273327187317031))).map Grid.toRows)
private def box27686_16_gram1476_run0 : Option (Grid 12) := box27686_16_gram1476_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1476_run0_eq : (box27686_16_gram1440_right.bind (run row27686Orientation.signs 20 0x602121303210827321303210213032102130321021303210213082a77093a2739273327187317031)) = box27686_16_gram1476_run0 := by decide +kernel

private theorem box27686_16_gram1476_run : box27686_16_gram1440_right.bind (run row27686Orientation.signs 20 0x602121303210827321303210213032102130321021303210213082a77093a2739273327187317031) = box27686_16_gram1476_run0 :=
  box27686_16_gram1476_run0_eq

private def box27686_16_gram1476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1476_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram1476_left : Option (Grid 12) := box27686_16_gram1476_leftRows.map Grid.ofRows
private theorem box27686_16_gram1476_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1476_run0 0 0 1 10 (91492429629098) false = box27686_16_gram1476_left := by decide +kernel

private def box27686_16_gram1476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1476_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram1476_right : Option (Grid 12) := box27686_16_gram1476_rightRows.map Grid.ofRows
private theorem box27686_16_gram1476_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1476_run0 0 0 1 10 (91492429629098) true = box27686_16_gram1476_right := by decide +kernel

private def box27686_16_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1476_left.bind (run row27686Orientation.signs 32 0x8562865285a152a18571a27182712180862086b996b882a781a721a7a187718380739672607287a175a1738170819871a2719271827176519741973187319231703186209174978371838173807387a175a182a1a271))).map Grid.toRows)
private def box27686_16_gram1477_run0 : Option (Grid 12) := box27686_16_gram1477_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1477_run0_eq : (box27686_16_gram1476_left.bind (run row27686Orientation.signs 32 0x8562865285a152a18571a27182712180862086b996b882a781a721a7a187718380739672607287a175a1738170819871a2719271827176519741973187319231703186209174978371838173807387a175a182a1a271)) = box27686_16_gram1477_run0 := by decide +kernel

private def box27686_16_gram1477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1477_run0.bind (run row27686Orientation.signs 11 0x8562865285a152a18571a27182712180862086b996b8))).map Grid.toRows)
private def box27686_16_gram1477_run32 : Option (Grid 12) := box27686_16_gram1477_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1477_run32_eq : (box27686_16_gram1477_run0.bind (run row27686Orientation.signs 11 0x8562865285a152a18571a27182712180862086b996b8)) = box27686_16_gram1477_run32 := by decide +kernel

private theorem box27686_16_gram1477_run : box27686_16_gram1476_left.bind (run row27686Orientation.signs 43 0x8562865285a152a18571a27182712180862086b996b882a781a721a7a187718380739672607287a175a1738170819871a2719271827176519741973187319231703186209174978371838173807387a175a182a1a271) = box27686_16_gram1477_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x8562865285a152a18571a27182712180862086b996b882a781a721a7a187718380739672607287a175a1738170819871a2719271827176519741973187319231703186209174978371838173807387a175a182a1a271 box27686_16_gram1477_run0_eq (box27686_16_gram1477_run32_eq)

def box27686_16_gram1477 : Tree 12 := .close 43 0x8562865285a152a18571a27182712180862086b996b882a781a721a7a187718380739672607287a175a1738170819871a2719271827176519741973187319231703186209174978371838173807387a175a182a1a271
private theorem box27686_16_gram1477_checked : box27686_16_gram1477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1476_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1477_run (by decide +kernel)

private def box27686_16_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1476_right.bind (run row27686Orientation.signs 4 0x87a187a282a1a271))).map Grid.toRows)
private def box27686_16_gram1478_run0 : Option (Grid 12) := box27686_16_gram1478_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1478_run0_eq : (box27686_16_gram1476_right.bind (run row27686Orientation.signs 4 0x87a187a282a1a271)) = box27686_16_gram1478_run0 := by decide +kernel

private theorem box27686_16_gram1478_run : box27686_16_gram1476_right.bind (run row27686Orientation.signs 4 0x87a187a282a1a271) = box27686_16_gram1478_run0 :=
  box27686_16_gram1478_run0_eq

private def box27686_16_gram1478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1478_run0 0 0 1 7 (-37933110582234) false).map Grid.toRows)
private def box27686_16_gram1478_left : Option (Grid 12) := box27686_16_gram1478_leftRows.map Grid.ofRows
private theorem box27686_16_gram1478_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1478_run0 0 0 1 7 (-37933110582234) false = box27686_16_gram1478_left := by decide +kernel

private def box27686_16_gram1478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1478_run0 0 0 1 7 (-37933110582234) true).map Grid.toRows)
private def box27686_16_gram1478_right : Option (Grid 12) := box27686_16_gram1478_rightRows.map Grid.ofRows
private theorem box27686_16_gram1478_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1478_run0 0 0 1 7 (-37933110582234) true = box27686_16_gram1478_right := by decide +kernel

private def box27686_16_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1478_left.bind (run row27686Orientation.signs 6 0x71a881a7a17575a187317531))).map Grid.toRows)
private def box27686_16_gram1479_run0 : Option (Grid 12) := box27686_16_gram1479_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1479_run0_eq : (box27686_16_gram1478_left.bind (run row27686Orientation.signs 6 0x71a881a7a17575a187317531)) = box27686_16_gram1479_run0 := by decide +kernel

private theorem box27686_16_gram1479_run : box27686_16_gram1478_left.bind (run row27686Orientation.signs 6 0x71a881a7a17575a187317531) = box27686_16_gram1479_run0 :=
  box27686_16_gram1479_run0_eq

def box27686_16_gram1479 : Tree 12 := .close 6 0x71a881a7a17575a187317531
private theorem box27686_16_gram1479_checked : box27686_16_gram1479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1478_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1479_run (by decide +kernel)

private def box27686_16_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1478_right.bind (run row27686Orientation.signs 32 0x321021a79043604364729571a2718271974197314390423021306320321064539143904360725371705154314031602143902130632042a732a740939043504375a1a471a37163714371))).map Grid.toRows)
private def box27686_16_gram1480_run0 : Option (Grid 12) := box27686_16_gram1480_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1480_run0_eq : (box27686_16_gram1478_right.bind (run row27686Orientation.signs 32 0x321021a79043604364729571a2718271974197314390423021306320321064539143904360725371705154314031602143902130632042a732a740939043504375a1a471a37163714371)) = box27686_16_gram1480_run0 := by decide +kernel

private def box27686_16_gram1480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1480_run0.bind (run row27686Orientation.signs 5 0x321021a7904360436472))).map Grid.toRows)
private def box27686_16_gram1480_run32 : Option (Grid 12) := box27686_16_gram1480_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1480_run32_eq : (box27686_16_gram1480_run0.bind (run row27686Orientation.signs 5 0x321021a7904360436472)) = box27686_16_gram1480_run32 := by decide +kernel

private theorem box27686_16_gram1480_run : box27686_16_gram1478_right.bind (run row27686Orientation.signs 37 0x321021a79043604364729571a2718271974197314390423021306320321064539143904360725371705154314031602143902130632042a732a740939043504375a1a471a37163714371) = box27686_16_gram1480_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x321021a79043604364729571a2718271974197314390423021306320321064539143904360725371705154314031602143902130632042a732a740939043504375a1a471a37163714371 box27686_16_gram1480_run0_eq (box27686_16_gram1480_run32_eq)

private def box27686_16_gram1480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1480_run32 0 0 3 7 (147240772589208) false).map Grid.toRows)
private def box27686_16_gram1480_left : Option (Grid 12) := box27686_16_gram1480_leftRows.map Grid.ofRows
private theorem box27686_16_gram1480_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1480_run32 0 0 3 7 (147240772589208) false = box27686_16_gram1480_left := by decide +kernel

private def box27686_16_gram1480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1480_run32 0 0 3 7 (147240772589208) true).map Grid.toRows)
private def box27686_16_gram1480_right : Option (Grid 12) := box27686_16_gram1480_rightRows.map Grid.ofRows
private theorem box27686_16_gram1480_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1480_run32 0 0 3 7 (147240772589208) true = box27686_16_gram1480_right := by decide +kernel

private def box27686_16_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1480_left.bind (run row27686Orientation.signs 32 0x7621768061802130321086b996b832a721a798b69675617586738173807387a26372a27182717621a321602198302130321096b821a780737692615287a1a27152719231523198302130862032a781738073a3717031))).map Grid.toRows)
private def box27686_16_gram1481_run0 : Option (Grid 12) := box27686_16_gram1481_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1481_run0_eq : (box27686_16_gram1480_left.bind (run row27686Orientation.signs 32 0x7621768061802130321086b996b832a721a798b69675617586738173807387a26372a27182717621a321602198302130321096b821a780737692615287a1a27152719231523198302130862032a781738073a3717031)) = box27686_16_gram1481_run0 := by decide +kernel

private def box27686_16_gram1481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1481_run0.bind (run row27686Orientation.signs 11 0x7621768061802130321086b996b832a721a798b69675))).map Grid.toRows)
private def box27686_16_gram1481_run32 : Option (Grid 12) := box27686_16_gram1481_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1481_run32_eq : (box27686_16_gram1481_run0.bind (run row27686Orientation.signs 11 0x7621768061802130321086b996b832a721a798b69675)) = box27686_16_gram1481_run32 := by decide +kernel

private theorem box27686_16_gram1481_run : box27686_16_gram1480_left.bind (run row27686Orientation.signs 43 0x7621768061802130321086b996b832a721a798b69675617586738173807387a26372a27182717621a321602198302130321096b821a780737692615287a1a27152719231523198302130862032a781738073a3717031) = box27686_16_gram1481_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x7621768061802130321086b996b832a721a798b69675617586738173807387a26372a27182717621a321602198302130321096b821a780737692615287a1a27152719231523198302130862032a781738073a3717031 box27686_16_gram1481_run0_eq (box27686_16_gram1481_run32_eq)

def box27686_16_gram1481 : Tree 12 := .close 43 0x7621768061802130321086b996b832a721a798b69675617586738173807387a26372a27182717621a321602198302130321096b821a780737692615287a1a27152719231523198302130862032a781738073a3717031
private theorem box27686_16_gram1481_checked : box27686_16_gram1481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1480_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1481_run (by decide +kernel)

private def box27686_16_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1480_right.bind (run row27686Orientation.signs 8 0x9430432032a7a3874093904343718731))).map Grid.toRows)
private def box27686_16_gram1482_run0 : Option (Grid 12) := box27686_16_gram1482_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1482_run0_eq : (box27686_16_gram1480_right.bind (run row27686Orientation.signs 8 0x9430432032a7a3874093904343718731)) = box27686_16_gram1482_run0 := by decide +kernel

private theorem box27686_16_gram1482_run : box27686_16_gram1480_right.bind (run row27686Orientation.signs 8 0x9430432032a7a3874093904343718731) = box27686_16_gram1482_run0 :=
  box27686_16_gram1482_run0_eq

def box27686_16_gram1482 : Tree 12 := .close 8 0x9430432032a7a3874093904343718731
private theorem box27686_16_gram1482_checked : box27686_16_gram1482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1480_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1482_run (by decide +kernel)

def box27686_16_gram1480 : Tree 12 := .split 37 0x321021a79043604364729571a2718271974197314390423021306320321064539143904360725371705154314031602143902130632042a732a740939043504375a1a471a37163714371 3 7 (147240772589208) box27686_16_gram1481 box27686_16_gram1482
private theorem box27686_16_gram1480_checked : box27686_16_gram1480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1478_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1480_run box27686_16_gram1480_left_eq box27686_16_gram1480_right_eq box27686_16_gram1481_checked box27686_16_gram1482_checked

def box27686_16_gram1478 : Tree 12 := .split 4 0x87a187a282a1a271 1 7 (-37933110582234) box27686_16_gram1479 box27686_16_gram1480
private theorem box27686_16_gram1478_checked : box27686_16_gram1478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1476_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1478_run box27686_16_gram1478_left_eq box27686_16_gram1478_right_eq box27686_16_gram1479_checked box27686_16_gram1480_checked

def box27686_16_gram1476 : Tree 12 := .split 20 0x602121303210827321303210213032102130321021303210213082a77093a2739273327187317031 1 10 (91492429629098) box27686_16_gram1477 box27686_16_gram1478
theorem box27686_16_gram1476_checked : box27686_16_gram1476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1440_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1476_run box27686_16_gram1476_left_eq box27686_16_gram1476_right_eq box27686_16_gram1477_checked box27686_16_gram1478_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
