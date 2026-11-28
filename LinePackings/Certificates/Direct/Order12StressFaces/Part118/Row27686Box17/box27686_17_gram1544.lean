module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1504_right.bind (run row27686Orientation.signs 16 0x827360212130321021303210213082a77093a2739273a3714371327187317031))).map Grid.toRows)
private def box27686_17_gram1544_run0 : Option (Grid 12) := box27686_17_gram1544_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1544_run0_eq : (box27686_17_gram1504_right.bind (run row27686Orientation.signs 16 0x827360212130321021303210213082a77093a2739273a3714371327187317031)) = box27686_17_gram1544_run0 := by decide +kernel

private theorem box27686_17_gram1544_run : box27686_17_gram1504_right.bind (run row27686Orientation.signs 16 0x827360212130321021303210213082a77093a2739273a3714371327187317031) = box27686_17_gram1544_run0 :=
  box27686_17_gram1544_run0_eq

private def box27686_17_gram1544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1544_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram1544_left : Option (Grid 12) := box27686_17_gram1544_leftRows.map Grid.ofRows
private theorem box27686_17_gram1544_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1544_run0 0 0 1 10 (91901038730146) false = box27686_17_gram1544_left := by decide +kernel

private def box27686_17_gram1544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1544_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram1544_right : Option (Grid 12) := box27686_17_gram1544_rightRows.map Grid.ofRows
private theorem box27686_17_gram1544_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1544_run0 0 0 1 10 (91901038730146) true = box27686_17_gram1544_right := by decide +kernel

private def box27686_17_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1544_left.bind (run row27686Orientation.signs 32 0x8562865285a152a18571a271827121308620321086b996b882a781a721a7a187718380739672607287a1a271927182717651974198319731873192319830862091749783718370838173807387a175a182a1a271))).map Grid.toRows)
private def box27686_17_gram1545_run0 : Option (Grid 12) := box27686_17_gram1545_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1545_run0_eq : (box27686_17_gram1544_left.bind (run row27686Orientation.signs 32 0x8562865285a152a18571a271827121308620321086b996b882a781a721a7a187718380739672607287a1a271927182717651974198319731873192319830862091749783718370838173807387a175a182a1a271)) = box27686_17_gram1545_run0 := by decide +kernel

private def box27686_17_gram1545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1545_run0.bind (run row27686Orientation.signs 10 0x8562865285a152a18571a2718271213086203210))).map Grid.toRows)
private def box27686_17_gram1545_run32 : Option (Grid 12) := box27686_17_gram1545_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1545_run32_eq : (box27686_17_gram1545_run0.bind (run row27686Orientation.signs 10 0x8562865285a152a18571a2718271213086203210)) = box27686_17_gram1545_run32 := by decide +kernel

private theorem box27686_17_gram1545_run : box27686_17_gram1544_left.bind (run row27686Orientation.signs 42 0x8562865285a152a18571a271827121308620321086b996b882a781a721a7a187718380739672607287a1a271927182717651974198319731873192319830862091749783718370838173807387a175a182a1a271) = box27686_17_gram1545_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x8562865285a152a18571a271827121308620321086b996b882a781a721a7a187718380739672607287a1a271927182717651974198319731873192319830862091749783718370838173807387a175a182a1a271 box27686_17_gram1545_run0_eq (box27686_17_gram1545_run32_eq)

def box27686_17_gram1545 : Tree 12 := .close 42 0x8562865285a152a18571a271827121308620321086b996b882a781a721a7a187718380739672607287a1a271927182717651974198319731873192319830862091749783718370838173807387a175a182a1a271
private theorem box27686_17_gram1545_checked : box27686_17_gram1545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1544_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1545_run (by decide +kernel)

private def box27686_17_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1544_right.bind (run row27686Orientation.signs 7 0x87a1a051504387a254a182a1a271))).map Grid.toRows)
private def box27686_17_gram1546_run0 : Option (Grid 12) := box27686_17_gram1546_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1546_run0_eq : (box27686_17_gram1544_right.bind (run row27686Orientation.signs 7 0x87a1a051504387a254a182a1a271)) = box27686_17_gram1546_run0 := by decide +kernel

private theorem box27686_17_gram1546_run : box27686_17_gram1544_right.bind (run row27686Orientation.signs 7 0x87a1a051504387a254a182a1a271) = box27686_17_gram1546_run0 :=
  box27686_17_gram1546_run0_eq

private def box27686_17_gram1546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1546_run0 0 0 1 7 (-38235555705573) false).map Grid.toRows)
private def box27686_17_gram1546_left : Option (Grid 12) := box27686_17_gram1546_leftRows.map Grid.ofRows
private theorem box27686_17_gram1546_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1546_run0 0 0 1 7 (-38235555705573) false = box27686_17_gram1546_left := by decide +kernel

private def box27686_17_gram1546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1546_run0 0 0 1 7 (-38235555705573) true).map Grid.toRows)
private def box27686_17_gram1546_right : Option (Grid 12) := box27686_17_gram1546_rightRows.map Grid.ofRows
private theorem box27686_17_gram1546_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1546_run0 0 0 1 7 (-38235555705573) true = box27686_17_gram1546_right := by decide +kernel

private def box27686_17_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1546_left.bind (run row27686Orientation.signs 6 0x81a771a5a17575a187317531))).map Grid.toRows)
private def box27686_17_gram1547_run0 : Option (Grid 12) := box27686_17_gram1547_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1547_run0_eq : (box27686_17_gram1546_left.bind (run row27686Orientation.signs 6 0x81a771a5a17575a187317531)) = box27686_17_gram1547_run0 := by decide +kernel

private theorem box27686_17_gram1547_run : box27686_17_gram1546_left.bind (run row27686Orientation.signs 6 0x81a771a5a17575a187317531) = box27686_17_gram1547_run0 :=
  box27686_17_gram1547_run0_eq

def box27686_17_gram1547 : Tree 12 := .close 6 0x81a771a5a17575a187317531
private theorem box27686_17_gram1547_checked : box27686_17_gram1547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1546_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1547_run (by decide +kernel)

private def box27686_17_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1546_right.bind (run row27686Orientation.signs 32 0x60436453904376929672647292a043904230632061203210a0737692a3729571a2718271a941974197319231403192a0439021303210a07391439043604321306320321064536472a372607253717051a94154316021439042302130632082a732a740939143904375a1a471a37163714371a27187317031))).map Grid.toRows)
private def box27686_17_gram1548_run0 : Option (Grid 12) := box27686_17_gram1548_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1548_run0_eq : (box27686_17_gram1546_right.bind (run row27686Orientation.signs 32 0x60436453904376929672647292a043904230632061203210a0737692a3729571a2718271a941974197319231403192a0439021303210a07391439043604321306320321064536472a372607253717051a94154316021439042302130632082a732a740939143904375a1a471a37163714371a27187317031)) = box27686_17_gram1548_run0 := by decide +kernel

private def box27686_17_gram1548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1548_run0.bind (run row27686Orientation.signs 28 0x60436453904376929672647292a043904230632061203210a0737692a3729571a2718271a941974197319231403192a0439021303210a073))).map Grid.toRows)
private def box27686_17_gram1548_run32 : Option (Grid 12) := box27686_17_gram1548_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1548_run32_eq : (box27686_17_gram1548_run0.bind (run row27686Orientation.signs 28 0x60436453904376929672647292a043904230632061203210a0737692a3729571a2718271a941974197319231403192a0439021303210a073)) = box27686_17_gram1548_run32 := by decide +kernel

private theorem box27686_17_gram1548_run : box27686_17_gram1546_right.bind (run row27686Orientation.signs 60 0x60436453904376929672647292a043904230632061203210a0737692a3729571a2718271a941974197319231403192a0439021303210a07391439043604321306320321064536472a372607253717051a94154316021439042302130632082a732a740939143904375a1a471a37163714371a27187317031) = box27686_17_gram1548_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x60436453904376929672647292a043904230632061203210a0737692a3729571a2718271a941974197319231403192a0439021303210a07391439043604321306320321064536472a372607253717051a94154316021439042302130632082a732a740939143904375a1a471a37163714371a27187317031 box27686_17_gram1548_run0_eq (box27686_17_gram1548_run32_eq)

private def box27686_17_gram1548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1548_run32 0 0 3 7 (147496834835201) false).map Grid.toRows)
private def box27686_17_gram1548_left : Option (Grid 12) := box27686_17_gram1548_leftRows.map Grid.ofRows
private theorem box27686_17_gram1548_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1548_run32 0 0 3 7 (147496834835201) false = box27686_17_gram1548_left := by decide +kernel

private def box27686_17_gram1548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1548_run32 0 0 3 7 (147496834835201) true).map Grid.toRows)
private def box27686_17_gram1548_right : Option (Grid 12) := box27686_17_gram1548_rightRows.map Grid.ofRows
private theorem box27686_17_gram1548_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1548_run32 0 0 3 7 (147496834835201) true = box27686_17_gram1548_right := by decide +kernel

private def box27686_17_gram1549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1548_left.bind (run row27686Orientation.signs 27 0x98b696758671762198302130321086b996b821a761758073967287a1a271762192a0a98098302130862032a78173a0738073a3717031))).map Grid.toRows)
private def box27686_17_gram1549_run0 : Option (Grid 12) := box27686_17_gram1549_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1549_run0_eq : (box27686_17_gram1548_left.bind (run row27686Orientation.signs 27 0x98b696758671762198302130321086b996b821a761758073967287a1a271762192a0a98098302130862032a78173a0738073a3717031)) = box27686_17_gram1549_run0 := by decide +kernel

private theorem box27686_17_gram1549_run : box27686_17_gram1548_left.bind (run row27686Orientation.signs 27 0x98b696758671762198302130321086b996b821a761758073967287a1a271762192a0a98098302130862032a78173a0738073a3717031) = box27686_17_gram1549_run0 :=
  box27686_17_gram1549_run0_eq

def box27686_17_gram1549 : Tree 12 := .close 27 0x98b696758671762198302130321086b996b821a761758073967287a1a271762192a0a98098302130862032a78173a0738073a3717031
private theorem box27686_17_gram1549_checked : box27686_17_gram1549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1548_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1549_run (by decide +kernel)

private def box27686_17_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1548_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_17_gram1550_run0 : Option (Grid 12) := box27686_17_gram1550_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1550_run0_eq : (box27686_17_gram1548_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_17_gram1550_run0 := by decide +kernel

private theorem box27686_17_gram1550_run : box27686_17_gram1548_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_17_gram1550_run0 :=
  box27686_17_gram1550_run0_eq

def box27686_17_gram1550 : Tree 12 := .close 1 0x7043
private theorem box27686_17_gram1550_checked : box27686_17_gram1550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1548_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1550_run (by decide +kernel)

def box27686_17_gram1548 : Tree 12 := .split 60 0x60436453904376929672647292a043904230632061203210a0737692a3729571a2718271a941974197319231403192a0439021303210a07391439043604321306320321064536472a372607253717051a94154316021439042302130632082a732a740939143904375a1a471a37163714371a27187317031 3 7 (147496834835201) box27686_17_gram1549 box27686_17_gram1550
private theorem box27686_17_gram1548_checked : box27686_17_gram1548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1546_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1548_run box27686_17_gram1548_left_eq box27686_17_gram1548_right_eq box27686_17_gram1549_checked box27686_17_gram1550_checked

def box27686_17_gram1546 : Tree 12 := .split 7 0x87a1a051504387a254a182a1a271 1 7 (-38235555705573) box27686_17_gram1547 box27686_17_gram1548
private theorem box27686_17_gram1546_checked : box27686_17_gram1546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1544_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1546_run box27686_17_gram1546_left_eq box27686_17_gram1546_right_eq box27686_17_gram1547_checked box27686_17_gram1548_checked

def box27686_17_gram1544 : Tree 12 := .split 16 0x827360212130321021303210213082a77093a2739273a3714371327187317031 1 10 (91901038730146) box27686_17_gram1545 box27686_17_gram1546
theorem box27686_17_gram1544_checked : box27686_17_gram1544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1504_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1544_run box27686_17_gram1544_left_eq box27686_17_gram1544_right_eq box27686_17_gram1545_checked box27686_17_gram1546_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
