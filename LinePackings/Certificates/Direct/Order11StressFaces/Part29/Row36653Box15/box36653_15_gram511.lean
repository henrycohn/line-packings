module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_15_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram443_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_15_gram511_run0 : Option (Grid 11) := box36653_15_gram511_run0Rows.map Grid.ofRows
private theorem box36653_15_gram511_run0_eq : (box36653_15_gram443_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_15_gram511_run0 := by decide +kernel

private theorem box36653_15_gram511_run : box36653_15_gram443_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_15_gram511_run0 :=
  box36653_15_gram511_run0_eq

private def box36653_15_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram511_run0 0 0 0 5 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram511_left : Option (Grid 11) := box36653_15_gram511_leftRows.map Grid.ofRows
private theorem box36653_15_gram511_left_eq : splitChild? row36653Orientation.signs box36653_15_gram511_run0 0 0 0 5 (176538294099918) false = box36653_15_gram511_left := by decide +kernel

private def box36653_15_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram511_run0 0 0 0 5 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram511_right : Option (Grid 11) := box36653_15_gram511_rightRows.map Grid.ofRows
private theorem box36653_15_gram511_right_eq : splitChild? row36653Orientation.signs box36653_15_gram511_run0 0 0 0 5 (176538294099918) true = box36653_15_gram511_right := by decide +kernel

private def box36653_15_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram511_left.bind (run row36653Orientation.signs 8 0x40515480405154805310425140515480318081502150))).map Grid.toRows)
private def box36653_15_gram512_run0 : Option (Grid 11) := box36653_15_gram512_run0Rows.map Grid.ofRows
private theorem box36653_15_gram512_run0_eq : (box36653_15_gram511_left.bind (run row36653Orientation.signs 8 0x40515480405154805310425140515480318081502150)) = box36653_15_gram512_run0 := by decide +kernel

private def box36653_15_gram512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram512_run0.bind (run row36653Orientation.signs 3 0x405154804051))).map Grid.toRows)
private def box36653_15_gram512_run8 : Option (Grid 11) := box36653_15_gram512_run8Rows.map Grid.ofRows
private theorem box36653_15_gram512_run8_eq : (box36653_15_gram512_run0.bind (run row36653Orientation.signs 3 0x405154804051)) = box36653_15_gram512_run8 := by decide +kernel

private theorem box36653_15_gram512_run : box36653_15_gram511_left.bind (run row36653Orientation.signs 11 0x40515480405154805310425140515480318081502150) = box36653_15_gram512_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40515480405154805310425140515480318081502150 box36653_15_gram512_run0_eq (box36653_15_gram512_run8_eq)

private def box36653_15_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram512_run8 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram512_left : Option (Grid 11) := box36653_15_gram512_leftRows.map Grid.ofRows
private theorem box36653_15_gram512_left_eq : splitChild? row36653Orientation.signs box36653_15_gram512_run8 0 0 0 8 (78309170554478) false = box36653_15_gram512_left := by decide +kernel

private def box36653_15_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram512_run8 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram512_right : Option (Grid 11) := box36653_15_gram512_rightRows.map Grid.ofRows
private theorem box36653_15_gram512_right_eq : splitChild? row36653Orientation.signs box36653_15_gram512_run8 0 0 0 8 (78309170554478) true = box36653_15_gram512_right := by decide +kernel

private def box36653_15_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram512_left.bind (run row36653Orientation.signs 8 0x50424051425054204263643254a13240428664534380a1856582425140515480538082508150))).map Grid.toRows)
private def box36653_15_gram513_run0 : Option (Grid 11) := box36653_15_gram513_run0Rows.map Grid.ofRows
private theorem box36653_15_gram513_run0_eq : (box36653_15_gram512_left.bind (run row36653Orientation.signs 8 0x50424051425054204263643254a13240428664534380a1856582425140515480538082508150)) = box36653_15_gram513_run0 := by decide +kernel

private def box36653_15_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram513_run0.bind (run row36653Orientation.signs 8 0x50424051425054204263643254a13240428664534380))).map Grid.toRows)
private def box36653_15_gram513_run8 : Option (Grid 11) := box36653_15_gram513_run8Rows.map Grid.ofRows
private theorem box36653_15_gram513_run8_eq : (box36653_15_gram513_run0.bind (run row36653Orientation.signs 8 0x50424051425054204263643254a13240428664534380)) = box36653_15_gram513_run8 := by decide +kernel

private def box36653_15_gram513_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram513_run8.bind (run row36653Orientation.signs 3 0x504240514250))).map Grid.toRows)
private def box36653_15_gram513_run16 : Option (Grid 11) := box36653_15_gram513_run16Rows.map Grid.ofRows
private theorem box36653_15_gram513_run16_eq : (box36653_15_gram513_run8.bind (run row36653Orientation.signs 3 0x504240514250)) = box36653_15_gram513_run16 := by decide +kernel

private theorem box36653_15_gram513_run : box36653_15_gram512_left.bind (run row36653Orientation.signs 19 0x50424051425054204263643254a13240428664534380a1856582425140515480538082508150) = box36653_15_gram513_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x50424051425054204263643254a13240428664534380a1856582425140515480538082508150 box36653_15_gram513_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x50424051425054204263643254a13240428664534380 box36653_15_gram513_run8_eq (box36653_15_gram513_run16_eq))

def box36653_15_gram513 : Tree 11 := .close 19 0x50424051425054204263643254a13240428664534380a1856582425140515480538082508150
private theorem box36653_15_gram513_checked : box36653_15_gram513.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram512_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram513_run (by decide +kernel)

private def box36653_15_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram512_right.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_15_gram514_run0 : Option (Grid 11) := box36653_15_gram514_run0Rows.map Grid.ofRows
private theorem box36653_15_gram514_run0_eq : (box36653_15_gram512_right.bind (run row36653Orientation.signs 1 0x4380)) = box36653_15_gram514_run0 := by decide +kernel

private theorem box36653_15_gram514_run : box36653_15_gram512_right.bind (run row36653Orientation.signs 1 0x4380) = box36653_15_gram514_run0 :=
  box36653_15_gram514_run0_eq

private def box36653_15_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram514_run0 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram514_left : Option (Grid 11) := box36653_15_gram514_leftRows.map Grid.ofRows
private theorem box36653_15_gram514_left_eq : splitChild? row36653Orientation.signs box36653_15_gram514_run0 0 0 5 8 (-29194608781758) false = box36653_15_gram514_left := by decide +kernel

private def box36653_15_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram514_run0 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram514_right : Option (Grid 11) := box36653_15_gram514_rightRows.map Grid.ofRows
private theorem box36653_15_gram514_right_eq : splitChild? row36653Orientation.signs box36653_15_gram514_run0 0 0 5 8 (-29194608781758) true = box36653_15_gram514_right := by decide +kernel

private def box36653_15_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram514_left.bind (run row36653Orientation.signs 5 0x53a8a340a052a2858250))).map Grid.toRows)
private def box36653_15_gram515_run0 : Option (Grid 11) := box36653_15_gram515_run0Rows.map Grid.ofRows
private theorem box36653_15_gram515_run0_eq : (box36653_15_gram514_left.bind (run row36653Orientation.signs 5 0x53a8a340a052a2858250)) = box36653_15_gram515_run0 := by decide +kernel

private theorem box36653_15_gram515_run : box36653_15_gram514_left.bind (run row36653Orientation.signs 5 0x53a8a340a052a2858250) = box36653_15_gram515_run0 :=
  box36653_15_gram515_run0_eq

private def box36653_15_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram515_run0 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram515_left : Option (Grid 11) := box36653_15_gram515_leftRows.map Grid.ofRows
private theorem box36653_15_gram515_left_eq : splitChild? row36653Orientation.signs box36653_15_gram515_run0 0 0 0 5 (164259653656738) false = box36653_15_gram515_left := by decide +kernel

private def box36653_15_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram515_run0 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram515_right : Option (Grid 11) := box36653_15_gram515_rightRows.map Grid.ofRows
private theorem box36653_15_gram515_right_eq : splitChild? row36653Orientation.signs box36653_15_gram515_run0 0 0 0 5 (164259653656738) true = box36653_15_gram515_right := by decide +kernel

private def box36653_15_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram515_left.bind (run row36653Orientation.signs 8 0x504254a142514051a15054204286a185a085a08364536582538082508150))).map Grid.toRows)
private def box36653_15_gram516_run0 : Option (Grid 11) := box36653_15_gram516_run0Rows.map Grid.ofRows
private theorem box36653_15_gram516_run0_eq : (box36653_15_gram515_left.bind (run row36653Orientation.signs 8 0x504254a142514051a15054204286a185a085a08364536582538082508150)) = box36653_15_gram516_run0 := by decide +kernel

private def box36653_15_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram516_run0.bind (run row36653Orientation.signs 7 0x504254a142514051a15054204286))).map Grid.toRows)
private def box36653_15_gram516_run8 : Option (Grid 11) := box36653_15_gram516_run8Rows.map Grid.ofRows
private theorem box36653_15_gram516_run8_eq : (box36653_15_gram516_run0.bind (run row36653Orientation.signs 7 0x504254a142514051a15054204286)) = box36653_15_gram516_run8 := by decide +kernel

private theorem box36653_15_gram516_run : box36653_15_gram515_left.bind (run row36653Orientation.signs 15 0x504254a142514051a15054204286a185a085a08364536582538082508150) = box36653_15_gram516_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x504254a142514051a15054204286a185a085a08364536582538082508150 box36653_15_gram516_run0_eq (box36653_15_gram516_run8_eq)

def box36653_15_gram516 : Tree 11 := .close 15 0x504254a142514051a15054204286a185a085a08364536582538082508150
private theorem box36653_15_gram516_checked : box36653_15_gram516.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram515_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram516_run (by decide +kernel)

private def box36653_15_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram515_right.bind (run row36653Orientation.signs 8 0x632132406120618460846432425140514380324054204286645365824051548053803180825081502150))).map Grid.toRows)
private def box36653_15_gram517_run0 : Option (Grid 11) := box36653_15_gram517_run0Rows.map Grid.ofRows
private theorem box36653_15_gram517_run0_eq : (box36653_15_gram515_right.bind (run row36653Orientation.signs 8 0x632132406120618460846432425140514380324054204286645365824051548053803180825081502150)) = box36653_15_gram517_run0 := by decide +kernel

private def box36653_15_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram517_run0.bind (run row36653Orientation.signs 8 0x6321324061206184608464324251405143803240542042866453))).map Grid.toRows)
private def box36653_15_gram517_run8 : Option (Grid 11) := box36653_15_gram517_run8Rows.map Grid.ofRows
private theorem box36653_15_gram517_run8_eq : (box36653_15_gram517_run0.bind (run row36653Orientation.signs 8 0x6321324061206184608464324251405143803240542042866453)) = box36653_15_gram517_run8 := by decide +kernel

private def box36653_15_gram517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram517_run8.bind (run row36653Orientation.signs 5 0x63213240612061846084))).map Grid.toRows)
private def box36653_15_gram517_run16 : Option (Grid 11) := box36653_15_gram517_run16Rows.map Grid.ofRows
private theorem box36653_15_gram517_run16_eq : (box36653_15_gram517_run8.bind (run row36653Orientation.signs 5 0x63213240612061846084)) = box36653_15_gram517_run16 := by decide +kernel

private theorem box36653_15_gram517_run : box36653_15_gram515_right.bind (run row36653Orientation.signs 21 0x632132406120618460846432425140514380324054204286645365824051548053803180825081502150) = box36653_15_gram517_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x632132406120618460846432425140514380324054204286645365824051548053803180825081502150 box36653_15_gram517_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x6321324061206184608464324251405143803240542042866453 box36653_15_gram517_run8_eq (box36653_15_gram517_run16_eq))

def box36653_15_gram517 : Tree 11 := .close 21 0x632132406120618460846432425140514380324054204286645365824051548053803180825081502150
private theorem box36653_15_gram517_checked : box36653_15_gram517.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram515_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram517_run (by decide +kernel)

def box36653_15_gram515 : Tree 11 := .split 5 0x53a8a340a052a2858250 0 5 (164259653656738) box36653_15_gram516 box36653_15_gram517
private theorem box36653_15_gram515_checked : box36653_15_gram515.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram514_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram515_run box36653_15_gram515_left_eq box36653_15_gram515_right_eq box36653_15_gram516_checked box36653_15_gram517_checked

private def box36653_15_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram514_right.bind (run row36653Orientation.signs 8 0x504240515420426364324380324042866453658242514051548053808250))).map Grid.toRows)
private def box36653_15_gram518_run0 : Option (Grid 11) := box36653_15_gram518_run0Rows.map Grid.ofRows
private theorem box36653_15_gram518_run0_eq : (box36653_15_gram514_right.bind (run row36653Orientation.signs 8 0x504240515420426364324380324042866453658242514051548053808250)) = box36653_15_gram518_run0 := by decide +kernel

private def box36653_15_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram518_run0.bind (run row36653Orientation.signs 7 0x5042405154204263643243803240))).map Grid.toRows)
private def box36653_15_gram518_run8 : Option (Grid 11) := box36653_15_gram518_run8Rows.map Grid.ofRows
private theorem box36653_15_gram518_run8_eq : (box36653_15_gram518_run0.bind (run row36653Orientation.signs 7 0x5042405154204263643243803240)) = box36653_15_gram518_run8 := by decide +kernel

private theorem box36653_15_gram518_run : box36653_15_gram514_right.bind (run row36653Orientation.signs 15 0x504240515420426364324380324042866453658242514051548053808250) = box36653_15_gram518_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x504240515420426364324380324042866453658242514051548053808250 box36653_15_gram518_run0_eq (box36653_15_gram518_run8_eq)

def box36653_15_gram518 : Tree 11 := .close 15 0x504240515420426364324380324042866453658242514051548053808250
private theorem box36653_15_gram518_checked : box36653_15_gram518.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram514_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram518_run (by decide +kernel)

def box36653_15_gram514 : Tree 11 := .split 1 0x4380 5 8 (-29194608781758) box36653_15_gram515 box36653_15_gram518
private theorem box36653_15_gram514_checked : box36653_15_gram514.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram512_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram514_run box36653_15_gram514_left_eq box36653_15_gram514_right_eq box36653_15_gram515_checked box36653_15_gram518_checked

def box36653_15_gram512 : Tree 11 := .split 11 0x40515480405154805310425140515480318081502150 0 8 (78309170554478) box36653_15_gram513 box36653_15_gram514
private theorem box36653_15_gram512_checked : box36653_15_gram512.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram511_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram512_run box36653_15_gram512_left_eq box36653_15_gram512_right_eq box36653_15_gram513_checked box36653_15_gram514_checked

private def box36653_15_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram511_right.bind (run row36653Orientation.signs 4 0x5310318081502150))).map Grid.toRows)
private def box36653_15_gram519_run0 : Option (Grid 11) := box36653_15_gram519_run0Rows.map Grid.ofRows
private theorem box36653_15_gram519_run0_eq : (box36653_15_gram511_right.bind (run row36653Orientation.signs 4 0x5310318081502150)) = box36653_15_gram519_run0 := by decide +kernel

private theorem box36653_15_gram519_run : box36653_15_gram511_right.bind (run row36653Orientation.signs 4 0x5310318081502150) = box36653_15_gram519_run0 :=
  box36653_15_gram519_run0_eq

private def box36653_15_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram519_run0 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram519_left : Option (Grid 11) := box36653_15_gram519_leftRows.map Grid.ofRows
private theorem box36653_15_gram519_left_eq : splitChild? row36653Orientation.signs box36653_15_gram519_run0 0 0 0 8 (78309170554478) false = box36653_15_gram519_left := by decide +kernel

private def box36653_15_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram519_run0 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram519_right : Option (Grid 11) := box36653_15_gram519_rightRows.map Grid.ofRows
private theorem box36653_15_gram519_right_eq : splitChild? row36653Orientation.signs box36653_15_gram519_run0 0 0 0 8 (78309170554478) true = box36653_15_gram519_right := by decide +kernel

private def box36653_15_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram519_left.bind (run row36653Orientation.signs 8 0x43804051548054a140515480a185405154808150))).map Grid.toRows)
private def box36653_15_gram520_run0 : Option (Grid 11) := box36653_15_gram520_run0Rows.map Grid.ofRows
private theorem box36653_15_gram520_run0_eq : (box36653_15_gram519_left.bind (run row36653Orientation.signs 8 0x43804051548054a140515480a185405154808150)) = box36653_15_gram520_run0 := by decide +kernel

private def box36653_15_gram520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram520_run0.bind (run row36653Orientation.signs 2 0x43804051))).map Grid.toRows)
private def box36653_15_gram520_run8 : Option (Grid 11) := box36653_15_gram520_run8Rows.map Grid.ofRows
private theorem box36653_15_gram520_run8_eq : (box36653_15_gram520_run0.bind (run row36653Orientation.signs 2 0x43804051)) = box36653_15_gram520_run8 := by decide +kernel

private theorem box36653_15_gram520_run : box36653_15_gram519_left.bind (run row36653Orientation.signs 10 0x43804051548054a140515480a185405154808150) = box36653_15_gram520_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x43804051548054a140515480a185405154808150 box36653_15_gram520_run0_eq (box36653_15_gram520_run8_eq)

private def box36653_15_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram520_run8 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram520_left : Option (Grid 11) := box36653_15_gram520_leftRows.map Grid.ofRows
private theorem box36653_15_gram520_left_eq : splitChild? row36653Orientation.signs box36653_15_gram520_run8 0 0 5 8 (-29194608781758) false = box36653_15_gram520_left := by decide +kernel

private def box36653_15_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram520_run8 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram520_right : Option (Grid 11) := box36653_15_gram520_rightRows.map Grid.ofRows
private theorem box36653_15_gram520_right_eq : splitChild? row36653Orientation.signs box36653_15_gram520_run8 0 0 5 8 (-29194608781758) true = box36653_15_gram520_right := by decide +kernel

private theorem box36653_15_gram521_run : box36653_15_gram520_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram520_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram520_left

private def box36653_15_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram520_left 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram521_left : Option (Grid 11) := box36653_15_gram521_leftRows.map Grid.ofRows
private theorem box36653_15_gram521_left_eq : splitChild? row36653Orientation.signs box36653_15_gram520_left 0 0 0 5 (188816934543098) false = box36653_15_gram521_left := by decide +kernel

private def box36653_15_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram520_left 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram521_right : Option (Grid 11) := box36653_15_gram521_rightRows.map Grid.ofRows
private theorem box36653_15_gram521_right_eq : splitChild? row36653Orientation.signs box36653_15_gram520_left 0 0 0 5 (188816934543098) true = box36653_15_gram521_right := by decide +kernel

private def box36653_15_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram521_left.bind (run row36653Orientation.signs 8 0x50415420426340513240542042104286645365824051548053808250))).map Grid.toRows)
private def box36653_15_gram522_run0 : Option (Grid 11) := box36653_15_gram522_run0Rows.map Grid.ofRows
private theorem box36653_15_gram522_run0_eq : (box36653_15_gram521_left.bind (run row36653Orientation.signs 8 0x50415420426340513240542042104286645365824051548053808250)) = box36653_15_gram522_run0 := by decide +kernel

private def box36653_15_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram522_run0.bind (run row36653Orientation.signs 6 0x504154204263405132405420))).map Grid.toRows)
private def box36653_15_gram522_run8 : Option (Grid 11) := box36653_15_gram522_run8Rows.map Grid.ofRows
private theorem box36653_15_gram522_run8_eq : (box36653_15_gram522_run0.bind (run row36653Orientation.signs 6 0x504154204263405132405420)) = box36653_15_gram522_run8 := by decide +kernel

private theorem box36653_15_gram522_run : box36653_15_gram521_left.bind (run row36653Orientation.signs 14 0x50415420426340513240542042104286645365824051548053808250) = box36653_15_gram522_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x50415420426340513240542042104286645365824051548053808250 box36653_15_gram522_run0_eq (box36653_15_gram522_run8_eq)

def box36653_15_gram522 : Tree 11 := .close 14 0x50415420426340513240542042104286645365824051548053808250
private theorem box36653_15_gram522_checked : box36653_15_gram522.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram521_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram522_run (by decide +kernel)

private def box36653_15_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram521_right.bind (run row36653Orientation.signs 8 0x4210428682656453654365324051432143803240542053104286645331626532405132405420612053104210428661846084645365824051548053803180825081502150))).map Grid.toRows)
private def box36653_15_gram523_run0 : Option (Grid 11) := box36653_15_gram523_run0Rows.map Grid.ofRows
private theorem box36653_15_gram523_run0_eq : (box36653_15_gram521_right.bind (run row36653Orientation.signs 8 0x4210428682656453654365324051432143803240542053104286645331626532405132405420612053104210428661846084645365824051548053803180825081502150)) = box36653_15_gram523_run0 := by decide +kernel

private def box36653_15_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram523_run0.bind (run row36653Orientation.signs 8 0x42104286826564536543653240514321438032405420531042866453316265324051324054206120531042104286618460846453))).map Grid.toRows)
private def box36653_15_gram523_run8 : Option (Grid 11) := box36653_15_gram523_run8Rows.map Grid.ofRows
private theorem box36653_15_gram523_run8_eq : (box36653_15_gram523_run0.bind (run row36653Orientation.signs 8 0x42104286826564536543653240514321438032405420531042866453316265324051324054206120531042104286618460846453)) = box36653_15_gram523_run8 := by decide +kernel

private def box36653_15_gram523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram523_run8.bind (run row36653Orientation.signs 8 0x421042868265645365436532405143214380324054205310428664533162653240513240))).map Grid.toRows)
private def box36653_15_gram523_run16 : Option (Grid 11) := box36653_15_gram523_run16Rows.map Grid.ofRows
private theorem box36653_15_gram523_run16_eq : (box36653_15_gram523_run8.bind (run row36653Orientation.signs 8 0x421042868265645365436532405143214380324054205310428664533162653240513240)) = box36653_15_gram523_run16 := by decide +kernel

private def box36653_15_gram523_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram523_run16.bind (run row36653Orientation.signs 8 0x4210428682656453654365324051432143803240))).map Grid.toRows)
private def box36653_15_gram523_run24 : Option (Grid 11) := box36653_15_gram523_run24Rows.map Grid.ofRows
private theorem box36653_15_gram523_run24_eq : (box36653_15_gram523_run16.bind (run row36653Orientation.signs 8 0x4210428682656453654365324051432143803240)) = box36653_15_gram523_run24 := by decide +kernel

private def box36653_15_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram523_run24.bind (run row36653Orientation.signs 2 0x42104286))).map Grid.toRows)
private def box36653_15_gram523_run32 : Option (Grid 11) := box36653_15_gram523_run32Rows.map Grid.ofRows
private theorem box36653_15_gram523_run32_eq : (box36653_15_gram523_run24.bind (run row36653Orientation.signs 2 0x42104286)) = box36653_15_gram523_run32 := by decide +kernel

private theorem box36653_15_gram523_run : box36653_15_gram521_right.bind (run row36653Orientation.signs 34 0x4210428682656453654365324051432143803240542053104286645331626532405132405420612053104210428661846084645365824051548053803180825081502150) = box36653_15_gram523_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x4210428682656453654365324051432143803240542053104286645331626532405132405420612053104210428661846084645365824051548053803180825081502150 box36653_15_gram523_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x42104286826564536543653240514321438032405420531042866453316265324051324054206120531042104286618460846453 box36653_15_gram523_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x421042868265645365436532405143214380324054205310428664533162653240513240 box36653_15_gram523_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x4210428682656453654365324051432143803240 box36653_15_gram523_run24_eq (box36653_15_gram523_run32_eq))))

def box36653_15_gram523 : Tree 11 := .close 34 0x4210428682656453654365324051432143803240542053104286645331626532405132405420612053104210428661846084645365824051548053803180825081502150
private theorem box36653_15_gram523_checked : box36653_15_gram523.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram521_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram523_run (by decide +kernel)

def box36653_15_gram521 : Tree 11 := .split 0 0x0 0 5 (188816934543098) box36653_15_gram522 box36653_15_gram523
private theorem box36653_15_gram521_checked : box36653_15_gram521.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram520_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram521_run box36653_15_gram521_left_eq box36653_15_gram521_right_eq box36653_15_gram522_checked box36653_15_gram523_checked

private def box36653_15_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram520_right.bind (run row36653Orientation.signs 8 0x421042868265658454636532643254a140514380324054204210428682a5a1856453658240515480538082508150))).map Grid.toRows)
private def box36653_15_gram524_run0 : Option (Grid 11) := box36653_15_gram524_run0Rows.map Grid.ofRows
private theorem box36653_15_gram524_run0_eq : (box36653_15_gram520_right.bind (run row36653Orientation.signs 8 0x421042868265658454636532643254a140514380324054204210428682a5a1856453658240515480538082508150)) = box36653_15_gram524_run0 := by decide +kernel

private def box36653_15_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram524_run0.bind (run row36653Orientation.signs 8 0x421042868265658454636532643254a140514380324054204210428682a5))).map Grid.toRows)
private def box36653_15_gram524_run8 : Option (Grid 11) := box36653_15_gram524_run8Rows.map Grid.ofRows
private theorem box36653_15_gram524_run8_eq : (box36653_15_gram524_run0.bind (run row36653Orientation.signs 8 0x421042868265658454636532643254a140514380324054204210428682a5)) = box36653_15_gram524_run8 := by decide +kernel

private def box36653_15_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram524_run8.bind (run row36653Orientation.signs 7 0x4210428682656584546365326432))).map Grid.toRows)
private def box36653_15_gram524_run16 : Option (Grid 11) := box36653_15_gram524_run16Rows.map Grid.ofRows
private theorem box36653_15_gram524_run16_eq : (box36653_15_gram524_run8.bind (run row36653Orientation.signs 7 0x4210428682656584546365326432)) = box36653_15_gram524_run16 := by decide +kernel

private theorem box36653_15_gram524_run : box36653_15_gram520_right.bind (run row36653Orientation.signs 23 0x421042868265658454636532643254a140514380324054204210428682a5a1856453658240515480538082508150) = box36653_15_gram524_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x421042868265658454636532643254a140514380324054204210428682a5a1856453658240515480538082508150 box36653_15_gram524_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x421042868265658454636532643254a140514380324054204210428682a5 box36653_15_gram524_run8_eq (box36653_15_gram524_run16_eq))

def box36653_15_gram524 : Tree 11 := .close 23 0x421042868265658454636532643254a140514380324054204210428682a5a1856453658240515480538082508150
private theorem box36653_15_gram524_checked : box36653_15_gram524.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram520_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram524_run (by decide +kernel)

def box36653_15_gram520 : Tree 11 := .split 10 0x43804051548054a140515480a185405154808150 5 8 (-29194608781758) box36653_15_gram521 box36653_15_gram524
private theorem box36653_15_gram520_checked : box36653_15_gram520.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram519_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram520_run box36653_15_gram520_left_eq box36653_15_gram520_right_eq box36653_15_gram521_checked box36653_15_gram524_checked

private theorem box36653_15_gram525_run : box36653_15_gram519_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram519_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram519_right

private def box36653_15_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram519_right 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram525_left : Option (Grid 11) := box36653_15_gram525_leftRows.map Grid.ofRows
private theorem box36653_15_gram525_left_eq : splitChild? row36653Orientation.signs box36653_15_gram519_right 0 0 5 8 (-29194608781758) false = box36653_15_gram525_left := by decide +kernel

private def box36653_15_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram519_right 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram525_right : Option (Grid 11) := box36653_15_gram525_rightRows.map Grid.ofRows
private theorem box36653_15_gram525_right_eq : splitChild? row36653Orientation.signs box36653_15_gram519_right 0 0 5 8 (-29194608781758) true = box36653_15_gram525_right := by decide +kernel

private theorem box36653_15_gram526_run : box36653_15_gram525_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram525_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram525_left

private def box36653_15_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram525_left 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram526_left : Option (Grid 11) := box36653_15_gram526_leftRows.map Grid.ofRows
private theorem box36653_15_gram526_left_eq : splitChild? row36653Orientation.signs box36653_15_gram525_left 0 0 0 5 (188816934543098) false = box36653_15_gram526_left := by decide +kernel

private def box36653_15_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram525_left 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram526_right : Option (Grid 11) := box36653_15_gram526_rightRows.map Grid.ofRows
private theorem box36653_15_gram526_right_eq : splitChild? row36653Orientation.signs box36653_15_gram525_left 0 0 0 5 (188816934543098) true = box36653_15_gram526_right := by decide +kernel

private def box36653_15_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram526_left.bind (run row36653Orientation.signs 6 0x54a1a1854081425181502150))).map Grid.toRows)
private def box36653_15_gram527_run0 : Option (Grid 11) := box36653_15_gram527_run0Rows.map Grid.ofRows
private theorem box36653_15_gram527_run0_eq : (box36653_15_gram526_left.bind (run row36653Orientation.signs 6 0x54a1a1854081425181502150)) = box36653_15_gram527_run0 := by decide +kernel

private theorem box36653_15_gram527_run : box36653_15_gram526_left.bind (run row36653Orientation.signs 6 0x54a1a1854081425181502150) = box36653_15_gram527_run0 :=
  box36653_15_gram527_run0_eq

private def box36653_15_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram527_run0 0 0 0 8 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram527_left : Option (Grid 11) := box36653_15_gram527_leftRows.map Grid.ofRows
private theorem box36653_15_gram527_left_eq : splitChild? row36653Orientation.signs box36653_15_gram527_run0 0 0 0 8 (90587810997658) false = box36653_15_gram527_left := by decide +kernel

private def box36653_15_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram527_run0 0 0 0 8 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram527_right : Option (Grid 11) := box36653_15_gram527_rightRows.map Grid.ofRows
private theorem box36653_15_gram527_right_eq : splitChild? row36653Orientation.signs box36653_15_gram527_run0 0 0 0 8 (90587810997658) true = box36653_15_gram527_right := by decide +kernel

private def box36653_15_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram527_left.bind (run row36653Orientation.signs 8 0x32613241432143803240612042866184608464536582405154805380438031808250))).map Grid.toRows)
private def box36653_15_gram528_run0 : Option (Grid 11) := box36653_15_gram528_run0Rows.map Grid.ofRows
private theorem box36653_15_gram528_run0_eq : (box36653_15_gram527_left.bind (run row36653Orientation.signs 8 0x32613241432143803240612042866184608464536582405154805380438031808250)) = box36653_15_gram528_run0 := by decide +kernel

private def box36653_15_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram528_run0.bind (run row36653Orientation.signs 8 0x326132414321438032406120428661846084))).map Grid.toRows)
private def box36653_15_gram528_run8 : Option (Grid 11) := box36653_15_gram528_run8Rows.map Grid.ofRows
private theorem box36653_15_gram528_run8_eq : (box36653_15_gram528_run0.bind (run row36653Orientation.signs 8 0x326132414321438032406120428661846084)) = box36653_15_gram528_run8 := by decide +kernel

private def box36653_15_gram528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram528_run8.bind (run row36653Orientation.signs 1 0x3261))).map Grid.toRows)
private def box36653_15_gram528_run16 : Option (Grid 11) := box36653_15_gram528_run16Rows.map Grid.ofRows
private theorem box36653_15_gram528_run16_eq : (box36653_15_gram528_run8.bind (run row36653Orientation.signs 1 0x3261)) = box36653_15_gram528_run16 := by decide +kernel

private theorem box36653_15_gram528_run : box36653_15_gram527_left.bind (run row36653Orientation.signs 17 0x32613241432143803240612042866184608464536582405154805380438031808250) = box36653_15_gram528_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x32613241432143803240612042866184608464536582405154805380438031808250 box36653_15_gram528_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x326132414321438032406120428661846084 box36653_15_gram528_run8_eq (box36653_15_gram528_run16_eq))

def box36653_15_gram528 : Tree 11 := .close 17 0x32613241432143803240612042866184608464536582405154805380438031808250
private theorem box36653_15_gram528_checked : box36653_15_gram528.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram527_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram528_run (by decide +kernel)

private def box36653_15_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram527_right.bind (run row36653Orientation.signs 8 0x4032405132414380542032104286645365824081423153804380318082508150))).map Grid.toRows)
private def box36653_15_gram529_run0 : Option (Grid 11) := box36653_15_gram529_run0Rows.map Grid.ofRows
private theorem box36653_15_gram529_run0_eq : (box36653_15_gram527_right.bind (run row36653Orientation.signs 8 0x4032405132414380542032104286645365824081423153804380318082508150)) = box36653_15_gram529_run0 := by decide +kernel

private def box36653_15_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram529_run0.bind (run row36653Orientation.signs 8 0x40324051324143805420321042866453))).map Grid.toRows)
private def box36653_15_gram529_run8 : Option (Grid 11) := box36653_15_gram529_run8Rows.map Grid.ofRows
private theorem box36653_15_gram529_run8_eq : (box36653_15_gram529_run0.bind (run row36653Orientation.signs 8 0x40324051324143805420321042866453)) = box36653_15_gram529_run8 := by decide +kernel

private theorem box36653_15_gram529_run : box36653_15_gram527_right.bind (run row36653Orientation.signs 16 0x4032405132414380542032104286645365824081423153804380318082508150) = box36653_15_gram529_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4032405132414380542032104286645365824081423153804380318082508150 box36653_15_gram529_run0_eq (box36653_15_gram529_run8_eq)

def box36653_15_gram529 : Tree 11 := .close 16 0x4032405132414380542032104286645365824081423153804380318082508150
private theorem box36653_15_gram529_checked : box36653_15_gram529.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram527_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram529_run (by decide +kernel)

def box36653_15_gram527 : Tree 11 := .split 6 0x54a1a1854081425181502150 0 8 (90587810997658) box36653_15_gram528 box36653_15_gram529
private theorem box36653_15_gram527_checked : box36653_15_gram527.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram526_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram527_run box36653_15_gram527_left_eq box36653_15_gram527_right_eq box36653_15_gram528_checked box36653_15_gram529_checked

private def box36653_15_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram526_right.bind (run row36653Orientation.signs 4 0x4081425181502150))).map Grid.toRows)
private def box36653_15_gram530_run0 : Option (Grid 11) := box36653_15_gram530_run0Rows.map Grid.ofRows
private theorem box36653_15_gram530_run0_eq : (box36653_15_gram526_right.bind (run row36653Orientation.signs 4 0x4081425181502150)) = box36653_15_gram530_run0 := by decide +kernel

private theorem box36653_15_gram530_run : box36653_15_gram526_right.bind (run row36653Orientation.signs 4 0x4081425181502150) = box36653_15_gram530_run0 :=
  box36653_15_gram530_run0_eq

private def box36653_15_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram530_run0 0 0 0 8 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram530_left : Option (Grid 11) := box36653_15_gram530_leftRows.map Grid.ofRows
private theorem box36653_15_gram530_left_eq : splitChild? row36653Orientation.signs box36653_15_gram530_run0 0 0 0 8 (90587810997658) false = box36653_15_gram530_left := by decide +kernel

private def box36653_15_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram530_run0 0 0 0 8 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram530_right : Option (Grid 11) := box36653_15_gram530_rightRows.map Grid.ofRows
private theorem box36653_15_gram530_right_eq : splitChild? row36653Orientation.signs box36653_15_gram530_run0 0 0 0 8 (90587810997658) true = box36653_15_gram530_right := by decide +kernel

private def box36653_15_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram530_left.bind (run row36653Orientation.signs 8 0x43213180321021a581a4a1423142a24142314380421032104286a285a18564536582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram531_run0 : Option (Grid 11) := box36653_15_gram531_run0Rows.map Grid.ofRows
private theorem box36653_15_gram531_run0_eq : (box36653_15_gram530_left.bind (run row36653Orientation.signs 8 0x43213180321021a581a4a1423142a24142314380421032104286a285a18564536582408153804380318082508150)) = box36653_15_gram531_run0 := by decide +kernel

private def box36653_15_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram531_run0.bind (run row36653Orientation.signs 8 0x43213180321021a581a4a1423142a24142314380421032104286a285a185))).map Grid.toRows)
private def box36653_15_gram531_run8 : Option (Grid 11) := box36653_15_gram531_run8Rows.map Grid.ofRows
private theorem box36653_15_gram531_run8_eq : (box36653_15_gram531_run0.bind (run row36653Orientation.signs 8 0x43213180321021a581a4a1423142a24142314380421032104286a285a185)) = box36653_15_gram531_run8 := by decide +kernel

private def box36653_15_gram531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram531_run8.bind (run row36653Orientation.signs 7 0x43213180321021a581a4a1423142))).map Grid.toRows)
private def box36653_15_gram531_run16 : Option (Grid 11) := box36653_15_gram531_run16Rows.map Grid.ofRows
private theorem box36653_15_gram531_run16_eq : (box36653_15_gram531_run8.bind (run row36653Orientation.signs 7 0x43213180321021a581a4a1423142)) = box36653_15_gram531_run16 := by decide +kernel

private theorem box36653_15_gram531_run : box36653_15_gram530_left.bind (run row36653Orientation.signs 23 0x43213180321021a581a4a1423142a24142314380421032104286a285a18564536582408153804380318082508150) = box36653_15_gram531_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x43213180321021a581a4a1423142a24142314380421032104286a285a18564536582408153804380318082508150 box36653_15_gram531_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x43213180321021a581a4a1423142a24142314380421032104286a285a185 box36653_15_gram531_run8_eq (box36653_15_gram531_run16_eq))

def box36653_15_gram531 : Tree 11 := .close 23 0x43213180321021a581a4a1423142a24142314380421032104286a285a18564536582408153804380318082508150
private theorem box36653_15_gram531_checked : box36653_15_gram531.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram530_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram531_run (by decide +kernel)

private def box36653_15_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram530_right.bind (run row36653Orientation.signs 8 0x432131803240428621a5328581a46453a142a2418241423143804286a285a18564536582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram532_run0 : Option (Grid 11) := box36653_15_gram532_run0Rows.map Grid.ofRows
private theorem box36653_15_gram532_run0_eq : (box36653_15_gram530_right.bind (run row36653Orientation.signs 8 0x432131803240428621a5328581a46453a142a2418241423143804286a285a18564536582408153804380318082508150)) = box36653_15_gram532_run0 := by decide +kernel

private def box36653_15_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram532_run0.bind (run row36653Orientation.signs 8 0x432131803240428621a5328581a46453a142a2418241423143804286a285a185))).map Grid.toRows)
private def box36653_15_gram532_run8 : Option (Grid 11) := box36653_15_gram532_run8Rows.map Grid.ofRows
private theorem box36653_15_gram532_run8_eq : (box36653_15_gram532_run0.bind (run row36653Orientation.signs 8 0x432131803240428621a5328581a46453a142a2418241423143804286a285a185)) = box36653_15_gram532_run8 := by decide +kernel

private def box36653_15_gram532_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram532_run8.bind (run row36653Orientation.signs 8 0x432131803240428621a5328581a46453))).map Grid.toRows)
private def box36653_15_gram532_run16 : Option (Grid 11) := box36653_15_gram532_run16Rows.map Grid.ofRows
private theorem box36653_15_gram532_run16_eq : (box36653_15_gram532_run8.bind (run row36653Orientation.signs 8 0x432131803240428621a5328581a46453)) = box36653_15_gram532_run16 := by decide +kernel

private theorem box36653_15_gram532_run : box36653_15_gram530_right.bind (run row36653Orientation.signs 24 0x432131803240428621a5328581a46453a142a2418241423143804286a285a18564536582408153804380318082508150) = box36653_15_gram532_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x432131803240428621a5328581a46453a142a2418241423143804286a285a18564536582408153804380318082508150 box36653_15_gram532_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x432131803240428621a5328581a46453a142a2418241423143804286a285a185 box36653_15_gram532_run8_eq (box36653_15_gram532_run16_eq))

def box36653_15_gram532 : Tree 11 := .close 24 0x432131803240428621a5328581a46453a142a2418241423143804286a285a18564536582408153804380318082508150
private theorem box36653_15_gram532_checked : box36653_15_gram532.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram530_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram532_run (by decide +kernel)

def box36653_15_gram530 : Tree 11 := .split 4 0x4081425181502150 0 8 (90587810997658) box36653_15_gram531 box36653_15_gram532
private theorem box36653_15_gram530_checked : box36653_15_gram530.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram526_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram530_run box36653_15_gram530_left_eq box36653_15_gram530_right_eq box36653_15_gram531_checked box36653_15_gram532_checked

def box36653_15_gram526 : Tree 11 := .split 0 0x0 0 5 (188816934543098) box36653_15_gram527 box36653_15_gram530
private theorem box36653_15_gram526_checked : box36653_15_gram526.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram525_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram526_run box36653_15_gram526_left_eq box36653_15_gram526_right_eq box36653_15_gram527_checked box36653_15_gram530_checked

private def box36653_15_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram525_right.bind (run row36653Orientation.signs 8 0x42104086648542636043605265324051324054206485658442636532643243803240421042866453658254a14051438054a882a5a18540515480538082508150))).map Grid.toRows)
private def box36653_15_gram533_run0 : Option (Grid 11) := box36653_15_gram533_run0Rows.map Grid.ofRows
private theorem box36653_15_gram533_run0_eq : (box36653_15_gram525_right.bind (run row36653Orientation.signs 8 0x42104086648542636043605265324051324054206485658442636532643243803240421042866453658254a14051438054a882a5a18540515480538082508150)) = box36653_15_gram533_run0 := by decide +kernel

private def box36653_15_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram533_run0.bind (run row36653Orientation.signs 8 0x42104086648542636043605265324051324054206485658442636532643243803240421042866453658254a140514380))).map Grid.toRows)
private def box36653_15_gram533_run8 : Option (Grid 11) := box36653_15_gram533_run8Rows.map Grid.ofRows
private theorem box36653_15_gram533_run8_eq : (box36653_15_gram533_run0.bind (run row36653Orientation.signs 8 0x42104086648542636043605265324051324054206485658442636532643243803240421042866453658254a140514380)) = box36653_15_gram533_run8 := by decide +kernel

private def box36653_15_gram533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram533_run8.bind (run row36653Orientation.signs 8 0x4210408664854263604360526532405132405420648565844263653264324380))).map Grid.toRows)
private def box36653_15_gram533_run16 : Option (Grid 11) := box36653_15_gram533_run16Rows.map Grid.ofRows
private theorem box36653_15_gram533_run16_eq : (box36653_15_gram533_run8.bind (run row36653Orientation.signs 8 0x4210408664854263604360526532405132405420648565844263653264324380)) = box36653_15_gram533_run16 := by decide +kernel

private def box36653_15_gram533_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram533_run16.bind (run row36653Orientation.signs 8 0x42104086648542636043605265324051))).map Grid.toRows)
private def box36653_15_gram533_run24 : Option (Grid 11) := box36653_15_gram533_run24Rows.map Grid.ofRows
private theorem box36653_15_gram533_run24_eq : (box36653_15_gram533_run16.bind (run row36653Orientation.signs 8 0x42104086648542636043605265324051)) = box36653_15_gram533_run24 := by decide +kernel

private theorem box36653_15_gram533_run : box36653_15_gram525_right.bind (run row36653Orientation.signs 32 0x42104086648542636043605265324051324054206485658442636532643243803240421042866453658254a14051438054a882a5a18540515480538082508150) = box36653_15_gram533_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x42104086648542636043605265324051324054206485658442636532643243803240421042866453658254a14051438054a882a5a18540515480538082508150 box36653_15_gram533_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x42104086648542636043605265324051324054206485658442636532643243803240421042866453658254a140514380 box36653_15_gram533_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x4210408664854263604360526532405132405420648565844263653264324380 box36653_15_gram533_run16_eq (box36653_15_gram533_run24_eq)))

def box36653_15_gram533 : Tree 11 := .close 32 0x42104086648542636043605265324051324054206485658442636532643243803240421042866453658254a14051438054a882a5a18540515480538082508150
private theorem box36653_15_gram533_checked : box36653_15_gram533.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram525_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram533_run (by decide +kernel)

def box36653_15_gram525 : Tree 11 := .split 0 0x0 5 8 (-29194608781758) box36653_15_gram526 box36653_15_gram533
private theorem box36653_15_gram525_checked : box36653_15_gram525.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram519_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram525_run box36653_15_gram525_left_eq box36653_15_gram525_right_eq box36653_15_gram526_checked box36653_15_gram533_checked

def box36653_15_gram519 : Tree 11 := .split 4 0x5310318081502150 0 8 (78309170554478) box36653_15_gram520 box36653_15_gram525
private theorem box36653_15_gram519_checked : box36653_15_gram519.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram511_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram519_run box36653_15_gram519_left_eq box36653_15_gram519_right_eq box36653_15_gram520_checked box36653_15_gram525_checked

def box36653_15_gram511 : Tree 11 := .split 1 0x4051 0 5 (176538294099918) box36653_15_gram512 box36653_15_gram519
theorem box36653_15_gram511_checked : box36653_15_gram511.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram443_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram511_run box36653_15_gram511_left_eq box36653_15_gram511_right_eq box36653_15_gram512_checked box36653_15_gram519_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
